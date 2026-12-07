module
/- Source paper attribution (adapted work):
   Adapted from Curt Healey (https://arxiv.org/abs/2510.00121v2); copyright (c) 2025 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md. -/
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2510_00121.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Operator Monotone and Operator Convex Functions

Formalization of Section 3.1 ("Operator Monotone and Operator Convex functions", lines 378–612) of
Curt Healey's review of Löwner's theorem (`arXiv:2510.00121v2`), establishing spectral convexity of
convex combinations of self-adjoint operators, order-lowering and cone closure properties, automatic
local continuity of order-`2` operator monotone functions on open subsets of `ℝ`, Hansen's unitary
dilation theorem (`order 2n` operator monotonicity on `(0, ∞)` implies `order n` operator
concavity), the Bendat–Sherman finite-order characterizations of `C⋆`-algebra operator monotonicity
and operator convexity, and concrete operator monotonicity of `x ↦ -x⁻¹` on `(0, ∞)` and `(-∞, 0)`.

## Main declarations

* `OperatorMonotone.spectrum_convex_combo_subset_cstar`,
  `OperatorMonotone.spectrum_convex_combo_subset`,
  `OperatorMonotone.spectrum_convex_combo_subset_Ioo`: spectral convexity of convex combinations.
* `OperatorMonotone.IsOperatorMonotoneOrderOn.mono_order`,
  `OperatorMonotone.IsOperatorConvexOrderOn.mono_order`,
  `OperatorMonotone.IsOperatorConcaveOrderOn.mono_order`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.monotoneOn`,
  `OperatorMonotone.IsOperatorConvexOrderOn.convexOn`,
  `OperatorMonotone.IsOperatorConcaveOrderOn.concaveOn`: order lowering and scalar specializations.
* `OperatorMonotone.IsOperatorMonotoneOrderOn.continuousOn`,
  `OperatorMonotone.IsOperatorMonotoneOn.continuousOn`: automatic continuity on open sets `U ⊆ ℝ`.
* `OperatorMonotone.IsOperatorMonotoneOn.add`, `OperatorMonotone.IsOperatorMonotoneOn.smul`,
  `OperatorMonotone.IsOperatorMonotoneOn.congr`, `OperatorMonotone.IsOperatorConcaveOn.add`,
  `OperatorMonotone.IsOperatorConcaveOn.smul`, `OperatorMonotone.IsOperatorConcaveOn.congr`: convex
  cone operations and congruence invariance.
* `OperatorMonotone.IsOperatorMonotoneOrderOn.isOperatorConcaveOrderOn_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.concaveOn_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.continuousOn_Ioi`: Hansen's unitary dilation theorem.
* `OperatorMonotone.isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex`,
  `OperatorMonotone.isOperatorConvexOn_iff_forall_order_of_isOpen_convex`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_iff_forall_order`,
  `OperatorMonotone.isOperatorConvexOn_Ioo_iff_forall_order`,
  `OperatorMonotone.IsOperatorMonotoneOn.isOperatorConcaveOn_Ioi`: finite-order characterizations
  and operator concavity on `(0, ∞)`.
* `OperatorMonotone.isOperatorMonotoneOrderOn_of_tendsto`,
  `OperatorMonotone.isOperatorMonotoneOn_of_tendsto`,
  `OperatorMonotone.isOperatorMonotoneOn_Ioi_neg_inv`,
  `OperatorMonotone.isOperatorMonotoneOn_Iio_neg_inv`: pointwise limits and `x ↦ -x⁻¹`.

## Source correspondence

Read against Section 3.1 (`loewner_theorem_review.tex`, lines 378–612, `arXiv:2510.00121v2`):
* Spectral convexity remark (line 389): `OperatorMonotone.spectrum_convex_combo_subset_cstar`,
  `OperatorMonotone.spectrum_convex_combo_subset`,
  `OperatorMonotone.spectrum_convex_combo_subset_Ioo`.
* `\label{operator-monotone-implies-operator-concave}`:
  `OperatorMonotone.IsOperatorMonotoneOrderOn.isOperatorConcaveOrderOn_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.concaveOn_Ioi`,
  `OperatorMonotone.IsOperatorMonotoneOrderOn.continuousOn_Ioi`.
* `\label{operator-monotone-characterized-by-finite-orders}`:
  `OperatorMonotone.isOperatorMonotoneOn_Ioo_iff_forall_order`,
  `OperatorMonotone.isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex`.
* `\label{operator-concave-characterized-by-finite-orders}`:
  `OperatorMonotone.isOperatorConvexOn_Ioo_iff_forall_order`,
  `OperatorMonotone.isOperatorConvexOn_iff_forall_order_of_isOpen_convex`.
* `\label{operatpr-monotone-implies-operator-concave}`:
  `OperatorMonotone.IsOperatorMonotoneOn.isOperatorConcaveOn_Ioi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Filter Matrix Polynomial Set Topology
open scoped CStarAlgebra ComplexOrder InnerProductSpace MatrixOrder

universe u

/-! ### Concavity Characterizations and Spectral Convexity -/

section ConcaveIffAndSpectrum

/-- Matrix-inequality characterization of `OperatorMonotone.IsOperatorConcaveOrderOn`. -/
theorem isOperatorConcaveOrderOn_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConcaveOrderOn n s f ↔
      ∀ ⦃A B : Matrix (Fin n) (Fin n) ℂ⦄,
        A.IsHermitian → B.IsHermitian → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t • cfc f A + (1 - t) • cfc f B ≤ cfc f (t • A + (1 - t) • B) := by
  rw [isOperatorConcaveOrderOn_iff_neg, isOperatorConvexOrderOn_iff]
  refine forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [cfc_neg', Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, smul_neg, ← neg_add,
    neg_le_neg_iff]
/-- Operator-inequality characterization of `OperatorMonotone.IsOperatorConcaveOn`. -/
theorem isOperatorConcaveOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConcaveOn.{u} s f ↔
      ∀ ⦃𝒜 : Type u⦄ [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] ⦃A B : 𝒜⦄,
        IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          t • cfc f A + (1 - t) • cfc f B ≤ cfc f (t • A + (1 - t) • B) := by
  rw [isOperatorConcaveOn_iff_neg, isOperatorConvexOn_iff]
  refine ⟨fun h 𝒜 _ _ _ A B hA hB hAs hBs t ht ↦ ?_, fun h 𝒜 _ _ _ A B hA hB hAs hBs t ht ↦ ?_⟩
  · have h' := h hA hB hAs hBs ht
    rwa [cfc_neg', Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, smul_neg, ← neg_add,
      neg_le_neg_iff] at h'
  · rw [cfc_neg', Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, smul_neg, ← neg_add,
      neg_le_neg_iff]
    exact h hA hB hAs hBs ht
private lemma exists_Icc_spectrum_bounds {𝒜 : Type u} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [Nontrivial 𝒜] {U : Set ℝ} (hU : Convex ℝ U) {A B : 𝒜}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAU : spectrum ℝ A ⊆ U) (hBU : spectrum ℝ B ⊆ U) :
    ∃ c d : ℝ, Icc c d ⊆ U ∧ algebraMap ℝ 𝒜 c ≤ A ∧ A ≤ algebraMap ℝ 𝒜 d ∧
      algebraMap ℝ 𝒜 c ≤ B ∧ B ≤ algebraMap ℝ 𝒜 d ∧
      spectrum ℝ A ⊆ Icc c d ∧ spectrum ℝ B ⊆ Icc c d := by
  set S : Set ℝ := spectrum ℝ A ∪ spectrum ℝ B
  have hScpt : IsCompact S := (ContinuousFunctionalCalculus.isCompact_spectrum A).union
    (ContinuousFunctionalCalculus.isCompact_spectrum B)
  have hSne : S.Nonempty := (ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA).inl
  obtain ⟨c, hcS, hc⟩ := hScpt.exists_isMinOn hSne continuousOn_id
  obtain ⟨d, hdS, hd⟩ := hScpt.exists_isMaxOn hSne continuousOn_id
  exact ⟨c, d, hU.ordConnected.out (union_subset hAU hBU hcS) (union_subset hAU hBU hdS),
    (algebraMap_le_iff_le_spectrum hA).mpr fun _ hx ↦ hc (Or.inl hx),
    (le_algebraMap_iff_spectrum_le hA).mpr fun _ hx ↦ hd (Or.inl hx),
    (algebraMap_le_iff_le_spectrum hB).mpr fun _ hx ↦ hc (Or.inr hx),
    (le_algebraMap_iff_spectrum_le hB).mpr fun _ hx ↦ hd (Or.inr hx),
    fun _ hx ↦ ⟨hc (Or.inl hx), hd (Or.inl hx)⟩, fun _ hx ↦ ⟨hc (Or.inr hx), hd (Or.inr hx)⟩⟩
/-- Real spectra of convex combinations of self-adjoint `C⋆`-algebra elements stay in `U`. -/
theorem spectrum_convex_combo_subset_cstar {𝒜 : Type u} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] {U : Set ℝ} (hU : Convex ℝ U) {A B : 𝒜} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hAU : spectrum ℝ A ⊆ U) (hBU : spectrum ℝ B ⊆ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : spectrum ℝ (t • A + (1 - t) • B) ⊆ U := by
  rcases subsingleton_or_nontrivial 𝒜 with _ | _
  · intro x hx; rw [spectrum.mem_iff] at hx
    exact False.elim (hx ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩)
  · obtain ⟨c, d, hcdU, hcA, hAd, hcB, hBd, -, -⟩ := exists_Icc_spectrum_bounds hU hA hB hAU hBU
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcomb_sa := ((IsSelfAdjoint.all t).smul hA).add ((IsSelfAdjoint.all (1 - t)).smul hB)
    have hsum_s (r : ℝ) : t • algebraMap ℝ 𝒜 r + (1 - t) • algebraMap ℝ 𝒜 r = algebraMap ℝ 𝒜 r := by
      rw [← add_smul, add_sub_cancel, one_smul]
    have hlow := (hsum_s c).symm.trans_le (add_le_add (smul_le_smul_of_nonneg_left hcA ht.1)
      (smul_le_smul_of_nonneg_left hcB ht1))
    have hhigh := (add_le_add (smul_le_smul_of_nonneg_left hAd ht.1)
      (smul_le_smul_of_nonneg_left hBd ht1)).trans_eq (hsum_s d)
    exact fun x hx ↦ hcdU ⟨(algebraMap_le_iff_le_spectrum hcomb_sa).mp hlow x hx,
      (le_algebraMap_iff_spectrum_le hcomb_sa).mp hhigh x hx⟩
/-- Real spectra of convex combinations of Hermitian matrices remain inside any convex set `U`. -/
theorem spectrum_convex_combo_subset {n : ℕ} {U : Set ℝ} (hU : Convex ℝ U)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAU : spectrum ℝ A ⊆ U) (hBU : spectrum ℝ B ⊆ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spectrum ℝ (t • A + (1 - t) • B) ⊆ U := by
  open scoped Matrix.Norms.L2Operator in
  exact spectrum_convex_combo_subset_cstar hU hA.isSelfAdjoint hB.isSelfAdjoint hAU hBU ht
/-- Real spectra of convex combinations of Hermitian matrices with spectra in `(a, b)` stay in
`(a, b)`. -/
theorem spectrum_convex_combo_subset_Ioo {n : ℕ} {a b : ℝ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAU : spectrum ℝ A ⊆ Ioo a b)
    (hBU : spectrum ℝ B ⊆ Ioo a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    spectrum ℝ (t • A + (1 - t) • B) ⊆ Ioo a b :=
  spectrum_convex_combo_subset (convex_Ioo a b) hA hB hAU hBU ht
end ConcaveIffAndSpectrum

/-! ### Block-Diagonal and Reindexing Helpers -/

section MatrixBlockHelpers

private noncomputable def reindexStarAlgEquiv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) :
    Matrix m m ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e) fun _ ↦ by
    ext; simp [star_eq_conjTranspose]

private lemma continuous_reindexStarAlgEquiv {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (e : m ≃ n) :
    Continuous (reindexStarAlgEquiv e) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))

private lemma isHermitian_fromBlocks_diag {m k : Type*} {A : Matrix m m ℂ} {B : Matrix k k ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq]; simp

private lemma posSemidef_fromBlocks_diag {m k : Type*} [Finite m] [Finite k]
    {A : Matrix m m ℂ} {B : Matrix k k ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite k
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨isHermitian_fromBlocks_diag hA.1 hB.1, fun x ↦ ?_⟩
  have hsplit : star x ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hsplit]; exact add_nonneg (hA.2 _) (hB.2 _)

private lemma fromBlocks_diag_le_iff {m k : Type*} [Finite m] [Finite k]
    {A₁ A₂ : Matrix m m ℂ} {B₁ B₂ : Matrix k k ℂ} :
    Matrix.fromBlocks A₁ 0 0 B₁ ≤ Matrix.fromBlocks A₂ 0 0 B₂ ↔ A₁ ≤ A₂ ∧ B₁ ≤ B₂ := by
  have hsub : Matrix.fromBlocks A₂ 0 0 B₂ - Matrix.fromBlocks A₁ 0 0 B₁ =
      Matrix.fromBlocks (A₂ - A₁) 0 0 (B₂ - B₁) := by ext (i | i) (j | j) <;> simp
  simp only [Matrix.le_iff, hsub]
  exact ⟨fun h ↦ ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩,
    fun h ↦ posSemidef_fromBlocks_diag h.1 h.2⟩

private lemma spectrum_real_fromBlocks_diag {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (A : Matrix m m ℂ) (B : Matrix k k ℂ) :
    spectrum ℝ (Matrix.fromBlocks A 0 0 B) = spectrum ℝ A ∪ spectrum ℝ B := by
  ext z
  simp only [Set.mem_union, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not]
  have hsub : algebraMap ℝ (Matrix (m ⊕ k) (m ⊕ k) ℂ) z - Matrix.fromBlocks A 0 0 B =
      Matrix.fromBlocks (algebraMap ℝ (Matrix m m ℂ) z - A) 0 0
        (algebraMap ℝ (Matrix k k ℂ) z - B) := by
    ext (i | i) (j | j) <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, mul_eq_zero]

private lemma cfc_fromBlocks_diag {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {A : Matrix m m ℂ} {B : Matrix k k ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hAB : (Matrix.fromBlocks A 0 0 B).IsHermitian := isHermitian_fromBlocks_diag hA hB
  let J₁ : Matrix (m ⊕ k) m ℂ := (1 : Matrix (m ⊕ k) (m ⊕ k) ℂ).submatrix id Sum.inl
  let J₂ : Matrix (m ⊕ k) k ℂ := (1 : Matrix (m ⊕ k) (m ⊕ k) ℂ).submatrix id Sum.inr
  have hmul₁ (M : Matrix (m ⊕ k) (m ⊕ k) ℂ) (r : m ⊕ k) (j : m) :
      (M * J₁) r j = M r (Sum.inl j) := by simp [J₁, Matrix.mul_apply, Matrix.one_apply]
  have hmul₂ (M : Matrix (m ⊕ k) (m ⊕ k) ℂ) (r : m ⊕ k) (j : k) :
      (M * J₂) r j = M r (Sum.inr j) := by simp [J₂, Matrix.mul_apply, Matrix.one_apply]
  have hinter₁ : Matrix.fromBlocks A 0 0 B * J₁ = J₁ * A := by
    ext (i | i) j <;> simp [hmul₁, J₁, Matrix.mul_apply, Matrix.one_apply]
  have hinter₂ : Matrix.fromBlocks A 0 0 B * J₂ = J₂ * B := by
    ext (i | i) j <;> simp [hmul₂, J₂, Matrix.mul_apply, Matrix.one_apply]
  have hcfc₁ := hAB.cfc_mul_eq_mul_cfc hA hinter₁ f
  have hcfc₂ := hAB.cfc_mul_eq_mul_cfc hB hinter₂ f
  ext (i | i) (j | j)
  · simpa [hmul₁, J₁, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hcfc₁ (Sum.inl i)) j
  · simpa [hmul₂, J₂, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hcfc₂ (Sum.inl i)) j
  · simpa [hmul₁, J₁, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hcfc₁ (Sum.inr i)) j
  · simpa [hmul₂, J₂, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hcfc₂ (Sum.inr i)) j

end MatrixBlockHelpers

/-! ### Finite-Order Lowering, Scalar Specializations, and `C⋆`-Algebra Specialization -/

section OrderLoweringAndScalar

private lemma pad_block_hermitian_and_spectrum {m n : ℕ} (hmn : m ≤ n) {s : Set ℝ} {c₀ : ℝ}
    (hc₀ : c₀ ∈ s) {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.IsHermitian) (hXs : spectrum ℝ X ⊆ s) :
    let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
    let X' := reindexStarAlgEquiv e (Matrix.fromBlocks X 0 0 (algebraMap ℝ _ c₀))
    X'.IsHermitian ∧ spectrum ℝ X' ⊆ s ∧
      ∀ f : ℝ → ℝ, cfc f X' = reindexStarAlgEquiv e
        (Matrix.fromBlocks (cfc f X) 0 0 (cfc f (algebraMap ℝ _ c₀))) := by
  open scoped Matrix.Norms.L2Operator in
  let C₀ : Matrix (Fin (n - m)) (Fin (n - m)) ℂ := algebraMap ℝ _ c₀
  have hC₀ : C₀.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) c₀)
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  let Φ := reindexStarAlgEquiv e; have hΦc := continuous_reindexStarAlgEquiv e
  let FB := Matrix.fromBlocks X 0 0 C₀
  have hFB : FB.IsHermitian := isHermitian_fromBlocks_diag hX hC₀
  refine ⟨isHermitian_iff_isSelfAdjoint.mpr (hFB.isSelfAdjoint.map Φ), ?_, fun f ↦ ?_⟩
  · rw [hFB.isSelfAdjoint.map_spectrum_real Φ Φ.injective hΦc, spectrum_real_fromBlocks_diag]
    exact union_subset hXs
      ((CFC.spectrum_algebraMap_subset c₀).trans (singleton_subset_iff.mpr hc₀))
  · rw [← StarAlgHomClass.map_cfc Φ f FB (FB.finite_real_spectrum.continuousOn f) hΦc
        (ha := hFB.isSelfAdjoint) (hφa := hFB.isSelfAdjoint.map Φ),
      cfc_fromBlocks_diag hX hC₀ f]

/-- Finite-order operator monotonicity lowers unconditionally from order `n` to any `m ≤ n`. -/
theorem IsOperatorMonotoneOrderOn.mono_order {m n : ℕ} (hmn : m ≤ n) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn n s f) : IsOperatorMonotoneOrderOn m s f := by
  rw [isOperatorMonotoneOrderOn_iff] at hf ⊢
  intro A B hA hB hAs hBs hAB
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (Subsingleton.elim (cfc f A) (cfc f B)).le
  · open scoped Matrix.Norms.L2Operator in
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨c₀, hc₀A⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA.isSelfAdjoint
    obtain ⟨hA', hA's, hA'c⟩ := pad_block_hermitian_and_spectrum hmn (hAs hc₀A) hA hAs
    obtain ⟨hB', hB's, hB'c⟩ := pad_block_hermitian_and_spectrum hmn (hAs hc₀A) hB hBs
    let Φ := reindexStarAlgEquiv (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn)))
    have hle := hf hA' hB' hA's hB's
      ((NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective).mpr
        (fromBlocks_diag_le_iff.mpr ⟨hAB, le_rfl⟩))
    rw [hA'c f, hB'c f, NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective,
      fromBlocks_diag_le_iff] at hle
    exact hle.1

/-- Finite-order operator convexity lowers unconditionally from order `n` to any `m ≤ n`. -/
theorem IsOperatorConvexOrderOn.mono_order {m n : ℕ} (hmn : m ≤ n) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOrderOn n s f) : IsOperatorConvexOrderOn m s f := by
  rw [isOperatorConvexOrderOn_iff] at hf ⊢
  intro A B hA hB hAs hBs t ht
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (Subsingleton.elim _ _).le
  · open scoped Matrix.Norms.L2Operator in
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨c₀, hc₀A⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA.isSelfAdjoint
    let C₀ : Matrix (Fin (n - m)) (Fin (n - m)) ℂ := algebraMap ℝ _ c₀
    obtain ⟨hA', hA's, hA'c⟩ := pad_block_hermitian_and_spectrum hmn (hAs hc₀A) hA hAs
    obtain ⟨hB', hB's, hB'c⟩ := pad_block_hermitian_and_spectrum hmn (hAs hc₀A) hB hBs
    have hAB : (t • A + (1 - t) • B).IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr
        (((IsSelfAdjoint.all t).smul hA.isSelfAdjoint).add
          ((IsSelfAdjoint.all (1 - t)).smul hB.isSelfAdjoint))
    have hC₀ : C₀.IsHermitian :=
      isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) c₀)
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
    let Φ := reindexStarAlgEquiv e; have hΦc := continuous_reindexStarAlgEquiv e
    let M' := Matrix.fromBlocks (t • A + (1 - t) • B) 0 0 C₀
    have hM' : M'.IsHermitian := isHermitian_fromBlocks_diag hAB hC₀
    have hΦ_smul (r : ℝ) (X : _) : r • Φ X = Φ (r • X) := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
    have hcomb : t • Φ (Matrix.fromBlocks A 0 0 C₀) +
        (1 - t) • Φ (Matrix.fromBlocks B 0 0 C₀) = Φ M' := by
      rw [hΦ_smul, hΦ_smul, ← map_add]; congr 1
      ext (i | i) (j | j) <;> simp [M', Complex.real_smul]; ring
    have hfb_lin : t • Matrix.fromBlocks (cfc f A) 0 0 (cfc f C₀) +
        (1 - t) • Matrix.fromBlocks (cfc f B) 0 0 (cfc f C₀) =
        Matrix.fromBlocks (t • cfc f A + (1 - t) • cfc f B) 0 0 (cfc f C₀) := by
      ext (i | i) (j | j) <;> simp [Complex.real_smul]; ring
    have hle := hf hA' hB' hA's hB's ht
    rw [hcomb, ← StarAlgHomClass.map_cfc Φ f M' (M'.finite_real_spectrum.continuousOn f) hΦc
        (ha := hM'.isSelfAdjoint) (hφa := hM'.isSelfAdjoint.map Φ),
      hA'c f, hB'c f, hΦ_smul, hΦ_smul, ← map_add,
      NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective,
      cfc_fromBlocks_diag hAB hC₀ f, hfb_lin, fromBlocks_diag_le_iff] at hle
    exact hle.1

/-- Finite-order operator concavity lowers unconditionally from order `n` to any `m ≤ n`. -/
theorem IsOperatorConcaveOrderOn.mono_order {m n : ℕ} (hmn : m ≤ n) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConcaveOrderOn n s f) : IsOperatorConcaveOrderOn m s f := by
  rw [isOperatorConcaveOrderOn_iff_neg] at hf ⊢; exact hf.mono_order hmn

private lemma algebraMap_matrix_fin_one_le_iff {x y : ℝ} :
    algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) x ≤ algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) y ↔
      x ≤ y := by
  open scoped Matrix.Norms.L2Operator in
  rw [algebraMap_le_iff_le_spectrum (cfc_predicate_algebraMap (R := ℝ) y),
    CFC.spectrum_algebraMap_eq y]
  simp

/-- Any function that is operator monotone of positive order `n > 0` on `s` is scalar monotone on
`s`. -/
theorem IsOperatorMonotoneOrderOn.monotoneOn {n : ℕ} (hn : 0 < n) {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn n s f) : MonotoneOn f s := by
  have hf1 := hf.mono_order hn; rw [isOperatorMonotoneOrderOn_iff] at hf1
  intro x hx y hy hxy
  open scoped Matrix.Norms.L2Operator in
  have hle := hf1
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) x))
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) y))
    ((CFC.spectrum_algebraMap_subset x).trans (singleton_subset_iff.mpr hx))
    ((CFC.spectrum_algebraMap_subset y).trans (singleton_subset_iff.mpr hy))
    (algebraMap_matrix_fin_one_le_iff.mpr hxy)
  rwa [cfc_algebraMap, cfc_algebraMap, algebraMap_matrix_fin_one_le_iff] at hle

/-- Any function that is operator convex of positive order `n > 0` on a convex set `s ⊆ ℝ` is
scalar convex on `s`. -/
theorem IsOperatorConvexOrderOn.convexOn {n : ℕ} (hn : 0 < n) {s : Set ℝ} (hs : Convex ℝ s)
    {f : ℝ → ℝ} (hf : IsOperatorConvexOrderOn n s f) : ConvexOn ℝ s f := by
  have hf1 := hf.mono_order hn; rw [isOperatorConvexOrderOn_iff] at hf1
  refine ⟨hs, fun x hx y hy a b ha _ hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  open scoped Matrix.Norms.L2Operator in
  have hle := hf1
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) x))
    (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate_algebraMap (R := ℝ) y))
    ((CFC.spectrum_algebraMap_subset x).trans (singleton_subset_iff.mpr hx))
    ((CFC.spectrum_algebraMap_subset y).trans (singleton_subset_iff.mpr hy)) ⟨ha, by linarith⟩
  have hlin (u v : ℝ) : a • algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) u +
      (1 - a) • algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) v =
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) (a * u + (1 - a) * v) := by
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, add_smul]
  rwa [hlin, cfc_algebraMap, cfc_algebraMap, cfc_algebraMap, hlin,
    algebraMap_matrix_fin_one_le_iff] at hle

/-- Any function that is operator concave of positive order `n > 0` on a convex set `s ⊆ ℝ` is
scalar concave on `s`. -/
theorem IsOperatorConcaveOrderOn.concaveOn {n : ℕ} (hn : 0 < n) {s : Set ℝ} (hs : Convex ℝ s)
    {f : ℝ → ℝ} (hf : IsOperatorConcaveOrderOn n s f) : ConcaveOn ℝ s f := by
  rw [isOperatorConcaveOrderOn_iff_neg] at hf; exact neg_convexOn_iff.mp (hf.convexOn hn hs)

/-- Operator monotonicity across `C⋆`-algebras in universe `u` implies finite-order operator
monotonicity of every order `n : ℕ`. -/
theorem IsOperatorMonotoneOn.isOperatorMonotoneOrderOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} s f) (n : ℕ) : IsOperatorMonotoneOrderOn n s f := by
  rw [isOperatorMonotoneOn_iff] at hf; rw [isOperatorMonotoneOrderOn_iff]
  intro A B hA hB hAs hBs hAB
  open scoped Matrix.Norms.L2Operator in
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.{u}.symm
  let Ψ := reindexStarAlgEquiv e; have hΨc := continuous_reindexStarAlgEquiv e
  have hle := hf (hA.isSelfAdjoint.map Ψ) (hB.isSelfAdjoint.map Ψ)
    ((hA.isSelfAdjoint.map_spectrum_real Ψ Ψ.injective hΨc).trans_subset hAs)
    ((hB.isSelfAdjoint.map_spectrum_real Ψ Ψ.injective hΨc).trans_subset hBs)
    ((NonUnitalStarAlgHom.map_le_map_iff Ψ Ψ.injective).mpr hAB)
  rwa [← StarAlgHomClass.map_cfc Ψ f A (A.finite_real_spectrum.continuousOn f) hΨc,
    ← StarAlgHomClass.map_cfc Ψ f B (B.finite_real_spectrum.continuousOn f) hΨc,
    NonUnitalStarAlgHom.map_le_map_iff Ψ Ψ.injective] at hle

/-- Operator convexity across `C⋆`-algebras in universe `u` implies finite-order operator convexity
of every order `n : ℕ`. -/
theorem IsOperatorConvexOn.isOperatorConvexOrderOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} s f) (n : ℕ) : IsOperatorConvexOrderOn n s f := by
  rw [isOperatorConvexOn_iff] at hf; rw [isOperatorConvexOrderOn_iff]
  intro A B hA hB hAs hBs t ht
  open scoped Matrix.Norms.L2Operator in
  let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.{u}.symm
  let Ψ := reindexStarAlgEquiv e; have hΨc := continuous_reindexStarAlgEquiv e
  have hle := hf (hA.isSelfAdjoint.map Ψ) (hB.isSelfAdjoint.map Ψ)
    ((hA.isSelfAdjoint.map_spectrum_real Ψ Ψ.injective hΨc).trans_subset hAs)
    ((hB.isSelfAdjoint.map_spectrum_real Ψ Ψ.injective hΨc).trans_subset hBs) ht
  have hsmul (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) : r • Ψ M = Ψ (r • M) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  have hAB_sa : IsSelfAdjoint (t • A + (1 - t) • B) :=
    ((IsSelfAdjoint.all t).smul hA.isSelfAdjoint).add
      ((IsSelfAdjoint.all (1 - t)).smul hB.isSelfAdjoint)
  have hmap_c := StarAlgHomClass.map_cfc Ψ f (t • A + (1 - t) • B)
    ((t • A + (1 - t) • B).finite_real_spectrum.continuousOn f) hΨc (ha := hAB_sa)
    (hφa := hAB_sa.map Ψ)
  rwa [hsmul, hsmul, ← map_add, ← hmap_c,
    ← StarAlgHomClass.map_cfc Ψ f A (A.finite_real_spectrum.continuousOn f) hΨc,
    ← StarAlgHomClass.map_cfc Ψ f B (B.finite_real_spectrum.continuousOn f) hΨc,
    hsmul, hsmul, ← map_add, NonUnitalStarAlgHom.map_le_map_iff Ψ Ψ.injective] at hle

/-- Operator concavity across `C⋆`-algebras in universe `u` implies finite-order operator concavity
of every order `n : ℕ`. -/
theorem IsOperatorConcaveOn.isOperatorConcaveOrderOn {s : Set ℝ} {f : ℝ → ℝ}
    (hf : IsOperatorConcaveOn.{u} s f) (n : ℕ) : IsOperatorConcaveOrderOn n s f := by
  rw [isOperatorConcaveOn_iff_neg] at hf; rw [isOperatorConcaveOrderOn_iff_neg]
  exact hf.isOperatorConvexOrderOn n

end OrderLoweringAndScalar

/-! ### Automatic Continuity of Order-2 Operator Monotone Functions on Open Sets -/

section AutomaticContinuity

/-- Any function `f : ℝ → ℝ` that is operator monotone of order `n ≥ 2` on an open set `U ⊆ ℝ` is
continuous on `U`. -/
theorem IsOperatorMonotoneOrderOn.continuousOn {n : ℕ} (hn : 2 ≤ n) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : IsOperatorMonotoneOrderOn n U f) : ContinuousOn f U := by
  have hf2 : IsOperatorMonotoneOrderOn 2 U f := hf.mono_order hn
  have hmono : MonotoneOn f U := hf2.monotoneOn (by omega)
  rw [isOperatorMonotoneOrderOn_iff] at hf2; rw [hU.continuousOn_iff]
  intro x₀ hx₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let δ : ℝ := r₀ / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_eq : 5 * δ = r₀ := by dsimp [δ]; ring
  have hsubU : Icc (x₀ - 2 * δ) (x₀ + 4 * δ) ⊆ U := fun y hy ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
      linarith [hy.1, hy.2, hδ_eq])
  set I_l : Set ℝ := Ioo (x₀ - δ) x₀; set I_r : Set ℝ := Ioo x₀ (x₀ + δ)
  have hIl_sub : I_l ⊆ U := fun y hy ↦ hsubU ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIr_sub : I_r ⊆ U := fun y hy ↦ hsubU ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hIl_ne : I_l.Nonempty := ⟨x₀ - δ / 2, by linarith, by linarith⟩
  have hIr_ne : I_r.Nonempty := ⟨x₀ + δ / 2, by linarith, by linarith⟩
  have hbdd_l : BddAbove (f '' I_l) :=
    ⟨f x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmono (hIl_sub hy) hx₀ hy.2.le⟩
  have hbdd_r : BddBelow (f '' I_r) :=
    ⟨f x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmono hx₀ (hIr_sub hy) hy.1.le⟩
  set L_l : ℝ := sSup (f '' I_l); set L_r : ℝ := sInf (f '' I_r)
  have hLl_le : L_l ≤ f x₀ := csSup_le (hIl_ne.image f) <| by
    rintro _ ⟨y, hy, rfl⟩; exact hmono (hIl_sub hy) hx₀ hy.2.le
  have hLr_ge : f x₀ ≤ L_r := le_csInf (hIr_ne.image f) <| by
    rintro _ ⟨y, hy, rfl⟩; exact hmono hx₀ (hIr_sub hy) hy.1.le
  have htend_l := (hmono.mono hIl_sub).tendsto_nhdsWithin_Ioo_left hIl_ne hbdd_l
  have htend_r := (hmono.mono hIr_sub).tendsto_nhdsWithin_Ioo_right hIr_ne hbdd_r
  set q : ℝ := 1 - Real.sqrt 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hq_sqC : (1 : ℂ) + 2 * (q : ℂ) = (q : ℂ) ^ 2 := by
    exact_mod_cast (show 1 + 2 * q = q ^ 2 by dsimp [q]; nlinarith)
  have hstep : ∀ η ∈ Ioo (0 : ℝ) δ,
      f (x₀ - η) + q ^ 2 * f (x₀ + η) ≤ (1 + q ^ 2) * L_l := by
    intro η ⟨hη0, hηδ⟩
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(x₀ - η : ℂ), (x₀ + η : ℂ)]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := A + (η : ℂ) • E
    have hA_herm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hB_herm : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, E]
    have hAB : A ≤ B := by
      rw [Matrix.le_iff]
      let u : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(Real.sqrt η : ℂ), (Real.sqrt η : ℂ)]]
      have hu : uᴴ * u = B - A := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [u, B, A, E, Matrix.mul_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt hη0.le]
      exact hu ▸ Matrix.posSemidef_conjTranspose_mul_self u
    have hspecA : spectrum ℝ A ⊆ U := fun z hz ↦ by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
      have hdet_r : (z - (x₀ - η)) * (z - (x₀ + η)) = 0 := by
        exact_mod_cast (by simpa [A, Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two,
          Complex.real_smul] using hz : ((z - (x₀ - η)) * (z - (x₀ + η)) : ℂ) = 0)
      rcases mul_eq_zero.mp hdet_r with hz1 | hz2 <;> exact hsubU ⟨by linarith, by linarith⟩
    have hspecB : spectrum ℝ B ⊆ U := fun z hz ↦ by
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
      let Mz : Matrix (Fin 2) (Fin 2) ℂ := algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) z - B
      have hdetC : (((z - x₀) * (z - (x₀ + 2 * η)) - η ^ 2 : ℝ) : ℂ) = 0 := by
        have hz' : Mz.det = 0 := hz; rw [Matrix.det_fin_two] at hz'
        have h00 : Mz 0 0 = (z : ℂ) - (x₀ : ℂ) := by
          simp [Mz, B, A, E, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
        have h01 : Mz 0 1 = -(η : ℂ) := by simp [Mz, B, A, E, Algebra.algebraMap_eq_smul_one]
        have h10 : Mz 1 0 = -(η : ℂ) := by simp [Mz, B, A, E, Algebra.algebraMap_eq_smul_one]
        have h11 : Mz 1 1 = (z : ℂ) - ((x₀ : ℂ) + 2 * (η : ℂ)) := by
          simp [Mz, B, A, E, Algebra.algebraMap_eq_smul_one, Complex.real_smul]; ring
        rw [h00, h01, h10, h11] at hz'; push_cast; linear_combination hz'
      have hdet_r : (z - x₀) * (z - (x₀ + 2 * η)) - η ^ 2 = 0 := by exact_mod_cast hdetC
      exact hsubU ⟨by nlinarith, by nlinarith⟩
    have hcfc_le : cfc f A ≤ cfc f B := hf2 hA_herm hB_herm hspecA hspecB hAB
    set μ : ℝ := x₀ + q * η
    let e₀ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 1
    let w : EuclideanSpace ℂ (Fin 2) := e₀ + (q : ℂ) • e₁
    have hAe₀ : A.toEuclideanLin e₀ = ((x₀ - η : ℝ) : ℂ) • e₀ := by
      ext i; fin_cases i <;> simp [A, e₀, toLpLin_apply]
    have hAe₁ : A.toEuclideanLin e₁ = ((x₀ + η : ℝ) : ℂ) • e₁ := by
      ext i; fin_cases i <;> simp [A, e₁, toLpLin_apply]
    have hBw : B.toEuclideanLin w = (μ : ℂ) • w := by
      ext i; fin_cases i
      · simp [B, A, E, w, e₀, e₁, μ, toLpLin_apply, Matrix.mulVec, dotProduct]; ring
      · simp [B, A, E, w, e₀, e₁, μ, toLpLin_apply, Matrix.mulVec, dotProduct]
        linear_combination (η : ℂ) * hq_sqC
    have hcfcB_w := hB_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f (μ := μ) hBw
    have hcfcA_w : (cfc f A).toEuclideanLin w =
        (f (x₀ - η) : ℂ) • e₀ + (q : ℂ) • ((f (x₀ + η) : ℂ) • e₁) := by
      rw [map_add, map_smul, hA_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f (μ := x₀ - η) hAe₀,
        hA_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f (μ := x₀ + η) hAe₁]; rfl
    have hquad_nonneg := (Matrix.le_iff.mp hcfc_le).re_dotProduct_nonneg w.ofLp
    have hquad_eq : RCLike.re (star w.ofLp ⬝ᵥ (cfc f B - cfc f A) *ᵥ w.ofLp) =
        (1 + q ^ 2) * f μ - (f (x₀ - η) + q ^ 2 * f (x₀ + η)) := by
      have hmulB : (cfc f B) *ᵥ w.ofLp = ((cfc f B).toEuclideanLin w).ofLp := rfl
      have hmulA : (cfc f A) *ᵥ w.ofLp = ((cfc f A).toEuclideanLin w).ofLp := rfl
      rw [Matrix.sub_mulVec, dotProduct_sub, hmulB, hmulA, hcfcB_w, hcfcA_w]
      simp [w, e₀, e₁, Fin.sum_univ_two, dotProduct]; ring
    have hfμ_le : f μ ≤ L_l := le_csSup hbdd_l
      (mem_image_of_mem f ⟨by dsimp [μ, q]; nlinarith, by dsimp [μ, q]; nlinarith⟩)
    nlinarith [hquad_eq ▸ hquad_nonneg]
  have hsub_tend : Tendsto (fun η : ℝ ↦ x₀ - η) (𝓝[>] 0) (𝓝[<] x₀) := by
    have hc : Tendsto (fun η : ℝ ↦ x₀ - η) (𝓝 0) (𝓝 (x₀ - 0)) :=
      continuousAt_const.sub continuousAt_id
    rw [sub_zero] at hc; exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) ↦ by simp [hη]⟩
  have hadd_tend : Tendsto (fun η : ℝ ↦ x₀ + η) (𝓝[>] 0) (𝓝[>] x₀) := by
    have hc : Tendsto (fun η : ℝ ↦ x₀ + η) (𝓝 0) (𝓝 (x₀ + 0)) :=
      continuousAt_const.add continuousAt_id
    rw [add_zero] at hc; exact tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun η (hη : 0 < η) ↦ by simp [hη]⟩
  have hineq_lim : L_l + q ^ 2 * L_r ≤ (1 + q ^ 2) * L_l :=
    le_of_tendsto ((htend_l.comp hsub_tend).add (tendsto_const_nhds.mul (htend_r.comp hadd_tend)))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) hstep)
  have hq_ne : q ≠ 0 := by dsimp [q]; linarith
  have hq_pos : 0 < q ^ 2 := by positivity
  have hLr_le_Ll : L_r ≤ L_l := by nlinarith
  have hLl_eq : L_l = f x₀ := le_antisymm hLl_le (hLr_ge.trans hLr_le_Ll)
  have hLr_eq : L_r = f x₀ := le_antisymm (hLr_le_Ll.trans hLl_le) hLr_ge
  rw [continuousAt_iff_continuous_left'_right']
  exact ⟨show Tendsto f (𝓝[<] x₀) (𝓝 (f x₀)) by rwa [← hLl_eq],
    show Tendsto f (𝓝[>] x₀) (𝓝 (f x₀)) by rwa [← hLr_eq]⟩

/-- Operator monotone functions on open sets `U ⊆ ℝ` are continuous on `U`. -/
theorem IsOperatorMonotoneOn.continuousOn {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} U f) : ContinuousOn f U :=
  (hf.isOperatorMonotoneOrderOn 2).continuousOn le_rfl hU

end AutomaticContinuity

/-! ### Convex Cone Operations and Congruence Invariance -/

section ConeOperations

private lemma cfc_real_smul_unconditional {𝒜 : Type u} [CStarAlgebra 𝒜]
    (c : ℝ) (f : ℝ → ℝ) (a : 𝒜) : cfc (fun x ↦ c * f x) a = c • cfc f a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, zero_smul]; exact cfc_const_zero ℝ a
  · by_cases hf : ContinuousOn f (spectrum ℝ a)
    · exact cfc_const_mul c f a hf
    · have hcf : ¬ ContinuousOn (fun x ↦ c * f x) (spectrum ℝ a) := fun h ↦
        hf ((h.const_smul c⁻¹).congr fun x _ ↦ by simp [smul_eq_mul, inv_mul_cancel_left₀ hc])
      rw [cfc_apply_of_not_continuousOn a hf, cfc_apply_of_not_continuousOn a hcf, smul_zero]

/-- Constant functions are operator monotone of every finite order `n` on any `s ⊆ ℝ`. -/
theorem isOperatorMonotoneOrderOn_const (n : ℕ) (s : Set ℝ) (c : ℝ) :
    IsOperatorMonotoneOrderOn n s (fun _ ↦ c) :=
  isOperatorMonotoneOrderOn_iff.mpr fun A B hA hB _ _ _ ↦ by
    rw [cfc_const c A hA.isSelfAdjoint, cfc_const c B hB.isSelfAdjoint]

/-- The identity function `x ↦ x` is operator monotone of every finite order `n` on any `s ⊆ ℝ`. -/
theorem isOperatorMonotoneOrderOn_id (n : ℕ) (s : Set ℝ) : IsOperatorMonotoneOrderOn n s id :=
  isOperatorMonotoneOrderOn_iff.mpr fun A B hA hB _ _ hAB ↦ by
    simpa [cfc_id' ℝ A hA.isSelfAdjoint, cfc_id' ℝ B hB.isSelfAdjoint] using hAB

/-- Sums of order-`n` operator monotone functions on `s` remain operator monotone of order `n`. -/
theorem IsOperatorMonotoneOrderOn.add {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn n s f) (hg : IsOperatorMonotoneOrderOn n s g) :
    IsOperatorMonotoneOrderOn n s (fun x ↦ f x + g x) := by
  rw [isOperatorMonotoneOrderOn_iff] at hf hg ⊢; intro A B hA hB hAs hBs hAB
  rw [cfc_add (a := A) f g (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    cfc_add (a := B) f g (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _)]
  exact add_le_add (hf hA hB hAs hBs hAB) (hg hA hB hAs hBs hAB)

/-- Nonnegative scalar multiples of order-`n` operator monotone functions remain operator monotone.
-/
theorem IsOperatorMonotoneOrderOn.smul {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorMonotoneOrderOn n s f) : IsOperatorMonotoneOrderOn n s (fun x ↦ c * f x) := by
  rw [isOperatorMonotoneOrderOn_iff] at hf ⊢; intro A B hA hB hAs hBs hAB
  rw [cfc_const_mul c f A (A.finite_real_spectrum.continuousOn _),
    cfc_const_mul c f B (B.finite_real_spectrum.continuousOn _)]
  exact smul_le_smul_of_nonneg_left (hf hA hB hAs hBs hAB) hc

/-- Finite-order operator monotonicity on `s` depends only on the values of the function on `s`. -/
theorem IsOperatorMonotoneOrderOn.congr {n : ℕ} {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn n s f) (hfg : EqOn f g s) :
    IsOperatorMonotoneOrderOn n s g := by
  rw [isOperatorMonotoneOrderOn_iff] at hf ⊢; intro A B hA hB hAs hBs hAB
  rw [← cfc_congr (hfg.mono hAs), ← cfc_congr (hfg.mono hBs)]; exact hf hA hB hAs hBs hAB

/-- Constant functions are operator monotone across all `C⋆`-algebras on any `s ⊆ ℝ`. -/
theorem isOperatorMonotoneOn_const (s : Set ℝ) (c : ℝ) : IsOperatorMonotoneOn.{u} s (fun _ ↦ c) :=
  isOperatorMonotoneOn_iff.mpr fun _ _ _ _ A B hA hB _ _ _ ↦ by
    rw [cfc_const c A hA, cfc_const c B hB]

/-- The identity function `x ↦ x` is operator monotone across all `C⋆`-algebras on any `s ⊆ ℝ`. -/
theorem isOperatorMonotoneOn_id (s : Set ℝ) : IsOperatorMonotoneOn.{u} s id :=
  isOperatorMonotoneOn_iff.mpr fun _ _ _ _ A B hA hB _ _ hAB ↦ by
    simpa [cfc_id' ℝ A hA, cfc_id' ℝ B hB] using hAB

/-- On any open set `s ⊆ ℝ`, the sum of two operator monotone functions is operator monotone. -/
theorem IsOperatorMonotoneOn.add {s : Set ℝ} (hs : IsOpen s) {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} s f) (hg : IsOperatorMonotoneOn.{u} s g) :
    IsOperatorMonotoneOn.{u} s (fun x ↦ f x + g x) := by
  have hfc := hf.continuousOn hs; have hgc := hg.continuousOn hs
  rw [isOperatorMonotoneOn_iff] at hf hg ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs hAB
  rw [cfc_add (a := A) f g (hfc.mono hAs) (hgc.mono hAs),
    cfc_add (a := B) f g (hfc.mono hBs) (hgc.mono hBs)]
  exact add_le_add (hf hA hB hAs hBs hAB) (hg hA hB hAs hBs hAB)

/-- Nonnegative scalar multiples of operator monotone functions remain operator monotone. -/
theorem IsOperatorMonotoneOn.smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorMonotoneOn.{u} s f) : IsOperatorMonotoneOn.{u} s (fun x ↦ c * f x) := by
  rw [isOperatorMonotoneOn_iff] at hf ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs hAB
  rw [cfc_real_smul_unconditional c f A, cfc_real_smul_unconditional c f B]
  exact smul_le_smul_of_nonneg_left (hf hA hB hAs hBs hAB) hc

/-- Operator monotonicity on `s` depends only on the values of the function on `s`. -/
theorem IsOperatorMonotoneOn.congr {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} s f) (hfg : EqOn f g s) : IsOperatorMonotoneOn.{u} s g := by
  rw [isOperatorMonotoneOn_iff] at hf ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs hAB
  rw [← cfc_congr (hfg.mono hAs), ← cfc_congr (hfg.mono hBs)]; exact hf hA hB hAs hBs hAB

/-- On any open convex set `s ⊆ ℝ`, the sum of two operator convex functions is operator convex. -/
theorem IsOperatorConvexOn.add {s : Set ℝ} (hs : IsOpen s) (hsc : Convex ℝ s) {f g : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} s f) (hg : IsOperatorConvexOn.{u} s g) :
    IsOperatorConvexOn.{u} s (fun x ↦ f x + g x) := by
  have hfc : ContinuousOn f s := by
    simpa [hs.interior_eq] using
      ((hf.isOperatorConvexOrderOn 1).convexOn zero_lt_one hsc).continuousOn_interior
  have hgc : ContinuousOn g s := by
    simpa [hs.interior_eq] using
      ((hg.isOperatorConvexOrderOn 1).convexOn zero_lt_one hsc).continuousOn_interior
  rw [isOperatorConvexOn_iff] at hf hg ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs t ht
  have hcs := spectrum_convex_combo_subset_cstar hsc hA hB hAs hBs ht
  rw [cfc_add (a := t • A + (1 - t) • B) f g (hfc.mono hcs) (hgc.mono hcs),
    cfc_add (a := A) f g (hfc.mono hAs) (hgc.mono hAs),
    cfc_add (a := B) f g (hfc.mono hBs) (hgc.mono hBs), smul_add, smul_add, add_add_add_comm]
  exact add_le_add (hf hA hB hAs hBs ht) (hg hA hB hAs hBs ht)

/-- Nonnegative scalar multiples of operator convex functions remain operator convex. -/
theorem IsOperatorConvexOn.smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorConvexOn.{u} s f) : IsOperatorConvexOn.{u} s (fun x ↦ c * f x) := by
  rw [isOperatorConvexOn_iff] at hf ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs t ht
  rw [cfc_real_smul_unconditional, cfc_real_smul_unconditional, cfc_real_smul_unconditional,
    smul_comm t c, smul_comm (1 - t) c, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf hA hB hAs hBs ht) hc

/-- Operator convexity on a convex set `s ⊆ ℝ` depends only on the values of the function on `s`. -/
theorem IsOperatorConvexOn.congr {s : Set ℝ} (hs : Convex ℝ s) {f g : ℝ → ℝ}
    (hf : IsOperatorConvexOn.{u} s f) (hfg : EqOn f g s) : IsOperatorConvexOn.{u} s g := by
  rw [isOperatorConvexOn_iff] at hf ⊢; intro 𝒜 _ _ _ A B hA hB hAs hBs t ht
  have hcs := spectrum_convex_combo_subset_cstar hs hA hB hAs hBs ht
  rw [← cfc_congr (hfg.mono hcs), ← cfc_congr (hfg.mono hAs), ← cfc_congr (hfg.mono hBs)]
  exact hf hA hB hAs hBs ht

/-- On an open convex set `s ⊆ ℝ`, the sum of two operator concave functions is operator concave. -/
theorem IsOperatorConcaveOn.add {s : Set ℝ} (hs : IsOpen s) (hsc : Convex ℝ s) {f g : ℝ → ℝ}
    (hf : IsOperatorConcaveOn.{u} s f) (hg : IsOperatorConcaveOn.{u} s g) :
    IsOperatorConcaveOn.{u} s (fun x ↦ f x + g x) := by
  rw [isOperatorConcaveOn_iff_neg] at hf hg ⊢
  convert hf.add hs hsc hg using 1; ext x; simp; ring

/-- Nonnegative scalar multiples of operator concave functions remain operator concave. -/
theorem IsOperatorConcaveOn.smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : IsOperatorConcaveOn.{u} s f) : IsOperatorConcaveOn.{u} s (fun x ↦ c * f x) := by
  rw [isOperatorConcaveOn_iff_neg] at hf ⊢; convert hf.smul hc using 1; ext x; simp

/-- Operator concavity on a convex set `s ⊆ ℝ` depends only on the values of the function on `s`. -/
theorem IsOperatorConcaveOn.congr {s : Set ℝ} (hs : Convex ℝ s) {f g : ℝ → ℝ}
    (hf : IsOperatorConcaveOn.{u} s f) (hfg : EqOn f g s) : IsOperatorConcaveOn.{u} s g :=
  isOperatorConcaveOn_iff_neg.mpr <|
    (isOperatorConcaveOn_iff_neg.mp hf).congr hs fun _ hx ↦ congrArg Neg.neg (hfg hx)

end ConeOperations

/-! ### Hansen's Unitary Dilation Theorem (`order 2n` Monotone Implies `order n` Concave) -/

section UnitaryDilation

open scoped Matrix.Norms.L2Operator

private lemma block_schur_upper_bound {n : ℕ} {M₀ N₀ C : Matrix (Fin n) (Fin n) ℂ}
    (hN₀_sa : IsSelfAdjoint N₀) (hC_sa : IsSelfAdjoint C) {ε : ℝ} (hε : 0 < ε) :
    let t : ℝ := max ‖N₀‖ (‖C‖ ^ 2 / ε) + 1
    0 < t ∧ Matrix.fromBlocks M₀ (-C) (-C) N₀ ≤
      Matrix.fromBlocks (M₀ + algebraMap ℝ _ ε) 0 0 (algebraMap ℝ _ (2 * t)) := by
  intro t; have ht_pos : 0 < t := by
    dsimp [t]; linarith [norm_nonneg N₀, le_max_left ‖N₀‖ (‖C‖ ^ 2 / ε)]
  refine ⟨ht_pos, ?_⟩
  have hscal_le {x y : ℝ} (hxy : x ≤ y) :
      algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) x ≤ algebraMap ℝ _ y :=
    (algebraMap_le_iff_le_spectrum (cfc_predicate_algebraMap (R := ℝ) y)).mpr fun z hz ↦
      hxy.trans (mem_singleton_iff.mp (CFC.spectrum_algebraMap_subset y hz)).ge
  have hN₀_le_t : N₀ ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) t :=
    hN₀_sa.le_algebraMap_norm_self.trans <| hscal_le <| by
      dsimp [t]; linarith [le_max_left ‖N₀‖ (‖C‖ ^ 2 / ε)]
  have hC_sq_le : t⁻¹ • (C ^ 2) ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ε := by
    have h1 : C ^ 2 ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (‖C‖ ^ 2) := by
      simpa [sq, hC_sa.star_eq] using CStarAlgebra.star_mul_le_algebraMap_norm_sq C
    have h2 : t⁻¹ • (C ^ 2) ≤ algebraMap ℝ _ (t⁻¹ * ‖C‖ ^ 2) := by
      simpa [Algebra.algebraMap_eq_smul_one, smul_smul] using
        smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
    refine h2.trans (hscal_le ((inv_mul_le_iff₀ ht_pos).mpr ?_))
    have ht_ge : ‖C‖ ^ 2 / ε ≤ t := by dsimp [t]; linarith [le_max_right ‖N₀‖ (‖C‖ ^ 2 / ε)]
    have hmul := mul_le_mul_of_nonneg_left ht_ge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul; linarith
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 (t⁻¹ • C) 0 1
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (algebraMap ℝ _ ε - t⁻¹ • (C ^ 2)) 0 0 (algebraMap ℝ _ t)
  have ht_psd : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) t).PosSemidef := by
    have hnn : (0 : Matrix (Fin n) (Fin n) ℂ) ≤ algebraMap ℝ _ t :=
      map_zero (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ)) ▸ hscal_le ht_pos.le
    simpa only [sub_zero] using Matrix.le_iff.mp hnn
  have hD_psd := posSemidef_fromBlocks_diag (Matrix.le_iff.mp hC_sq_le) ht_psd
  have hL_conj : Lᴴ = Matrix.fromBlocks 1 0 (t⁻¹ • C) 1 := by
    have hc_conj : (t⁻¹ • C)ᴴ = t⁻¹ • C := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), conjTranspose_smul, RCLike.star_def,
        RCLike.conj_ofReal, (isHermitian_iff_isSelfAdjoint.mpr hC_sa).eq,
        ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [L, Matrix.fromBlocks_conjTranspose, hc_conj]
  have hLDL_blocks : L * D * Lᴴ = Matrix.fromBlocks (algebraMap ℝ _ ε) C C (algebraMap ℝ _ t) := by
    rw [hL_conj]; simp only [L, D, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
    have hinv1 : t⁻¹ * (t * t⁻¹) = t⁻¹ := by rw [mul_inv_cancel₀ ht_pos.ne', mul_one]
    rw [hinv1, sub_add_cancel, mul_inv_cancel₀ ht_pos.ne', inv_mul_cancel₀ ht_pos.ne', one_smul]
  have hdiff_eq : Matrix.fromBlocks (M₀ + algebraMap ℝ _ ε) 0 0 (algebraMap ℝ _ (2 * t)) -
      Matrix.fromBlocks M₀ (-C) (-C) N₀ =
      L * D * Lᴴ + Matrix.fromBlocks 0 0 0 (algebraMap ℝ _ t - N₀) := by
    rw [hLDL_blocks]; ext (i | i) (j | j) <;>
      simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]; ring
  rw [Matrix.le_iff, hdiff_eq]
  exact (hD_psd.mul_mul_conjTranspose_same L).add
    (posSemidef_fromBlocks_diag .zero (Matrix.le_iff.mp hN₀_le_t))

private lemma unitary_dilation_eps_bound {n : ℕ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn (2 * n) (Ioi 0) f) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAs : spectrum ℝ A ⊆ Ioi 0)
    (hBs : spectrum ℝ B ⊆ Ioi 0) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    lam • cfc f A + (1 - lam) • cfc f B ≤
      cfc f ((lam • A + (1 - lam) • B) + algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ε) := by
  have hf_sum : ∀ ⦃X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ⦄, X.IsHermitian → Y.IsHermitian →
      spectrum ℝ X ⊆ Ioi 0 → spectrum ℝ Y ⊆ Ioi 0 → X ≤ Y → cfc f X ≤ cfc f Y := by
    rw [isOperatorMonotoneOrderOn_iff] at hf; intro X Y hX hY hXs hYs hXY
    let e := finSumFinEquiv.trans (finCongr (two_mul n).symm)
    let Φ := reindexStarAlgEquiv e; have hΦc := continuous_reindexStarAlgEquiv e
    have hle := hf (isHermitian_iff_isSelfAdjoint.mpr (hX.isSelfAdjoint.map Φ))
      (isHermitian_iff_isSelfAdjoint.mpr (hY.isSelfAdjoint.map Φ))
      ((hX.isSelfAdjoint.map_spectrum_real Φ Φ.injective hΦc).trans_subset hXs)
      ((hY.isSelfAdjoint.map_spectrum_real Φ Φ.injective hΦc).trans_subset hYs)
      ((NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective).mpr hXY)
    rwa [← StarAlgHomClass.map_cfc Φ f X (X.finite_real_spectrum.continuousOn f) hΦc,
      ← StarAlgHomClass.map_cfc Φ f Y (Y.finite_real_spectrum.continuousOn f) hΦc,
      NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective] at hle
  set M₀ : Matrix (Fin n) (Fin n) ℂ := lam • A + (1 - lam) • B
  have hM₀_sa : IsSelfAdjoint M₀ :=
    ((IsSelfAdjoint.all lam).smul hA.isSelfAdjoint).add
      ((IsSelfAdjoint.all (1 - lam)).smul hB.isSelfAdjoint)
  have hM₀_spec : spectrum ℝ M₀ ⊆ Ioi 0 :=
    spectrum_convex_combo_subset (convex_Ioi 0) hA hB hAs hBs hlam
  set a : ℝ := Real.sqrt lam; set b : ℝ := Real.sqrt (1 - lam)
  have ha2C : (a : ℂ) * (a : ℂ) = (lam : ℂ) := by exact_mod_cast Real.mul_self_sqrt hlam.1
  have hb2C : (b : ℂ) * (b : ℂ) = 1 - (lam : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hlam.2)
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks ((a : ℂ) • 1) ((-(b : ℂ)) • 1) ((b : ℂ) • 1) ((a : ℂ) • 1)
  have hU_conj : Uᴴ =
      Matrix.fromBlocks ((a : ℂ) • 1) ((b : ℂ) • 1) ((-(b : ℂ)) • 1) ((a : ℂ) • 1) := by
    simp [U, Matrix.fromBlocks_conjTranspose]
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, hU_conj]; constructor <;>
    · simp only [U, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, neg_mul_neg, ha2C, hb2C]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> split_ifs <;> ring
  let Ψ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (star ⟨U, hU_mem⟩)
  have hΨc : Continuous Ψ := by
    change Continuous fun M ↦ (star ⟨U, hU_mem⟩ : unitary _).1 * M *
      (star (star ⟨U, hU_mem⟩ : unitary _)).1; fun_prop
  have hΨ_apply (M : _) : Ψ M = Uᴴ * M * U := by
    simp [Ψ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hconj_blocks (P Q : Matrix (Fin n) (Fin n) ℂ) :
      Uᴴ * Matrix.fromBlocks P 0 0 Q * U =
        Matrix.fromBlocks (lam • P + (1 - lam) • Q) ((a * b) • (Q - P))
          ((a * b) • (Q - P)) ((1 - lam) • P + lam • Q) := by
    rw [hU_conj]; simp only [U, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      neg_mul_neg, ha2C, hb2C]
    ext (i | i) (j | j) <;> simp [Complex.real_smul] <;> ring
  let D_AB := Matrix.fromBlocks A 0 0 B
  have hD_AB : D_AB.IsHermitian := isHermitian_fromBlocks_diag hA hB
  let X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Ψ D_AB
  set N₀ : Matrix (Fin n) (Fin n) ℂ := (1 - lam) • A + lam • B
  set C : Matrix (Fin n) (Fin n) ℂ := -((a * b) • (B - A))
  have hN₀_sa : IsSelfAdjoint N₀ :=
    ((IsSelfAdjoint.all (1 - lam)).smul hA.isSelfAdjoint).add
      ((IsSelfAdjoint.all lam).smul hB.isSelfAdjoint)
  have hC_sa : IsSelfAdjoint C :=
    ((IsSelfAdjoint.all (a * b)).smul (hB.isSelfAdjoint.sub hA.isSelfAdjoint)).neg
  obtain ⟨ht_pos, hschur⟩ := block_schur_upper_bound (M₀ := M₀) hN₀_sa hC_sa hε
  set t : ℝ := max ‖N₀‖ (‖C‖ ^ 2 / ε) + 1
  let Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks (M₀ + algebraMap ℝ _ ε) 0 0 (algebraMap ℝ _ (2 * t))
  have hXY : X ≤ Y := by
    have hX_eq : X = Matrix.fromBlocks M₀ (-C) (-C) N₀ := by
      rw [show X = Uᴴ * D_AB * U from hΨ_apply _, hconj_blocks A B]; simp [M₀, N₀, C]
    rw [hX_eq]; exact hschur
  have hX_sa : IsSelfAdjoint X := hD_AB.isSelfAdjoint.map Ψ
  have hM₀_eps_sa : IsSelfAdjoint (M₀ + algebraMap ℝ _ ε) :=
    hM₀_sa.add (cfc_predicate_algebraMap (R := ℝ) ε)
  have hM₀_eps_h := isHermitian_iff_isSelfAdjoint.mpr hM₀_eps_sa
  have h2t_h := isHermitian_iff_isSelfAdjoint.mpr
    (cfc_predicate_algebraMap (R := ℝ) (A := Matrix (Fin n) (Fin n) ℂ) (2 * t))
  have hX_spec : spectrum ℝ X ⊆ Ioi 0 := by
    rw [hD_AB.isSelfAdjoint.map_spectrum_real Ψ Ψ.injective hΨc, spectrum_real_fromBlocks_diag]
    exact union_subset hAs hBs
  have hM₀_eps_spec : spectrum ℝ (M₀ + algebraMap ℝ _ ε) ⊆ Ioi 0 := by
    have hM₀_nn := (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) M₀ hM₀_sa).mpr
      fun _ hz ↦ (hM₀_spec hz).le
    exact fun z hz ↦ lt_of_lt_of_le hε
      ((algebraMap_le_iff_le_spectrum hM₀_eps_sa).mp (le_add_of_nonneg_left hM₀_nn) z hz)
  have hY_spec : spectrum ℝ Y ⊆ Ioi 0 := by
    rw [spectrum_real_fromBlocks_diag]; exact union_subset hM₀_eps_spec
      ((CFC.spectrum_algebraMap_subset (2 * t)).trans
        (singleton_subset_iff.mpr (mul_pos zero_lt_two ht_pos)))
  have hcfc_XY := hf_sum (isHermitian_iff_isSelfAdjoint.mpr hX_sa)
    (isHermitian_fromBlocks_diag hM₀_eps_h h2t_h) hX_spec hY_spec hXY
  have hcfcX_eq : cfc f X = Uᴴ * Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) * U := by
    rw [← StarAlgHomClass.map_cfc Ψ f D_AB (D_AB.finite_real_spectrum.continuousOn f) hΨc
        (ha := hD_AB.isSelfAdjoint) (hφa := hX_sa), hΨ_apply, cfc_fromBlocks_diag hA hB f]
  have hblock11 : (cfc f Y - cfc f X).submatrix Sum.inl Sum.inl =
      cfc f (M₀ + algebraMap ℝ _ ε) - (lam • cfc f A + (1 - lam) • cfc f B) := by
    rw [hcfcX_eq, hconj_blocks (cfc f A) (cfc f B), cfc_fromBlocks_diag hM₀_eps_h h2t_h f]
    ext i j; simp
  rw [Matrix.le_iff, ← hblock11]; exact (Matrix.le_iff.mp hcfc_XY).submatrix Sum.inl

/-- **Hansen's unitary dilation theorem.** Any function `f : ℝ → ℝ` that is operator monotone of
order `2 * n` on `(0, ∞)` is operator concave of order `n` on `(0, ∞)`. -/
theorem IsOperatorMonotoneOrderOn.isOperatorConcaveOrderOn_Ioi {n : ℕ} {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn (2 * n) (Ioi 0) f) : IsOperatorConcaveOrderOn n (Ioi 0) f := by
  rw [isOperatorConcaveOrderOn_iff]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro _ _ _ _ _ _ _ _; exact (Subsingleton.elim _ _).le
  · have hf_cont : ContinuousOn f (Ioi 0) := hf.continuousOn (by omega) isOpen_Ioi
    intro A B hA hB hAs hBs lam hlam
    set M₀ : Matrix (Fin n) (Fin n) ℂ := lam • A + (1 - lam) • B
    have hM₀_sa : IsSelfAdjoint M₀ :=
      ((IsSelfAdjoint.all lam).smul hA.isSelfAdjoint).add
        ((IsSelfAdjoint.all (1 - lam)).smul hB.isSelfAdjoint)
    have hM₀_spec := spectrum_convex_combo_subset (convex_Ioi 0) hA hB hAs hBs hlam
    have h_cfc_shift (ε : ℝ) : cfc f (M₀ + algebraMap ℝ _ ε) = cfc (fun x ↦ f (x + ε)) M₀ := by
      have hid_shift : cfc (fun x : ℝ ↦ x + ε) M₀ = M₀ + algebraMap ℝ _ ε := by
        simpa [cfc_id' ℝ M₀ hM₀_sa] using cfc_add_const ε (id : ℝ → ℝ) M₀ continuousOn_id hM₀_sa
      rw [← hid_shift, ← cfc_comp' f (fun x : ℝ ↦ x + ε) M₀
        ((M₀.finite_real_spectrum.image _).continuousOn f) (M₀.finite_real_spectrum.continuousOn _)
        hM₀_sa]
    have htend : Tendsto (fun ε : ℝ ↦ cfc (fun x ↦ f (x + ε)) M₀) (𝓝[>] 0) (𝓝 (cfc f M₀)) := by
      refine TauCeti.tendsto_cfc_fun_of_finite_spectrum M₀.finite_real_spectrum fun x hx ↦ ?_
      have hc : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝 0) (𝓝 (x + 0)) :=
        continuousAt_const.add continuousAt_id
      rw [add_zero] at hc
      exact (hf_cont.continuousAt (isOpen_Ioi.mem_nhds (hM₀_spec hx))).tendsto.comp
        (hc.mono_left nhdsWithin_le_nhds)
    exact ge_of_tendsto htend <| Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ by
      rw [← h_cfc_shift ε]; exact unitary_dilation_eps_bound hf hA hB hAs hBs hlam hε

/-- Order-`2 * n` (`n > 0`) operator monotone functions on `(0, ∞)` are scalar concave. -/
theorem IsOperatorMonotoneOrderOn.concaveOn_Ioi {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn (2 * n) (Ioi 0) f) : ConcaveOn ℝ (Ioi 0) f :=
  hf.isOperatorConcaveOrderOn_Ioi.concaveOn hn (convex_Ioi 0)

/-- Order-`2 * n` (`n > 0`) operator monotone functions on `(0, ∞)` are continuous. -/
theorem IsOperatorMonotoneOrderOn.continuousOn_Ioi {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOrderOn (2 * n) (Ioi 0) f) : ContinuousOn f (Ioi 0) := by
  simpa [isOpen_Ioi.interior_eq] using (hf.concaveOn_Ioi hn).continuousOn_interior

end UnitaryDilation

/-! ### Finite-Order Characterizations of `C⋆`-Algebra Operator Monotonicity and Convexity -/

section FiniteOrderCharacterization

private lemma nonneg_of_forall_positiveLinearMap_nonneg {𝒜 : Type u} [CStarAlgebra 𝒜]
    [PartialOrder 𝒜] [StarOrderedRing 𝒜] {x : 𝒜} (hx : IsSelfAdjoint x)
    (h : ∀ ω : 𝒜 →ₚ[ℂ] ℂ, 0 ≤ ω x) : 0 ≤ x := by
  rcases subsingleton_or_nontrivial 𝒜 with _ | _
  · exact Subsingleton.elim 0 x ▸ le_rfl
  · rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) x hx]
    intro r hr
    have : IsStarNormal x := hx.isStarNormal
    let B := StarAlgebra.elemental ℂ x
    have : IsClosed (B : Set 𝒜) := StarAlgebra.elemental.isClosed ℂ x
    let xB : B := ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩
    have hrC : (r : ℂ) ∈ spectrum ℂ xB := by
      have h1 := spectrum.algebraMap_mem ℂ hr
      rwa [StarSubalgebra.spectrum_eq (S := B) (a := xB)]
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hrC
    let gB : B.toSubalgebra.toSubmodule →L[ℂ] ℂ :=
      ⟨(WeakDual.toStrongDual (χ : WeakDual ℂ B)).toLinearMap,
        (WeakDual.toStrongDual (χ : WeakDual ℂ B)).cont⟩
    have hgB_norm : ‖gB‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
      ((WeakDual.toStrongDual (χ : WeakDual ℂ B)).le_opNorm y).trans <|
        mul_le_mul_of_nonneg_right
          (by simpa using WeakDual.CharacterSpace.norm_le_norm_one χ) (norm_nonneg _)
    obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq B.toSubalgebra.toSubmodule gB
    have hg1 : g 1 = 1 := (hg_ext ⟨1, B.one_mem⟩).trans (map_one χ)
    have hgnorm1 : ‖g‖ = 1 :=
      le_antisymm (hg_norm.trans_le hgB_norm) (by simpa [hg1] using g.le_opNorm 1)
    have hstate : StrongDual.toWeakDual g ∈ TauCeti.stateSpace 𝒜 :=
      TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨by simpa using hgnorm1, hg1⟩
    obtain ⟨ω, -, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hstate
    have hωx : ω x = (r : ℂ) := by
      have h1 : (StrongDual.toWeakDual (PositiveContinuousLinearMap.ofClass ω : 𝒜 →L[ℂ] ℂ)) x =
          (StrongDual.toWeakDual g) x := congr($hω_eq x)
      exact h1.trans ((hg_ext xB).trans hχ)
    exact (Complex.nonneg_iff.mp (hωx ▸ h ω)).1

private def krylovSubmodule {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (ξ : H) : ℕ → Submodule ℂ H
  | 0 => Submodule.span ℂ {ξ}
  | k + 1 => krylovSubmodule T₁ T₂ ξ k ⊔ (krylovSubmodule T₁ T₂ ξ k).map (T₁ : H →ₗ[ℂ] H) ⊔
      (krylovSubmodule T₁ T₂ ξ k).map (T₂ : H →ₗ[ℂ] H)

private lemma krylovSubmodule_mono {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (ξ : H) : Monotone (krylovSubmodule T₁ T₂ ξ) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans le_sup_left

private lemma finiteDimensional_krylovSubmodule {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T₁ T₂ : H →L[ℂ] H) (ξ : H) (k : ℕ) :
    FiniteDimensional ℂ (krylovSubmodule T₁ T₂ ξ k) := by
  induction k with
  | zero => exact Module.Finite.span_singleton ℂ ξ
  | succ k ih =>
    let W := krylovSubmodule T₁ T₂ ξ k
    have : FiniteDimensional ℂ W := ih
    have : FiniteDimensional ℂ (W.map (T₁ : H →ₗ[ℂ] H)) := Module.Finite.map W (T₁ : H →ₗ[ℂ] H)
    have : FiniteDimensional ℂ (W.map (T₂ : H →ₗ[ℂ] H)) := Module.Finite.map W (T₂ : H →ₗ[ℂ] H)
    exact Submodule.finiteDimensional_sup (W ⊔ W.map (T₁ : H →ₗ[ℂ] H)) (W.map (T₂ : H →ₗ[ℂ] H))

private lemma subtypeL_adjoint_comp_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Submodule ℂ H) [CompleteSpace V] :
    V.subtypeL.adjoint ∘L V.subtypeL = 1 :=
  ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ by
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, ContinuousLinearMap.adjoint_inner_left,
      Submodule.subtypeL_apply, Submodule.subtypeL_apply, Submodule.coe_inner]

private lemma isSelfAdjoint_compression {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Submodule ℂ H) [CompleteSpace V] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (V.subtypeL.adjoint ∘L T ∘L V.subtypeL) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, hT.star_eq, ContinuousLinearMap.comp_assoc]

private lemma abs_re_inner_cfc_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : E →L[ℂ] E} (_ : IsSelfAdjoint R) {c d ε : ℝ} (hε : 0 < ε)
    (hspec : spectrum ℝ R ⊆ Icc c d) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc c d))
    {p : ℝ[X]} (hp : ∀ x ∈ Icc c d, |p.eval x - f x| < ε) (η : E) :
    |(⟪cfc f R η, η⟫_ℂ).re - (⟪cfc p.eval R η, η⟫_ℂ).re| ≤ ε * ‖η‖ ^ 2 := by
  have hdiff : cfc f R - cfc p.eval R = cfc (fun x ↦ f x - p.eval x) R :=
    (cfc_sub (a := R) f p.eval (hf.mono hspec) p.continuous.continuousOn).symm
  have hnorm : ‖cfc f R - cfc p.eval R‖ ≤ ε := by
    rw [hdiff]; refine norm_cfc_le hε.le fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp x (hspec hx)).le
  calc
    |(⟪cfc f R η, η⟫_ℂ).re - (⟪cfc p.eval R η, η⟫_ℂ).re|
      = |(⟪(cfc f R - cfc p.eval R) η, η⟫_ℂ).re| := by
          rw [sub_apply, inner_sub_left, Complex.sub_re]
    _ ≤ ‖(cfc f R - cfc p.eval R) η‖ * ‖η‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ((ε * ‖η‖) * ‖η‖) := mul_le_mul_of_nonneg_right
          (((cfc f R - cfc p.eval R).le_opNorm η).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg η))) (norm_nonneg η)
    _ = ε * ‖η‖ ^ 2 := by ring

private lemma krylov_cfc_approx_re_inner {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T₁ T₂ : H →L[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂) (ξ : H) {c d ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc c d)) {p : ℝ[X]}
    (hp : ∀ x ∈ Icc c d, |p.eval x - f x| < ε) (a₁ a₂ : ℝ)
    (hTH_cd : spectrum ℝ (a₁ • T₁ + a₂ • T₂) ⊆ Icc c d)
    (hSV_cd : let V := krylovSubmodule T₁ T₂ ξ p.natDegree
      have : FiniteDimensional ℂ V := finiteDimensional_krylovSubmodule T₁ T₂ ξ p.natDegree
      spectrum ℝ (a₁ • (V.subtypeL.adjoint ∘L T₁ ∘L V.subtypeL) +
        a₂ • (V.subtypeL.adjoint ∘L T₂ ∘L V.subtypeL)) ⊆ Icc c d) :
    let V := krylovSubmodule T₁ T₂ ξ p.natDegree
    have : FiniteDimensional ℂ V := finiteDimensional_krylovSubmodule T₁ T₂ ξ p.natDegree
    let S₁ : V →L[ℂ] V := V.subtypeL.adjoint ∘L T₁ ∘L V.subtypeL
    let S₂ : V →L[ℂ] V := V.subtypeL.adjoint ∘L T₂ ∘L V.subtypeL
    let ξ_V : V := ⟨ξ, krylovSubmodule_mono T₁ T₂ ξ (Nat.zero_le _)
      (Submodule.subset_span (mem_singleton ξ))⟩
    |(⟪cfc f (a₁ • S₁ + a₂ • S₂) ξ_V, ξ_V⟫_ℂ).re -
      (⟪cfc f (a₁ • T₁ + a₂ • T₂) ξ, ξ⟫_ℂ).re| ≤ 2 * (ε * ‖ξ‖ ^ 2) := by
  intro V _ S₁ S₂ ξ_V
  let ι := V.subtypeL
  have hpow : ∀ j ≤ p.natDegree,
      ((a₁ • T₁ + a₂ • T₂) ^ j) ξ ∈ krylovSubmodule T₁ T₂ ξ j ∧
        ι (((a₁ • S₁ + a₂ • S₂) ^ j) ξ_V) = ((a₁ • T₁ + a₂ • T₂) ^ j) ξ := by
    intro j hj
    induction j with
    | zero => exact ⟨Submodule.subset_span (mem_singleton ξ), rfl⟩
    | succ j ih =>
      obtain ⟨hmem_j, heq_j⟩ := ih (Nat.le_of_succ_le hj)
      have hmem_succ : ((a₁ • T₁ + a₂ • T₂) ^ (j + 1)) ξ ∈ krylovSubmodule T₁ T₂ ξ (j + 1) := by
        rw [pow_succ', mul_apply_eq_comp, add_apply, smul_apply, smul_apply]
        exact Submodule.add_mem _
          (Submodule.smul_of_tower_mem _ a₁
            (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_map_of_mem hmem_j))))
          (Submodule.smul_of_tower_mem _ a₂
            (Submodule.mem_sup_right (Submodule.mem_map_of_mem hmem_j)))
      refine ⟨hmem_succ, ?_⟩
      have hL_apply (w : V) :
          (a₁ • S₁ + a₂ • S₂) w = ι.adjoint ((a₁ • T₁ + a₂ • T₂) (ι w)) := by
        simp only [S₁, S₂, ι, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
          RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
          map_add, map_smul, map_smul]
      rw [pow_succ', mul_apply_eq_comp, hL_apply, heq_j, ← mul_apply_eq_comp, ← pow_succ']
      let uV : V := ⟨((a₁ • T₁ + a₂ • T₂) ^ (j + 1)) ξ, krylovSubmodule_mono T₁ T₂ ξ hj hmem_succ⟩
      have huV : ι uV = ((a₁ • T₁ + a₂ • T₂) ^ (j + 1)) ξ := rfl
      rw [← huV, show ι.adjoint (ι uV) = uV from congr($(subtypeL_adjoint_comp_self V) uV)]
  have hLH : IsSelfAdjoint (a₁ • T₁ + a₂ • T₂) :=
    ((IsSelfAdjoint.all a₁).smul hT₁).add ((IsSelfAdjoint.all a₂).smul hT₂)
  have hLV : IsSelfAdjoint (a₁ • S₁ + a₂ • S₂) :=
    ((IsSelfAdjoint.all a₁).smul (isSelfAdjoint_compression V hT₁)).add
      ((IsSelfAdjoint.all a₂).smul (isSelfAdjoint_compression V hT₂))
  have hvec : ι (cfc p.eval (a₁ • S₁ + a₂ • S₂) ξ_V) = cfc p.eval (a₁ • T₁ + a₂ • T₂) ξ := by
    rw [cfc_polynomial p _ hLV, cfc_polynomial p _ hLH,
      Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_apply, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) (p.coeff j),
      RCLike.real_smul_eq_coe_smul (K := ℂ) (p.coeff j), map_smul]
    exact congrArg ((p.coeff j : ℂ) • ·) (hpow j (Finset.mem_range_succ_iff.mp hj)).2
  have hp_eq : (⟪cfc p.eval (a₁ • S₁ + a₂ • S₂) ξ_V, ξ_V⟫_ℂ).re =
      (⟪cfc p.eval (a₁ • T₁ + a₂ • T₂) ξ, ξ⟫_ℂ).re :=
    congrArg Complex.re ((V.coe_inner (cfc p.eval (a₁ • S₁ + a₂ • S₂) ξ_V) ξ_V).symm.trans
      (by rw [← hvec]; rfl))
  have heH := abs_re_inner_cfc_sub_le hLH hε hTH_cd hf hp ξ
  have heV := abs_re_inner_cfc_sub_le hLV hε hSV_cd hf hp ξ_V
  rw [show ‖ξ_V‖ = ‖ξ‖ from rfl] at heV; rw [abs_le] at heH heV ⊢
  constructor <;> linarith

private lemma compression_mono {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : Submodule ℂ H) [CompleteSpace V] {X Y : H →L[ℂ] H} (hXY : X ≤ Y) :
    V.subtypeL.adjoint ∘L X ∘L V.subtypeL ≤ V.subtypeL.adjoint ∘L Y ∘L V.subtypeL := by
  set ι := V.subtypeL
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive] at hXY ⊢
  have hdiff : ι.adjoint ∘L Y ∘L ι - ι.adjoint ∘L X ∘L ι = ι.adjoint ∘L (Y - X) ∘L ι := by
    ext v; simp
  rw [hdiff, ContinuousLinearMap.isPositive_iff_complex]
  have hsa := isSelfAdjoint_compression V hXY.isSelfAdjoint
  refine fun v ↦ ⟨hsa.isSymmetric.coe_re_inner_apply_self v, ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  exact hXY.re_inner_nonneg_left (ι v)

private lemma compression_spectrum_subset_Icc {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Submodule ℂ H) [CompleteSpace V]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {c d : ℝ}
    (hlow : algebraMap ℝ (H →L[ℂ] H) c ≤ T) (hhigh : T ≤ algebraMap ℝ (H →L[ℂ] H) d) :
    spectrum ℝ (V.subtypeL.adjoint ∘L T ∘L V.subtypeL) ⊆ Icc c d := by
  have hS := isSelfAdjoint_compression V hT
  have halg (r : ℝ) :
      V.subtypeL.adjoint ∘L algebraMap ℝ (H →L[ℂ] H) r ∘L V.subtypeL =
        algebraMap ℝ (V →L[ℂ] V) r := by
    ext v
    simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.comp_apply, smul_apply,
      one_apply_eq_self]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      show V.subtypeL.adjoint (V.subtypeL v) = v from congr($(subtypeL_adjoint_comp_self V) v),
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hSlow : algebraMap ℝ (V →L[ℂ] V) c ≤ V.subtypeL.adjoint ∘L T ∘L V.subtypeL :=
    halg c ▸ compression_mono V hlow
  have hShigh : V.subtypeL.adjoint ∘L T ∘L V.subtypeL ≤ algebraMap ℝ (V →L[ℂ] V) d :=
    halg d ▸ compression_mono V hhigh
  exact fun x hx ↦ ⟨(algebraMap_le_iff_le_spectrum hS).mp hSlow x hx,
    (le_algebraMap_iff_spectrum_le hS).mp hShigh x hx⟩

private lemma re_inner_le_of_clm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B : E →L[ℂ] E} (h : A ≤ B) (v : E) :
    (⟪A v, v⟫_ℂ).re ≤ (⟪B v, v⟫_ℂ).re := by
  have hnn : 0 ≤ (⟪(B - A) v, v⟫_ℂ).re :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).re_inner_nonneg_left v
  rwa [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] at hnn

private lemma re_inner_convex_combo_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : E →L[ℂ] E) (t : ℝ) (v : E) :
    (⟪(t • A + (1 - t) • B) v, v⟫_ℂ).re =
      t * (⟪A v, v⟫_ℂ).re + (1 - t) * (⟪B v, v⟫_ℂ).re := by
  rw [add_apply, smul_apply, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_add_left, inner_smul_left, inner_smul_left]
  simp [Complex.add_re, Complex.mul_re]

private lemma finDim_cfc_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {U : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, IsOperatorMonotoneOrderOn n U f) {S₁ S₂ : E →L[ℂ] E}
    (hS₁ : IsSelfAdjoint S₁) (hS₂ : IsSelfAdjoint S₂)
    (hS₁U : spectrum ℝ S₁ ⊆ U) (hS₂U : spectrum ℝ S₂ ⊆ U) (hS : S₁ ≤ S₂) :
    cfc f S₁ ≤ cfc f S₂ := by
  open scoped Matrix.Norms.L2Operator in
  let N := Module.finrank ℂ E
  let Φ : Matrix (Fin N) (Fin N) ℂ ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
    Matrix.toEuclideanCLM.trans (stdOrthonormalBasis ℂ E).repr.symm.conjStarAlgEquiv
  let M₁ := Φ.symm S₁; let M₂ := Φ.symm S₂
  have hM₁_sa : IsSelfAdjoint M₁ := hS₁.map Φ.symm
  have hM₂_sa : IsSelfAdjoint M₂ := hS₂.map Φ.symm
  have hord := hf N; rw [isOperatorMonotoneOrderOn_iff] at hord
  have hle_E := (NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective).mpr <|
    hord (isHermitian_iff_isSelfAdjoint.mpr hM₁_sa) (isHermitian_iff_isSelfAdjoint.mpr hM₂_sa)
      ((hS₁.map_spectrum_real Φ.symm Φ.symm.injective).trans_subset hS₁U)
      ((hS₂.map_spectrum_real Φ.symm Φ.symm.injective).trans_subset hS₂U)
      ((NonUnitalStarAlgHom.map_le_map_iff Φ.symm Φ.symm.injective).mpr hS)
  rwa [StarAlgHomClass.map_cfc Φ f M₁ (M₁.finite_real_spectrum.continuousOn f)
      (ha := hM₁_sa) (hφa := hM₁_sa.map Φ),
    StarAlgHomClass.map_cfc Φ f M₂ (M₂.finite_real_spectrum.continuousOn f)
      (ha := hM₂_sa) (hφa := hM₂_sa.map Φ),
    Φ.apply_symm_apply S₁, Φ.apply_symm_apply S₂] at hle_E

private lemma finDim_cfc_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {U : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, IsOperatorConvexOrderOn n U f) {S₁ S₂ : E →L[ℂ] E}
    (hS₁ : IsSelfAdjoint S₁) (hS₂ : IsSelfAdjoint S₂)
    (hS₁U : spectrum ℝ S₁ ⊆ U) (hS₂U : spectrum ℝ S₂ ⊆ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc f (t • S₁ + (1 - t) • S₂) ≤ t • cfc f S₁ + (1 - t) • cfc f S₂ := by
  open scoped Matrix.Norms.L2Operator in
  let N := Module.finrank ℂ E
  let Φ : Matrix (Fin N) (Fin N) ℂ ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
    Matrix.toEuclideanCLM.trans (stdOrthonormalBasis ℂ E).repr.symm.conjStarAlgEquiv
  let M₁ := Φ.symm S₁; let M₂ := Φ.symm S₂
  have hM₁_sa : IsSelfAdjoint M₁ := hS₁.map Φ.symm
  have hM₂_sa : IsSelfAdjoint M₂ := hS₂.map Φ.symm
  have hMc_sa : IsSelfAdjoint (t • M₁ + (1 - t) • M₂) :=
    ((IsSelfAdjoint.all t).smul hM₁_sa).add ((IsSelfAdjoint.all (1 - t)).smul hM₂_sa)
  have hord := hf N; rw [isOperatorConvexOrderOn_iff] at hord
  have hle_E := (NonUnitalStarAlgHom.map_le_map_iff Φ Φ.injective).mpr <|
    hord (isHermitian_iff_isSelfAdjoint.mpr hM₁_sa) (isHermitian_iff_isSelfAdjoint.mpr hM₂_sa)
      ((hS₁.map_spectrum_real Φ.symm Φ.symm.injective).trans_subset hS₁U)
      ((hS₂.map_spectrum_real Φ.symm Φ.symm.injective).trans_subset hS₂U) ht
  have hsmul (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : Φ (r • M) = r • Φ M := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  rwa [map_add, hsmul, hsmul,
    StarAlgHomClass.map_cfc Φ f (t • M₁ + (1 - t) • M₂)
      ((t • M₁ + (1 - t) • M₂).finite_real_spectrum.continuousOn f)
      (ha := hMc_sa) (hφa := hMc_sa.map Φ),
    StarAlgHomClass.map_cfc Φ f M₁ (M₁.finite_real_spectrum.continuousOn f)
      (ha := hM₁_sa) (hφa := hM₁_sa.map Φ),
    StarAlgHomClass.map_cfc Φ f M₂ (M₂.finite_real_spectrum.continuousOn f)
      (ha := hM₂_sa) (hφa := hM₂_sa.map Φ),
    map_add, hsmul, hsmul, Φ.apply_symm_apply S₁, Φ.apply_symm_apply S₂] at hle_E

private lemma hilbert_cfc_mono_of_forall_order {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ∀ n : ℕ, IsOperatorMonotoneOrderOn n U f)
    {T₁ T₂ : H →L[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hT₁U : spectrum ℝ T₁ ⊆ U) (hT₂U : spectrum ℝ T₂ ⊆ U) (hT : T₁ ≤ T₂) :
    cfc f T₁ ≤ cfc f T₂ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact (Subsingleton.elim _ _).le
  · have hf_cont : ContinuousOn f U := (hf 2).continuousOn le_rfl hUo
    obtain ⟨c, d, hcdU, hcT₁, hT₁d, hcT₂, hT₂d, hspec₁, hspec₂⟩ :=
      exists_Icc_spectrum_bounds hUc hT₁ hT₂ hT₁U hT₂U
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    refine fun ξ ↦
      ⟨((cfc_predicate f T₂).sub (cfc_predicate f T₁)).isSymmetric.coe_re_inner_apply_self ξ, ?_⟩
    change 0 ≤ (⟪(cfc f T₂ - cfc f T₁) ξ, ξ⟫_ℂ).re
    rw [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (4 * (‖ξ‖ ^ 2 + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn c d f (hf_cont.mono hcdU) ε hε
    let V := krylovSubmodule T₁ T₂ ξ p.natDegree
    have : FiniteDimensional ℂ V := finiteDimensional_krylovSubmodule T₁ T₂ ξ p.natDegree
    have hS₁_cd := compression_spectrum_subset_Icc V hT₁ hcT₁ hT₁d
    have hS₂_cd := compression_spectrum_subset_Icc V hT₂ hcT₂ hT₂d
    let ξ_V : V := ⟨ξ, krylovSubmodule_mono T₁ T₂ ξ (Nat.zero_le _)
      (Submodule.subset_span (mem_singleton ξ))⟩
    have hS_in := re_inner_le_of_clm_le
      (finDim_cfc_mono hf (isSelfAdjoint_compression V hT₁) (isSelfAdjoint_compression V hT₂)
        (hS₁_cd.trans hcdU) (hS₂_cd.trans hcdU) (compression_mono V hT)) ξ_V
    have ha₁ := abs_le.mp (krylov_cfc_approx_re_inner hT₁ hT₂ ξ hε (hf_cont.mono hcdU) hp 1 0
      (by simpa using hspec₁) (by simpa using hS₁_cd))
    have ha₂ := abs_le.mp (krylov_cfc_approx_re_inner hT₁ hT₂ ξ hε (hf_cont.mono hcdU) hp 0 1
      (by simpa using hspec₂) (by simpa using hS₂_cd))
    simp only [one_smul, zero_smul, add_zero, zero_add] at ha₁ ha₂
    have h4ε : 4 * (ε * ‖ξ‖ ^ 2) ≤ δ := by
      calc 4 * (ε * ‖ξ‖ ^ 2) ≤ 4 * (ε * (‖ξ‖ ^ 2 + 1)) := by gcongr; linarith
        _ = δ := by dsimp [ε]; field_simp
    linarith [ha₁.2, ha₂.1]

private lemma hilbert_cfc_convex_of_forall_order {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ∀ n : ℕ, IsOperatorConvexOrderOn n U f)
    {T₁ T₂ : H →L[ℂ] H} (hT₁ : IsSelfAdjoint T₁) (hT₂ : IsSelfAdjoint T₂)
    (hT₁U : spectrum ℝ T₁ ⊆ U) (hT₂U : spectrum ℝ T₂ ⊆ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc f (t • T₁ + (1 - t) • T₂) ≤ t • cfc f T₁ + (1 - t) • cfc f T₂ := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact (Subsingleton.elim _ _).le
  · have hf_cont : ContinuousOn f U := by
      simpa [hUo.interior_eq] using ((hf 1).convexOn zero_lt_one hUc).continuousOn_interior
    obtain ⟨c, d, hcdU, hcT₁, hT₁d, hcT₂, hT₂d, hspec₁, hspec₂⟩ :=
      exists_Icc_spectrum_bounds hUc hT₁ hT₂ hT₁U hT₂U
    have hspec_c := spectrum_convex_combo_subset_cstar (convex_Icc c d) hT₁ hT₂ hspec₁ hspec₂ ht
    have hrhs_sa : IsSelfAdjoint (t • cfc f T₁ + (1 - t) • cfc f T₂) :=
      ((IsSelfAdjoint.all t).smul (cfc_predicate f T₁)).add
        ((IsSelfAdjoint.all (1 - t)).smul (cfc_predicate f T₂))
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    refine fun ξ ↦ ⟨(hrhs_sa.sub (cfc_predicate f _)).isSymmetric.coe_re_inner_apply_self ξ, ?_⟩
    change 0 ≤ (⟪(t • cfc f T₁ + (1 - t) • cfc f T₂ - cfc f (t • T₁ + (1 - t) • T₂)) ξ, ξ⟫_ℂ).re
    rw [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg,
      re_inner_convex_combo_clm (cfc f T₁) (cfc f T₂) t ξ]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε : ℝ := δ / (4 * (‖ξ‖ ^ 2 + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn c d f (hf_cont.mono hcdU) ε hε
    let V := krylovSubmodule T₁ T₂ ξ p.natDegree
    have : FiniteDimensional ℂ V := finiteDimensional_krylovSubmodule T₁ T₂ ξ p.natDegree
    have hS₁_sa := isSelfAdjoint_compression V hT₁
    have hS₂_sa := isSelfAdjoint_compression V hT₂
    have hS₁_cd := compression_spectrum_subset_Icc V hT₁ hcT₁ hT₁d
    have hS₂_cd := compression_spectrum_subset_Icc V hT₂ hcT₂ hT₂d
    have hSc_cd :=
      spectrum_convex_combo_subset_cstar (convex_Icc c d) hS₁_sa hS₂_sa hS₁_cd hS₂_cd ht
    let ξ_V : V := ⟨ξ, krylovSubmodule_mono T₁ T₂ ξ (Nat.zero_le _)
      (Submodule.subset_span (mem_singleton ξ))⟩
    have hS_in := re_inner_le_of_clm_le
      (finDim_cfc_convex hf hS₁_sa hS₂_sa (hS₁_cd.trans hcdU) (hS₂_cd.trans hcdU) ht) ξ_V
    rw [re_inner_convex_combo_clm _ _ t ξ_V] at hS_in
    have ha₁ := abs_le.mp (krylov_cfc_approx_re_inner hT₁ hT₂ ξ hε (hf_cont.mono hcdU) hp 1 0
      (by simpa using hspec₁) (by simpa using hS₁_cd))
    have ha₂ := abs_le.mp (krylov_cfc_approx_re_inner hT₁ hT₂ ξ hε (hf_cont.mono hcdU) hp 0 1
      (by simpa using hspec₂) (by simpa using hS₂_cd))
    have hac := abs_le.mp (krylov_cfc_approx_re_inner hT₁ hT₂ ξ hε (hf_cont.mono hcdU) hp t (1 - t)
      hspec_c hSc_cd)
    simp only [one_smul, zero_smul, add_zero, zero_add] at ha₁ ha₂
    have h4ε : 4 * (ε * ‖ξ‖ ^ 2) ≤ δ := by
      calc 4 * (ε * ‖ξ‖ ^ 2) ≤ 4 * (ε * (‖ξ‖ ^ 2 + 1)) := by gcongr; linarith
        _ = δ := by dsimp [ε]; field_simp
    have h_t1 := mul_le_mul_of_nonneg_left ha₁.2 ht.1
    have h_t2 := mul_le_mul_of_nonneg_left ha₂.2 (sub_nonneg.mpr ht.2)
    have h_sum_t : t * (2 * (ε * ‖ξ‖ ^ 2)) + (1 - t) * (2 * (ε * ‖ξ‖ ^ 2)) =
        2 * (ε * ‖ξ‖ ^ 2) := by ring
    linarith [hac.1]

/-- **Finite-order characterization of operator monotonicity on open convex sets.** -/
theorem isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex {U : Set ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} U f ↔ ∀ n : ℕ, IsOperatorMonotoneOrderOn n U f := by
  refine ⟨fun hf n ↦ hf.isOperatorMonotoneOrderOn n, fun hf ↦ ?_⟩
  have hf_cont : ContinuousOn f U := (hf 2).continuousOn le_rfl hUo
  rw [isOperatorMonotoneOn_iff]; intro 𝒜 _ _ _ A B hA hB hAU hBU hAB; rw [← sub_nonneg]
  refine nonneg_of_forall_positiveLinearMap_nonneg
    ((cfc_predicate f B).sub (cfc_predicate f A)) fun ω ↦ ?_
  let π := ω.gnsStarAlgHom
  have hle_GNS := hilbert_cfc_mono_of_forall_order hUo hUc hf (hA.map π) (hB.map π)
    ((AlgHom.spectrum_apply_subset (π.restrictScalars ℝ) A).trans hAU)
    ((AlgHom.spectrum_apply_subset (π.restrictScalars ℝ) B).trans hBU) (OrderHomClass.mono π hAB)
  have hinner : ω (cfc f B - cfc f A) = ⟪ω.gnsVector, π (cfc f B - cfc f A) ω.gnsVector⟫_ℂ := by
    have h := (ω.inner_gnsStarAlgHom_gnsVector 1 (cfc f B - cfc f A)).symm
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h
  rw [hinner, map_sub, π.map_cfc f A (hf_cont.mono hAU) (ha := hA) (hφa := hA.map π),
    π.map_cfc f B (hf_cont.mono hBU) (ha := hB) (hφa := hB.map π)]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle_GNS)).inner_nonneg_right
    ω.gnsVector

/-- **Finite-order characterization of operator convexity on open convex sets.** -/
theorem isOperatorConvexOn_iff_forall_order_of_isOpen_convex {U : Set ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ} :
    IsOperatorConvexOn.{u} U f ↔ ∀ n : ℕ, IsOperatorConvexOrderOn n U f := by
  refine ⟨fun hf n ↦ hf.isOperatorConvexOrderOn n, fun hf ↦ ?_⟩
  have hf_cont : ContinuousOn f U := by
    simpa [hUo.interior_eq] using ((hf 1).convexOn zero_lt_one hUc).continuousOn_interior
  rw [isOperatorConvexOn_iff]; intro 𝒜 _ _ _ A B hA hB hAU hBU t ht; rw [← sub_nonneg]
  have hcomb_sa : IsSelfAdjoint (t • A + (1 - t) • B) :=
    ((IsSelfAdjoint.all t).smul hA).add ((IsSelfAdjoint.all (1 - t)).smul hB)
  have hcomb_U := spectrum_convex_combo_subset_cstar hUc hA hB hAU hBU ht
  refine nonneg_of_forall_positiveLinearMap_nonneg
    ((((IsSelfAdjoint.all t).smul (cfc_predicate f A)).add
      ((IsSelfAdjoint.all (1 - t)).smul (cfc_predicate f B))).sub (cfc_predicate f _)) fun ω ↦ ?_
  let π := ω.gnsStarAlgHom
  have hle_GNS := hilbert_cfc_convex_of_forall_order hUo hUc hf (hA.map π) (hB.map π)
    ((AlgHom.spectrum_apply_subset (π.restrictScalars ℝ) A).trans hAU)
    ((AlgHom.spectrum_apply_subset (π.restrictScalars ℝ) B).trans hBU) ht
  have hπ_smul (r : ℝ) (x : 𝒜) : π (r • x) = r • π x := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  set y := t • cfc f A + (1 - t) • cfc f B - cfc f (t • A + (1 - t) • B)
  have hinner : ω y = ⟪ω.gnsVector, π y ω.gnsVector⟫_ℂ := by
    have h := (ω.inner_gnsStarAlgHom_gnsVector 1 y).symm
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h
  rw [hinner]; dsimp only [y]
  rw [map_sub, map_add, hπ_smul, hπ_smul,
    π.map_cfc f A (hf_cont.mono hAU) (ha := hA) (hφa := hA.map π),
    π.map_cfc f B (hf_cont.mono hBU) (ha := hB) (hφa := hB.map π),
    π.map_cfc f (t • A + (1 - t) • B) (hf_cont.mono hcomb_U) (ha := hcomb_sa)
      (hφa := hcomb_sa.map π), map_add, hπ_smul, hπ_smul]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle_GNS)).inner_nonneg_right
    ω.gnsVector

/-- **Finite-order characterization of operator concavity on open convex sets.** -/
theorem isOperatorConcaveOn_iff_forall_order_of_isOpen_convex {U : Set ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ} :
    IsOperatorConcaveOn.{u} U f ↔ ∀ n : ℕ, IsOperatorConcaveOrderOn n U f := by
  simp only [isOperatorConcaveOn_iff_neg, isOperatorConcaveOrderOn_iff_neg]
  exact isOperatorConvexOn_iff_forall_order_of_isOpen_convex hUo hUc

/-- Finite-order characterization of operator monotonicity on `(a, b)`. -/
theorem isOperatorMonotoneOn_Ioo_iff_forall_order {a b : ℝ} {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} (Ioo a b) f ↔ ∀ n : ℕ, IsOperatorMonotoneOrderOn n (Ioo a b) f :=
  isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex isOpen_Ioo (convex_Ioo a b)

/-- Finite-order characterization of operator convexity on `(a, b)`. -/
theorem isOperatorConvexOn_Ioo_iff_forall_order {a b : ℝ} {f : ℝ → ℝ} :
    IsOperatorConvexOn.{u} (Ioo a b) f ↔ ∀ n : ℕ, IsOperatorConvexOrderOn n (Ioo a b) f :=
  isOperatorConvexOn_iff_forall_order_of_isOpen_convex isOpen_Ioo (convex_Ioo a b)

/-- Finite-order characterization of operator concavity on `(a, b)`. -/
theorem isOperatorConcaveOn_Ioo_iff_forall_order {a b : ℝ} {f : ℝ → ℝ} :
    IsOperatorConcaveOn.{u} (Ioo a b) f ↔ ∀ n : ℕ, IsOperatorConcaveOrderOn n (Ioo a b) f :=
  isOperatorConcaveOn_iff_forall_order_of_isOpen_convex isOpen_Ioo (convex_Ioo a b)

/-- Finite-order characterization of operator monotonicity on `(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_iff_forall_order {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} (Ioi 0) f ↔ ∀ n : ℕ, IsOperatorMonotoneOrderOn n (Ioi 0) f :=
  isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex isOpen_Ioi (convex_Ioi 0)

/-- Finite-order characterization of operator convexity on `(0, ∞)`. -/
theorem isOperatorConvexOn_Ioi_iff_forall_order {f : ℝ → ℝ} :
    IsOperatorConvexOn.{u} (Ioi 0) f ↔ ∀ n : ℕ, IsOperatorConvexOrderOn n (Ioi 0) f :=
  isOperatorConvexOn_iff_forall_order_of_isOpen_convex isOpen_Ioi (convex_Ioi 0)

/-- Finite-order characterization of operator concavity on `(0, ∞)`. -/
theorem isOperatorConcaveOn_Ioi_iff_forall_order {f : ℝ → ℝ} :
    IsOperatorConcaveOn.{u} (Ioi 0) f ↔ ∀ n : ℕ, IsOperatorConcaveOrderOn n (Ioi 0) f :=
  isOperatorConcaveOn_iff_forall_order_of_isOpen_convex isOpen_Ioi (convex_Ioi 0)

/-- Universe invariance of operator monotonicity on open convex sets `U ⊆ ℝ`. -/
theorem isOperatorMonotoneOn_iff_zero_of_isOpen_convex {U : Set ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U) {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} U f ↔ IsOperatorMonotoneOn.{0} U f :=
  (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex.{u} hUo hUc).trans
    (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex.{0} hUo hUc).symm

/-- **Operator monotonicity on `(0, ∞)` implies operator concavity on `(0, ∞)`.** -/
theorem IsOperatorMonotoneOn.isOperatorConcaveOn_Ioi {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) : IsOperatorConcaveOn.{u} (Ioi 0) f :=
  isOperatorConcaveOn_Ioi_iff_forall_order.mpr fun n ↦
    (hf.isOperatorMonotoneOrderOn (2 * n)).isOperatorConcaveOrderOn_Ioi

end FiniteOrderCharacterization

/-! ### Pointwise Limit Closure and Concrete Operator Monotonicity of `x ↦ -x⁻¹` -/

section PointwiseLimitsAndNegInv

/-- Finite-order operator monotonicity on `s ⊆ ℝ` is closed under pointwise limits along any
nontrivial filter. -/
theorem isOperatorMonotoneOrderOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {n : ℕ} {s : Set ℝ} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ k in l, IsOperatorMonotoneOrderOn n s (F k))
    (hlim : ∀ t ∈ s, Tendsto (fun k ↦ F k t) l (𝓝 (f t))) : IsOperatorMonotoneOrderOn n s f := by
  rw [isOperatorMonotoneOrderOn_iff]; intro A B hA hB hAs hBs hAB
  refine le_of_tendsto_of_tendsto
    (TauCeti.tendsto_cfc_fun_of_finite_spectrum A.finite_real_spectrum fun t ht ↦ hlim t (hAs ht))
    (TauCeti.tendsto_cfc_fun_of_finite_spectrum B.finite_real_spectrum fun t ht ↦ hlim t (hBs ht))
    (hF.mono fun _ hk ↦ (isOperatorMonotoneOrderOn_iff.mp hk) hA hB hAs hBs hAB)

/-- Operator monotonicity on any open convex set `U ⊆ ℝ` is closed under pointwise limits along any
nontrivial filter. -/
theorem isOperatorMonotoneOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {U : Set ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U) {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ᶠ k in l, IsOperatorMonotoneOn.{u} U (F k))
    (hlim : ∀ t ∈ U, Tendsto (fun k ↦ F k t) l (𝓝 (f t))) : IsOperatorMonotoneOn.{u} U f :=
  (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex hUo hUc).mpr fun n ↦
    isOperatorMonotoneOrderOn_of_tendsto (hF.mono fun _ hk ↦ hk.isOperatorMonotoneOrderOn n) hlim

private lemma cfc_neg_inv_eq_neg_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (h0 : ∀ x ∈ spectrum ℝ M, x ≠ 0) : cfc (fun x : ℝ ↦ -x⁻¹) M = -M⁻¹ := by
  rw [cfc_neg (fun x : ℝ ↦ x⁻¹) M]; congr 1
  have hinv := cfc_inv (a := M) (id : ℝ → ℝ) h0 (M.finite_real_spectrum.continuousOn _) hM
  have hid : cfc (id : ℝ → ℝ) M = M := cfc_id' ℝ M hM
  rw [hid, ← Matrix.nonsing_inv_eq_ringInverse] at hinv; exact hinv

/-- The function `x ↦ -x⁻¹` is operator monotone of every finite order `n` on `(0, ∞)`. -/
theorem isOperatorMonotoneOrderOn_Ioi_neg_inv (n : ℕ) :
    IsOperatorMonotoneOrderOn n (Ioi 0) (fun x ↦ -x⁻¹) := by
  rw [isOperatorMonotoneOrderOn_iff]; intro A B hA hB hAs hBs hAB
  open scoped Matrix.Norms.L2Operator in
  have hA_pd : A.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).mpr hAs)
  rw [cfc_neg_inv_eq_neg_inv hA (fun x hx ↦ (hAs hx).ne'),
    cfc_neg_inv_eq_neg_inv hB (fun x hx ↦ (hBs hx).ne'), neg_le_neg_iff]
  exact hA_pd.inv_le_inv hAB

/-- The function `x ↦ -x⁻¹` is operator monotone across all unital `C⋆`-algebras on `(0, ∞)`. -/
theorem isOperatorMonotoneOn_Ioi_neg_inv : IsOperatorMonotoneOn.{u} (Ioi 0) (fun x ↦ -x⁻¹) :=
  isOperatorMonotoneOn_Ioi_iff_forall_order.mpr isOperatorMonotoneOrderOn_Ioi_neg_inv

/-- The function `x ↦ -x⁻¹` is operator monotone of every finite order `n` on `(-∞, 0)`. -/
theorem isOperatorMonotoneOrderOn_Iio_neg_inv (n : ℕ) :
    IsOperatorMonotoneOrderOn n (Iio 0) (fun x ↦ -x⁻¹) := by
  rw [isOperatorMonotoneOrderOn_iff]; intro A B hA hB hAs hBs hAB
  open scoped Matrix.Norms.L2Operator in
  have hnegB_spec : ∀ x ∈ spectrum ℝ (-B), 0 < x := fun x hx ↦ by
    have hneg_eq : (-B : Matrix (Fin n) (Fin n) ℂ) = cfc (- · : ℝ → ℝ) B :=
      (cfc_neg_id (R := ℝ) (a := B) hB.isSelfAdjoint).symm
    rw [hneg_eq, cfc_map_spectrum (- · : ℝ → ℝ) B hB.isSelfAdjoint
      (B.finite_real_spectrum.continuousOn _)] at hx
    rcases hx with ⟨y, hy, rfl⟩; exact neg_pos.mpr (hBs hy)
  have hnegB_pd : (-B).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
    ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (-B) hB.isSelfAdjoint.neg).mpr
      hnegB_spec)
  have hneg_inv (M : Matrix (Fin n) (Fin n) ℂ) : (-M)⁻¹ = -M⁻¹ := by
    have hsmul : (-M : Matrix (Fin n) (Fin n) ℂ) = (-1 : ℂ) • M := by simp
    by_cases hdet : IsUnit M.det
    · let _ : Invertible (-1 : ℂ) := invertibleOfNonzero (by norm_num)
      rw [hsmul, Matrix.inv_smul M (-1 : ℂ) hdet, invOf_eq_inv]; simp
    · have hndet : ¬ IsUnit (-M).det := by
        rw [hsmul, Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hndet, neg_zero]
  rw [cfc_neg_inv_eq_neg_inv hA (fun x hx ↦ (hAs hx).ne),
    cfc_neg_inv_eq_neg_inv hB (fun x hx ↦ (hBs hx).ne), ← hneg_inv A, ← hneg_inv B]
  exact hnegB_pd.inv_le_inv (neg_le_neg hAB)

/-- The function `x ↦ -x⁻¹` is operator monotone across all unital `C⋆`-algebras on `(-∞, 0)`. -/
theorem isOperatorMonotoneOn_Iio_neg_inv : IsOperatorMonotoneOn.{u} (Iio 0) (fun x ↦ -x⁻¹) :=
  (isOperatorMonotoneOn_iff_forall_order_of_isOpen_convex isOpen_Iio (convex_Iio 0)).mpr
    isOperatorMonotoneOrderOn_Iio_neg_inv

end PointwiseLimitsAndNegInv

end OperatorMonotone

end Papers.arxiv_2510_00121
