module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basit Auyoob Mir, Fouzul Atik, Priti
   Prasanna Mondal, "On the Spectral Analysis of Power Graph of Dihedral Groups",
   arXiv:2502.19914 (v2), https://arxiv.org/abs/2502.19914v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2502_19914.DihedralPowerGraph
public import Papers.arxiv_2502_19914.ZModPowerSpectrum

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Data.Nat.Totient

/-!
# Laplacian Characteristic Polynomial and Eigenvalues of $\mathcal{G}_{D_{2n}}$

This module formalizes the Laplacian spectral decomposition of the power graph
`dihedralPowerGraph n` (`Group.powerGraph (DihedralGroup n)`) in terms of `zmodPowerGraph n`
(`Group.powerGraph (Multiplicative (ZMod n))`), corresponding to Section 2 (`\label{theo2.5}`,
Chattopadhyay & Panigrahi [2015]) of `main.tex`:

1. **Laplacian characteristic polynomial identity (`charpoly_lapMatrix_dihedralPowerGraph_eq`)**:
   Decomposes `DihedralGroup n → ℝ` into three mutually complementary invariant subspaces
   `dihReflZeroSumSubspace n` (dimension `n - 1`, eigenvalue `1`),
   `dihRotZeroSumSubspace n` (dimension `n - 1`, isomorphic to `rotZeroSumSubspace n`), and
   `dihThreeDimSubspace n` (dimension `3`, characteristic polynomial `(X - 1) * X * (X - 2n)`),
   establishing
   $$P_{\mathcal{L}(\mathcal{G}_{D_{2n}})}(x) (x - n) =
     P_{\mathcal{L}(\mathcal{G}_{\mathbb{Z}_n})}(x) (x - 1)^n (x - 2n)$$
   for every `2 ≤ n`.
2. **Sorted Laplacian eigenvalues for composite `n > 3`
   (`eigenvalues₀_dihedralPowerLapMatrix_of_not_prime`)**:
   For any non-prime `n > 3`, expresses all `2n` non-increasing eigenvalues
   `λ₁ ≥ λ₂ ≥ ⋯ ≥ λ_{2n}` of `dihedralPowerLapMatrix n ℝ` explicitly in terms of the sorted
   eigenvalues of `zmodPowerLapMatrix n ℝ`.

## Source correspondence

Formalizes Section 2, Theorem 2.3 of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_19914

/-! ### 1. Symmetry and Hermitian Structure of `dihedralPowerLapMatrix n ℝ` -/

section HermitianLaplacian

/-- `dihedralPowerLapMatrix n ℝ` is symmetric. -/
theorem isSymm_dihedralPowerLapMatrix (n : ℕ) [NeZero n] :
    (dihedralPowerLapMatrix n ℝ).IsSymm := by
  classical
  rw [dihedralPowerLapMatrix_def]
  exact (dihedralPowerGraph n).isSymm_lapMatrix ℝ

/-- `dihedralPowerLapMatrix n ℝ` is Hermitian. -/
theorem isHermitian_dihedralPowerLapMatrix (n : ℕ) [NeZero n] :
    (dihedralPowerLapMatrix n ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dihedralPowerLapMatrix n)

end HermitianLaplacian

/-! ### 2. Invariant Subspace Decomposition and Characteristic Polynomial Identity -/

section LaplacianIdentity

private abbrev ZMul (n : ℕ) := Multiplicative (ZMod n)

private def dihReflZeroSumSubspace (n : ℕ) [NeZero n] : Submodule ℝ (DihedralGroup n → ℝ) where
  carrier := {f | f (DihedralGroup.r 0) = 0 ∧ (∀ i : ZMod n, i ≠ 0 → f (DihedralGroup.r i) = 0) ∧
    ∑ k : ZMod n, f (DihedralGroup.sr k) = 0}
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Pi.add_apply]; rw [hf₁.1, hf₂.1, add_zero]
    · intro i hi; dsimp only [Pi.add_apply]; rw [hf₁.2.1 i hi, hf₂.2.1 i hi, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hf₁.2.2, hf₂.2.2, add_zero]
  zero_mem' := ⟨rfl, fun _ _ ↦ rfl, by simp⟩
  smul_mem' r f hf := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hf.1, mul_zero]
    · intro i hi; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hf.2.1 i hi, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf.2.2, mul_zero]

private def dihRotZeroSumSubspace (n : ℕ) [NeZero n] : Submodule ℝ (DihedralGroup n → ℝ) where
  carrier := {f | f (DihedralGroup.r 0) = 0 ∧ (∀ k : ZMod n, f (DihedralGroup.sr k) = 0) ∧
    ∑ i : ZMod n with i ≠ 0, f (DihedralGroup.r i) = 0}
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Pi.add_apply]; rw [hf₁.1, hf₂.1, add_zero]
    · intro k; dsimp only [Pi.add_apply]; rw [hf₁.2.1 k, hf₂.2.1 k, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hf₁.2.2, hf₂.2.2, add_zero]
  zero_mem' := ⟨rfl, fun _ ↦ rfl, by simp⟩
  smul_mem' r f hf := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hf.1, mul_zero]
    · intro k; dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hf.2.1 k, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf.2.2, mul_zero]

private def dihThreeDimSubspace (n : ℕ) : Submodule ℝ (DihedralGroup n → ℝ) where
  carrier := {f | (∀ i j : ZMod n, i ≠ 0 → j ≠ 0 →
      f (DihedralGroup.r i) = f (DihedralGroup.r j)) ∧
    ∀ k l : ZMod n, f (DihedralGroup.sr k) = f (DihedralGroup.sr l)}
  add_mem' hf₁ hf₂ := ⟨fun i j hi hj ↦ by simp [hf₁.1 i j hi hj, hf₂.1 i j hi hj],
    fun k l ↦ by simp [hf₁.2 k l, hf₂.2 k l]⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' r f hf := ⟨fun i j hi hj ↦ by simp [hf.1 i j hi hj],
    fun k l ↦ by simp [hf.2 k l]⟩

private lemma dih_lapMatrix_mulVec_sr {n : ℕ} [NeZero n] (f : DihedralGroup n → ℝ) (k : ZMod n) :
    (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.sr k) =
      f (DihedralGroup.sr k) - f (DihedralGroup.r 0) := by
  classical
  rw [dihedralPowerLapMatrix_def, SimpleGraph.lapMatrix_mulVec_apply']
  have hnb : (dihedralPowerGraph n).neighborFinset (DihedralGroup.sr k) = {DihedralGroup.r 0} := by
    ext g
    simp only [SimpleGraph.mem_neighborFinset, dihedralPowerGraph_adj_sr_iff, Finset.mem_singleton]
    rw [DihedralGroup.one_def]
  rw [hnb, Finset.sum_singleton]

private lemma sum_dihedralGroup {n : ℕ} [NeZero n] (φ : DihedralGroup n → ℝ) :
    ∑ g : DihedralGroup n, φ g =
      (∑ i : ZMod n, φ (DihedralGroup.r i)) + (∑ k : ZMod n, φ (DihedralGroup.sr k)) := by
  let e : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    { toFun := fun x ↦ match x with
        | Sum.inl i => DihedralGroup.r i
        | Sum.inr k => DihedralGroup.sr k
      invFun := fun g ↦ match g with
        | DihedralGroup.r i => Sum.inl i
        | DihedralGroup.sr k => Sum.inr k
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun g ↦ by cases g <;> rfl }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  rfl

private lemma dih_lapMatrix_mulVec_r_zero {n : ℕ} [NeZero n] (f : DihedralGroup n → ℝ) :
    (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.r 0) =
      (2 * (n : ℝ) - 1) * f (DihedralGroup.r 0) -
        (∑ j : ZMod n with j ≠ 0, f (DihedralGroup.r j)) -
        (∑ k : ZMod n, f (DihedralGroup.sr k)) := by
  classical
  rw [dihedralPowerLapMatrix_def, SimpleGraph.lapMatrix_mulVec_apply']
  have hnb : (dihedralPowerGraph n).neighborFinset (DihedralGroup.r 0) =
      Finset.univ.erase (DihedralGroup.r 0) := by
    ext g
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
    rw [← DihedralGroup.one_def, dihedralPowerGraph_adj, Group.powerGraph_adj_one_left, ne_comm]
  have hsum_univ : ∑ g : DihedralGroup n, (f (DihedralGroup.r 0) - f g) =
      ∑ u ∈ Finset.univ.erase (DihedralGroup.r 0), (f (DihedralGroup.r 0) - f u) +
        (f (DihedralGroup.r 0) - f (DihedralGroup.r 0)) :=
    (Finset.sum_erase_add Finset.univ (fun g ↦ f (DihedralGroup.r 0) - f g)
      (Finset.mem_univ (DihedralGroup.r 0))).symm
  rw [sub_self, add_zero] at hsum_univ
  rw [hnb, ← hsum_univ, sum_dihedralGroup, sum_zmod_eq_zero_add_ne_zero]
  simp only [sub_self, zero_add, Finset.sum_sub_distrib]
  rw [sum_zmod_ne_zero_const]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

private lemma dih_lapMatrix_mulVec_r_of_ne_zero {n : ℕ} [NeZero n]
    [DecidableRel (zmodPowerGraph n).Adj]
    (f : DihedralGroup n → ℝ) {i : ZMod n} (hi : i ≠ 0) :
    (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.r i) =
      ((zmodPowerGraph n).lapMatrix ℝ *ᵥ
        fun x : ZMul n ↦ f (DihedralGroup.r (Multiplicative.toAdd x)))
        (Multiplicative.ofAdd i) := by
  classical
  rw [dihedralPowerLapMatrix_def, SimpleGraph.lapMatrix_mulVec_apply',
    SimpleGraph.lapMatrix_mulVec_apply']
  refine Finset.sum_nbij (s := (dihedralPowerGraph n).neighborFinset (DihedralGroup.r i))
    (fun g : DihedralGroup n ↦
      match g with
      | DihedralGroup.r j => Multiplicative.ofAdd j
      | DihedralGroup.sr _ => 1) ?_ ?_ ?_ ?_
  · intro g hg
    rw [SimpleGraph.mem_neighborFinset] at hg ⊢
    cases g with
    | r j => exact (dihedralPowerGraph_adj_r_iff n i j).mp hg
    | sr k =>
      rw [SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff] at hg
      exact absurd hg hi
  · intro g₁ hg₁ g₂ hg₂ h
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hg₁ hg₂
    cases g₁ with
    | r j₁ =>
      cases g₂ with
      | r j₂ =>
        dsimp at h
        rw [Multiplicative.ofAdd.injective h]
      | sr k₂ =>
        rw [SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff] at hg₂
        exact absurd hg₂ hi
    | sr k₁ =>
      rw [SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff] at hg₁
      exact absurd hg₁ hi
  · intro x hx
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
    refine ⟨DihedralGroup.r j, ?_, rfl⟩
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (dihedralPowerGraph_adj_r_iff n i j).mpr hx
  · intro g hg
    rw [SimpleGraph.mem_neighborFinset] at hg
    cases g with
    | r j => rfl
    | sr k =>
      rw [SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff] at hg
      exact absurd hg hi

private lemma dih_lapMatrix_eq_self_of_mem_refl {n : ℕ} [NeZero n]
    {f : DihedralGroup n → ℝ} (hf : f ∈ dihReflZeroSumSubspace n) :
    (dihedralPowerLapMatrix n ℝ).mulVecLin f = f := by
  classical
  ext g
  simp only [Matrix.mulVecLin_apply]
  cases g with
  | r i =>
    by_cases hi : i = 0
    · subst hi
      rw [dih_lapMatrix_mulVec_r_zero, hf.1, hf.2.2]
      have hsum : ∑ j : ZMod n with j ≠ 0, f (DihedralGroup.r j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hf.2.1 j (Finset.mem_filter.mp hj).2
      rw [hsum]
      ring
    · rw [dih_lapMatrix_mulVec_r_of_ne_zero f hi, SimpleGraph.lapMatrix_mulVec_apply']
      have hfi : f (DihedralGroup.r i) = 0 := hf.2.1 i hi
      have hsum : ∑ u ∈ (zmodPowerGraph n).neighborFinset (Multiplicative.ofAdd i),
          (f (DihedralGroup.r (Multiplicative.toAdd (Multiplicative.ofAdd i))) -
            f (DihedralGroup.r (Multiplicative.toAdd u))) = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective u
        by_cases hj : j = 0
        · subst hj
          simp only [toAdd_ofAdd, hf.1, hfi, sub_self]
        · simp only [toAdd_ofAdd, hf.2.1 j hj, hfi, sub_self]
      rw [hsum, hfi]
  | sr k =>
    rw [dih_lapMatrix_mulVec_sr, hf.1, sub_zero]

private lemma dih_lapMatrix_mem_rotZeroSumSubspace {n : ℕ} [NeZero n]
    {f : DihedralGroup n → ℝ} (hf : f ∈ dihRotZeroSumSubspace n) :
    (dihedralPowerLapMatrix n ℝ).mulVecLin f ∈ dihRotZeroSumSubspace n := by
  classical
  let g : ZMul n → ℝ := fun x ↦ f (DihedralGroup.r (Multiplicative.toAdd x))
  have hg : g ∈ rotZeroSumSubspace n := (mem_rotZeroSumSubspace_iff n g).mpr ⟨hf.1, hf.2.2⟩
  have hLg := (mem_rotZeroSumSubspace_iff n (((zmodPowerGraph n).lapMatrix ℝ).mulVecLin g)).mp
    (zMul_lapMatrix_mem_rotZeroSumSubspace g hg)
  refine ⟨?_, ?_, ?_⟩
  · change (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.r 0) = 0
    rw [dih_lapMatrix_mulVec_r_zero, hf.1, hf.2.2]
    have hsr : ∑ k : ZMod n, f (DihedralGroup.sr k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf.2.1 k
    rw [hsr]
    ring
  · intro k
    change (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.sr k) = 0
    rw [dih_lapMatrix_mulVec_sr, hf.2.1 k, hf.1, sub_self]
  · have hcongr : ∑ i : ZMod n with i ≠ 0,
        ((dihedralPowerLapMatrix n ℝ).mulVecLin f) (DihedralGroup.r i) =
      ∑ i : ZMod n with i ≠ 0,
        ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) (Multiplicative.ofAdd i) :=
      Finset.sum_congr rfl fun i hi ↦ dih_lapMatrix_mulVec_r_of_ne_zero f
        (Finset.mem_filter.mp hi).2
    rw [hcongr]
    exact hLg.2

private def dihRotZeroEquiv (n : ℕ) [NeZero n] :
    dihRotZeroSumSubspace n ≃ₗ[ℝ] rotZeroSumSubspace n where
  toFun f := ⟨fun x ↦ f.1 (DihedralGroup.r (Multiplicative.toAdd x)),
    (mem_rotZeroSumSubspace_iff n _).mpr ⟨f.2.1, f.2.2.2⟩⟩
  invFun g :=
    ⟨fun u ↦ match u with
      | DihedralGroup.r i => g.1 (Multiplicative.ofAdd i)
      | DihedralGroup.sr _ => 0,
      ⟨((mem_rotZeroSumSubspace_iff n g.1).mp g.2).1, fun _ ↦ rfl,
        ((mem_rotZeroSumSubspace_iff n g.1).mp g.2).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext; funext u
    cases u with
    | r i => rfl
    | sr k => exact (f.2.2.1 k).symm
  right_inv g := by
    apply Subtype.ext; funext x
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    rfl

private lemma dih_lapMatrix_mem_threeDimSubspace {n : ℕ} [NeZero n]
    {f : DihedralGroup n → ℝ} (hf : f ∈ dihThreeDimSubspace n) :
    (dihedralPowerLapMatrix n ℝ).mulVecLin f ∈ dihThreeDimSubspace n := by
  classical
  refine ⟨fun i j hi hj ↦ ?_, fun k l ↦ ?_⟩
  · change (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.r i) =
      (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.r j)
    rw [dih_lapMatrix_mulVec_r_of_ne_zero f hi, dih_lapMatrix_mulVec_r_of_ne_zero f hj]
    let g : ZMul n → ℝ := fun x ↦ f (DihedralGroup.r (Multiplicative.toAdd x))
    have hg : g ∈ rotTwoDimSubspace n := (mem_rotTwoDimSubspace_iff n g).mpr hf.1
    exact (mem_rotTwoDimSubspace_iff n _).mp
      (zMul_lapMatrix_mem_rotTwoDimSubspace g hg) i j hi hj
  · change (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.sr k) =
      (dihedralPowerLapMatrix n ℝ *ᵥ f) (DihedralGroup.sr l)
    rw [dih_lapMatrix_mulVec_sr, dih_lapMatrix_mulVec_sr, hf.2 k l]

private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private def dihThreeDimEquiv (n : ℕ) (hn : 2 ≤ n) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] dihThreeDimSubspace n where
  toFun v :=
    ⟨fun g ↦ match g with
      | DihedralGroup.r i => if i = 0 then v 0 else v 1
      | DihedralGroup.sr _ => v 2,
      ⟨fun i j hi hj ↦ by simp [hi, hj], fun _ _ ↦ rfl⟩⟩
  invFun f := ![f.1 (DihedralGroup.r 0), f.1 (DihedralGroup.r 1), f.1 (DihedralGroup.sr 0)]
  map_add' v₁ v₂ := by
    apply Subtype.ext; funext g
    dsimp only [Submodule.coe_add, Pi.add_apply]
    cases g with
    | r i => by_cases hi : i = 0 <;> simp [hi]
    | sr k => rfl
  map_smul' r v := by
    apply Subtype.ext; funext g
    dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    cases g with
    | r i => by_cases hi : i = 0 <;> simp [hi]
    | sr k => rfl
  left_inv v := by
    have hone := zmod_one_ne_zero hn
    ext k
    fin_cases k <;> simp [hone]
  right_inv f := by
    have hone := zmod_one_ne_zero hn
    apply Subtype.ext; funext g
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi; simp
      · simp only [hi, ↓reduceIte, Matrix.cons_val_one]
        exact f.2.1 1 i hone hi
    | sr k =>
      simp only [Matrix.cons_val_two]
      exact f.2.2 0 k

private def dihReflZeroEquiv (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (Fin (n - 1) → ℝ) ≃ₗ[ℝ] dihReflZeroSumSubspace n where
  toFun v :=
    ⟨fun g ↦ match g with
      | DihedralGroup.r _ => 0
      | DihedralGroup.sr k =>
        if h : k.val = 0 then -(∑ a : Fin (n - 1), v a)
        else v ⟨k.val - 1, by have := k.val_lt; omega⟩,
      ⟨rfl, fun _ _ ↦ rfl, by
        rw [sum_zmod_eq_zero_add_ne_zero]
        simp only [ZMod.val_zero, ↓reduceDIte]
        have hsum : ∑ k : ZMod n with k ≠ 0,
            (if h : k.val = 0 then -(∑ a : Fin (n - 1), v a)
              else v ⟨k.val - 1, by have := k.val_lt; omega⟩) =
            ∑ a : Fin (n - 1), v a := by
          refine Finset.sum_nbij (s := Finset.univ.filter fun k : ZMod n ↦ k ≠ 0)
            (fun k : ZMod n ↦ ⟨k.val - 1, by have := k.val_lt; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ hk₁ k₂ hk₂ h
            have hk₁0 : k₁.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hk₁).2 ((ZMod.val_eq_zero k₁).mp h0)
            have hk₂0 : k₂.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hk₂).2 ((ZMod.val_eq_zero k₂).mp h0)
            have hval : k₁.val = k₂.val := by
              have h1 := congrArg Fin.val h
              dsimp at h1
              omega
            exact ZMod.val_injective n hval
          · intro a _
            have hlt : a.1 + 1 < n := by omega
            let k : ZMod n := ((a.1 + 1 : ℕ) : ZMod n)
            have hkval : k.val = a.1 + 1 := ZMod.val_natCast_of_lt hlt
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩, ?_⟩
            · intro hk0
              rw [hk0, ZMod.val_zero] at hkval
              omega
            · ext
              simp [hkval]
          · intro k hk
            have hk0 : k.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hk).2 ((ZMod.val_eq_zero k).mp h0)
            simp [hk0]
        rw [hsum, neg_add_cancel]⟩⟩
  invFun f a := f.1 (DihedralGroup.sr ((a.1 + 1 : ℕ) : ZMod n))
  map_add' v₁ v₂ := by
    apply Subtype.ext; funext g
    dsimp only [Submodule.coe_add, Pi.add_apply]
    cases g with
    | r _ => simp
    | sr k =>
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, Finset.sum_add_distrib]
        ring
      · simp only [hk, ↓reduceDIte]
  map_smul' r v := by
    apply Subtype.ext; funext g
    dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    cases g with
    | r _ => simp
    | sr k =>
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte]
        rw [← Finset.mul_sum]
        ring
      · simp only [hk, ↓reduceDIte]
  left_inv v := by
    ext a
    have hlt : a.1 + 1 < n := by omega
    have hkval : (((a.1 + 1 : ℕ) : ZMod n)).val = a.1 + 1 := ZMod.val_natCast_of_lt hlt
    have hk0 : (((a.1 + 1 : ℕ) : ZMod n)).val ≠ 0 := by omega
    dsimp only
    split_ifs with h
    · exact absurd h hk0
    · simp only [hkval, Nat.add_sub_cancel]
  right_inv f := by
    apply Subtype.ext; funext g
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi; exact f.2.1.symm
      · exact (f.2.2.1 i hi).symm
    | sr k =>
      by_cases hk : k.val = 0
      · have hk0 : k = 0 := (ZMod.val_eq_zero k).mp hk
        subst hk0
        have htot := f.2.2.2
        rw [sum_zmod_eq_zero_add_ne_zero] at htot
        have hsum : ∑ j : ZMod n with j ≠ 0, f.1 (DihedralGroup.sr j) =
            ∑ a : Fin (n - 1), f.1 (DihedralGroup.sr ((a.1 + 1 : ℕ) : ZMod n)) := by
          refine Finset.sum_nbij (s := Finset.univ.filter fun j : ZMod n ↦ j ≠ 0)
            (fun j : ZMod n ↦ ⟨j.val - 1, by have := j.val_lt; omega⟩)
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have hj₁0 : j₁.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hj₁).2 ((ZMod.val_eq_zero j₁).mp h0)
            have hj₂0 : j₂.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hj₂).2 ((ZMod.val_eq_zero j₂).mp h0)
            have h1 := congrArg Fin.val h
            dsimp at h1
            exact ZMod.val_injective n (by omega)
          · intro a _
            have hlt : a.1 + 1 < n := by omega
            let j : ZMod n := ((a.1 + 1 : ℕ) : ZMod n)
            have hjval : j.val = a.1 + 1 := ZMod.val_natCast_of_lt hlt
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, ?_⟩
            · intro hj0
              rw [hj0, ZMod.val_zero] at hjval
              omega
            · ext
              simp [hjval]
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h0 ↦
              (Finset.mem_filter.mp hj).2 ((ZMod.val_eq_zero j).mp h0)
            have hsub : j.val - 1 + 1 = j.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
            simp [hsub]
        simp only [ZMod.val_zero, ↓reduceDIte]
        linarith
      · have hsub : k.val - 1 + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
        simp [hk, hsub]

private lemma isCompl_dihSubspaces {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsCompl (dihReflZeroSumSubspace n ⊔ dihRotZeroSumSubspace n) (dihThreeDimSubspace n) ∧
      Disjoint (dihReflZeroSumSubspace n) (dihRotZeroSumSubspace n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hdisj12 : Disjoint (dihReflZeroSumSubspace n) (dihRotZeroSumSubspace n) := by
    rw [Submodule.disjoint_def]
    intro f hf₁ hf₂
    ext g
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi; exact hf₁.1
      · exact hf₁.2.1 i hi
    | sr k => exact hf₂.2.1 k
  have hsup12_mem : ∀ f : DihedralGroup n → ℝ,
      f ∈ dihReflZeroSumSubspace n ⊔ dihRotZeroSumSubspace n ↔
        f (DihedralGroup.r 0) = 0 ∧
        ∑ i : ZMod n with i ≠ 0, f (DihedralGroup.r i) = 0 ∧
        ∑ k : ZMod n, f (DihedralGroup.sr k) = 0 := by
    intro f
    refine ⟨fun hf ↦ ?_, ?_⟩
    · rw [Submodule.mem_sup] at hf
      obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hf
      refine ⟨by dsimp only [Pi.add_apply]; rw [hf₁.1, hf₂.1, add_zero], ?_, ?_⟩
      · have hsum : ∑ i : ZMod n with i ≠ 0, (f₁ + f₂) (DihedralGroup.r i) =
            ∑ i : ZMod n with i ≠ 0, f₂ (DihedralGroup.r i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [hf₁.2.1 i (Finset.mem_filter.mp hi).2]
        rw [hsum, hf₂.2.2]
      · have hsum : ∑ k : ZMod n, (f₁ + f₂) (DihedralGroup.sr k) =
            ∑ k : ZMod n, f₁ (DihedralGroup.sr k) :=
          Finset.sum_congr rfl fun k _ ↦ by simp [hf₂.2.1 k]
        rw [hsum, hf₁.2.2]
    · rintro ⟨hr0, hrot, hrefl⟩
      let f₁ : DihedralGroup n → ℝ := fun g ↦ match g with
        | DihedralGroup.r _ => 0
        | DihedralGroup.sr k => f (DihedralGroup.sr k)
      let f₂ : DihedralGroup n → ℝ := fun g ↦ match g with
        | DihedralGroup.r i => if i = 0 then 0 else f (DihedralGroup.r i)
        | DihedralGroup.sr _ => 0
      have hf₁ : f₁ ∈ dihReflZeroSumSubspace n := ⟨rfl, fun _ _ ↦ rfl, hrefl⟩
      have hf₂ : f₂ ∈ dihRotZeroSumSubspace n := by
        refine ⟨by dsimp only [f₂]; simp, fun _ ↦ rfl, ?_⟩
        have hcongr : ∑ i : ZMod n with i ≠ 0, f₂ (DihedralGroup.r i) =
            ∑ i : ZMod n with i ≠ 0, f (DihedralGroup.r i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            dsimp only [f₂]
            simp [(Finset.mem_filter.mp hi).2]
        rw [hcongr, hrot]
      have heq : f = f₁ + f₂ := by
        ext g
        dsimp only [Pi.add_apply]
        cases g with
        | r i =>
          by_cases hi : i = 0
          · subst hi
            dsimp only [f₁, f₂]
            simp only [↓reduceIte, zero_add, hr0]
          · dsimp only [f₁, f₂]
            simp only [hi, ↓reduceIte, zero_add]
        | sr k =>
          dsimp only [f₁, f₂]
          simp only [add_zero]
      rw [heq]
      exact Submodule.add_mem_sup hf₁ hf₂
  refine ⟨⟨?_, ?_⟩, hdisj12⟩
  · rw [Submodule.disjoint_def]
    intro f hf12 hf3
    obtain ⟨hr0, hrot, hrefl⟩ := (hsup12_mem f).mp hf12
    ext g
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi; exact hr0
      · have hsum : ∑ j : ZMod n with j ≠ 0, f (DihedralGroup.r j) =
            ((n : ℝ) - 1) * f (DihedralGroup.r i) := by
          rw [← sum_zmod_ne_zero_const]
          exact Finset.sum_congr rfl fun j hj ↦ hf3.1 j i (Finset.mem_filter.mp hj).2 hi
        have hmul : ((n : ℝ) - 1) * f (DihedralGroup.r i) = 0 := by rw [← hsum, hrot]
        exact (mul_eq_zero.mp hmul).resolve_left hn1_ne
    | sr k =>
      have hsum : ∑ l : ZMod n, f (DihedralGroup.sr l) = (n : ℝ) * f (DihedralGroup.sr k) := by
        have hcongr : ∑ l : ZMod n, f (DihedralGroup.sr l) =
            ∑ _l : ZMod n, f (DihedralGroup.sr k) :=
          Finset.sum_congr rfl fun l _ ↦ hf3.2 l k
        rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hmul : (n : ℝ) * f (DihedralGroup.sr k) = 0 := by rw [← hsum, hrefl]
      exact (mul_eq_zero.mp hmul).resolve_left hn_ne
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    let b : ℝ := (∑ i : ZMod n with i ≠ 0, f (DihedralGroup.r i)) / ((n : ℝ) - 1)
    let c : ℝ := (∑ k : ZMod n, f (DihedralGroup.sr k)) / (n : ℝ)
    let f₃ : DihedralGroup n → ℝ := fun g ↦ match g with
      | DihedralGroup.r i => if i = 0 then f (DihedralGroup.r 0) else b
      | DihedralGroup.sr _ => c
    let f12 : DihedralGroup n → ℝ := f - f₃
    have hf₃ : f₃ ∈ dihThreeDimSubspace n :=
      ⟨fun i j hi hj ↦ by simp [f₃, hi, hj], fun _ _ ↦ rfl⟩
    have hf12 : f12 ∈ dihReflZeroSumSubspace n ⊔ dihRotZeroSumSubspace n := by
      rw [hsup12_mem]
      refine ⟨by dsimp only [f12, f₃, Pi.sub_apply]; simp, ?_, ?_⟩
      · simp only [f12, Pi.sub_apply, Finset.sum_sub_distrib]
        have hsum : ∑ i : ZMod n with i ≠ 0, f₃ (DihedralGroup.r i) =
            ∑ i : ZMod n with i ≠ 0, f (DihedralGroup.r i) := by
          have hcongr : ∑ i : ZMod n with i ≠ 0, f₃ (DihedralGroup.r i) =
              ∑ i : ZMod n with i ≠ 0, b :=
            Finset.sum_congr rfl fun i hi ↦ by simp [f₃, (Finset.mem_filter.mp hi).2]
          rw [hcongr, sum_zmod_ne_zero_const]
          simp [b, mul_div_cancel₀ _ hn1_ne]
        rw [hsum, sub_self]
      · simp only [f12, Pi.sub_apply, Finset.sum_sub_distrib]
        have hsum : ∑ k : ZMod n, f₃ (DihedralGroup.sr k) =
            ∑ k : ZMod n, f (DihedralGroup.sr k) := by
          have hcongr : ∑ k : ZMod n, f₃ (DihedralGroup.sr k) = ∑ _k : ZMod n, c := rfl
          rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          simp [c, mul_div_cancel₀ _ hn_ne]
        rw [hsum, sub_self]
    have hsplit : f = f12 + f₃ := by simp [f12]
    rw [hsplit]
    exact Submodule.add_mem_sup hf12 hf₃

/-- **Laplacian characteristic polynomial identity for $\mathcal{G}_{D_{2n}}$**: for every
`n ≥ 2`, the Laplacian characteristic polynomial of `dihedralPowerGraph n` satisfies
`L(G_{D_{2n}}).charpoly * (X - n) = L(G_{Z_n}).charpoly * (X - 1) ^ n * (X - 2 * n)`. -/
theorem charpoly_lapMatrix_dihedralPowerGraph_eq {n : ℕ} (hn : 2 ≤ n) :
    let : NeZero n := ⟨by omega⟩
    (dihedralPowerLapMatrix n ℝ).charpoly * (Polynomial.X - Polynomial.C (n : ℝ)) =
      (zmodPowerLapMatrix n ℝ).charpoly *
        (Polynomial.X - 1) ^ n * (Polynomial.X - Polynomial.C (2 * (n : ℝ))) := by
  intro hn0
  classical
  rw [zmodPowerLapMatrix_def]
  let L := dihedralPowerLapMatrix n ℝ
  let LZ := (zmodPowerGraph n).lapMatrix ℝ
  let U12 : Submodule ℝ (DihedralGroup n → ℝ) :=
    dihReflZeroSumSubspace n ⊔ dihRotZeroSumSubspace n
  have hInv1 : ∀ f ∈ dihReflZeroSumSubspace n, L.mulVecLin f ∈ dihReflZeroSumSubspace n :=
    fun f hf ↦ (dih_lapMatrix_eq_self_of_mem_refl hf).symm ▸ hf
  have hInv2 : ∀ f ∈ dihRotZeroSumSubspace n, L.mulVecLin f ∈ dihRotZeroSumSubspace n :=
    fun f hf ↦ dih_lapMatrix_mem_rotZeroSumSubspace hf
  have hInv12 : ∀ f ∈ U12, L.mulVecLin f ∈ U12 := by
    intro f hf
    rw [Submodule.mem_sup] at hf ⊢
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hf
    exact ⟨L.mulVecLin f₁, hInv1 f₁ hf₁, L.mulVecLin f₂, hInv2 f₂ hf₂,
      (map_add L.mulVecLin f₁ f₂).symm⟩
  have hInv3 : ∀ f ∈ dihThreeDimSubspace n, L.mulVecLin f ∈ dihThreeDimSubspace n :=
    fun f hf ↦ dih_lapMatrix_mem_threeDimSubspace hf
  obtain ⟨hcompl_top, hdisj12⟩ := isCompl_dihSubspaces hn
  have hfactor1 : L.charpoly =
      (L.mulVecLin.restrict hInv12).charpoly * (L.mulVecLin.restrict hInv3).charpoly := by
    rw [← Matrix.charpoly_mulVecLin L]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant L.mulVecLin hcompl_top hInv12 hInv3
  let S1 : Submodule ℝ U12 := (dihReflZeroSumSubspace n).comap U12.subtype
  let S2 : Submodule ℝ U12 := (dihRotZeroSumSubspace n).comap U12.subtype
  have hcompl12 : IsCompl S1 S2 := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hdisj12 x.1 hx₁ hx₂
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨f₁, hf₁, f₂, hf₂, hsum⟩ := Submodule.mem_sup.mp x.2
      have hx_eq : x = ⟨f₁, Submodule.mem_sup_left hf₁⟩ + ⟨f₂, Submodule.mem_sup_right hf₂⟩ :=
        Subtype.ext hsum.symm
      rw [hx_eq]
      exact Submodule.add_mem_sup hf₁ hf₂
  have hS1Inv : ∀ x ∈ S1, (L.mulVecLin.restrict hInv12) x ∈ S1 := fun x hx ↦ hInv1 x.1 hx
  have hS2Inv : ∀ x ∈ S2, (L.mulVecLin.restrict hInv12) x ∈ S2 := fun x hx ↦ hInv2 x.1 hx
  have hfactor12 : (L.mulVecLin.restrict hInv12).charpoly =
      ((L.mulVecLin.restrict hInv12).restrict hS1Inv).charpoly *
        ((L.mulVecLin.restrict hInv12).restrict hS2Inv).charpoly :=
    LinearMap.charpoly_eq_mul_of_isCompl_invariant _ hcompl12 hS1Inv hS2Inv
  let eS1 : dihReflZeroSumSubspace n ≃ₗ[ℝ] S1 :=
    { toFun := fun f ↦ ⟨⟨f.1, Submodule.mem_sup_left f.2⟩, f.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconj1 : ((dihReflZeroEquiv n hn).trans eS1).conj (1 : Module.End ℝ (Fin (n - 1) → ℝ)) =
      (L.mulVecLin.restrict hInv12).restrict hS1Inv := by
    apply LinearMap.ext; intro x
    apply Subtype.ext; apply Subtype.ext
    simpa [LinearEquiv.conj_apply] using (dih_lapMatrix_eq_self_of_mem_refl x.2).symm
  have hcp1 : ((L.mulVecLin.restrict hInv12).restrict hS1Inv).charpoly =
      (Polynomial.X - 1) ^ (n - 1) := by
    rw [← hconj1, LinearMap.charpoly_eq_of_conj]
    have hone_smul : (1 : Module.End ℝ (Fin (n - 1) → ℝ)) = (1 : ℝ) • 1 := (one_smul ℝ _).symm
    rw [hone_smul, LinearMap.charpoly_smul_one, Module.finrank_fin_fun, map_one]
  let eS2 : dihRotZeroSumSubspace n ≃ₗ[ℝ] S2 :=
    { toFun := fun f ↦ ⟨⟨f.1, Submodule.mem_sup_right f.2⟩, f.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconj2 : ((dihRotZeroEquiv n).symm.trans eS2).conj
      ((zmodPowerGraph n).lapMatrix ℝ |>.mulVecLin.restrict
        (zMul_lapMatrix_mem_rotZeroSumSubspace (n := n))) =
      (L.mulVecLin.restrict hInv12).restrict hS2Inv := by
    apply LinearMap.ext; intro x
    apply Subtype.ext; apply Subtype.ext; funext g
    simp only [LinearEquiv.conj_apply, LinearEquiv.trans_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.restrict_apply, Matrix.mulVecLin_apply, eS2]
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi
        have hlhs : ((zmodPowerGraph n).lapMatrix ℝ *ᵥ
            ((dihRotZeroEquiv n) ⟨x.1.1, x.2⟩).1) 1 = 0 :=
          ((mem_rotZeroSumSubspace_iff n _).mp
            (zMul_lapMatrix_mem_rotZeroSumSubspace _
              ((dihRotZeroEquiv n) ⟨x.1.1, x.2⟩).2)).1
        have hrhs : (L *ᵥ x.1.1) (DihedralGroup.r 0) = 0 := (hInv2 x.1.1 x.2).1
        exact hlhs.trans hrhs.symm
      · exact (dih_lapMatrix_mulVec_r_of_ne_zero x.1.1 hi).symm
    | sr k =>
      have hrhs : (L *ᵥ x.1.1) (DihedralGroup.sr k) = 0 := (hInv2 x.1.1 x.2).2.1 k
      exact hrhs.symm
  have hcp2 : ((L.mulVecLin.restrict hInv12).restrict hS2Inv).charpoly =
      ((zmodPowerGraph n).lapMatrix ℝ |>.mulVecLin.restrict
        (zMul_lapMatrix_mem_rotZeroSumSubspace (n := n))).charpoly := by
    rw [← hconj2, LinearMap.charpoly_eq_of_conj]
  have hone := zmod_one_ne_zero hn
  let M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![2 * (n : ℝ) - 1, -((n : ℝ) - 1), -(n : ℝ); -1, 1, 0; -1, 0, 1]
  have hM00 : M₃ 0 0 = 2 * (n : ℝ) - 1 := rfl
  have hM01 : M₃ 0 1 = -((n : ℝ) - 1) := rfl
  have hM02 : M₃ 0 2 = -(n : ℝ) := rfl
  have hM10 : M₃ 1 0 = -1 := rfl
  have hM11 : M₃ 1 1 = 1 := rfl
  have hM12 : M₃ 1 2 = 0 := rfl
  have hM20 : M₃ 2 0 = -1 := rfl
  have hM21 : M₃ 2 1 = 0 := rfl
  have hM22 : M₃ 2 2 = 1 := rfl
  have htoFun : ∀ (v : Fin 3 → ℝ) (g : DihedralGroup n),
      ((dihThreeDimEquiv n hn) v).1 g =
        match g with
        | DihedralGroup.r i => if i = 0 then v 0 else v 1
        | DihedralGroup.sr _ => v 2 := fun _ _ ↦ rfl
  have hsymm0 : ∀ f : dihThreeDimSubspace n,
      (dihThreeDimEquiv n hn).symm f 0 = f.1 (DihedralGroup.r 0) := fun _ ↦ rfl
  have hsymm1 : ∀ f : dihThreeDimSubspace n,
      (dihThreeDimEquiv n hn).symm f 1 = f.1 (DihedralGroup.r 1) := fun _ ↦ rfl
  have hsymm2 : ∀ f : dihThreeDimSubspace n,
      (dihThreeDimEquiv n hn).symm f 2 = f.1 (DihedralGroup.sr 0) := fun _ ↦ rfl
  have hconj3 : (dihThreeDimEquiv n hn).conj M₃.mulVecLin = L.mulVecLin.restrict hInv3 := by
    apply LinearMap.ext; intro f
    apply Subtype.ext; funext g
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    cases g with
    | r i =>
      by_cases hi : i = 0
      · subst hi
        have hlhs : ((dihThreeDimEquiv n hn)
            (M₃ *ᵥ (dihThreeDimEquiv n hn).symm f)).1 (DihedralGroup.r 0) =
            (2 * (n : ℝ) - 1) * f.1 (DihedralGroup.r 0) -
              ((n : ℝ) - 1) * f.1 (DihedralGroup.r 1) - (n : ℝ) * f.1 (DihedralGroup.sr 0) := by
          rw [htoFun]
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hM00, hM01, hM02, hsymm0, hsymm1, hsymm2]
          ring
        have hrhs : (L *ᵥ f.1) (DihedralGroup.r 0) =
            (2 * (n : ℝ) - 1) * f.1 (DihedralGroup.r 0) -
              ((n : ℝ) - 1) * f.1 (DihedralGroup.r 1) - (n : ℝ) * f.1 (DihedralGroup.sr 0) := by
          rw [dih_lapMatrix_mulVec_r_zero]
          have hrot : ∑ j : ZMod n with j ≠ 0, f.1 (DihedralGroup.r j) =
              ((n : ℝ) - 1) * f.1 (DihedralGroup.r 1) := by
            rw [← sum_zmod_ne_zero_const]
            exact Finset.sum_congr rfl fun j hj ↦ f.2.1 j 1 (Finset.mem_filter.mp hj).2 hone
          have hsr : ∑ k : ZMod n, f.1 (DihedralGroup.sr k) =
              (n : ℝ) * f.1 (DihedralGroup.sr 0) := by
            have hcongr : ∑ k : ZMod n, f.1 (DihedralGroup.sr k) =
                ∑ _k : ZMod n, f.1 (DihedralGroup.sr 0) :=
              Finset.sum_congr rfl fun k _ ↦ f.2.2 k 0
            rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          rw [hrot, hsr]
        exact hlhs.trans hrhs.symm
      · have hlhs : ((dihThreeDimEquiv n hn)
            (M₃ *ᵥ (dihThreeDimEquiv n hn).symm f)).1 (DihedralGroup.r i) =
            f.1 (DihedralGroup.r i) - f.1 (DihedralGroup.r 0) := by
          rw [htoFun]
          simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hM10, hM11, hM12, hsymm0, hsymm1, hsymm2, f.2.1 1 i hone hi]
          ring
        have hrhs : (L *ᵥ f.1) (DihedralGroup.r i) =
            f.1 (DihedralGroup.r i) - f.1 (DihedralGroup.r 0) := by
          rw [dih_lapMatrix_mulVec_r_of_ne_zero f.1 hi]
          exact zMul_lapMatrix_mulVec_of_const_ne_zero f.2.1 hi
        exact hlhs.trans hrhs.symm
    | sr k =>
      have hlhs : ((dihThreeDimEquiv n hn)
          (M₃ *ᵥ (dihThreeDimEquiv n hn).symm f)).1 (DihedralGroup.sr k) =
          f.1 (DihedralGroup.sr k) - f.1 (DihedralGroup.r 0) := by
        rw [htoFun]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hM20, hM21, hM22, hsymm0, hsymm1, hsymm2, f.2.2 0 k]
        ring
      have hrhs : (L *ᵥ f.1) (DihedralGroup.sr k) =
          f.1 (DihedralGroup.sr k) - f.1 (DihedralGroup.r 0) :=
        dih_lapMatrix_mulVec_sr f.1 k
      exact hlhs.trans hrhs.symm
  have hcp3 : (L.mulVecLin.restrict hInv3).charpoly =
      (Polynomial.X - 1) * Polynomial.X * (Polynomial.X - Polynomial.C (2 * (n : ℝ))) := by
    rw [← hconj3, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, Matrix.charpoly,
      Matrix.det_fin_three]
    simp [M₃, Fin.isValue, map_ofNat]
    ring
  rw [hfactor1, hfactor12, hcp1, hcp2, hcp3, charpoly_zMul_lapMatrix_factor hn]
  have hpow : (Polynomial.X - (1 : ℝ[X])) ^ (n - 1) * (Polynomial.X - 1) =
      (Polynomial.X - 1) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    (Polynomial.X - 1) ^ (n - 1) *
        (LZ.mulVecLin.restrict zMul_lapMatrix_mem_rotZeroSumSubspace).charpoly *
        ((Polynomial.X - 1) * Polynomial.X * (Polynomial.X - Polynomial.C (2 * (n : ℝ)))) *
        (Polynomial.X - Polynomial.C (n : ℝ))
      = ((LZ.mulVecLin.restrict zMul_lapMatrix_mem_rotZeroSumSubspace).charpoly *
          (Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ)))) *
          ((Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - 1)) *
          (Polynomial.X - Polynomial.C (2 * (n : ℝ))) := by ring
    _ = ((LZ.mulVecLin.restrict zMul_lapMatrix_mem_rotZeroSumSubspace).charpoly *
          (Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ)))) *
          (Polynomial.X - 1) ^ n * (Polynomial.X - Polynomial.C (2 * (n : ℝ))) := by
        rw [hpow]

end LaplacianIdentity

/-! ### 3. Sorted Laplacian Eigenvalues of $\mathcal{G}_{D_{2n}}$ for Composite $n > 3$ -/

section SortedEigenvalues

private lemma multiset_ofFn_congr {m k : ℕ} (hm : m = k) (φ : Fin m → ℝ) :
    (List.ofFn φ : Multiset ℝ) =
      (List.ofFn (fun i : Fin k ↦ φ ⟨i.1, by omega⟩) : Multiset ℝ) := by
  subst hm
  rfl

private lemma multiset_ofFn_add {a b : ℕ} (φ : Fin (a + b) → ℝ) :
    (List.ofFn φ : Multiset ℝ) =
      (List.ofFn (fun i : Fin a ↦ φ ⟨i.1, by omega⟩) : Multiset ℝ) +
      (List.ofFn (fun j : Fin b ↦ φ ⟨a + j.1, by omega⟩) : Multiset ℝ) := by
  rw [List.ofFn_add, ← Multiset.coe_add]
  rfl

private lemma multiset_ofFn_one (φ : Fin 1 → ℝ) :
    (List.ofFn φ : Multiset ℝ) = {φ ⟨0, Nat.one_pos⟩} := by
  rw [List.ofFn_succ, List.ofFn_zero]
  rfl

private lemma finset_univ_val_eq_ofFn {m k : ℕ} (hcard : m = k) :
    (Finset.univ : Finset (Fin m)).val =
      (List.ofFn (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin m)) : Multiset (Fin m)) := by
  subst hcard
  refine (Finset.univ.nodup.ext ?_).mpr fun x ↦ ?_
  · rw [Multiset.coe_nodup, List.nodup_ofFn]
    exact fun _ _ h ↦ h
  · simp

private lemma list_ofFn_eq_of_antitone_perm {m : ℕ} {f g : Fin m → ℝ}
    (hf : Antitone f) (hg : Antitone g) (hperm : (List.ofFn f).Perm (List.ofFn g)) :
    f = g := by
  have hpf : (List.ofFn f).Pairwise (· ≥ ·) := List.pairwise_ofFn.mpr fun _ _ hij ↦ hf hij.le
  have hpg : (List.ofFn g).Pairwise (· ≥ ·) := List.pairwise_ofFn.mpr fun _ _ hij ↦ hg hij.le
  have hlist : List.ofFn f = List.ofFn g :=
    hperm.eq_of_pairwise (fun _ _ _ _ ha hb ↦ le_antisymm hb ha) hpf hpg
  ext k
  have hk := congrArg (fun l : List ℝ ↦ l[k.1]?) hlist
  simpa using hk

/-- **Section 2, Theorem 2.3 (`\label{theo2.5}`, Chattopadhyay & Panigrahi [2015])**: for any
non-prime `n > 3`, the `2 * n` non-increasing Laplacian eigenvalues `hHD.eigenvalues₀ k`
(`0 ≤ k < 2 * n`, corresponding to 1-based indices `1 ≤ i ≤ 2 * n`) of `dihedralPowerLapMatrix n ℝ`
are expressed in terms of the sorted eigenvalues `hHZ.eigenvalues₀` of `zmodPowerLapMatrix n ℝ` by:
- `k = 0` (`i = 1`): `2 * n`,
- `1 ≤ k ≤ φ(n)` (`2 ≤ i ≤ φ(n) + 1`): `hHZ.eigenvalues₀ ⟨k, _⟩ = n`,
- `φ(n) + 1 ≤ k < n - 1` (`φ(n) + 2 ≤ i ≤ n - 1`): `hHZ.eigenvalues₀ ⟨k, _⟩`,
- `n - 1 ≤ k < 2 * n - 1` (`n ≤ i ≤ 2 * n - 1`): `1`,
- `k = 2 * n - 1` (`i = 2 * n`): `0`. -/
theorem eigenvalues₀_dihedralPowerLapMatrix_of_not_prime {n : ℕ} (hn : 3 < n) (hnp : ¬ n.Prime) :
    let : NeZero n := ⟨by omega⟩
    let hHD := isHermitian_dihedralPowerLapMatrix n
    let hHZ := isHermitian_zmodPowerLapMatrix n
    (∀ k : Fin (Fintype.card (DihedralGroup n)),
      (k : ℕ) = 0 → hHD.eigenvalues₀ k = 2 * (n : ℝ)) ∧
    (∀ k : Fin (Fintype.card (DihedralGroup n)),
      1 ≤ (k : ℕ) → (k : ℕ) ≤ Nat.totient n →
        hHD.eigenvalues₀ k = (n : ℝ) ∧
        ∃ hkZ : (k : ℕ) < Fintype.card (Multiplicative (ZMod n)),
          hHZ.eigenvalues₀ ⟨k, hkZ⟩ = (n : ℝ)) ∧
    (∀ k : Fin (Fintype.card (DihedralGroup n)),
      Nat.totient n + 1 ≤ (k : ℕ) → (k : ℕ) < n - 1 →
        ∃ hkZ : (k : ℕ) < Fintype.card (Multiplicative (ZMod n)),
          hHD.eigenvalues₀ k = hHZ.eigenvalues₀ ⟨k, hkZ⟩) ∧
    (∀ k : Fin (Fintype.card (DihedralGroup n)),
      n - 1 ≤ (k : ℕ) → (k : ℕ) < 2 * n - 1 → hHD.eigenvalues₀ k = 1) ∧
    (∀ k : Fin (Fintype.card (DihedralGroup n)),
      (k : ℕ) = 2 * n - 1 → hHD.eigenvalues₀ k = 0) := by
  intro hn0 hHD hHZ
  have hn2 : 2 ≤ n := by omega
  have hcardD : Fintype.card (DihedralGroup n) = 2 * n := DihedralGroup.card
  have hcardZ : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  obtain ⟨hphi_lt, hZn_top, hZn_mid, hZn_last⟩ :=
    eigenvalues₀_zmodPowerLapMatrix_of_not_prime hn hnp
  let g : Fin (2 * n) → ℝ := fun k ↦
    if (k : ℕ) = 0 then 2 * (n : ℝ)
    else if hk : (k : ℕ) < n - 1 then hHZ.eigenvalues₀ ⟨k, by rw [hcardZ]; omega⟩
    else if (k : ℕ) < 2 * n - 1 then 1
    else 0
  have hg_anti : Antitone g := by
    intro a b hab
    dsimp only [g]
    have ha_lt : (a : ℕ) < 2 * n := a.2
    have hb_lt : (b : ℕ) < 2 * n := b.2
    have hab_nat : (a : ℕ) ≤ (b : ℕ) := hab
    by_cases ha0 : (a : ℕ) = 0
    · simp only [ha0, ↓reduceIte]
      by_cases hb0 : (b : ℕ) = 0
      · simp [hb0]
      · simp only [hb0, ↓reduceIte]
        split_ifs with hb1 hb2
        · have hle_n : hHZ.eigenvalues₀ ⟨b, by rw [hcardZ]; omega⟩ ≤ (n : ℝ) := by
            by_cases hb_phi : (b : ℕ) ≤ Nat.totient n
            · rw [hZn_top _ hb_phi]
            · have hb_ge : Nat.totient n + 1 ≤ (⟨b, by rw [hcardZ]; omega⟩ :
                  Fin (Fintype.card (Multiplicative (ZMod n)))).1 := by
                dsimp only; omega
              exact (hZn_mid _ hb_ge hb1).2
          have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        · have hn2_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
          linarith
        · positivity
    · simp only [ha0, ↓reduceIte]
      have hb0 : (b : ℕ) ≠ 0 := by omega
      simp only [hb0, ↓reduceIte]
      by_cases ha1 : (a : ℕ) < n - 1
      · simp only [ha1, ↓reduceDIte]
        by_cases hb1 : (b : ℕ) < n - 1
        · simp only [hb1, ↓reduceDIte]
          exact hHZ.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hab_nat)
        · simp only [hb1, ↓reduceDIte]
          have hge1 : 1 ≤ hHZ.eigenvalues₀ ⟨a, by rw [hcardZ]; omega⟩ := by
            by_cases ha_phi : (a : ℕ) ≤ Nat.totient n
            · rw [hZn_top _ ha_phi]
              have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
              linarith
            · have ha_ge : Nat.totient n + 1 ≤ (⟨a, by rw [hcardZ]; omega⟩ :
                  Fin (Fintype.card (Multiplicative (ZMod n)))).1 := by
                dsimp only; omega
              exact (hZn_mid _ ha_ge ha1).1
          split_ifs
          · exact hge1
          · linarith
      · have hb1 : ¬ (b : ℕ) < n - 1 := by omega
        simp only [ha1, hb1, ↓reduceDIte]
        by_cases ha2 : (a : ℕ) < 2 * n - 1
        · simp only [ha2, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · norm_num
        · have hb2 : ¬ (b : ℕ) < 2 * n - 1 := by omega
          simp only [ha2, hb2, ↓reduceIte, le_rfl]
  let f : Fin (2 * n) → ℝ := fun k ↦ hHD.eigenvalues₀ ⟨k, by rw [hcardD]; exact k.2⟩
  have hf_anti : Antitone f := fun a b hab ↦ hHD.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hab)
  have hpoly := charpoly_lapMatrix_dihedralPowerGraph_eq hn2
  dsimp only at hpoly
  have hne_lhs :
      (dihedralPowerLapMatrix n ℝ).charpoly * (Polynomial.X - Polynomial.C (n : ℝ)) ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hne_rhs1 : (zmodPowerLapMatrix n ℝ).charpoly * (Polynomial.X - 1) ^ n ≠ 0 :=
    mul_ne_zero (Matrix.charpoly_monic _).ne_zero ((Polynomial.monic_X_sub_C _).pow n).ne_zero
  have hne_rhs : (zmodPowerLapMatrix n ℝ).charpoly * (Polynomial.X - 1) ^ n *
      (Polynomial.X - Polynomial.C (2 * (n : ℝ))) ≠ 0 :=
    mul_ne_zero hne_rhs1 (Polynomial.X_sub_C_ne_zero _)
  have hX1 : (Polynomial.X - (1 : ℝ[X])).roots = {1} := by
    rw [← Polynomial.C_1, Polynomial.roots_X_sub_C]
  have hroots_eq := congrArg Polynomial.roots hpoly
  rw [Polynomial.roots_mul hne_lhs, Polynomial.roots_mul hne_rhs, Polynomial.roots_mul hne_rhs1,
    Polynomial.roots_pow, hX1, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hroots_eq
  have hroots_D : (dihedralPowerLapMatrix n ℝ).charpoly.roots = (List.ofFn f : Multiset ℝ) := by
    rw [hHD.roots_charpoly_eq_eigenvalues₀]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [finset_univ_val_eq_ofFn hcardD, Multiset.map_coe, List.map_ofFn]
    rfl
  have hroots_Z : (zmodPowerLapMatrix n ℝ).charpoly.roots =
      (List.ofFn (fun k : Fin n ↦ hHZ.eigenvalues₀ ⟨k.1, by rw [hcardZ]; exact k.2⟩) :
        Multiset ℝ) := by
    rw [hHZ.roots_charpoly_eq_eigenvalues₀]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
    rw [finset_univ_val_eq_ofFn hcardZ, Multiset.map_coe, List.map_ofFn]
    rfl
  have hmult_g : (List.ofFn g : Multiset ℝ) + {(n : ℝ)} =
      (List.ofFn (fun k : Fin n ↦ hHZ.eigenvalues₀ ⟨k.1, by rw [hcardZ]; exact k.2⟩) :
        Multiset ℝ) + n • {(1 : ℝ)} + {2 * (n : ℝ)} := by
    have hsplit_2n : (List.ofFn g : Multiset ℝ) =
        {g ⟨0, by omega⟩} +
          (List.ofFn (fun j : Fin (n - 2) ↦ g ⟨j.1 + 1, by omega⟩) : Multiset ℝ) +
          (List.ofFn (fun j : Fin n ↦ g ⟨j.1 + (n - 1), by omega⟩) : Multiset ℝ) +
          {g ⟨2 * n - 1, by omega⟩} := by
      rw [multiset_ofFn_congr (show 2 * n = ((1 + (n - 2)) + n) + 1 by omega) g,
        multiset_ofFn_add, multiset_ofFn_add, multiset_ofFn_add,
        multiset_ofFn_one, multiset_ofFn_one]
      have hmid_eq : (List.ofFn (fun j : Fin (n - 2) ↦ g ⟨1 + j.1, by omega⟩) : Multiset ℝ) =
          (List.ofFn (fun j : Fin (n - 2) ↦ g ⟨j.1 + 1, by omega⟩) : Multiset ℝ) :=
        congrArg (fun h : Fin (n - 2) → ℝ ↦ (List.ofFn h : Multiset ℝ))
          (funext fun j ↦ congrArg g (Fin.ext (by dsimp only; omega)))
      have hones_eq : (List.ofFn (fun j : Fin n ↦ g ⟨1 + (n - 2) + j.1, by omega⟩) : Multiset ℝ) =
          (List.ofFn (fun j : Fin n ↦ g ⟨j.1 + (n - 1), by omega⟩) : Multiset ℝ) :=
        congrArg (fun h : Fin n → ℝ ↦ (List.ofFn h : Multiset ℝ))
          (funext fun j ↦ congrArg g (Fin.ext (by dsimp only; omega)))
      have hlast_eq : g ⟨1 + (n - 2) + n + 0, by omega⟩ = g ⟨2 * n - 1, by omega⟩ :=
        congrArg g (Fin.ext (by dsimp only; omega))
      rw [hmid_eq, hones_eq, hlast_eq]
    have hg0 : g ⟨0, by omega⟩ = 2 * (n : ℝ) := by simp [g]
    have hglast : g ⟨2 * n - 1, by omega⟩ = 0 := by
      simp only [g, show 2 * n - 1 ≠ 0 by omega, ↓reduceIte,
        show ¬ (2 * n - 1 < n - 1) by omega, ↓reduceDIte,
        show ¬ (2 * n - 1 < 2 * n - 1) by omega]
    have hgones : (List.ofFn (fun j : Fin n ↦ g ⟨j.1 + (n - 1), by omega⟩) : Multiset ℝ) =
        n • {(1 : ℝ)} := by
      have heq : (fun j : Fin n ↦ g ⟨j.1 + (n - 1), by omega⟩) = fun _ ↦ (1 : ℝ) := by
        ext j
        have hj1 : j.1 + (n - 1) ≠ 0 := by omega
        have hj2 : ¬ (j.1 + (n - 1) < n - 1) := by omega
        have hj3 : j.1 + (n - 1) < 2 * n - 1 := by have := j.2; omega
        simp only [g, hj1, ↓reduceIte, hj2, ↓reduceDIte, hj3]
      rw [heq, List.ofFn_const, Multiset.coe_replicate, Multiset.nsmul_singleton]
    have hsplit_Z :
        (List.ofFn (fun k : Fin n ↦ hHZ.eigenvalues₀ ⟨k.1, by rw [hcardZ]; exact k.2⟩) :
          Multiset ℝ) =
        {hHZ.eigenvalues₀ ⟨0, by rw [hcardZ]; omega⟩} +
          (List.ofFn (fun j : Fin (n - 2) ↦ g ⟨j.1 + 1, by omega⟩) : Multiset ℝ) +
          {hHZ.eigenvalues₀ ⟨n - 1, by rw [hcardZ]; omega⟩} := by
      rw [multiset_ofFn_congr (show n = (1 + (n - 2)) + 1 by omega),
        multiset_ofFn_add, multiset_ofFn_add, multiset_ofFn_one, multiset_ofFn_one]
      have hmidZ :
          (List.ofFn (fun j : Fin (n - 2) ↦
            hHZ.eigenvalues₀ ⟨1 + j.1, by rw [hcardZ]; omega⟩) : Multiset ℝ) =
          (List.ofFn (fun j : Fin (n - 2) ↦ g ⟨j.1 + 1, by omega⟩) : Multiset ℝ) := by
        refine congrArg (fun h : Fin (n - 2) → ℝ ↦ (List.ofFn h : Multiset ℝ)) (funext fun j ↦ ?_)
        have hj1 : j.1 + 1 ≠ 0 := by omega
        have hj2 : j.1 + 1 < n - 1 := by have := j.2; omega
        simp only [g, hj1, ↓reduceIte, hj2, ↓reduceDIte]
        exact congrArg hHZ.eigenvalues₀ (Fin.ext (by dsimp only; omega))
      have hlastZ :
          hHZ.eigenvalues₀ ⟨1 + (n - 2) + 0, by rw [hcardZ]; omega⟩ =
          hHZ.eigenvalues₀ ⟨n - 1, by rw [hcardZ]; omega⟩ :=
        congrArg hHZ.eigenvalues₀ (Fin.ext (by dsimp only; omega))
      rw [hmidZ, hlastZ]
    have hZ0 : hHZ.eigenvalues₀ ⟨0, by rw [hcardZ]; omega⟩ = (n : ℝ) :=
      hZn_top ⟨0, by rw [hcardZ]; omega⟩ (Nat.zero_le _)
    have hZlast : hHZ.eigenvalues₀ ⟨n - 1, by rw [hcardZ]; omega⟩ = 0 :=
      hZn_last ⟨n - 1, by rw [hcardZ]; omega⟩ rfl
    rw [hsplit_2n, hg0, hglast, hgones, hsplit_Z, hZ0, hZlast]
    ac_rfl
  rw [hroots_D, hroots_Z] at hroots_eq
  have hmult_fg : (List.ofFn f : Multiset ℝ) = (List.ofFn g : Multiset ℝ) :=
    add_right_cancel (hroots_eq.trans hmult_g.symm)
  have hfg : f = g :=
    list_ofFn_eq_of_antitone_perm hf_anti hg_anti (Multiset.coe_eq_coe.mp hmult_fg)
  have hD_eq : ∀ k : Fin (Fintype.card (DihedralGroup n)),
      hHD.eigenvalues₀ k = g ⟨k.1, by rw [← hcardD]; exact k.2⟩ := fun k ↦ by
    have hk := congrFun hfg ⟨k.1, by rw [← hcardD]; exact k.2⟩
    simpa [f] using hk
  refine ⟨fun k hk0 ↦ ?_, fun k hk1 hkphi ↦ ?_, fun k hkphi hkn1 ↦ ?_,
    fun k hkn1 hk2n1 ↦ ?_, fun k hk2n1 ↦ ?_⟩
  · rw [hD_eq k]; simp [g, hk0]
  · have hkZ : (k : ℕ) < Fintype.card (Multiplicative (ZMod n)) := by rw [hcardZ]; omega
    have hZval : hHZ.eigenvalues₀ ⟨k, hkZ⟩ = (n : ℝ) := hZn_top ⟨k, hkZ⟩ hkphi
    refine ⟨?_, hkZ, hZval⟩
    rw [hD_eq k]
    simp [g, show (k : ℕ) ≠ 0 by omega, show (k : ℕ) < n - 1 by omega, hZval]
  · have hkZ : (k : ℕ) < Fintype.card (Multiplicative (ZMod n)) := by rw [hcardZ]; omega
    refine ⟨hkZ, ?_⟩
    rw [hD_eq k]
    simp [g, show (k : ℕ) ≠ 0 by omega, hkn1]
  · rw [hD_eq k]
    simp [g, show (k : ℕ) ≠ 0 by omega, show ¬ ((k : ℕ) < n - 1) by omega, hk2n1]
  · rw [hD_eq k]
    simp [g, show (k : ℕ) ≠ 0 by omega, show ¬ ((k : ℕ) < n - 1) by omega,
      show ¬ ((k : ℕ) < 2 * n - 1) by omega]

end SortedEigenvalues

end Papers.arxiv_2502_19914
