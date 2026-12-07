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

import PaperLib.Combinatorics.WeightedSpectrum.Equitable
import Mathlib.Data.Nat.Totient

/-!
# Laplacian Invariant Subspaces and Spectral Structure of $\mathcal{G}_{\mathbb{Z}_n}$

This module analyzes the invariant subspaces and Laplacian spectrum of `zmodPowerGraph n`
(`Group.powerGraph (Multiplicative (ZMod n))`) used in the Laplacian eigenvalue characterization
for dihedral power graphs (Section 2, `\label{theo2.5}` of
`main.tex`):

1. **Invariant-subspace factorization (`charpoly_zMul_lapMatrix_factor`)**:
   Decomposes `Multiplicative (ZMod n) → ℝ` into `rotZeroSumSubspace n` and `rotTwoDimSubspace n`,
   showing `(zmodPowerLapMatrix n ℝ).charpoly` factors as the restriction on `rotZeroSumSubspace n`
   times `X * (X - n)` for all `2 ≤ n`.
2. **Eigenvalue bounds and universal-vertex multiplicity**:
   Proves that all Laplacian eigenvalues of `zmodPowerLapMatrix n ℝ` lie in `[0, n]`, that `0` has
   multiplicity `1`, that every nonzero eigenvalue is at least `1`, and that for non-prime `n > 3`
   the eigenvalue `n` has multiplicity at least `φ(n) + 1`, yielding the decreasing eigenvalue
   ordering `eigenvalues₀_zmodPowerLapMatrix_of_not_prime`.

## Source correspondence

Supports Section 2 (`\label{theo2.5}`, Chattopadhyay & Panigrahi [2015]) of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2502_19914

/-! ### 1. Invariant Subspaces for `zmodPowerLapMatrix n ℝ` -/

section InvariantSubspaces

private abbrev ZMul (n : ℕ) := Multiplicative (ZMod n)

/-- The codimension-2 subspace of vectors `g : Multiplicative (ZMod n) → ℝ` vanishing at `1` and
having zero sum over all non-identity elements. -/
def rotZeroSumSubspace (n : ℕ) [NeZero n] : Submodule ℝ (Multiplicative (ZMod n) → ℝ) where
  carrier := {g | g 1 = 0 ∧ ∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j) = 0}
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    refine ⟨?_, ?_⟩
    · dsimp only [Pi.add_apply]; rw [hg₁.1, hg₂.1, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hg₁.2, hg₂.2, add_zero]
  zero_mem' := ⟨rfl, by simp⟩
  smul_mem' r g hg := by
    refine ⟨?_, ?_⟩
    · dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hg.1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hg.2, mul_zero]

/-- Membership characterization for `rotZeroSumSubspace`. -/
@[simp]
theorem mem_rotZeroSumSubspace_iff (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n) → ℝ) :
    g ∈ rotZeroSumSubspace n ↔
      g 1 = 0 ∧ ∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j) = 0 := by
  unfold rotZeroSumSubspace; exact Iff.rfl

/-- The 2-dimensional subspace of vectors `g : Multiplicative (ZMod n) → ℝ` constant on all
non-identity elements. -/
def rotTwoDimSubspace (n : ℕ) : Submodule ℝ (Multiplicative (ZMod n) → ℝ) where
  carrier := {g | ∀ i j : ZMod n, i ≠ 0 → j ≠ 0 →
    g (Multiplicative.ofAdd i) = g (Multiplicative.ofAdd j)}
  add_mem' {g₁ g₂} hg₁ hg₂ i j hi hj := by
    dsimp only [Pi.add_apply]
    rw [hg₁ i j hi hj, hg₂ i j hi hj]
  zero_mem' _ _ _ _ := rfl
  smul_mem' r g hg i j hi hj := by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [hg i j hi hj]

/-- Membership characterization for `rotTwoDimSubspace`. -/
@[simp]
theorem mem_rotTwoDimSubspace_iff (n : ℕ) (g : Multiplicative (ZMod n) → ℝ) :
    g ∈ rotTwoDimSubspace n ↔
      ∀ i j : ZMod n, i ≠ 0 → j ≠ 0 →
        g (Multiplicative.ofAdd i) = g (Multiplicative.ofAdd j) := by
  unfold rotTwoDimSubspace; exact Iff.rfl

/-- Sum of a constant over nonzero elements of `ZMod n`. -/
theorem sum_zmod_ne_zero_const {n : ℕ} [NeZero n] (c : ℝ) :
    ∑ j : ZMod n with j ≠ 0, c = ((n : ℝ) - 1) * c := by
  have hfilt : (Finset.univ.filter fun j : ZMod n ↦ j ≠ 0) = Finset.univ.erase (0 : ZMod n) := by
    ext j
    simp
  rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]

/-- Splitting a sum over `ZMod n` into `0` and nonzero elements. -/
theorem sum_zmod_eq_zero_add_ne_zero {n : ℕ} [NeZero n] (f : ZMod n → ℝ) :
    ∑ j : ZMod n, f j = f 0 + ∑ j : ZMod n with j ≠ 0, f j := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod n))
  have hfilt : Finset.univ.erase (0 : ZMod n) = Finset.univ.filter fun j : ZMod n ↦ j ≠ 0 := by
    ext j
    simp
  rw [← hfilt, h]

private lemma zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h0
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)
  have hle : n ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- `rotZeroSumSubspace n` and `rotTwoDimSubspace n` are complementary submodules for `2 ≤ n`. -/
theorem isCompl_rotSubspaces {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsCompl (rotZeroSumSubspace n) (rotTwoDimSubspace n) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  constructor
  · rw [Submodule.disjoint_def]
    intro g hg₀ hg₁
    rw [mem_rotZeroSumSubspace_iff] at hg₀
    rw [mem_rotTwoDimSubspace_iff] at hg₁
    ext x
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    by_cases hi : i = 0
    · subst hi
      exact hg₀.1
    · have hsum : ∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j) =
          ((n : ℝ) - 1) * g (Multiplicative.ofAdd i) := by
        rw [← sum_zmod_ne_zero_const]
        exact Finset.sum_congr rfl fun j hj ↦ hg₁ j i (Finset.mem_filter.mp hj).2 hi
      have hmul : ((n : ℝ) - 1) * g (Multiplicative.ofAdd i) = 0 := by rw [← hsum, hg₀.2]
      exact (mul_eq_zero.mp hmul).resolve_left hn1
  · rw [codisjoint_iff, eq_top_iff]
    intro g _
    let b : ℝ := (∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j)) / ((n : ℝ) - 1)
    let g₁ : ZMul n → ℝ := fun x ↦ if x = 1 then g 1 else b
    let g₀ : ZMul n → ℝ := g - g₁
    have hg₁ : g₁ ∈ rotTwoDimSubspace n := by
      rw [mem_rotTwoDimSubspace_iff]
      intro i j hi hj
      simp [g₁, hi, hj]
    have hg₀ : g₀ ∈ rotZeroSumSubspace n := by
      rw [mem_rotZeroSumSubspace_iff]
      refine ⟨by simp [g₀, g₁], ?_⟩
      simp only [g₀, Pi.sub_apply, Finset.sum_sub_distrib]
      have hsum_g₁ : ∑ j : ZMod n with j ≠ 0, g₁ (Multiplicative.ofAdd j) =
          ∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j) := by
        have hcongr : ∑ j : ZMod n with j ≠ 0, g₁ (Multiplicative.ofAdd j) =
            ∑ j : ZMod n with j ≠ 0, b :=
          Finset.sum_congr rfl fun j hj ↦ by simp [g₁, (Finset.mem_filter.mp hj).2]
        rw [hcongr, sum_zmod_ne_zero_const, mul_div_cancel₀ _ hn1]
      rw [hsum_g₁, sub_self]
    have hsplit : g = g₀ + g₁ := by simp [g₀]
    rw [hsplit]
    exact Submodule.add_mem_sup hg₀ hg₁

/-- Value of `(zmodPowerLapMatrix n ℝ *ᵥ g) 1`. -/
theorem zMul_lapMatrix_mulVec_one {n : ℕ} [NeZero n]
    {_inst : DecidableRel (zmodPowerGraph n).Adj} (g : Multiplicative (ZMod n) → ℝ) :
    ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) 1 =
      ((n : ℝ) - 1) * g 1 - ∑ j : ZMod n with j ≠ 0, g (Multiplicative.ofAdd j) := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have hnb : (zmodPowerGraph n).neighborFinset (1 : ZMul n) =
      Finset.univ.erase (1 : ZMul n) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset,
      zmodPowerGraph_adj, Group.powerGraph_adj_one_left]
  have hsum_univ : ∑ x : ZMul n, (g 1 - g x) =
      ∑ u ∈ Finset.univ.erase 1, (g 1 - g u) + (g 1 - g 1) :=
    (Finset.sum_erase_add Finset.univ (fun x : ZMul n ↦ g 1 - g x)
      (Finset.mem_univ (1 : ZMul n))).symm
  rw [sub_self, add_zero] at hsum_univ
  rw [hnb, ← hsum_univ, ← (Multiplicative.ofAdd : ZMod n ≃ ZMul n).sum_comp,
    sum_zmod_eq_zero_add_ne_zero, ofAdd_zero, sub_self, zero_add, Finset.sum_sub_distrib,
    sum_zmod_ne_zero_const]

/-- Action of `(zmodPowerGraph n).lapMatrix ℝ` at nonzero elements on functions constant away from
the identity. -/
theorem zMul_lapMatrix_mulVec_of_const_ne_zero {n : ℕ} [NeZero n]
    {_inst : DecidableRel (zmodPowerGraph n).Adj} {g : Multiplicative (ZMod n) → ℝ}
    (hg : ∀ i j : ZMod n, i ≠ 0 → j ≠ 0 →
      g (Multiplicative.ofAdd i) = g (Multiplicative.ofAdd j))
    {i : ZMod n} (hi : i ≠ 0) :
    ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) (Multiplicative.ofAdd i) =
      g (Multiplicative.ofAdd i) - g 1 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have h1mem : (1 : ZMul n) ∈ (zmodPowerGraph n).neighborFinset (Multiplicative.ofAdd i) := by
    rw [SimpleGraph.mem_neighborFinset, zmodPowerGraph_adj, Group.powerGraph_adj_one_right]
    simpa using hi
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hrest :
      ∑ u ∈ ((zmodPowerGraph n).neighborFinset (Multiplicative.ofAdd i)).erase 1,
        (g (Multiplicative.ofAdd i) - g u) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective u
    have hj : j ≠ 0 := by
      have hne1 := (Finset.mem_erase.mp hu).1
      simpa using hne1
    rw [hg i j hi hj, sub_self]
  rw [hrest, add_zero]

private lemma sum_zMul_lapMatrix_mulVec_eq_zero {n : ℕ} [NeZero n]
    [DecidableRel (zmodPowerGraph n).Adj] (g : ZMul n → ℝ) :
    ∑ x : ZMul n, ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) x = 0 := by
  have hsymm : ∀ x y : ZMul n,
      (zmodPowerGraph n).lapMatrix ℝ x y = (zmodPowerGraph n).lapMatrix ℝ y x :=
    fun x y ↦ ((zmodPowerGraph n).isSymm_lapMatrix ℝ).apply y x
  have hcol : ∀ y : ZMul n, ∑ x : ZMul n, (zmodPowerGraph n).lapMatrix ℝ x y = 0 := fun y ↦ by
    have hrow := congrFun ((zmodPowerGraph n).lapMatrix_mulVec_one_eq_zero ℝ) y
    simpa [Matrix.mulVec, dotProduct, hsymm] using hrow
  calc
    ∑ x : ZMul n, ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) x
      = ∑ x : ZMul n, ∑ y : ZMul n, (zmodPowerGraph n).lapMatrix ℝ x y * g y := rfl
    _ = ∑ y : ZMul n, (∑ x : ZMul n, (zmodPowerGraph n).lapMatrix ℝ x y) * g y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_mul]
    _ = 0 := by simp [hcol]

/-- `rotZeroSumSubspace n` is invariant under `zmodPowerLapMatrix n ℝ`. -/
theorem zMul_lapMatrix_mem_rotZeroSumSubspace {n : ℕ} [NeZero n]
    {_inst : DecidableRel (zmodPowerGraph n).Adj} :
    ∀ g ∈ rotZeroSumSubspace n, ((zmodPowerGraph n).lapMatrix ℝ).mulVecLin g ∈
      rotZeroSumSubspace n := by
  intro g hg
  rw [mem_rotZeroSumSubspace_iff] at hg ⊢
  have h1 : ((zmodPowerGraph n).lapMatrix ℝ *ᵥ g) 1 = 0 := by
    rw [zMul_lapMatrix_mulVec_one, hg.1, hg.2]
    ring
  have htot := sum_zMul_lapMatrix_mulVec_eq_zero g
  rw [← (Multiplicative.ofAdd : ZMod n ≃ ZMul n).sum_comp, sum_zmod_eq_zero_add_ne_zero,
    ofAdd_zero] at htot
  refine ⟨h1, ?_⟩
  simp only [Matrix.mulVecLin_apply]
  linarith

/-- `rotTwoDimSubspace n` is invariant under `zmodPowerLapMatrix n ℝ`. -/
theorem zMul_lapMatrix_mem_rotTwoDimSubspace {n : ℕ} [NeZero n]
    {_inst : DecidableRel (zmodPowerGraph n).Adj} :
    ∀ g ∈ rotTwoDimSubspace n, ((zmodPowerGraph n).lapMatrix ℝ).mulVecLin g ∈
      rotTwoDimSubspace n := by
  intro g hg
  rw [mem_rotTwoDimSubspace_iff] at hg ⊢
  intro i j hi hj
  simp only [Matrix.mulVecLin_apply]
  rw [zMul_lapMatrix_mulVec_of_const_ne_zero hg hi, zMul_lapMatrix_mulVec_of_const_ne_zero hg hj,
    hg i j hi hj]

private def rotTwoDimEquiv (n : ℕ) (hn : 2 ≤ n) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] rotTwoDimSubspace n where
  toFun v := ⟨fun x ↦ if x = 1 then v 0 else v 1,
    (mem_rotTwoDimSubspace_iff n _).mpr fun i j hi hj ↦ by simp [hi, hj]⟩
  invFun g := ![g.1 1, g.1 (Multiplicative.ofAdd (1 : ZMod n))]
  map_add' v₁ v₂ := by
    apply Subtype.ext; funext x
    dsimp only [Submodule.coe_add, Pi.add_apply]
    by_cases hx : x = 1 <;> simp [hx]
  map_smul' r v := by
    apply Subtype.ext; funext x
    dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x = 1 <;> simp [hx]
  left_inv v := by
    have hone := zmod_one_ne_zero hn
    ext k
    fin_cases k <;> simp [hone]
  right_inv g := by
    have hone := zmod_one_ne_zero hn
    apply Subtype.ext; funext x
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    by_cases hi : i = 0
    · subst hi; simp
    · simp only [ofAdd_eq_one, hi, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (mem_rotTwoDimSubspace_iff n g.1).mp g.2 1 i hone hi

/-- Characteristic polynomial factorization of `(zmodPowerGraph n).lapMatrix ℝ` over
`rotZeroSumSubspace n` and `rotTwoDimSubspace n` (`2 ≤ n`). -/
theorem charpoly_zMul_lapMatrix_factor {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {_inst : DecidableRel (zmodPowerGraph n).Adj} :
    ((zmodPowerGraph n).lapMatrix ℝ).charpoly =
      (((zmodPowerGraph n).lapMatrix ℝ).mulVecLin.restrict
        (zMul_lapMatrix_mem_rotZeroSumSubspace (n := n))).charpoly *
      (Polynomial.X * (Polynomial.X - Polynomial.C (n : ℝ))) := by
  let L := (zmodPowerGraph n).lapMatrix ℝ
  rw [← Matrix.charpoly_mulVecLin L,
    LinearMap.charpoly_eq_mul_of_isCompl_invariant L.mulVecLin (isCompl_rotSubspaces hn)
      zMul_lapMatrix_mem_rotZeroSumSubspace zMul_lapMatrix_mem_rotTwoDimSubspace]
  congr 1
  have hone := zmod_one_ne_zero hn
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(n : ℝ) - 1, -((n : ℝ) - 1); -1, 1]
  have hM00 : M₂ 0 0 = (n : ℝ) - 1 := rfl
  have hM01 : M₂ 0 1 = -((n : ℝ) - 1) := rfl
  have hM10 : M₂ 1 0 = -1 := rfl
  have hM11 : M₂ 1 1 = 1 := rfl
  have hconj : (rotTwoDimEquiv n hn).conj M₂.mulVecLin =
      L.mulVecLin.restrict zMul_lapMatrix_mem_rotTwoDimSubspace := by
    apply LinearMap.ext; intro g
    apply Subtype.ext; funext x
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.restrict_apply, Matrix.mulVecLin_apply]
    have hg := (mem_rotTwoDimSubspace_iff n g.1).mp g.2
    by_cases hi : i = 0
    · subst hi
      have hlhs : ((rotTwoDimEquiv n hn) (M₂ *ᵥ (rotTwoDimEquiv n hn).symm g)).1 1 =
          ((n : ℝ) - 1) * g.1 1 - ((n : ℝ) - 1) * g.1 (Multiplicative.ofAdd (1 : ZMod n)) := by
        simp only [rotTwoDimEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.coe_symm_mk, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hM00, hM01]
        ring
      have hrhs : (L *ᵥ g.1) 1 =
          ((n : ℝ) - 1) * g.1 1 - ((n : ℝ) - 1) * g.1 (Multiplicative.ofAdd (1 : ZMod n)) := by
        rw [zMul_lapMatrix_mulVec_one]
        have hsum : ∑ j : ZMod n with j ≠ 0, g.1 (Multiplicative.ofAdd j) =
            ((n : ℝ) - 1) * g.1 (Multiplicative.ofAdd (1 : ZMod n)) := by
          rw [← sum_zmod_ne_zero_const]
          exact Finset.sum_congr rfl fun j hj ↦ hg j 1 (Finset.mem_filter.mp hj).2 hone
        rw [hsum]
      exact hlhs.trans hrhs.symm
    · have hlhs : ((rotTwoDimEquiv n hn)
          (M₂ *ᵥ (rotTwoDimEquiv n hn).symm g)).1 (Multiplicative.ofAdd i) =
          g.1 (Multiplicative.ofAdd i) - g.1 1 := by
        simp only [rotTwoDimEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.coe_symm_mk, ofAdd_eq_one, hi, ↓reduceIte, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hM10, hM11, hg 1 i hone hi]
        ring
      have hrhs : (L *ᵥ g.1) (Multiplicative.ofAdd i) =
          g.1 (Multiplicative.ofAdd i) - g.1 1 :=
        zMul_lapMatrix_mulVec_of_const_ne_zero hg hi
      exact hlhs.trans hrhs.symm
  rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin, Matrix.charpoly,
    Matrix.det_fin_two]
  simp [M₂, Fin.isValue]
  ring

end InvariantSubspaces

/-! ### 2. Eigenvalue Bounds and Universal-Vertex Multiplicity for $\mathcal{G}_{\mathbb{Z}_n}$ -/

section ZModSpectrum

/-- `zmodPowerLapMatrix n ℝ` is symmetric. -/
theorem isSymm_zmodPowerLapMatrix (n : ℕ) [NeZero n] :
    (zmodPowerLapMatrix n ℝ).IsSymm := by
  classical
  rw [zmodPowerLapMatrix_def]
  exact (zmodPowerGraph n).isSymm_lapMatrix ℝ

/-- `zmodPowerLapMatrix n ℝ` is Hermitian. -/
theorem isHermitian_zmodPowerLapMatrix (n : ℕ) [NeZero n] :
    (zmodPowerLapMatrix n ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_zmodPowerLapMatrix n)

private lemma dotProduct_self_pos_of_ne_zero {α : Type*} [Fintype α] {v : α → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hnonneg : ∀ j : α, 0 ≤ v j * v j := fun j ↦ mul_self_nonneg (v j)
  have hpos : 0 < v i * v i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i))

private lemma zMul_lapMatrix_eigenvalue_bounds {n : ℕ} [NeZero n]
    [DecidableRel (zmodPowerGraph n).Adj] {μ : ℝ} {v : ZMul n → ℝ} (hv : v ≠ 0)
    (heig : (zmodPowerGraph n).lapMatrix ℝ *ᵥ v = μ • v) :
    0 ≤ μ ∧ μ ≤ (n : ℝ) ∧ (μ ≠ 0 → 1 ≤ μ) := by
  have hvv : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hquad_eq : v ⬝ᵥ ((zmodPowerGraph n).lapMatrix ℝ *ᵥ v) = μ * (v ⬝ᵥ v) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hquad_sum : v ⬝ᵥ ((zmodPowerGraph n).lapMatrix ℝ *ᵥ v) =
      (∑ x : ZMul n, ∑ y : ZMul n,
        if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) / 2 := by
    have hL := (zmodPowerGraph n).lapMatrix_toLinearMap₂' ℝ v
    rwa [Matrix.toLinearMap₂'_apply'] at hL
  have hnonneg : 0 ≤ μ := by
    have h0 : 0 ≤ v ⬝ᵥ ((zmodPowerGraph n).lapMatrix ℝ *ᵥ v) := by
      rw [hquad_sum]
      positivity
    rw [hquad_eq] at h0
    exact nonneg_of_mul_nonneg_left h0 hvv
  have hle_n : μ ≤ (n : ℝ) := by
    have hsum_le :
        (∑ x : ZMul n, ∑ y : ZMul n,
          if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) ≤
        ∑ x : ZMul n, ∑ y : ZMul n, (v x - v y) ^ 2 := by
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    have hfull :
        (∑ x : ZMul n, ∑ y : ZMul n, (v x - v y) ^ 2) / 2 =
          (n : ℝ) * (v ⬝ᵥ v) - (∑ x : ZMul n, v x) ^ 2 := by
      have hcard : (Fintype.card (ZMul n) : ℝ) = (n : ℝ) := by
        rw [Fintype.card_multiplicative, ZMod.card]
      have hexp : ∑ x : ZMul n, ∑ y : ZMul n, (v x - v y) ^ 2 =
          ∑ x : ZMul n, ∑ y : ZMul n, (v x ^ 2 - 2 * (v x * v y) + v y ^ 2) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hcard]
      have hsq : v ⬝ᵥ v = ∑ x : ZMul n, v x ^ 2 := by
        simp only [dotProduct, sq]
      rw [hsq]
      ring
    have hbound : μ * (v ⬝ᵥ v) ≤ (n : ℝ) * (v ⬝ᵥ v) := by
      rw [← hquad_eq, hquad_sum]
      calc (∑ x : ZMul n, ∑ y : ZMul n,
              if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) / 2
          ≤ (∑ x : ZMul n, ∑ y : ZMul n, (v x - v y) ^ 2) / 2 := by linarith
        _ = (n : ℝ) * (v ⬝ᵥ v) - (∑ x : ZMul n, v x) ^ 2 := hfull
        _ ≤ (n : ℝ) * (v ⬝ᵥ v) := sub_le_self _ (sq_nonneg _)
    exact le_of_mul_le_mul_right hbound hvv
  refine ⟨hnonneg, hle_n, fun hne ↦ ?_⟩
  have hsum_zero : ∑ x : ZMul n, v x = 0 := by
    have h1 : (1 : ZMul n → ℝ) ⬝ᵥ ((zmodPowerGraph n).lapMatrix ℝ *ᵥ v) = 0 := by
      rw [((zmodPowerGraph n).isSymm_lapMatrix ℝ).dotProduct_mulVec_comm,
        SimpleGraph.lapMatrix_mulVec_one_eq_zero, dotProduct_zero]
    rw [heig, dotProduct_smul, smul_eq_mul] at h1
    have hdot1 : (1 : ZMul n → ℝ) ⬝ᵥ v = 0 := (mul_eq_zero.mp h1).resolve_left hne
    simpa [dotProduct] using hdot1
  have hge_edge :
      2 * ∑ y : ZMul n, (v 1 - v y) ^ 2 ≤
        ∑ x : ZMul n, ∑ y : ZMul n,
          if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0 := by
    have hsplit_x :
        ∑ x : ZMul n, ∑ y : ZMul n,
          (if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) =
        (∑ y : ZMul n, if (zmodPowerGraph n).Adj 1 y then (v 1 - v y) ^ 2 else 0) +
        ∑ x ∈ Finset.univ.erase (1 : ZMul n), ∑ y : ZMul n,
          (if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMul n))).symm
    have hrow1 :
        ∑ y : ZMul n, (if (zmodPowerGraph n).Adj 1 y then (v 1 - v y) ^ 2 else 0) =
          ∑ y : ZMul n, (v 1 - v y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y = 1
      · subst hy; simp
      · have hadj : (zmodPowerGraph n).Adj 1 y := by
          rw [zmodPowerGraph_adj, Group.powerGraph_adj_one_left]; exact hy
        simp only [hadj, ↓reduceIte]
    have hcol1 :
        ∑ y : ZMul n, (v 1 - v y) ^ 2 ≤
          ∑ x ∈ Finset.univ.erase (1 : ZMul n), ∑ y : ZMul n,
            (if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) := by
      have hsingle : ∀ x ∈ Finset.univ.erase (1 : ZMul n),
          (v 1 - v x) ^ 2 ≤
            ∑ y : ZMul n, (if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) := by
        intro x hx
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have hadj : (zmodPowerGraph n).Adj x 1 := by
          rw [zmodPowerGraph_adj, Group.powerGraph_adj_one_right]; exact hx1
        calc (v 1 - v x) ^ 2 = (v x - v 1) ^ 2 := by ring
          _ = (if (zmodPowerGraph n).Adj x 1 then (v x - v 1) ^ 2 else 0) := by
            simp only [hadj, ↓reduceIte]
          _ ≤ ∑ y : ZMul n, (if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0) :=
            Finset.single_le_sum
              (f := fun y : ZMul n ↦ if (zmodPowerGraph n).Adj x y then (v x - v y) ^ 2 else 0)
              (fun y _ ↦ by split_ifs <;> positivity) (Finset.mem_univ 1)
      have hsum_er := Finset.sum_le_sum hsingle
      have hadd : (∑ y : ZMul n, (v 1 - v y) ^ 2) =
          ∑ x ∈ Finset.univ.erase (1 : ZMul n), (v 1 - v x) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun x : ZMul n ↦ (v 1 - v x) ^ 2)
          (Finset.mem_univ 1), sub_self, zero_pow two_ne_zero, zero_add]
      rw [hadd]
      exact hsum_er
    linarith
  have hstar_id : ∑ y : ZMul n, (v 1 - v y) ^ 2 = (n : ℝ) * v 1 ^ 2 + (v ⬝ᵥ v) := by
    have hcard : (Fintype.card (ZMul n) : ℝ) = (n : ℝ) := by
      rw [Fintype.card_multiplicative, ZMod.card]
    have hexp : ∑ y : ZMul n, (v 1 - v y) ^ 2 =
        ∑ y : ZMul n, (v 1 ^ 2 - 2 * v 1 * v y + v y * v y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, ← Finset.mul_sum, hsum_zero]
    simp only [dotProduct]
    ring
  have hge_vv : v ⬝ᵥ v ≤ μ * (v ⬝ᵥ v) := by
    rw [← hquad_eq, hquad_sum]
    have hnonneg_v1 : 0 ≤ (n : ℝ) * v 1 ^ 2 := by positivity
    linarith
  exact le_of_mul_le_mul_right (by simpa using hge_vv) hvv

/-- Every eigenvalue of `zmodPowerLapMatrix n ℝ` lies in `[0, n]`, and every nonzero eigenvalue is
at least `1`. -/
theorem mem_roots_charpoly_zmodPowerLapMatrix_bounds {n : ℕ} [NeZero n] {μ : ℝ}
    (hμ : μ ∈ (zmodPowerLapMatrix n ℝ).charpoly.roots) :
    0 ≤ μ ∧ μ ≤ (n : ℝ) ∧ (μ ≠ 0 → 1 ≤ μ) := by
  classical
  have hH := isHermitian_zmodPowerLapMatrix n
  rw [hH.roots_charpoly_eq_eigenvalues] at hμ
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    RCLike.ofReal_real_eq_id, Function.id_comp] at hμ
  obtain ⟨j, rfl⟩ := hμ
  have hv : (⇑(hH.eigenvectorBasis j) : ZMul n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j)
  have heig : (zmodPowerGraph n).lapMatrix ℝ *ᵥ ⇑(hH.eigenvectorBasis j) =
      hH.eigenvalues j • ⇑(hH.eigenvectorBasis j) :=
    (congrArg (fun M ↦ M *ᵥ ⇑(hH.eigenvectorBasis j)) (zmodPowerLapMatrix_def n ℝ).symm).trans
      (hH.mulVec_eigenvectorBasis j)
  exact zMul_lapMatrix_eigenvalue_bounds hv heig

/-- The eigenvalue `0` has multiplicity `1` in `(zmodPowerLapMatrix n ℝ).charpoly`. -/
theorem count_zero_roots_zmodPowerLapMatrix (n : ℕ) [NeZero n] :
    (zmodPowerLapMatrix n ℝ).charpoly.roots.count 0 = 1 := by
  classical
  have hH := isHermitian_zmodPowerLapMatrix n
  rw [hH.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp]
  have hconn : (zmodPowerGraph n).Connected := by
    rw [zmodPowerGraph_def]
    exact Group.connected_powerGraph (ZMul n)
  have hcard_pos : 0 < (Finset.univ.filter fun j : ZMul n ↦ hH.eigenvalues j = 0).card := by
    rw [Finset.card_pos]
    have hmem : (0 : ℝ) ∈ (zmodPowerLapMatrix n ℝ).charpoly.roots := by
      rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot,
        ← Polynomial.coeff_zero_eq_eval_zero]
      have hdet0 : (zmodPowerLapMatrix n ℝ).det = 0 := by
        rw [zmodPowerLapMatrix_def]
        exact (zmodPowerGraph n).det_lapMatrix_eq_zero ℝ
      have hdet_eq := Matrix.det_eq_sign_charpoly_coeff (zmodPowerLapMatrix n ℝ)
      rw [hdet_eq] at hdet0
      exact (mul_eq_zero.mp hdet0).resolve_left (pow_ne_zero _ (by norm_num))
    rw [hH.roots_charpoly_eq_eigenvalues] at hmem
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.id_comp] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hcard_le : (Finset.univ.filter fun j : ZMul n ↦ hH.eigenvalues j = 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    have hj₁0 : hH.eigenvalues j₁ = 0 := (Finset.mem_filter.mp hj₁).2
    have hj₂0 : hH.eigenvalues j₂ = 0 := (Finset.mem_filter.mp hj₂).2
    have he₁ : (zmodPowerGraph n).lapMatrix ℝ *ᵥ ⇑(hH.eigenvectorBasis j₁) = 0 := by
      calc (zmodPowerGraph n).lapMatrix ℝ *ᵥ ⇑(hH.eigenvectorBasis j₁)
          = zmodPowerLapMatrix n ℝ *ᵥ ⇑(hH.eigenvectorBasis j₁) :=
            congrArg (fun M ↦ M *ᵥ ⇑(hH.eigenvectorBasis j₁)) (zmodPowerLapMatrix_def n ℝ).symm
        _ = hH.eigenvalues j₁ • ⇑(hH.eigenvectorBasis j₁) :=
            hH.mulVec_eigenvectorBasis j₁
        _ = 0 := by rw [hj₁0, zero_smul]
    have he₂ : (zmodPowerGraph n).lapMatrix ℝ *ᵥ ⇑(hH.eigenvectorBasis j₂) = 0 := by
      calc (zmodPowerGraph n).lapMatrix ℝ *ᵥ ⇑(hH.eigenvectorBasis j₂)
          = zmodPowerLapMatrix n ℝ *ᵥ ⇑(hH.eigenvectorBasis j₂) :=
            congrArg (fun M ↦ M *ᵥ ⇑(hH.eigenvectorBasis j₂)) (zmodPowerLapMatrix_def n ℝ).symm
        _ = hH.eigenvalues j₂ • ⇑(hH.eigenvectorBasis j₂) :=
            hH.mulVec_eigenvectorBasis j₂
        _ = 0 := by rw [hj₂0, zero_smul]
    have hc₁ : ∀ x : ZMul n, hH.eigenvectorBasis j₁ x = hH.eigenvectorBasis j₁ 1 := fun x ↦
      (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable
        (G := zmodPowerGraph n)).mp he₁ x 1 (hconn x 1)
    have hc₂ : ∀ x : ZMul n, hH.eigenvectorBasis j₂ x = hH.eigenvectorBasis j₂ 1 := fun x ↦
      (SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable
        (G := zmodPowerGraph n)).mp he₂ x 1 (hconn x 1)
    have horth : inner ℝ (hH.eigenvectorBasis j₁) (hH.eigenvectorBasis j₂) = 0 :=
      hH.eigenvectorBasis.orthonormal.2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    have hprod : ∑ x : ZMul n, hH.eigenvectorBasis j₁ x * hH.eigenvectorBasis j₂ x =
        (n : ℝ) * (hH.eigenvectorBasis j₁ 1 * hH.eigenvectorBasis j₂ 1) := by
      have hcongr : ∑ x : ZMul n, hH.eigenvectorBasis j₁ x * hH.eigenvectorBasis j₂ x =
          ∑ _x : ZMul n, (hH.eigenvectorBasis j₁ 1 * hH.eigenvectorBasis j₂ 1) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hc₁ x, hc₂ x]
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
        nsmul_eq_mul]
    have hdot_eq :
        (⇑(hH.eigenvectorBasis j₂) : ZMul n → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j₁) = 0 := by
      simpa [dotProduct] using horth
    have hmul0 : (n : ℝ) * (hH.eigenvectorBasis j₁ 1 * hH.eigenvectorBasis j₂ 1) = 0 := by
      rw [← hprod]
      simpa [dotProduct, mul_comm] using hdot_eq
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hn0) with h1z | h2z
    · have hv1 : (⇑(hH.eigenvectorBasis j₁) : ZMul n → ℝ) = 0 := by
        ext x; rw [hc₁ x, h1z]; rfl
      exact ((WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j₁)) hv1
    · have hv2 : (⇑(hH.eigenvectorBasis j₂) : ZMul n → ℝ) = 0 := by
        ext x; rw [hc₂ x, h2z]; rfl
      exact ((WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero j₂)) hv2
  have hcount :
      Multiset.count (0 : ℝ) (Multiset.map hH.eigenvalues Finset.univ.val) =
        (Finset.univ.filter fun j : ZMul n ↦ hH.eigenvalues j = 0).card := by
    simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_def]
    congr 1; ext j; simp only [eq_comm]
  rw [hcount]
  omega

private lemma totient_add_one_lt_of_not_prime {n : ℕ} (hn : 3 < n) (hnp : ¬ n.Prime) :
    Nat.totient n + 1 < n := by
  have hmin_gt : 1 < n.minFac := Nat.minFac_prime (by omega) |>.one_lt
  have hmin_lt : n.minFac < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦
      hnp (heq ▸ Nat.minFac_prime (by omega))
  have hmin_not_cop : ¬ Nat.Coprime n n.minFac := by
    intro hcop
    have hgcd := hcop.gcd_eq_one
    rw [Nat.gcd_eq_right (Nat.minFac_dvd n)] at hgcd
    omega
  have hzero_not_cop : ¬ Nat.Coprime n 0 := by
    rw [Nat.coprime_zero_right]
    omega
  have hsub : Finset.filter (Nat.Coprime n) (Finset.range n) ⊆
      ((Finset.range n).erase 0).erase n.minFac := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine Finset.mem_erase.mpr ⟨fun hxm ↦ hmin_not_cop (hxm ▸ hx.2),
      Finset.mem_erase.mpr ⟨fun hx0 ↦ hzero_not_cop (hx0 ▸ hx.2), Finset.mem_range.mpr hx.1⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [← Nat.totient_eq_card_coprime] at hcard
  have hmin_mem : n.minFac ∈ (Finset.range n).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hmin_lt⟩
  rw [Finset.card_erase_of_mem hmin_mem,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range] at hcard
  omega

private lemma zmod_universal_adj {n : ℕ} [NeZero n] (u v : ZMul n)
    (hu : u = 1 ∨ ∃ a : ZMod n, u = Multiplicative.ofAdd a ∧ Nat.Coprime a.val n)
    (huv : u ≠ v) :
    (zmodPowerGraph n).Adj u v := by
  rw [zmodPowerGraph_adj, Group.powerGraph_adj]
  refine ⟨huv, ?_⟩
  rcases hu with rfl | ⟨a, ha_eq, hcop⟩
  · exact Or.inl (Subgroup.one_mem _)
  · rw [ha_eq]
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective v
    right
    rw [Subgroup.mem_zpowers_iff]
    have hbez : (Nat.gcd a.val n : ℤ) = (a.val : ℤ) * Nat.gcdA a.val n +
        (n : ℤ) * Nat.gcdB a.val n := Nat.gcd_eq_gcd_ab a.val n
    have hbez_mod : (1 : ZMod n) = (Nat.gcdA a.val n : ZMod n) * a := by
      have h := congrArg (Int.cast : ℤ → ZMod n) hbez
      rw [hcop.gcd_eq_one] at h
      simpa [ZMod.natCast_self, mul_comm] using h
    refine ⟨(b.val : ℤ) * Nat.gcdA a.val n, ?_⟩
    rw [← ofAdd_zsmul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← hbez_mod,
      mul_one, ZMod.natCast_zmod_val]

/-- For non-prime `n > 3`, the eigenvalue `n` has multiplicity at least `Nat.totient n + 1` in
`(zmodPowerLapMatrix n ℝ).charpoly`. -/
theorem totient_add_one_le_count_roots_zmodPowerLapMatrix {n : ℕ} (hn : 3 < n)
    (hnp : ¬ n.Prime) :
    let : NeZero n := ⟨by omega⟩
    Nat.totient n + 1 ≤ (zmodPowerLapMatrix n ℝ).charpoly.roots.count (n : ℝ) := by
  intro hn0
  classical
  let U : Finset (ZMul n) :=
    insert (1 : ZMul n) (Finset.univ.image fun i : {a : ZMod n // Nat.Coprime a.val n} ↦
      Multiplicative.ofAdd i.1)
  have hU_mem : ∀ u ∈ U, u = 1 ∨ ∃ a : ZMod n, u = Multiplicative.ofAdd a ∧ Nat.Coprime a.val n :=
    fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | himg
      · exact Or.inl rfl
      · obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp himg
        exact Or.inr ⟨a, rfl, ha⟩
  have hU_card : U.card = Nat.totient n + 1 := by
    have h1_not_mem : (1 : ZMul n) ∉ Finset.univ.image
        (fun i : {a : ZMod n // Nat.Coprime a.val n} ↦ Multiplicative.ofAdd i.1) := by
      intro hmem
      obtain ⟨⟨a, ha⟩, _, ha1⟩ := Finset.mem_image.mp hmem
      have ha0 : a = 0 := by simpa using ha1
      rw [ha0, ZMod.val_zero, Nat.coprime_zero_left] at ha
      omega
    rw [Finset.card_insert_of_notMem h1_not_mem, Finset.card_image_of_injective _
      (fun i j h ↦ Subtype.ext (Multiplicative.ofAdd.injective h)), Finset.card_univ,
      Fintype.card_subtype]
    have hbij : (Finset.univ.filter fun a : ZMod n ↦ Nat.Coprime a.val n).card =
        (Finset.filter (Nat.Coprime n) (Finset.range n)).card := by
      refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr a.val_lt, (Finset.mem_filter.mp ha).2.symm⟩
      · intro a₁ _ a₂ _ h; exact ZMod.val_injective n h
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_range] at hm
        exact ⟨(m : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt hm.1]; exact hm.2.symm⟩, ZMod.val_natCast_of_lt hm.1⟩
    rw [hbij, ← Nat.totient_eq_card_coprime, add_comm]
  have hU_lt : U.card < n := by
    rw [hU_card]
    exact totient_add_one_lt_of_not_prime hn hnp
  let k : ℕ := U.card
  let m : ℕ := n - k
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hUc_card : (Finset.univ.filter (· ∉ U)).card = m := by
    have hdisj : Disjoint U (Finset.univ.filter (· ∉ U)) :=
      Finset.disjoint_left.mpr fun x hx hnx ↦ (Finset.mem_filter.mp hnx).2 hx
    have hunion : U ∪ Finset.univ.filter (· ∉ U) = Finset.univ := by
      ext x
      simp [em]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_multiplicative, ZMod.card] at hsum
    omega
  let W : Submodule ℝ (ZMul n → ℝ) :=
    { carrier := {f | (∀ w ∉ U, ∀ w' ∉ U, f w = f w') ∧ ∑ x : ZMul n, f x = 0}
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦
        ⟨fun w hw w' hw' ↦ by dsimp only [Pi.add_apply]; rw [hf₁.1 w hw w' hw', hf₂.1 w hw w' hw'],
         by simp only [Pi.add_apply, Finset.sum_add_distrib, hf₁.2, hf₂.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ _ _ ↦ rfl, by simp⟩
      smul_mem' := fun r f hf ↦
        ⟨fun w hw w' hw' ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hf.1 w hw w' hw'],
         by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf.2, mul_zero]⟩ }
  have hW_eig : ∀ f ∈ W, (zmodPowerLapMatrix n ℝ).mulVecLin f = (n : ℝ) • f := by
    intro f hf
    rcases hf with ⟨hconst, hsum0⟩
    rw [zmodPowerLapMatrix_def]
    ext x
    simp only [Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul,
      SimpleGraph.lapMatrix_mulVec_apply']
    by_cases hx : x ∈ U
    · have hnb : (zmodPowerGraph n).neighborFinset x = Finset.univ.erase x := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.ne.symm, fun hyx ↦ zmod_universal_adj x y (hU_mem x hx) hyx.symm⟩
      have hsum_univ : ∑ y : ZMul n, (f x - f y) =
          ∑ u ∈ Finset.univ.erase x, (f x - f u) + (f x - f x) :=
        (Finset.sum_erase_add Finset.univ (fun y : ZMul n ↦ f x - f y) (Finset.mem_univ x)).symm
      rw [sub_self, add_zero] at hsum_univ
      rw [hnb, ← hsum_univ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, hsum0, sub_zero]
    · have hnb : U ⊆ (zmodPowerGraph n).neighborFinset x := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        have hux : u ≠ x := fun heq ↦ hx (heq ▸ hu)
        exact (zmodPowerGraph n).adj_symm (zmod_universal_adj u x (hU_mem u hu) hux)
      rw [← Finset.sum_sdiff hnb]
      have hsdiff_zero :
          ∑ y ∈ (zmodPowerGraph n).neighborFinset x \ U, (f x - f y) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyU : y ∉ U := (Finset.mem_sdiff.mp hy).2
        rw [hconst x hx y hyU, sub_self]
      rw [hsdiff_zero, zero_add, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hsplit : ∑ y : ZMul n, f y = ∑ u ∈ U, f u + ∑ w ∈ Finset.univ.filter (· ∉ U), f w := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U) f]
        congr 1
        refine Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
      have hUc_sum : ∑ w ∈ Finset.univ.filter (· ∉ U), f w = (m : ℝ) * f x := by
        have hcongr : ∑ w ∈ Finset.univ.filter (· ∉ U), f w =
            ∑ _w ∈ Finset.univ.filter (· ∉ U), f x :=
          Finset.sum_congr rfl fun w hw ↦ hconst w (Finset.mem_filter.mp hw).2 x hx
        rw [hcongr, Finset.sum_const, hUc_card, nsmul_eq_mul]
      rw [hsum0, hUc_sum] at hsplit
      have hsumU : ∑ u ∈ U, f u = -((m : ℝ) * f x) := by linarith
      rw [hsumU]
      have hk_add : (k : ℝ) + (m : ℝ) = (n : ℝ) := by
        have hkm : k + m = n := Nat.add_sub_of_le hU_lt.le
        exact_mod_cast hkm
      calc (k : ℝ) * f x - -((m : ℝ) * f x) = ((k : ℝ) + (m : ℝ)) * f x := by ring
        _ = (n : ℝ) * f x := by rw [hk_add]
  have hw0_ex : ∃ w₀ : ZMul n, w₀ ∉ U := by
    have hne : (Finset.univ.filter (· ∉ U)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty] at hUc_card
      omega
    obtain ⟨w₀, hw₀⟩ := hne
    exact ⟨w₀, (Finset.mem_filter.mp hw₀).2⟩
  obtain ⟨w₀, hw₀⟩ := hw0_ex
  let eW : (U → ℝ) ≃ₗ[ℝ] W :=
    { toFun := fun g ↦
        ⟨fun x ↦ if hx : x ∈ U then g ⟨x, hx⟩ else -(∑ u : U, g u) / (m : ℝ),
         ⟨fun w hw w' hw' ↦ by simp [hw, hw'], by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)]
          have h1 : ∑ x ∈ Finset.univ.filter (· ∈ U),
              (if hx : x ∈ U then g ⟨x, hx⟩ else -(∑ u : U, g u) / (m : ℝ)) =
              ∑ u : U, g u := by
            refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
              fun x hx ↦ ?_
            simp [(Finset.mem_filter.mp hx).2]
          have h2 : ∑ x ∈ Finset.univ.filter (· ∉ U),
              (if hx : x ∈ U then g ⟨x, hx⟩ else -(∑ u : U, g u) / (m : ℝ)) =
              (m : ℝ) * (-(∑ u : U, g u) / (m : ℝ)) := by
            have hcongr : ∑ x ∈ Finset.univ.filter (· ∉ U),
                (if hx : x ∈ U then g ⟨x, hx⟩ else -(∑ u : U, g u) / (m : ℝ)) =
                ∑ _x ∈ Finset.univ.filter (· ∉ U), (-(∑ u : U, g u) / (m : ℝ)) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
            rw [hcongr, Finset.sum_const, hUc_card, nsmul_eq_mul]
          rw [h1, h2, mul_div_cancel₀ _ hm_ne, add_neg_cancel]⟩⟩
      invFun := fun f u ↦ f.1 u.1
      map_add' := fun g₁ g₂ ↦ by
        apply Subtype.ext; funext x
        dsimp only [Submodule.coe_add, Pi.add_apply]
        by_cases hx : x ∈ U
        · simp [hx]
        · simp only [hx, ↓reduceDIte, Finset.sum_add_distrib]
          ring
      map_smul' := fun r g ↦ by
        apply Subtype.ext; funext x
        dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hx : x ∈ U
        · simp [hx]
        · simp only [hx, ↓reduceDIte, ← Finset.mul_sum]
          ring
      left_inv := fun g ↦ by ext ⟨u, hu⟩; simp [hu]
      right_inv := fun f ↦ by
        apply Subtype.ext; funext x
        by_cases hx : x ∈ U
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have hsum0 := f.2.2
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ U)] at hsum0
          have h1 : ∑ y ∈ Finset.univ.filter (· ∈ U), f.1 y = ∑ u : U, f.1 u.1 :=
            Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
              fun _ _ ↦ rfl
          have h2 : ∑ y ∈ Finset.univ.filter (· ∉ U), f.1 y = (m : ℝ) * f.1 x := by
            have hcongr : ∑ y ∈ Finset.univ.filter (· ∉ U), f.1 y =
                ∑ _y ∈ Finset.univ.filter (· ∉ U), f.1 x :=
              Finset.sum_congr rfl fun y hy ↦ f.2.1 y (Finset.mem_filter.mp hy).2 x hx
            rw [hcongr, Finset.sum_const, hUc_card, nsmul_eq_mul]
          rw [h1, h2] at hsum0
          have heq : f.1 x * (m : ℝ) = -(∑ u : U, f.1 u.1) := by linarith
          exact (eq_div_of_mul_eq hm_ne heq).symm }
  have hfinrank : Module.finrank ℝ W = Nat.totient n + 1 := by
    rw [← eW.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hU_card]
  have hdvd := LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem
    (zmodPowerLapMatrix n ℝ).mulVecLin W (n : ℝ) hW_eig
  rw [Matrix.charpoly_mulVecLin, hfinrank] at hdvd
  rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff (Matrix.charpoly_monic _).ne_zero]
  exact hdvd

/-- Sorted Laplacian eigenvalues of `zmodPowerLapMatrix n ℝ` for non-prime `n > 3`. -/
theorem eigenvalues₀_zmodPowerLapMatrix_of_not_prime {n : ℕ} (hn : 3 < n) (hnp : ¬ n.Prime) :
    let : NeZero n := ⟨by omega⟩
    let hH := isHermitian_zmodPowerLapMatrix n
    Nat.totient n + 1 < n ∧
    (∀ i : Fin (Fintype.card (Multiplicative (ZMod n))),
      (i : ℕ) ≤ Nat.totient n → hH.eigenvalues₀ i = (n : ℝ)) ∧
    (∀ i : Fin (Fintype.card (Multiplicative (ZMod n))),
      Nat.totient n + 1 ≤ (i : ℕ) → (i : ℕ) < n - 1 →
        1 ≤ hH.eigenvalues₀ i ∧ hH.eigenvalues₀ i ≤ (n : ℝ)) ∧
    (∀ i : Fin (Fintype.card (Multiplicative (ZMod n))),
      (i : ℕ) = n - 1 → hH.eigenvalues₀ i = 0) := by
  intro hn0 hH
  have hlt := totient_add_one_lt_of_not_prime hn hnp
  have hcard : Fintype.card (ZMul n) = n := by rw [Fintype.card_multiplicative, ZMod.card]
  have hbounds : ∀ i : Fin (Fintype.card (ZMul n)),
      0 ≤ hH.eigenvalues₀ i ∧ hH.eigenvalues₀ i ≤ (n : ℝ) ∧
        (hH.eigenvalues₀ i ≠ 0 → 1 ≤ hH.eigenvalues₀ i) := fun i ↦ by
    apply mem_roots_charpoly_zmodPowerLapMatrix_bounds
    rw [hH.roots_charpoly_eq_eigenvalues₀]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    exact ⟨i, rfl⟩
  have hcount0 : (zmodPowerLapMatrix n ℝ).charpoly.roots.count 0 = 1 :=
    count_zero_roots_zmodPowerLapMatrix n
  have hcountn : Nat.totient n + 1 ≤ (zmodPowerLapMatrix n ℝ).charpoly.roots.count (n : ℝ) :=
    totient_add_one_le_count_roots_zmodPowerLapMatrix hn hnp
  have heig_last : ∀ i : Fin (Fintype.card (ZMul n)), (i : ℕ) = n - 1 → hH.eigenvalues₀ i = 0 := by
    intro i hi
    have hmem : (0 : ℝ) ∈ (zmodPowerLapMatrix n ℝ).charpoly.roots := by
      rw [← Multiset.count_pos, hcount0]; exact Nat.one_pos
    rw [hH.roots_charpoly_eq_eigenvalues₀] at hmem
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      RCLike.ofReal_real_eq_id, Function.id_comp] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hj_lt : (j : ℕ) < n := lt_of_lt_of_eq j.2 hcard
    have hle : (j : ℕ) ≤ (i : ℕ) := by omega
    have hge := hH.eigenvalues₀_antitone hle
    have h0 := (hbounds i).1
    linarith
  have hne0_of_lt : ∀ i : Fin (Fintype.card (ZMul n)), (i : ℕ) < n - 1 → hH.eigenvalues₀ i ≠ 0 := by
    intro i hi h0
    let last : Fin (Fintype.card (ZMul n)) := ⟨n - 1, by rw [hcard]; omega⟩
    have hlast0 : hH.eigenvalues₀ last = 0 := heig_last last rfl
    have hne : i ≠ last := fun heq ↦ by
      have := congrArg Fin.val heq
      change i.1 = n - 1 at this
      omega
    have hcount_ge2 : 2 ≤ (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
        hH.eigenvalues₀ j = 0).card := by
      refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩,
        last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, hlast0⟩, hne⟩
    have hcount_eq : (zmodPowerLapMatrix n ℝ).charpoly.roots.count 0 =
        (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
          hH.eigenvalues₀ j = 0).card := by
      rw [hH.roots_charpoly_eq_eigenvalues₀]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map]
      rw [← Finset.filter_val, Finset.card_def]
      congr 1; ext j; simp only [eq_comm]
    omega
  have heig_n : ∀ i : Fin (Fintype.card (ZMul n)),
      (i : ℕ) ≤ Nat.totient n → hH.eigenvalues₀ i = (n : ℝ) := by
    intro i hi
    by_contra hne
    have hlt_n : hH.eigenvalues₀ i < (n : ℝ) := lt_of_le_of_ne (hbounds i).2.1 hne
    have hsub : (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
        hH.eigenvalues₀ j = (n : ℝ)) ⊆
        Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦ (j : ℕ) < (i : ℕ) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hji
      have hle : (i : ℕ) ≤ (j : ℕ) := Nat.le_of_not_lt hji
      have := hH.eigenvalues₀_antitone hle
      linarith [hj.2]
    have hcard_le : (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
        hH.eigenvalues₀ j = (n : ℝ)).card ≤ (i : ℕ) := by
      calc (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
              hH.eigenvalues₀ j = (n : ℝ)).card
          ≤ (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦ (j : ℕ) < (i : ℕ)).card :=
            Finset.card_le_card hsub
        _ ≤ (i : ℕ) := by
          let f : {j : Fin (Fintype.card (ZMul n)) // (j : ℕ) < (i : ℕ)} → Fin (i : ℕ) :=
            fun j ↦ ⟨j.1.1, j.2⟩
          have hf : Function.Injective f := fun a b h ↦
            Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (i : ℕ) → ℕ) h))
          simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hf
    have hcount_eq : (zmodPowerLapMatrix n ℝ).charpoly.roots.count (n : ℝ) =
        (Finset.univ.filter fun j : Fin (Fintype.card (ZMul n)) ↦
          hH.eigenvalues₀ j = (n : ℝ)).card := by
      rw [hH.roots_charpoly_eq_eigenvalues₀]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map]
      rw [← Finset.filter_val, Finset.card_def]
      congr 1; ext j; simp only [eq_comm]
    omega
  refine ⟨hlt, heig_n, fun i _ hi2 ↦ ⟨(hbounds i).2.2 (hne0_of_lt i hi2), (hbounds i).2.1⟩,
    heig_last⟩

end ZModSpectrum

end Papers.arxiv_2502_19914
