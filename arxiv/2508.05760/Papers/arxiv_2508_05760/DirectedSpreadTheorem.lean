module

/-
Copyright (c) 2025 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susie Lu, John Urschel, "On the Maximum
   Spread of Non-Negative Matrices", arXiv:2508.05760 (v2), https://arxiv.org/abs/2508.05760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.MaximumSpread
public import Papers.arxiv_2508_05760.NonsymmetricSuboptimality

/-!
# Symmetric Nonnegative Spread Theorem, Directed Spread Theorem, and Digraph Spread Maximization

This module formalizes the symmetric nonnegative spread theorem (`\label{thm:spread}`, Theorem 1),
the Directed Spread Theorem (`\label{thm:main}`, Theorem 2), and the affirmative resolution of the
Breen–Riasanovsky–Tait–Urschel open problem on directed graph spectral spread from Susie Lu and
John Urschel, *On the Maximum Spread of Non-Negative Matrices*, `arXiv:2508.05760v2`
(`main.tex`, lines 177–202 and 312–560), under standard Lean axioms.
All declarations live in `namespace Papers.arxiv_2508_05760`.

## Main declarations and source correspondence

- **Symmetric Nonnegative Spread Theorem (`\label{thm:spread}`, Theorem 1, lines 177–185)**:
  `maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three`,
  `realSpectralSpread_le_two_mul_card_div_sqrt_three_of_isSymm`,
  `maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_norm_eq_one`,
  `maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_ne_zero`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_isSymm`,
  `maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff`,
  `symm_spread_maximizer_zero_one_and_lower_bound`,
  `exists_forall_zeroDiag_symm_maximizer_and_lower_bound`.
- **Directed Spread Theorem (`\label{thm:main}`, Theorem 2, lines 196–202 and 312–560)**:
  `realSpectralSpread_le_two_mul_card_div_sqrt_three_of_nonneg`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_ne_zero`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg`,
  `isSymm_of_isMaxOn_unit_nonneg`,
  `eq_zero_or_eq_one_of_isMaxOn_unit_nonneg`,
  `isSymm_of_isMaxOn_nonneg_ratio`,
  `exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff`,
  `exists_forall_isMaxOn_zeroDiag_nonneg_ratio_iff`.
- **Digraph maximum spread open problem (lines 188–194)**:
  `isSymmetric_of_isMaxOn_digraphSpread`,
  `exists_forall_loopless_digraphSpread_max_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix
open scoped Matrix Kronecker Matrix.Norms.Elementwise

/-! ### 1. Symmetric Nonnegative Spread Theorem (`\label{thm:spread}`, Theorem 1) -/

section SymmetricSpreadTheorem

/-- **Extremal eigenvalue difference bound for symmetric nonnegative matrices**: for every finite
index type `V` and every symmetric entrywise nonnegative matrix `A : Matrix V V ℝ`,
`hA.maxEigenvalue - hA.minEigenvalue ≤ 2 * Fintype.card V / √3 * ‖A‖`. -/
theorem maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three
    {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : V, 0 ≤ A i j) :
    hA.maxEigenvalue - hA.minEigenvalue ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ :=
  PaperLib.Matrix.IsSymm.maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three hA hnn

/-- **Symmetric nonnegative spectral spread bound on a finite index type**: for every finite index
type `V` and every symmetric entrywise nonnegative matrix `A : Matrix V V ℝ`,
`A.realSpectralSpread ≤ 2 * Fintype.card V / √3 * ‖A‖`. -/
theorem realSpectralSpread_le_two_mul_card_div_sqrt_three_of_isSymm
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : V, 0 ≤ A i j) :
    A.realSpectralSpread ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ :=
  PaperLib.Matrix.IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three hA hnn

/-- **Unit-norm Kronecker equality characterization for extremal symmetric eigenvalues**: for
`1 ≤ n` and a symmetric entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ` with
`‖A‖ = 1`, `hA.maxEigenvalue - hA.minEigenvalue = 2 * n / √3` holds if and only if `3 ∣ n` and `A`
is permutation-conjugate to `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_norm_eq_one
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) (hnorm : ‖A‖ = 1) :
    hA.maxEigenvalue - hA.minEigenvalue = 2 * (n : ℝ) / Real.sqrt 3 ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ := by
  rw [← hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  open PaperLib.Matrix in
  exact IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
    hn hA hnn hnorm

/-- **Scale-homogeneous Kronecker equality characterization for extremal symmetric eigenvalues**:
for any nonzero symmetric entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`hA.maxEigenvalue - hA.minEigenvalue = 2 * n / √3 * ‖A‖` holds if and only if `3 ∣ n` and `A`
equals `‖A‖` times a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff_of_ne_zero
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) (hA0 : A ≠ 0) :
    hA.maxEigenvalue - hA.minEigenvalue = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = ‖A‖ • (σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ) := by
  rw [← hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  open PaperLib.Matrix in
  exact IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_ne_zero hA hnn hA0

/-- **Unconditional symmetric nonnegative spread equality characterization**: for every `n : ℕ` and
every symmetric entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`A.realSpectralSpread = 2 * n / √3 * ‖A‖` holds if and only if `A = 0` or `3 ∣ n` and `A` equals
`‖A‖` times a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_isSymm
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      A = 0 ∨
        ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
          A = ‖A‖ • (σ.permMatrix ℝ *
            Matrix.reindex
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
            (σ.permMatrix ℝ)ᵀ) := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · open PaperLib.Matrix in
    rw [IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_ne_zero hA hnn hA0]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hA0⟩

/-- **Unconditional extremal-eigenvalue difference equality characterization**: for every `n : ℕ`
and every symmetric entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`hA.maxEigenvalue - hA.minEigenvalue = 2 * n / √3 * ‖A‖` holds if and only if `A = 0` or `3 ∣ n`
and `A` equals `‖A‖` times a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem maxEigenvalue_sub_minEigenvalue_eq_kronecker_iff
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) :
    hA.maxEigenvalue - hA.minEigenvalue = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      A = 0 ∨
        ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
          A = ‖A‖ • (σ.permMatrix ℝ *
            Matrix.reindex
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
            (σ.permMatrix ℝ)ᵀ) := by
  rw [← hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  exact realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_isSymm hA hnn

/-- **`(0, 1)`-rigidity and quantitative lower bound for symmetric spread maximizers**: every matrix
`A ∈ symmUnitNonnegSet V` maximizing `realSpectralSpread` over `symmUnitNonnegSet V` is a `(0, 1)`
matrix, and satisfies `2 * card V / √3 - 1 / (2 * √3 * card V) ≤ A.realSpectralSpread` whenever
`2 ≤ Fintype.card V`. -/
theorem symm_spread_maximizer_zero_one_and_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_mem : A ∈ symmUnitNonnegSet V)
    (hmax : IsMaxOn realSpectralSpread (symmUnitNonnegSet V) A) :
    (∀ i j : V, A i j = 0 ∨ A i j = 1) ∧
      (2 ≤ Fintype.card V →
        2 * (Fintype.card V : ℝ) / Real.sqrt 3 -
          1 / (2 * Real.sqrt 3 * (Fintype.card V : ℝ)) ≤ A.realSpectralSpread) :=
  ⟨eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet hA_mem hmax,
    fun hn ↦ constructive_lower_bound_le_of_isMaxOn_symmUnitNonnegSet hn hmax⟩

/-- **Asymptotic zero-diagonal symmetric maximizer characterization and split-graph lower bound**:
for all sufficiently large `n`, `A : Matrix (Fin n) (Fin n) ℝ` belongs to and maximizes
`realSpectralSpread` on `zeroDiagSymmUnitNonnegSet (Fin n)` if and only if `A` is
permutation-conjugate to `(SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ`; moreover,
`(2 * n - 1) / √3 ≤ (SimpleGraph.splitCliqueIndepJoin n).graphSpread` holds for every `1 < n`. -/
theorem exists_forall_zeroDiag_symm_maximizer_and_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      (∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
        (A ∈ zeroDiagSymmUnitNonnegSet (Fin n) ∧
          IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet (Fin n)) A) ↔
        ∃ σ : Equiv.Perm (Fin n),
          A = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
            (σ.permMatrix ℝ)ᵀ) ∧
      ∀ ⦃n : ℕ⦄, 1 < n →
        (2 * (n : ℝ) - 1) / Real.sqrt 3 ≤ (SimpleGraph.splitCliqueIndepJoin n).graphSpread := by
  obtain ⟨N₀, hN₀, hiff⟩ :=
    PaperLib.Matrix.exists_forall_isMaxOn_zeroDiagSymmUnitNonnegSet_iff
  exact ⟨N₀, hN₀, hiff,
    fun _ hn ↦ SimpleGraph.div_sqrt_three_le_graphSpread_splitCliqueIndepJoin hn⟩

end SymmetricSpreadTheorem

/-! ### 2. Directed Spread Theorem (`\label{thm:main}`, Theorem 2) -/

section DirectedSpreadTheorem

private lemma norm_inv_smul_eq_one {V : Type*} [Fintype V] {M : Matrix V V ℝ} (hM : M ≠ 0) :
    ‖‖M‖⁻¹ • M‖ = 1 := by
  have hpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma permMatrix_conj_eq_submatrix_self {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (M : Matrix α α ℝ) :
    σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ = M.submatrix σ σ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)
    (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.mul_apply, Finset.sum_eq_single (σ i)
    (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- **Directed Spread Theorem — universal upper bound**: for every finite index type `V` and every
entrywise nonnegative matrix `A : Matrix V V ℝ` (without any symmetry assumption),
`A.realSpectralSpread ≤ 2 * Fintype.card V / √3 * ‖A‖`. -/
theorem realSpectralSpread_le_two_mul_card_div_sqrt_three_of_nonneg
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hnn : ∀ i j : V, 0 ≤ A i j) :
    A.realSpectralSpread ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    let A₀ : Matrix V V ℝ := ‖A‖⁻¹ • A
    have hA₀_nn : ∀ i j : V, 0 ≤ A₀ i j :=
      fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hnn i j)
    have hA₀_norm : ‖A₀‖ = 1 := norm_inv_smul_eq_one hA0
    have hscale : A.realSpectralSpread = ‖A‖ * A₀.realSpectralSpread := by
      conv_lhs => rw [show A = ‖A‖ • A₀ by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
      rw [realSpectralSpread_smul, abs_of_pos hpos]
    have hunit : A₀.realSpectralSpread ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 := by
      by_cases hsym : A₀.IsSymm
      · simpa only [hA₀_norm, mul_one] using
          PaperLib.Matrix.IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three hsym hA₀_nn
      · obtain ⟨B, hB_mem, hlt⟩ :=
          exists_symmUnitNonnegSet_gt_of_not_isSymm hA₀_nn hA₀_norm.le hsym
        rw [mem_symmUnitNonnegSet_iff] at hB_mem
        exact hlt.le.trans <| by
          simpa only [hB_mem.2.2, mul_one] using
            PaperLib.Matrix.IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three
              hB_mem.1 hB_mem.2.1
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hunit hpos.le

/-- **Directed Spread Theorem — unit-norm equality characterization**: for `1 ≤ n` and an entrywise
nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ` with `‖A‖ = 1` (not assumed symmetric),
`A.realSpectralSpread = 2 * n / √3` holds if and only if `3 ∣ n` and `A` is permutation-conjugate
to `breenBlockThree ⊗ₖ J_{n/3}` reindexed along `breenKroneckerEquiv (n / 3)`. -/
theorem realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) (hnorm : ‖A‖ = 1) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h3, σ, hA_eq⟩ ↦ ?_⟩
  · have hsym : A.IsSymm := by
      by_contra hnsym
      obtain ⟨B, hB_mem, hlt⟩ := exists_symmUnitNonnegSet_gt_of_not_isSymm hnn hnorm.le hnsym
      rw [mem_symmUnitNonnegSet_iff] at hB_mem
      have hB_le :=
        PaperLib.Matrix.IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three
          hB_mem.1 hB_mem.2.1
      rw [Fintype.card_fin, hB_mem.2.2, mul_one] at hB_le; linarith
    open PaperLib.Matrix in
    exact (IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
      hn hsym hnn hnorm).mp heq
  · have hsym : A.IsSymm := by
      rw [hA_eq, permMatrix_conj_eq_submatrix_self]
      ext i j; simp [breenBlockThree_def, loopedSplitMatrix_apply, or_comm]
    open PaperLib.Matrix in
    exact (IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
      hn hsym hnn hnorm).mpr ⟨h3, σ, hA_eq⟩

/-- **Directed Spread Theorem — nonzero scale-homogeneous equality characterization**: for any
nonzero entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ` (not assumed symmetric),
`A.realSpectralSpread = 2 * n / √3 * ‖A‖` holds if and only if `3 ∣ n` and `A` equals `‖A‖` times
a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_ne_zero
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) (hA0 : A ≠ 0) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = ‖A‖ • (σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ) := by
  have hn : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; exact hA0 (by ext i; exact i.elim0)
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  let B : Matrix (Fin n) (Fin n) ℝ := ‖A‖⁻¹ • A
  have hB_nn : ∀ i j : Fin n, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hnn i j)
  have hscale : A.realSpectralSpread = ‖A‖ * B.realSpectralSpread := by
    conv_lhs => rw [show A = ‖A‖ • B by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
    rw [realSpectralSpread_smul, abs_of_pos hpos]
  rw [hscale, mul_comm (2 * (n : ℝ) / Real.sqrt 3) ‖A‖, mul_right_inj' hpos.ne',
    realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one
      hn hB_nn (norm_inv_smul_eq_one hA0)]
  refine exists_congr fun h3 ↦ exists_congr fun σ ↦ ⟨fun hB_eq ↦ ?_, fun hA_eq ↦
    (congrArg (‖A‖⁻¹ • ·) hA_eq).trans (inv_smul_smul₀ hpos.ne' _)⟩
  calc A = ‖A‖ • B := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    _ = _ := by rw [hB_eq]

/-- **Directed Spread Theorem — unconditional equality characterization**: for every `n : ℕ` and
every entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`A.realSpectralSpread = 2 * n / √3 * ‖A‖` holds if and only if `A = 0` or `3 ∣ n` and `A` equals
`‖A‖` times a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      A = 0 ∨
        ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
          A = ‖A‖ • (σ.permMatrix ℝ *
            Matrix.reindex
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
              (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
            (σ.permMatrix ℝ)ᵀ) := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  · rw [realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_ne_zero hnn hA0]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hA0⟩

/-- **Symmetry of unit-norm nonnegative spread maximizers**: for every finite index type `V`,
every `A ∈ {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1}` maximizing `realSpectralSpread` over
`{M | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1}` is symmetric. -/
theorem isSymm_of_isMaxOn_unit_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_mem : A ∈ {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1})
    (hmax : IsMaxOn realSpectralSpread {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A) :
    A.IsSymm := by
  by_contra hnsym
  obtain ⟨B, hB_mem, hlt⟩ :=
    exists_symmUnitNonnegSet_gt_of_not_isSymm hA_mem.1 hA_mem.2.le hnsym
  rw [mem_symmUnitNonnegSet_iff] at hB_mem
  have hB_le : B.realSpectralSpread ≤ A.realSpectralSpread := hmax ⟨hB_mem.2.1, hB_mem.2.2⟩
  exact hlt.not_ge hB_le

/-- **Symmetry and `(0, 1)`-rigidity of unit-norm nonnegative spread maximizers**: every maximizer
`A` of `realSpectralSpread` over `{M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1}` is symmetric
and has all entries in `{0, 1}`. -/
theorem eq_zero_or_eq_one_of_isMaxOn_unit_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_mem : A ∈ {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1})
    (hmax : IsMaxOn realSpectralSpread {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A) :
    A.IsSymm ∧ ∀ i j : V, A i j = 0 ∨ A i j = 1 := by
  have hsym : A.IsSymm := isSymm_of_isMaxOn_unit_nonneg hA_mem hmax
  refine ⟨hsym, eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet ⟨hsym, hA_mem.1, hA_mem.2⟩ ?_⟩
  exact fun M hM ↦ hmax ⟨hM.2.1, hM.2.2⟩

/-- **Symmetry of scale-invariant nonnegative spread maximizers**: for every finite index type `V`,
every nonzero nonnegative matrix `A` maximizing `fun M ↦ M.realSpectralSpread / ‖M‖` over
`{M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ M ≠ 0}` is symmetric. -/
theorem isSymm_of_isMaxOn_nonneg_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA_mem : A ∈ {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ M ≠ 0})
    (hmax : IsMaxOn (fun M : Matrix V V ℝ ↦ M.realSpectralSpread / ‖M‖)
      {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} A) :
    A.IsSymm := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA_mem.2
  let A₀ : Matrix V V ℝ := ‖A‖⁻¹ • A
  have hA₀_mem : A₀ ∈ {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} :=
    ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hA_mem.1 i j), norm_inv_smul_eq_one hA_mem.2⟩
  have hA₀_sp : A₀.realSpectralSpread = A.realSpectralSpread / ‖A‖ := by
    rw [realSpectralSpread_smul, abs_inv, abs_of_pos hpos, div_eq_inv_mul]
  have hA₀_max : IsMaxOn realSpectralSpread
      {M : Matrix V V ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀ := fun M hM ↦ by
    change M.realSpectralSpread ≤ A₀.realSpectralSpread
    have hM0 : M ≠ 0 := fun h0 ↦ by simp [h0] at hM
    have hratio : M.realSpectralSpread / ‖M‖ ≤ A.realSpectralSpread / ‖A‖ := hmax ⟨hM.1, hM0⟩
    rwa [hM.2, div_one, ← hA₀_sp] at hratio
  have hrec : A = ‖A‖ • A₀ := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  exact hrec ▸ (isSymm_of_isMaxOn_unit_nonneg hA₀_mem hA₀_max).smul ‖A‖

/-- **Asymptotic characterization of unit-norm zero-diagonal nonnegative spread maximizers**:
there exists `N₀ ≥ 2` such that for all `n ≥ N₀`, `A : Matrix (Fin n) (Fin n) ℝ` belongs to and
maximizes `realSpectralSpread` over `{M | (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1}` if
and only if `A` is permutation-conjugate to `(SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ`. -/
theorem exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (A ∈ {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} ∧
        IsMaxOn realSpectralSpread
          {M : Matrix (Fin n) (Fin n) ℝ |
            (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A) ↔
        ∃ σ : Equiv.Perm (Fin n),
          A = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
            (σ.permMatrix ℝ)ᵀ := by
  obtain ⟨N₁, _, hsym_iff⟩ :=
    PaperLib.Matrix.exists_forall_isMaxOn_zeroDiagSymmUnitNonnegSet_iff
  refine ⟨max N₁ 76, by omega, fun {n} hn {A} ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 76).trans hn
  have hcard : 76 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact (le_max_right N₁ 76).trans hn
  refine ⟨fun ⟨hA_mem, hA_max⟩ ↦ ?_, fun ⟨σ, hA_eq⟩ ↦ ?_⟩
  · have hsym : A.IsSymm := by
      by_contra hnsym
      obtain ⟨B, hB_mem, hlt⟩ := exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm hcard
        hA_mem.1 hA_mem.2.1 hA_mem.2.2.le hnsym
      rw [mem_zeroDiagSymmUnitNonnegSet_iff] at hB_mem
      have hB_le : B.realSpectralSpread ≤ A.realSpectralSpread :=
        hA_max ⟨hB_mem.2.1, hB_mem.2.2.1, hB_mem.2.2.2⟩
      exact hlt.not_ge hB_le
    exact (hsym_iff hn1).mp ⟨⟨hsym, hA_mem.1, hA_mem.2.1, hA_mem.2.2⟩,
      fun M hM ↦ hA_max ⟨hM.2.1, hM.2.2.1, hM.2.2.2⟩⟩
  · obtain ⟨hA_symm_mem, hA_symm_max⟩ := (hsym_iff hn1).mpr ⟨σ, hA_eq⟩
    rw [mem_zeroDiagSymmUnitNonnegSet_iff] at hA_symm_mem
    refine ⟨⟨hA_symm_mem.2.1, hA_symm_mem.2.2.1, hA_symm_mem.2.2.2⟩, fun M hM ↦ ?_⟩
    change M.realSpectralSpread ≤ A.realSpectralSpread
    by_cases hM_symm : M.IsSymm
    · exact hA_symm_max ⟨hM_symm, hM.1, hM.2.1, hM.2.2⟩
    · obtain ⟨B, hB_mem, hlt⟩ := exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm hcard
        hM.1 hM.2.1 hM.2.2.le hM_symm
      have hBA : B.realSpectralSpread ≤ A.realSpectralSpread := hA_symm_max hB_mem
      exact hlt.le.trans hBA

private lemma isMaxOn_zeroDiag_ratio_of_smul_unit {n : ℕ} {c : ℝ} (hc : 0 < c)
    {A₀ : Matrix (Fin n) (Fin n) ℝ}
    (hA₀_mem : A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
      (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1})
    (hA₀_max : IsMaxOn realSpectralSpread
      {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀) :
    c • A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} ∧
      IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.realSpectralSpread / ‖M‖)
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} (c • A₀) ∧
      ‖c • A₀‖ = c := by
  have hnorm_c : ‖c • A₀‖ = c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hA₀_mem.2.2, mul_one]
  have hne0 : c • A₀ ≠ 0 := fun h0 ↦ hc.ne' (by simpa [h0] using hnorm_c.symm)
  refine ⟨⟨fun i ↦ by rw [Matrix.smul_apply, hA₀_mem.1 i, smul_zero],
    fun i j ↦ mul_nonneg hc.le (hA₀_mem.2.1 i j), hne0⟩, fun M hM ↦ ?_, hnorm_c⟩
  change M.realSpectralSpread / ‖M‖ ≤ (c • A₀).realSpectralSpread / ‖c • A₀‖
  have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM.2.2
  let M₀ : Matrix (Fin n) (Fin n) ℝ := ‖M‖⁻¹ • M
  have hM₀_mem : M₀ ∈ {B : Matrix (Fin n) (Fin n) ℝ |
      (∀ i, B i i = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ‖B‖ = 1} :=
    ⟨fun i ↦ by simp [M₀, hM.1 i],
      fun i j ↦ mul_nonneg (inv_nonneg.mpr hM_pos.le) (hM.2.1 i j),
      norm_inv_smul_eq_one hM.2.2⟩
  have hM_eq : M.realSpectralSpread / ‖M‖ = M₀.realSpectralSpread := by
    rw [realSpectralSpread_smul, abs_inv, abs_of_pos hM_pos, div_eq_inv_mul]
  rw [hM_eq, hnorm_c, realSpectralSpread_smul c A₀, abs_of_pos hc, mul_div_cancel_left₀ _ hc.ne']
  exact hA₀_max hM₀_mem

/-- **Asymptotic characterization of scale-invariant zero-diagonal nonnegative spread maximizers**:
there exists `N₀ ≥ 2` such that for all `n ≥ N₀`, `A : Matrix (Fin n) (Fin n) ℝ` belongs to and
maximizes `fun M ↦ M.realSpectralSpread / ‖M‖` over
`{M | (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0}` if and only if `A ≠ 0` and `A` equals `‖A‖`
times a permutation conjugate of `(SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ`. -/
theorem exists_forall_isMaxOn_zeroDiag_nonneg_ratio_iff :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (A ∈ {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} ∧
        IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.realSpectralSpread / ‖M‖)
          {M : Matrix (Fin n) (Fin n) ℝ |
            (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} A) ↔
        A ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin n),
          A = ‖A‖ • (σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
            (σ.permMatrix ℝ)ᵀ) := by
  obtain ⟨N₀, hN₀, hunit_iff⟩ := exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff
  refine ⟨N₀, hN₀, fun {n} hn {A} ↦ ⟨fun ⟨hA_mem, hA_max⟩ ↦ ?_, fun ⟨hA0, σ, hA_eq⟩ ↦ ?_⟩⟩
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA_mem.2.2
    let A₀ : Matrix (Fin n) (Fin n) ℝ := ‖A‖⁻¹ • A
    have hA₀_mem : A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} :=
      ⟨fun i ↦ by simp [A₀, hA_mem.1 i],
        fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hA_mem.2.1 i j),
        norm_inv_smul_eq_one hA_mem.2.2⟩
    have hA₀_sp : A₀.realSpectralSpread = A.realSpectralSpread / ‖A‖ := by
      rw [realSpectralSpread_smul, abs_inv, abs_of_pos hpos, div_eq_inv_mul]
    have hA₀_max : IsMaxOn realSpectralSpread
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀ := fun M hM ↦ by
      change M.realSpectralSpread ≤ A₀.realSpectralSpread
      have hM0 : M ≠ 0 := fun h0 ↦ by simp [h0] at hM
      have hle : M.realSpectralSpread / ‖M‖ ≤ A.realSpectralSpread / ‖A‖ :=
        hA_max ⟨hM.1, hM.2.1, hM0⟩
      rwa [hM.2.2, div_one, ← hA₀_sp] at hle
    obtain ⟨σ, hσ⟩ := (hunit_iff hn).mp ⟨hA₀_mem, hA₀_max⟩
    refine ⟨hA_mem.2.2, σ, ?_⟩
    calc A = ‖A‖ • A₀ := by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      _ = _ := by rw [hσ]
  · obtain ⟨hP_mem, hP_max⟩ := (hunit_iff hn).mpr ⟨σ, rfl⟩
    obtain ⟨hmem, hmax, _⟩ := isMaxOn_zeroDiag_ratio_of_smul_unit (norm_pos_iff.mpr hA0)
      hP_mem hP_max
    exact hA_eq ▸ ⟨hmem, hmax⟩

end DirectedSpreadTheorem

/-! ### 3. Digraph Maximum Spread Open Problem (`main.tex:188–194`) -/

section DigraphSpreadMaximization

private lemma digraph_adjMatrix_nonneg {V : Type*} (D : Digraph V) (u v : V) :
    0 ≤ D.adjMatrix ℝ u v := by
  by_cases h : D.Adj u v
  · rw [Digraph.adjMatrix_apply_of_adj h]; exact zero_le_one
  · rw [Digraph.adjMatrix_apply_of_not_adj h]

private lemma norm_digraph_adjMatrix_le_one {V : Type*} [Fintype V] (D : Digraph V) :
    ‖D.adjMatrix ℝ‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr fun u v ↦ by
    by_cases h : D.Adj u v
    · rw [Digraph.adjMatrix_apply_of_adj h]; norm_num
    · rw [Digraph.adjMatrix_apply_of_not_adj h]; norm_num

private lemma norm_digraph_adjMatrix_eq_one_of_ne_zero {V : Type*} [Fintype V] {D : Digraph V}
    (h0 : D.adjMatrix ℝ ≠ 0) : ‖D.adjMatrix ℝ‖ = 1 := by
  refine le_antisymm (norm_digraph_adjMatrix_le_one D) ?_
  obtain ⟨u, hrow⟩ := Function.ne_iff.mp h0
  obtain ⟨v, huv_ne⟩ := Function.ne_iff.mp hrow
  have huv : D.Adj u v := by
    by_contra hnot; exact huv_ne (Digraph.adjMatrix_apply_of_not_adj hnot)
  simpa only [Digraph.adjMatrix_apply_of_adj huv, norm_one] using
    Matrix.norm_apply_le_norm (D.adjMatrix ℝ) (i := u) (j := v)

/-- **Every spread-maximizing finite digraph is symmetric**: for any finite vertex type `V` and
any `D : Digraph V`, if `digraphSpread H ≤ digraphSpread D` holds for all `H : Digraph V`, then
`D.IsSymmetric`. -/
theorem isSymmetric_of_isMaxOn_digraphSpread {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmax : ∀ H : Digraph V, digraphSpread H ≤ digraphSpread D) :
    D.IsSymmetric := by
  rcases le_or_gt (Fintype.card V) 1 with hle1 | hgt1
  · have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    rw [Digraph.isSymmetric_iff]
    intro u v huv
    rw [Subsingleton.elim v u] at huv ⊢
    exact huv
  · have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨B, hB_mem, hB_max⟩ := exists_isMaxOn_symmUnitNonnegSet V
    have hB_01 := eq_zero_or_eq_one_of_isMaxOn_symmUnitNonnegSet hB_mem hB_max
    let H_B : Digraph V := ⟨fun u v ↦ B u v = 1⟩
    have hHB_adj : H_B.adjMatrix ℝ = B := by
      ext u v
      rcases hB_01 u v with h0 | h1
      · rw [Digraph.adjMatrix_apply_of_not_adj
          (show ¬ H_B.Adj u v by change B u v ≠ 1; linarith), h0]
      · rw [Digraph.adjMatrix_apply_of_adj (show H_B.Adj u v from h1), h1]
    have hB_le_D : B.realSpectralSpread ≤ (D.adjMatrix ℝ).realSpectralSpread := by
      simpa only [digraphSpread_def, hHB_adj] using hmax H_B
    rw [← isSymm_adjMatrix_iff_isSymmetric]
    by_contra hnsym
    obtain ⟨B', hB'_mem, hlt⟩ := exists_symmUnitNonnegSet_gt_of_not_isSymm
      (digraph_adjMatrix_nonneg D) (norm_digraph_adjMatrix_le_one D) hnsym
    have hB'_le_B : B'.realSpectralSpread ≤ B.realSpectralSpread := hB_max hB'_mem
    exact (hlt.trans_le hB'_le_B).not_ge hB_le_D

/-- **Asymptotic characterization of spread-maximizing loopless digraphs**: there exists `N₀ ≥ 2`
such that for every `n ≥ N₀` and every `D : Digraph (Fin n)`, `D` is loopless and maximizes
`digraphSpread` among all loopless digraphs on `Fin n` if and only if `D` is isomorphic to
`(SimpleGraph.splitCliqueIndepJoin n).toDigraph`. -/
theorem exists_forall_loopless_digraphSpread_max_iff :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (D : Digraph (Fin n)),
      (D.IsLoopless ∧
        ∀ H : Digraph (Fin n), H.IsLoopless → digraphSpread H ≤ digraphSpread D) ↔
        Nonempty (D.Iso (SimpleGraph.splitCliqueIndepJoin n).toDigraph) := by
  obtain ⟨N₀, hN₀, hunit_iff⟩ := exists_forall_isMaxOn_zeroDiag_unit_nonneg_iff
  refine ⟨N₀, hN₀, fun {n} hn D ↦ ?_⟩
  have hn2 : 2 ≤ n := hN₀.trans hn
  let S := (SimpleGraph.splitCliqueIndepJoin n).toDigraph
  have hS_loop : S.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  have hS_unit := (hunit_iff hn (A := (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ)).mpr
    ⟨1, by simp⟩
  have hloopless_le : ∀ H : Digraph (Fin n), H.IsLoopless → digraphSpread H ≤ digraphSpread S := by
    intro H hH
    rw [digraphSpread_def H, digraphSpread_toDigraph, SimpleGraph.graphSpread_def]
    by_cases h0 : H.adjMatrix ℝ = 0
    · rw [h0, realSpectralSpread_zero]; exact realSpectralSpread_nonneg _
    · exact hS_unit.2 ⟨fun i ↦ Digraph.adjMatrix_apply_of_not_adj (hH.not_adj_self i),
        digraph_adjMatrix_nonneg H, norm_digraph_adjMatrix_eq_one_of_ne_zero h0⟩
  refine ⟨fun ⟨hD_loop, hD_max⟩ ↦ ?_, fun ⟨φ⟩ ↦
    ⟨φ.isLoopless_iff.mpr hS_loop, fun H hH ↦ iso_digraphSpread_eq φ ▸ hloopless_le H hH⟩⟩
  have hS_pos : 0 < digraphSpread S := by
    rw [digraphSpread_toDigraph]
    have hm2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
    exact (div_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))).trans
      (SimpleGraph.div_sqrt_three_lt_graphSpread_splitCliqueIndepJoin (by omega))
  have hS_le_D : digraphSpread S ≤ digraphSpread D := hD_max S hS_loop
  have hD_ne_zero : D.adjMatrix ℝ ≠ 0 := fun h0 ↦ by
    rw [digraphSpread_def D, h0, realSpectralSpread_zero] at hS_le_D; linarith
  have hD_mem : D.adjMatrix ℝ ∈
      {M : Matrix (Fin n) (Fin n) ℝ | (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} :=
    ⟨fun i ↦ Digraph.adjMatrix_apply_of_not_adj (hD_loop.not_adj_self i),
      digraph_adjMatrix_nonneg D, norm_digraph_adjMatrix_eq_one_of_ne_zero hD_ne_zero⟩
  have hD_max_unit : IsMaxOn realSpectralSpread
      {M : Matrix (Fin n) (Fin n) ℝ | (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1}
      (D.adjMatrix ℝ) := fun M hM ↦ by
    change M.realSpectralSpread ≤ (D.adjMatrix ℝ).realSpectralSpread
    have hle : M.realSpectralSpread ≤
        ((SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ).realSpectralSpread := hS_unit.2 hM
    rw [← SimpleGraph.graphSpread_def, ← digraphSpread_toDigraph] at hle
    exact hle.trans (digraphSpread_def D ▸ hS_le_D)
  obtain ⟨σ, hσ⟩ := (hunit_iff hn).mp ⟨hD_mem, hD_max_unit⟩
  refine ⟨{ toEquiv := σ, map_rel_iff' := fun {i j} ↦ ?_ }⟩
  have hij := congrFun (congrFun hσ i) j
  have hsub : (σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
      (σ.permMatrix ℝ)ᵀ) i j =
      (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ (σ i) (σ j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)
      (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.mul_apply, Finset.sum_eq_single (σ i)
      (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [hsub, SimpleGraph.adjMatrix_apply] at hij
  change (SimpleGraph.splitCliqueIndepJoin n).Adj (σ i) (σ j) ↔ D.Adj i j
  by_cases hd : D.Adj i j <;> by_cases hs : (SimpleGraph.splitCliqueIndepJoin n).Adj (σ i) (σ j)
  · exact iff_of_true hs hd
  · rw [Digraph.adjMatrix_apply_of_adj hd, ite_eq_right_of_eq_false _ _ (eq_false hs)] at hij
    exact absurd hij one_ne_zero
  · rw [Digraph.adjMatrix_apply_of_not_adj hd, ite_eq_left_of_eq_true _ _ (eq_true hs)] at hij
    exact absurd hij zero_ne_one
  · exact iff_of_false hs hd

end DigraphSpreadMaximization

end Papers.arxiv_2508_05760
