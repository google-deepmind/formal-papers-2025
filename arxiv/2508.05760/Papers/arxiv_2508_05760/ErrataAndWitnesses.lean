module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susie Lu, John Urschel, "On the Maximum
   Spread of Non-Negative Matrices", arXiv:2508.05760 (v2), https://arxiv.org/abs/2508.05760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05760.NonsymmetricSuboptimality

/-!
# Formalization Notes Disproofs and Intended-Domain Non-Vacuity Witnesses (`arXiv:2508.05760v2`)

This module collects compiling disproofs for source discrepancies 2–5 in
`main.tex` (`arXiv:2508.05760v2`, documented in
`README.md#formalization-notes`) together with concrete intended-domain non-vacuity witnesses
on `Fin 3` and `Fin 6`. Every declaration lives strictly inside
`namespace Papers.arxiv_2508_05760` and depends only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Errata 2–5 disproofs**: `erratum_missing_transpose_equality_false`,
  `erratum_zero_matrix_equality_not_dvd_three`, `erratum_scaled_matrix_equality_not_zero_one`,
  `erratum_symm_lower_bound_fails_fin_one`, `erratum_zeroDiag_ratio_maximizer_scaled`.
- **Directed `3`-cycle witness (Lemma 3 and Corollary 4)**: `directedCycleThree`,
  `directedCycleThree_def`, `not_isSymm_directedCycleThree`, `directedCycleThree_nonneg`,
  `norm_directedCycleThree`, `cubeRootUnity_mem_spectrum_directedCycleThree`,
  `directedCycleThree_norm_sq_and_re_sq_bounds`, `directedCycleThree_norm_and_abs_re_bounds`.
- **Unconditional `Fin 3` maximizer witness (Theorem 1(1), Theorem 2(1), digraph symmetry)**:
  `breenBlockThreeDigraph`, `breenBlockThreeDigraph_def`, `breenBlockThreeDigraph_adj`,
  `fin_three_spread_maximizer_witness`.
- **Joint `Fin 6` Kronecker and non-symmetric digraph witness**: `directedCycleSix`,
  `directedCycleSix_def`, `directedCycleSix_adj`, `digraphSpread_directedCycleSix`,
  `fin_six_kronecker_and_nonsymm_digraph_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_05760

open Matrix
open scoped Matrix Kronecker Matrix.Norms.Elementwise

/-! ### Private Helpers -/

private lemma two_mul_three_div_sqrt_three : 2 * (3 : ℝ) / Real.sqrt 3 = 2 * Real.sqrt 3 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']; linarith

private lemma two_mul_six_div_sqrt_three : 2 * (6 : ℝ) / Real.sqrt 3 = 4 * Real.sqrt 3 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne']; linarith

private lemma norm_reindex_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : ‖Matrix.reindex e e M‖ = ‖M‖ :=
  le_antisymm
    ((Matrix.norm_le_iff (norm_nonneg M)).mpr fun i j ↦
      Matrix.norm_apply_le_norm M (i := e.symm i) (j := e.symm j))
    ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j ↦ by
      simpa using Matrix.norm_apply_le_norm (Matrix.reindex e e M) (i := e i) (j := e j))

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

private lemma norm_inv_smul_eq_one {V : Type*} [Fintype V] {M : Matrix V V ℝ} (hM : M ≠ 0) :
    ‖‖M‖⁻¹ • M‖ = 1 := by
  have hpos : 0 < ‖M‖ := norm_pos_iff.mpr hM
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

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

/-! ### 1. Compiling Errata 2–5 Disproofs -/

section ErrataDisproofs

/-- **Erratum disproof (missing right transpose in permutation conjugation)**: for
`σ = finRotate 3`, `A = σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ` is entrywise
nonnegative with `‖A‖ = 1`, yet `¬ A.IsSymm` and
`A.realSpectralSpread ≠ 2 * 3 / √3 * ‖A‖`. -/
theorem erratum_missing_transpose_equality_false :
    let σ : Equiv.Perm (Fin 3) := finRotate 3
    let A : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ
    (∀ i j : Fin 3, 0 ≤ A i j) ∧
      ‖A‖ = 1 ∧
      ¬ A.IsSymm ∧
      A.realSpectralSpread ≠ 2 * (3 : ℝ) / Real.sqrt 3 * ‖A‖ := by
  let σ : Equiv.Perm (Fin 3) := finRotate 3
  let A : Matrix (Fin 3) (Fin 3) ℝ := σ.permMatrix ℝ * breenBlockThree * σ.permMatrix ℝ
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide
  have hA_eq : A = Matrix.of ![![1, 1, 1], ![0, 1, 1], ![1, 1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three, breenBlockThree_eq_of,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hσ.1, hσ.2.1, hσ.2.2]
  have hnn : ∀ i j : Fin 3, 0 ≤ A i j := fun i j ↦ by
    rw [hA_eq]; fin_cases i <;> fin_cases j <;> norm_num
  have hnorm : ‖A‖ = 1 :=
    le_antisymm
      ((Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
        rw [hA_eq]; fin_cases i <;> fin_cases j <;> simp)
      ((by rw [hA_eq]; simp : ‖A 0 0‖ = 1) ▸ Matrix.norm_apply_le_norm A)
  obtain ⟨hnsym, hlt⟩ := not_isSymm_and_spread_lt_permMatrix_mul_same
  have hrhs : 2 * (3 : ℝ) / Real.sqrt 3 * ‖A‖ = 2 * Real.sqrt 3 := by
    rw [hnorm, mul_one, two_mul_three_div_sqrt_three]
  exact ⟨hnn, hnorm, hnsym, hrhs.symm ▸ hlt.ne⟩

/-- **Erratum disproof (zero matrix satisfies unguarded equality when `3 ∤ n`)**: on `Fin 1`,
`A = 0` is symmetric and entrywise nonnegative with
`A.realSpectralSpread = 2 * 1 / √3 * ‖A‖`, yet `¬ (3 ∣ 1)`. -/
theorem erratum_zero_matrix_equality_not_dvd_three :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    A.IsSymm ∧
      (∀ i j : Fin 1, 0 ≤ A i j) ∧
      A.realSpectralSpread = 2 * (1 : ℝ) / Real.sqrt 3 * ‖A‖ ∧
      ¬ (3 ∣ 1) :=
  ⟨isSymm_zero, fun _ _ ↦ le_rfl, by simp, by decide⟩

/-- **Erratum disproof (positive scaling preserves equality without `(0, 1)` entries)**: on
`Fin 3`, `A = (2 : ℝ) • breenBlockThree` is symmetric and entrywise nonnegative with
`A.realSpectralSpread = 2 * 3 / √3 * ‖A‖`, yet `A` is not equal to any unscaled permutation
conjugate `σ.permMatrix ℝ * breenBlockThree * (σ.permMatrix ℝ)ᵀ`. -/
theorem erratum_scaled_matrix_equality_not_zero_one :
    let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • breenBlockThree
    A.IsSymm ∧
      (∀ i j : Fin 3, 0 ≤ A i j) ∧
      A.realSpectralSpread = 2 * (3 : ℝ) / Real.sqrt 3 * ‖A‖ ∧
      ∀ σ : Equiv.Perm (Fin 3), A ≠ σ.permMatrix ℝ * breenBlockThree * (σ.permMatrix ℝ)ᵀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • breenBlockThree
  have hnormA : ‖A‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, norm_breenBlockThree, mul_one]
  have hsp : A.realSpectralSpread = 2 * (3 : ℝ) / Real.sqrt 3 * ‖A‖ := by
    rw [realSpectralSpread_smul, abs_of_pos zero_lt_two, realSpectralSpread_breenBlockThree,
      hnormA, two_mul_three_div_sqrt_three]; ring
  refine ⟨isSymm_breenBlockThree.smul 2,
    fun i j ↦ mul_nonneg zero_le_two (breenBlockThree_nonneg i j), hsp, fun σ hEq ↦ ?_⟩
  have hnorm_rhs : ‖σ.permMatrix ℝ * breenBlockThree * (σ.permMatrix ℝ)ᵀ‖ = 1 := by
    rw [permMatrix_conj_eq_submatrix_self]
    change ‖Matrix.reindex σ.symm σ.symm breenBlockThree‖ = 1
    rw [norm_reindex_eq, norm_breenBlockThree]
  have h21 : (2 : ℝ) = 1 := hnormA.symm.trans ((congrArg norm hEq).trans hnorm_rhs)
  norm_num at h21

/-- **Erratum disproof (symmetric maximizer lower bound fails at `n = 1`)**: on `Fin 1`,
`Matrix.of ![![1]]` belongs to and maximizes `realSpectralSpread` on `symmUnitNonnegSet (Fin 1)`,
yet its spread is strictly less than `2 * 1 / √3 - 1 / (2 * √3 * 1)`. -/
theorem erratum_symm_lower_bound_fails_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    A ∈ symmUnitNonnegSet (Fin 1) ∧
      IsMaxOn realSpectralSpread (symmUnitNonnegSet (Fin 1)) A ∧
      A.realSpectralSpread < 2 * (1 : ℝ) / Real.sqrt 3 - 1 / (2 * Real.sqrt 3 * (1 : ℝ)) := by
  obtain ⟨hmem, hmax, _, hlt⟩ := not_lower_bound_fin_one
  rw [Fintype.card_fin, Nat.cast_one] at hlt
  exact ⟨hmem, hmax, hlt⟩

/-- **Erratum disproof (scale-invariant zero-diagonal ratio admits non-`(0, 1)` maximizers)**:
for every maximizer `A₀` of `realSpectralSpread` on unit-norm zero-diagonal nonnegative matrices
(which exists inside `zeroDiagSymmUnitNonnegSet (Fin n)` for every `76 ≤ n`), `(2 : ℝ) • A₀`
maximizes `M ↦ M.realSpectralSpread / ‖M‖` over all zero-diagonal nonzero nonnegative matrices yet
has `‖(2 : ℝ) • A₀‖ = 2` and is not `(0, 1)`-valued; consequently, no threshold `N₀` makes every
zero-diagonal ratio maximizer an unscaled adjacency conjugate of `splitCliqueIndepJoin n`. -/
theorem erratum_zeroDiag_ratio_maximizer_scaled :
    (∀ ⦃n : ℕ⦄ {A₀ : Matrix (Fin n) (Fin n) ℝ},
      A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} →
      IsMaxOn realSpectralSpread
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀ →
        (2 : ℝ) • A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
            (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} ∧
          IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.realSpectralSpread / ‖M‖)
            {M : Matrix (Fin n) (Fin n) ℝ |
              (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} ((2 : ℝ) • A₀) ∧
          ‖(2 : ℝ) • A₀‖ = 2 ∧
          ¬ ∀ i j : Fin n, ((2 : ℝ) • A₀) i j = 0 ∨ ((2 : ℝ) • A₀) i j = 1) ∧
    (∀ ⦃n : ℕ⦄, 76 ≤ n → ∃ A₀ ∈ zeroDiagSymmUnitNonnegSet (Fin n),
      IsMaxOn realSpectralSpread
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀) ∧
    ¬ ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
        A ∈ {M : Matrix (Fin n) (Fin n) ℝ |
            (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} →
        IsMaxOn (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.realSpectralSpread / ‖M‖)
          {M : Matrix (Fin n) (Fin n) ℝ |
            (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} A →
        ∃ σ : Equiv.Perm (Fin n),
          A = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
            (σ.permMatrix ℝ)ᵀ := by
  have hpart1 {n : ℕ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
      (hA₀_mem : A₀ ∈ {M : Matrix (Fin n) (Fin n) ℝ |
        (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1})
      (hA₀_max : IsMaxOn realSpectralSpread
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀) := by
    obtain ⟨hmem, hmax, hnorm2⟩ := isMaxOn_zeroDiag_ratio_of_smul_unit zero_lt_two hA₀_mem hA₀_max
    have hnot01 : ¬ ∀ i j : Fin n, ((2 : ℝ) • A₀) i j = 0 ∨ ((2 : ℝ) • A₀) i j = 1 := fun h01 ↦ by
      have hle1 : ‖(2 : ℝ) • A₀‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
        rcases h01 i j with h | h <;> rw [h] <;> norm_num
      linarith
    exact And.intro hmem (And.intro hmax (And.intro hnorm2 hnot01))
  have hexists {n : ℕ} (hn : 76 ≤ n) : ∃ A₀ ∈ zeroDiagSymmUnitNonnegSet (Fin n),
      IsMaxOn realSpectralSpread
        {M : Matrix (Fin n) (Fin n) ℝ |
          (∀ i, M i i = 0) ∧ (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} A₀ := by
    have _ : Nontrivial (Fin n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
    obtain ⟨A₀, hA₀_symm, hA₀_smax⟩ := exists_isMaxOn_zeroDiagSymmUnitNonnegSet (Fin n)
    refine ⟨A₀, hA₀_symm, fun M hM ↦ ?_⟩
    change M.realSpectralSpread ≤ A₀.realSpectralSpread
    by_cases hMs : M.IsSymm
    · exact hA₀_smax ⟨hMs, hM.1, hM.2.1, hM.2.2⟩
    · obtain ⟨B, hB_mem, hlt⟩ := exists_zeroDiagSymmUnitNonnegSet_gt_of_not_isSymm
        (by rw [Fintype.card_fin]; exact hn) hM.1 hM.2.1 hM.2.2.le hMs
      have hBA : B.realSpectralSpread ≤ A₀.realSpectralSpread := hA₀_smax hB_mem
      exact hlt.le.trans hBA
  refine ⟨fun _ _ h1 h2 ↦ hpart1 h1 h2, fun _ hn ↦ hexists hn, fun ⟨N₁, hN₁⟩ ↦ ?_⟩
  let m := max N₁ 76
  obtain ⟨A₀, hA₀_symm, hA₀_umax⟩ := hexists (le_max_right N₁ 76)
  rw [mem_zeroDiagSymmUnitNonnegSet_iff] at hA₀_symm
  obtain ⟨h2_mem, h2_max, h2_norm, _⟩ :=
    hpart1 ⟨hA₀_symm.2.1, hA₀_symm.2.2.1, hA₀_symm.2.2.2⟩ hA₀_umax
  obtain ⟨σ, hσ⟩ := hN₁ (le_max_left N₁ 76) h2_mem h2_max
  have hrhs_norm : ‖σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin m).adjMatrix ℝ *
      (σ.permMatrix ℝ)ᵀ‖ = 1 := by
    rw [permMatrix_conj_eq_submatrix_self]
    change ‖Matrix.reindex σ.symm σ.symm ((SimpleGraph.splitCliqueIndepJoin m).adjMatrix ℝ)‖ = 1
    rw [norm_reindex_eq, SimpleGraph.norm_adjMatrix_splitCliqueIndepJoin (by omega)]
  have h21 : (2 : ℝ) = 1 := h2_norm.symm.trans ((congrArg norm hσ).trans hrhs_norm)
  norm_num at h21

end ErrataDisproofs

/-! ### 2. Directed `3`-Cycle Non-Vacuity Witness (Lemma 3 and Corollary 4) -/

section DirectedCycleThreeWitness

/-- Adjacency matrix of the directed `3`-cycle `0 → 1 → 2 → 0`, a canonical non-symmetric
entrywise nonnegative `(0, 1)` matrix with unit elementwise norm and non-real cube-root-of-unity
eigenvalues `(-1 ± i √3) / 2`. -/
def directedCycleThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `directedCycleThree`. -/
theorem directedCycleThree_def :
    directedCycleThree = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  rfl

/-- The directed `3`-cycle adjacency matrix `directedCycleThree` is not symmetric. -/
theorem not_isSymm_directedCycleThree : ¬ directedCycleThree.IsSymm := by
  intro hsymm
  have h01 : directedCycleThree 0 1 = directedCycleThree 1 0 := hsymm.apply 1 0
  simp [directedCycleThree_def] at h01

/-- Every entry of `directedCycleThree` is nonnegative. -/
theorem directedCycleThree_nonneg (i j : Fin 3) : 0 ≤ directedCycleThree i j := by
  fin_cases i <;> fin_cases j <;> simp [directedCycleThree_def]

/-- The elementwise maximum norm of `directedCycleThree` equals `1`. -/
theorem norm_directedCycleThree : ‖directedCycleThree‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.norm_le_iff zero_le_one]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [directedCycleThree_def]
  · have h01 := Matrix.norm_apply_le_norm directedCycleThree (i := 0) (j := 1)
    simpa [directedCycleThree_def] using h01

/-- The primitive cube root of unity `ω = -1 / 2 + (√3 / 2) i` is a complex eigenvalue of
`directedCycleThree` with strictly nonzero imaginary part. -/
theorem cubeRootUnity_mem_spectrum_directedCycleThree :
    (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I ∈
        spectrum ℂ (directedCycleThree.map Complex.ofReal) ∧
      ((-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I).im ≠ 0 := by
  set ω : ℂ := (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
  refine ⟨?_, ?_⟩
  · have hs3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hcyc : ω ^ 2 + ω + 1 = 0 := by
      dsimp only [ω]
      push_cast
      calc
        ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 2 +
            ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) + 1
            = (3 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
        _ = 0 := by rw [hs3, Complex.I_sq]; ring
    have hω3 : ω ^ 3 = 1 := by
      calc
        ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
        _ = 1 := by rw [hcyc, mul_zero, zero_add]
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, ω, ω ^ 2], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      norm_num at h
    · ext i
      fin_cases i <;>
        simp [directedCycleThree_def, mulVec, dotProduct, Fin.sum_univ_three, sq]
      simpa [pow_three] using hω3.symm
  · have him : ω.im = Real.sqrt 3 / 2 := by
      simp [ω]
    rw [him]
    positivity

/-- Concrete instantiation of `nonreal_eigenvalue_norm_sq_and_re_sq_bounds` on the non-symmetric
directed `3`-cycle matrix `directedCycleThree` and its non-real eigenvalue
`ω = -1 / 2 + (√3 / 2) i`. -/
theorem directedCycleThree_norm_sq_and_re_sq_bounds :
    let ω : ℂ := (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
    0 ≤ spreadSlackGamma directedCycleThree ∧
      ‖ω‖ ^ 2 ≤
        min
          (((Fintype.card (Fin 3) : ℝ) ^ 2 +
              (Fintype.card (Fin 3) : ℝ) * perronRoot directedCycleThree -
              2 * perronRoot directedCycleThree ^ 2 -
              spreadSlackGamma directedCycleThree) / 4)
          (perronRoot directedCycleThree ^ 2) ∧
      ω.re ^ 2 ≤
        min
          (((Fintype.card (Fin 3) : ℝ) ^ 2 +
              3 * (Fintype.card (Fin 3) : ℝ) * perronRoot directedCycleThree -
              4 * perronRoot directedCycleThree ^ 2 -
              spreadSlackGamma directedCycleThree) / 8)
          (perronRoot directedCycleThree ^ 2) :=
  nonreal_eigenvalue_norm_sq_and_re_sq_bounds directedCycleThree_nonneg
    norm_directedCycleThree.le cubeRootUnity_mem_spectrum_directedCycleThree.1
    cubeRootUnity_mem_spectrum_directedCycleThree.2

/-- Concrete instantiation of `nonreal_eigenvalue_norm_and_abs_re_bounds` on the non-symmetric
directed `3`-cycle matrix `directedCycleThree` and its non-real eigenvalue
`ω = -1 / 2 + (√3 / 2) i`. -/
theorem directedCycleThree_norm_and_abs_re_bounds :
    let ω : ℂ := (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
    ‖ω‖ ≤ (Fintype.card (Fin 3) : ℝ) / 2 ∧
      |ω.re| ≤ (3 + Real.sqrt 57) / 24 * (Fintype.card (Fin 3) : ℝ) :=
  nonreal_eigenvalue_norm_and_abs_re_bounds directedCycleThree_nonneg
    norm_directedCycleThree.le cubeRootUnity_mem_spectrum_directedCycleThree.1
    cubeRootUnity_mem_spectrum_directedCycleThree.2

end DirectedCycleThreeWitness

/-! ### 3. Unconditional `Fin 3` Joint-Hypothesis Maximizer Witness -/

section FinThreeMaximizerWitness

/-- The symmetric looped `3`-vertex digraph whose adjacency matrix is `Matrix.breenBlockThree`. -/
def breenBlockThreeDigraph : Digraph (Fin 3) where
  Adj u v := u.val < 2 ∨ v.val < 2

/-- Scoped decidability of adjacency in `breenBlockThreeDigraph`. -/
scoped instance instDecidableRelBreenBlockThreeDigraphAdj :
    DecidableRel breenBlockThreeDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < 2 ∨ v.val < 2))

/-- Definitional expansion of `breenBlockThreeDigraph`. -/
theorem breenBlockThreeDigraph_def :
    breenBlockThreeDigraph = ⟨fun u v : Fin 3 ↦ u.val < 2 ∨ v.val < 2⟩ := by
  rfl

@[simp, grind =]
theorem breenBlockThreeDigraph_adj (u v : Fin 3) :
    breenBlockThreeDigraph.Adj u v ↔ u.val < 2 ∨ v.val < 2 :=
  Iff.rfl

private lemma adjMatrix_breenBlockThreeDigraph :
    breenBlockThreeDigraph.adjMatrix ℝ = breenBlockThree := by
  ext u v
  rw [breenBlockThree_def, loopedSplitMatrix_apply]
  by_cases h : u.val < 2 ∨ v.val < 2
  · rw [Digraph.adjMatrix_apply_of_adj (show breenBlockThreeDigraph.Adj u v from h),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [Digraph.adjMatrix_apply_of_not_adj (show ¬ breenBlockThreeDigraph.Adj u v from h),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma realSpectralSpread_le_breenBlockThree {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hnn : ∀ i j : Fin 3, 0 ≤ M i j) (hnorm : ‖M‖ ≤ 1) :
    M.realSpectralSpread ≤ breenBlockThree.realSpectralSpread := by
  have hsym_le : ∀ {B : Matrix (Fin 3) (Fin 3) ℝ},
      B.IsSymm → (∀ i j, 0 ≤ B i j) → ‖B‖ ≤ 1 →
      B.realSpectralSpread ≤ breenBlockThree.realSpectralSpread := fun hBs hBnn hBnorm ↦ by
    have h1 := realSpectralSpread_le_of_card_le_three (by rw [Fintype.card_fin]) hBs hBnn
    rw [Fintype.card_fin, Nat.cast_ofNat, two_mul_three_div_sqrt_three] at h1
    rw [realSpectralSpread_breenBlockThree]
    exact h1.trans (by nlinarith [Real.sqrt_nonneg 3])
  by_cases hMs : M.IsSymm
  · exact hsym_le hMs hnn hnorm
  · obtain ⟨B, hB_mem, hlt⟩ := exists_symmUnitNonnegSet_gt_of_not_isSymm hnn hnorm hMs
    rw [mem_symmUnitNonnegSet_iff] at hB_mem
    exact hlt.le.trans (hsym_le hB_mem.1 hB_mem.2.1 hB_mem.2.2.le)

/-- **Unconditional `Fin 3` joint-hypothesis maximizer witness**: under standard Lean axioms alone,
`Matrix.breenBlockThree` and `breenBlockThreeDigraph` simultaneously witness the joint `IsMaxOn`
hypotheses of Theorem 1(1), Theorem 2(1) (both unit-norm and ratio forms), and the digraph
symmetry theorem on `Fin 3`. -/
theorem fin_three_spread_maximizer_witness :
    (breenBlockThree ∈ symmUnitNonnegSet (Fin 3) ∧
      IsMaxOn realSpectralSpread (symmUnitNonnegSet (Fin 3)) breenBlockThree) ∧
    (breenBlockThree ∈ {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} ∧
      IsMaxOn realSpectralSpread
        {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} breenBlockThree) ∧
    (breenBlockThree ∈ {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} ∧
      IsMaxOn (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.realSpectralSpread / ‖M‖)
        {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ M ≠ 0} breenBlockThree) ∧
    (breenBlockThreeDigraph.IsSymmetric ∧
      ∀ H : Digraph (Fin 3), digraphSpread H ≤ digraphSpread breenBlockThreeDigraph) := by
  have hmem_unit : breenBlockThree ∈
      {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} :=
    ⟨breenBlockThree_nonneg, norm_breenBlockThree⟩
  have hmax_unit : IsMaxOn realSpectralSpread
      {M : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ M i j) ∧ ‖M‖ = 1} breenBlockThree :=
    fun M hM ↦ realSpectralSpread_le_breenBlockThree hM.1 hM.2.le
  have hne0 : breenBlockThree ≠ 0 := fun h0 ↦ by
    have h1 := norm_breenBlockThree
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hsym_digraph : breenBlockThreeDigraph.IsSymmetric :=
    isSymm_adjMatrix_iff_isSymmetric.mp (adjMatrix_breenBlockThreeDigraph ▸ isSymm_breenBlockThree)
  refine ⟨⟨⟨isSymm_breenBlockThree, breenBlockThree_nonneg, norm_breenBlockThree⟩,
      fun M hM ↦ hmax_unit ⟨hM.2.1, hM.2.2⟩⟩,
    ⟨hmem_unit, hmax_unit⟩,
    ⟨⟨breenBlockThree_nonneg, hne0⟩, fun M hM ↦ ?_⟩,
    ⟨hsym_digraph, fun H ↦ ?_⟩⟩
  · change M.realSpectralSpread / ‖M‖ ≤ breenBlockThree.realSpectralSpread / ‖breenBlockThree‖
    have hpos : 0 < ‖M‖ := norm_pos_iff.mpr hM.2
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := ‖M‖⁻¹ • M
    have hM₀_mem : M₀ ∈ {B : Matrix (Fin 3) (Fin 3) ℝ | (∀ i j, 0 ≤ B i j) ∧ ‖B‖ = 1} :=
      ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hM.1 i j), norm_inv_smul_eq_one hM.2⟩
    have hM_eq : M.realSpectralSpread / ‖M‖ = M₀.realSpectralSpread := by
      rw [realSpectralSpread_smul, abs_inv, abs_of_pos hpos, div_eq_inv_mul]
    rw [hM_eq, norm_breenBlockThree, div_one]
    exact hmax_unit hM₀_mem
  · rw [digraphSpread_def, digraphSpread_def, adjMatrix_breenBlockThreeDigraph]
    refine realSpectralSpread_le_breenBlockThree (fun u v ↦ ?_)
      ((Matrix.norm_le_iff zero_le_one).mpr fun u v ↦ ?_)
    · by_cases h : H.Adj u v
      · rw [Digraph.adjMatrix_apply_of_adj h]; exact zero_le_one
      · rw [Digraph.adjMatrix_apply_of_not_adj h]
    · by_cases h : H.Adj u v
      · rw [Digraph.adjMatrix_apply_of_adj h]; norm_num
      · rw [Digraph.adjMatrix_apply_of_not_adj h]; norm_num

end FinThreeMaximizerWitness

/-! ### 4. Joint `Fin 6` Kronecker and Non-Symmetric Digraph Witness -/

section FinSixWitness

/-- The directed `6`-cycle `0 → 1 → 2 → 3 → 4 → 5 → 0` on `Fin 6`, a loopless non-symmetric
`1`-regular digraph whose spectrum consists of the `6`th roots of unity and whose spread is `2`. -/
def directedCycleSix : Digraph (Fin 6) where
  Adj u v := v = finRotate 6 u

/-- Scoped decidability of adjacency in `directedCycleSix`. -/
scoped instance instDecidableRelDirectedCycleSixAdj : DecidableRel directedCycleSix.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v = finRotate 6 u))

/-- Definitional expansion of `directedCycleSix`. -/
theorem directedCycleSix_def :
    directedCycleSix = ⟨fun u v : Fin 6 ↦ v = finRotate 6 u⟩ := by
  rfl

@[simp, grind =]
theorem directedCycleSix_adj (u v : Fin 6) :
    directedCycleSix.Adj u v ↔ v = finRotate 6 u := Iff.rfl

/-- Exact spectral spread of `directedCycleSix`: `digraphSpread directedCycleSix = 2`. -/
theorem digraphSpread_directedCycleSix : digraphSpread directedCycleSix = 2 := by
  rw [digraphSpread_def]
  have hmulVec : ∀ (w : Fin 6 → ℂ) (i : Fin 6),
      (((directedCycleSix.adjMatrix ℝ).map Complex.ofReal) *ᵥ w) i = w (finRotate 6 i) := by
    intro w i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [Finset.sum_eq_single (finRotate 6 i)]
    · have hadj : directedCycleSix.Adj i (finRotate 6 i) := rfl
      rw [Digraph.adjMatrix_apply_of_adj hadj]; simp
    · intro j _ hne
      have hnot : ¬ directedCycleSix.Adj i j := hne
      rw [Digraph.adjMatrix_apply_of_not_adj hnot]; simp
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine le_antisymm ?_ ?_
  · rw [Matrix.realSpectralSpread_le_iff zero_le_two]
    have hmod : ∀ z ∈ spectrum ℂ ((directedCycleSix.adjMatrix ℝ).map Complex.ofReal),
        ‖z‖ ≤ 1 := fun z hz ↦ by
      obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 6 ↦ ‖v i‖)
        Finset.univ_nonempty
      have hpos : 0 < ‖v i₀‖ := by
        by_contra! hle0
        exact hv_ne (funext fun j ↦ norm_le_zero_iff.mp ((hi₀ j (Finset.mem_univ j)).trans hle0))
      have hmul : ‖z‖ * ‖v i₀‖ ≤ 1 * ‖v i₀‖ := by
        calc
          ‖z‖ * ‖v i₀‖ = ‖(z • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          _ = ‖(((directedCycleSix.adjMatrix ℝ).map Complex.ofReal) *ᵥ v) i₀‖ := by rw [hAv]
          _ = ‖v (finRotate 6 i₀)‖ := by rw [hmulVec]
          _ ≤ 1 * ‖v i₀‖ := by rw [one_mul]; exact hi₀ _ (Finset.mem_univ _)
      exact le_of_mul_le_mul_right hmul hpos
    intro lam hlam lam' hlam'
    calc
      ‖lam - lam'‖ ≤ ‖lam‖ + ‖lam'‖ := norm_sub_le lam lam'
      _ ≤ 1 + 1 := add_le_add (hmod lam hlam) (hmod lam' hlam')
      _ = 2 := by norm_num
  · have h1 : (1 : ℂ) ∈ spectrum ℂ ((directedCycleSix.adjMatrix ℝ).map Complex.ofReal) := by
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨fun _ ↦ 1, ?_, ?_⟩
      · intro h0; exact one_ne_zero (congrFun h0 0)
      · ext i; rw [hmulVec]; simp
    have hm1 : (-1 : ℂ) ∈ spectrum ℂ ((directedCycleSix.adjMatrix ℝ).map Complex.ofReal) := by
      let v : Fin 6 → ℂ := ![1, -1, 1, -1, 1, -1]
      have hrot : finRotate 6 0 = 1 ∧ finRotate 6 1 = 2 ∧ finRotate 6 2 = 3 ∧
          finRotate 6 3 = 4 ∧ finRotate 6 4 = 5 ∧ finRotate 6 5 = 0 := by decide
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, ?_, ?_⟩
      · intro h0; exact one_ne_zero (congrFun h0 0)
      · ext i; rw [hmulVec]
        fin_cases i <;>
          simp [v, hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2.1, hrot.2.2.2.2.1, hrot.2.2.2.2.2]
    have hd := Matrix.norm_sub_le_realSpectralSpread h1 hm1
    rwa [show (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) by ring, Complex.norm_ofNat] at hd

/-- **Joint intended-domain non-vacuity witness on `Fin 6`**: on `n = 6` (`3 ∣ 6`), the reindexed
Kronecker product `A₆ = Matrix.reindex (breenKroneckerEquiv 2) (breenKroneckerEquiv 2)
  (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)))` is symmetric and entrywise
nonnegative with `‖A₆‖ = 1` and exact extremal spread `4 * √3 = 2 * 6 / √3 * ‖A₆‖`, whereas the
loopless non-symmetric `6`-cycle digraph `D₆ = directedCycleSix` satisfies
`¬ (D₆.adjMatrix ℝ).IsSymm`, `‖D₆.adjMatrix ℝ‖ = 1`, and strictly smaller spread
`digraphSpread D₆ = 2 < A₆.realSpectralSpread`. -/
theorem fin_six_kronecker_and_nonsymm_digraph_witness :
    let A₆ : Matrix (Fin 6) (Fin 6) ℝ :=
      Matrix.reindex (breenKroneckerEquiv 2) (breenKroneckerEquiv 2)
        (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)))
    let D₆ : Digraph (Fin 6) := directedCycleSix
    A₆.IsSymm ∧
      (∀ i j : Fin 6, 0 ≤ A₆ i j) ∧
      ‖A₆‖ = 1 ∧
      A₆.realSpectralSpread = 4 * Real.sqrt 3 ∧
      A₆.realSpectralSpread = 2 * (6 : ℝ) / Real.sqrt 3 * ‖A₆‖ ∧
      D₆.IsLoopless ∧
      ¬ (D₆.adjMatrix ℝ).IsSymm ∧
      ‖D₆.adjMatrix ℝ‖ = 1 ∧
      digraphSpread D₆ = 2 ∧
      (D₆.adjMatrix ℝ).realSpectralSpread < A₆.realSpectralSpread := by
  let A₆ : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.reindex (breenKroneckerEquiv 2) (breenKroneckerEquiv 2)
      (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)))
  let D₆ : Digraph (Fin 6) := directedCycleSix
  have hA₆_eq : A₆ = loopedSplitMatrix 6 4 :=
    reindex_breenKroneckerEquiv_breenBlockThree_kronecker 2
  have hA₆_symm : A₆.IsSymm := by rw [hA₆_eq]; exact isSymm_loopedSplitMatrix 6 4
  have hA₆_nn : ∀ i j : Fin 6, 0 ≤ A₆ i j := fun i j ↦ by
    rw [hA₆_eq]; exact loopedSplitMatrix_nonneg 6 4 i j
  have hA₆_norm : ‖A₆‖ = 1 := by
    rw [hA₆_eq]; exact norm_loopedSplitMatrix (by norm_num) (by norm_num)
  have hA₆_sp : A₆.realSpectralSpread = 4 * Real.sqrt 3 := by
    rw [hA₆_eq]
    have hsp := realSpectralSpread_loopedSplitMatrix_three_mul (k := 2) (by norm_num)
    have hsp' : (loopedSplitMatrix 6 4).realSpectralSpread = 2 * (6 : ℝ) / Real.sqrt 3 := by
      simpa only [show 3 * 2 = 6 by rfl, show 2 * 2 = 4 by rfl,
        show (3 * (2 : ℕ) : ℝ) = 6 by norm_num] using hsp
    exact hsp'.trans two_mul_six_div_sqrt_three
  have hA₆_eq_bd : A₆.realSpectralSpread = 2 * (6 : ℝ) / Real.sqrt 3 * ‖A₆‖ := by
    rw [hA₆_sp, hA₆_norm, mul_one, two_mul_six_div_sqrt_three]
  have hD₆_loop : D₆.IsLoopless := by
    rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> decide
  have hD₆_nsym : ¬ (D₆.adjMatrix ℝ).IsSymm := by
    rw [isSymm_adjMatrix_iff_isSymmetric, Digraph.isSymmetric_iff]
    intro hsym
    have h01 : D₆.Adj 0 1 := by decide
    exact absurd (hsym h01) (by decide)
  have hD₆_norm : ‖D₆.adjMatrix ℝ‖ = 1 := by
    refine le_antisymm ((Matrix.norm_le_iff zero_le_one).mpr fun u v ↦ ?_) ?_
    · by_cases h : D₆.Adj u v
      · rw [Digraph.adjMatrix_apply_of_adj h]; norm_num
      · rw [Digraph.adjMatrix_apply_of_not_adj h]; norm_num
    · have h01 : D₆.Adj 0 1 := by decide
      simpa only [Digraph.adjMatrix_apply_of_adj h01, norm_one] using
        Matrix.norm_apply_le_norm (D₆.adjMatrix ℝ) (i := 0) (j := 1)
  have hlt : (D₆.adjMatrix ℝ).realSpectralSpread < A₆.realSpectralSpread := by
    rw [← digraphSpread_def, digraphSpread_directedCycleSix, hA₆_sp]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  exact ⟨hA₆_symm, hA₆_nn, hA₆_norm, hA₆_sp, hA₆_eq_bd, hD₆_loop, hD₆_nsym, hD₆_norm,
    digraphSpread_directedCycleSix, hlt⟩

end FinSixWitness

end Papers.arxiv_2508_05760

end
end
