module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21318.Subharmonic

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Subharmonic Block Decoupling and Section 4.1--4.2 Errata

Formalizes the orthogonal similarity block decoupling of the subharmonic Koopman-Hill formulation
(`arXiv:2503.21318v2`, Section 4.1--4.2): odd-block Hill matrices (`oddHillDiag`, `oddHillMatrix`,
`oddHillStack`, `oddHillExtract`, `evenExtract`), permutation similarity `subhPermMatrix`, block
diagonalization of `subhHillMatrix`, `subhHillDiag`, and `subhHillQ` (`main.tex:776`, which holds
identically because both `M` and `Mᵀ` leave the identity stack `subhHillStack` invariant), the
repaired block-difference formula `\label{eq:subh:KoopHill:blocks}`, and compiling counterexamples
for the Section 4.1--4.2 errata on real $T$-periodic systems with $0 < \omega$.

## Main declarations

* **Odd-block & extraction matrices**: `oddHillDiag`, `oddHillDiag_def`, `oddHillDiag_apply`,
  `oddHillDiag_apply_eq`, `oddHillDiag_apply_ne`, `oddHillMatrix`, `oddHillMatrix_def`,
  `oddHillMatrix_apply`, `oddHillStack`, `oddHillStack_def`, `oddHillStack_apply`,
  `oddHillExtract`, `oddHillExtract_def`, `oddHillExtract_apply`, `oddHillExtract_eq_transpose`,
  `evenExtract`, `evenExtract_def`, `rowBlockEntry_evenExtract`, `evenExtract_eq_transpose`.
* **Block decoupling (`\label{eq:subh:KoopHill:blocks}`, L761--L783)**:
  `subhProdEquiv`, `subhPermMatrix`, `subhPermMatrix_def`, `subhPermMatrix_apply`,
  `subhPermMatrix_mul_transpose`, `subhPermMatrix_transpose_mul`,
  `subhPermMatrix_mul_subhHillStack`, `subhPermMatrix_transpose_mul_blockStack`,
  `subhPermMatrix_mul_subhHillMatrix_mul_transpose`, `subhHillMatrix_eq_transpose_mul_fromBlocks`,
  `subhPermMatrix_mul_subhHillDiag_mul_transpose`, `subhHillDiag_eq_transpose_mul_fromBlocks`,
  `subhHillQ_eq_transpose_mul_fromBlocks_mul`, `subhPermMatrix_reindex_fixes_subhHillStack`,
  `oddHillMatrix_eq_submatrix_sub`, `oddHillDiag_eq_submatrix_add`,
  `subharmonicKoopmanHill_eq_block_sub`.
* **Section 4.1--4.2 errata counterexamples**:
  `subhHillMatrix_bottom_right_ne_two_mul_erratum`, `subhHillDiag_two_neg_two_erratum`,
  `oddHillDiag_sub_half_I_omega_erratum`, `subhBlock_plus_erratum_zero`,
  `subhBlock_neg_diag_sign_erratum`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`): Section 4.1 (L635--L654) and
  Section 4.2 (L759--L784).

## Formalization notes

* **Section 4.1 ($\tilde{\mathbf{H}}$ for $N = 1$, Eq. (47))**: bottom-right block writes
  $-2i\omega \mathbf{I}$ instead of $-i\omega \mathbf{I}$
  (`subhHillMatrix_bottom_right_ne_two_mul_erratum`).
* **Section 4.1 ($\tilde{\mathbf{D}}$ display)**: $\tilde{\mathbf{D}}$ writes $N - 1$ instead of
  $-N + 1$ (`subhHillDiag_two_neg_two_erratum`).
* **Section 4.2 ($\hat{\mathbf{D}}$ definition)**: claims $\hat{\mathbf{D}}$ shifts the truncated
  $\mathbf{D}$ by $-0.5 i\omega$ instead of $+0.5$ (`oddHillDiag_sub_half_I_omega_erratum`;
  repaired in `oddHillDiag_eq_submatrix_add`).
* **Section 4.2 (decoupled block projection, Eq. (64))**: writes `+` and $-i\omega \mathbf{D} t$,
  $-i\omega \hat{\mathbf{D}} t$ (`subhBlock_plus_erratum_zero`, `subhBlock_neg_diag_sign_erratum`;
  repaired in `subharmonicKoopmanHill_eq_block_sub`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open scoped Matrix Finset

/-! ### Odd-block matrices and extraction stacks -/

section OddMatrices

/-- Half-integer frequency diagonal matrix $\hat{D}$ on `OddBlockIdx N × Fin n`. -/
noncomputable def oddHillDiag (N n : ℕ) :
    Matrix (OddBlockIdx N × Fin n) (OddBlockIdx N × Fin n) ℂ :=
  Matrix.diagonal fun a ↦ ((a.1.1 : ℤ) : ℂ) + 1 / 2

/-- Definitional unfolding of `oddHillDiag`. -/
theorem oddHillDiag_def (N n : ℕ) : oddHillDiag N n =
    Matrix.diagonal fun a : OddBlockIdx N × Fin n ↦ ((a.1.1 : ℤ) : ℂ) + 1 / 2 := rfl

/-- Entrywise evaluation of `oddHillDiag`. -/
theorem oddHillDiag_apply (N n : ℕ) (a b : OddBlockIdx N × Fin n) :
    oddHillDiag N n a b = if a = b then ((a.1.1 : ℤ) : ℂ) + 1 / 2 else 0 :=
  Matrix.diagonal_apply _ _ _

/-- Diagonal entry evaluation of `oddHillDiag`. -/
@[simp, grind =] theorem oddHillDiag_apply_eq (N n : ℕ) (a : OddBlockIdx N × Fin n) :
    oddHillDiag N n a a = ((a.1.1 : ℤ) : ℂ) + 1 / 2 := Matrix.diagonal_apply_eq _ _

/-- Off-diagonal entry evaluation of `oddHillDiag`. -/
@[simp, grind =] theorem oddHillDiag_apply_ne (N n : ℕ) {a b : OddBlockIdx N × Fin n} (h : a ≠ b) :
    oddHillDiag N n a b = 0 := Matrix.diagonal_apply_ne _ h

/-- Odd-block Hill matrix $\hat{H}$ of size $2nN \times 2nN$ with half-integer frequency shifts. -/
noncomputable def oddHillMatrix (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (OddBlockIdx N × Fin n) (OddBlockIdx N × Fin n) ℂ :=
  Matrix.of (fun a b ↦ Jc (a.1.1 - b.1.1) a.2 b.2) - (Complex.I * (ω : ℂ)) • oddHillDiag N n

/-- Definitional unfolding of `oddHillMatrix`. -/
theorem oddHillMatrix_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    oddHillMatrix N ω Jc = Matrix.of (fun a b ↦ Jc (a.1.1 - b.1.1) a.2 b.2) -
      (Complex.I * (ω : ℂ)) • oddHillDiag N n := rfl

/-- Entrywise evaluation of `oddHillMatrix`. -/
@[simp, grind =] theorem oddHillMatrix_apply (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (a b : OddBlockIdx N × Fin n) :
    oddHillMatrix N ω Jc a b = Jc (a.1.1 - b.1.1) a.2 b.2 -
      if a = b then Complex.I * (ω : ℂ) * (((a.1.1 : ℤ) : ℂ) + 1 / 2) else 0 := by
  rw [oddHillMatrix_def, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, oddHillDiag_apply,
    smul_eq_mul]; by_cases hab : a = b <;> simp [hab, mul_assoc]

/-- Vertical stack $\hat{W}$ of $2N$ identity blocks indexed by `OddBlockIdx N`. -/
def oddHillStack (N n : ℕ) : Matrix (OddBlockIdx N × Fin n) (Fin n) ℂ :=
  Matrix.of fun a s ↦ (1 : Matrix (Fin n) (Fin n) ℂ) a.2 s

/-- Definitional unfolding of `oddHillStack`. -/
theorem oddHillStack_def (N n : ℕ) :
    oddHillStack N n = Matrix.of fun a s ↦ (1 : Matrix (Fin n) (Fin n) ℂ) a.2 s := rfl

/-- Entrywise evaluation of `oddHillStack`. -/
@[simp, grind =] theorem oddHillStack_apply (N n : ℕ) (a : OddBlockIdx N × Fin n) (s : Fin n) :
    oddHillStack N n a s = if a.2 = s then 1 else 0 := by
  rw [oddHillStack_def, Matrix.of_apply, Matrix.one_apply]

/-- Horizontal stack $\hat{W}^T$ of $2N$ identity blocks indexed by `OddBlockIdx N`. -/
def oddHillExtract (N n : ℕ) : Matrix (Fin n) (OddBlockIdx N × Fin n) ℂ :=
  Matrix.of fun r b ↦ (1 : Matrix (Fin n) (Fin n) ℂ) r b.2

/-- Definitional unfolding of `oddHillExtract`. -/
theorem oddHillExtract_def (N n : ℕ) :
    oddHillExtract N n = Matrix.of fun r b ↦ (1 : Matrix (Fin n) (Fin n) ℂ) r b.2 := rfl

/-- Entrywise evaluation of `oddHillExtract`. -/
@[simp, grind =] theorem oddHillExtract_apply (N n : ℕ) (r : Fin n) (b : OddBlockIdx N × Fin n) :
    oddHillExtract N n r b = if r = b.2 then 1 else 0 := by
  rw [oddHillExtract_def, Matrix.of_apply, Matrix.one_apply]

/-- `oddHillExtract N n` is the transpose of `oddHillStack N n`. -/
theorem oddHillExtract_eq_transpose (N n : ℕ) : oddHillExtract N n = (oddHillStack N n)ᵀ := by
  ext r b; simp [eq_comm]

/-- Horizontal stack $W^T$ of $2N + 1$ identity blocks indexed by `BlockIdx N`. -/
def evenExtract (N n : ℕ) : Matrix (Fin n) (BlockIdx N × Fin n) ℂ :=
  ofRowBlocks fun _ : BlockIdx N ↦ (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Definitional unfolding of `evenExtract`. -/
theorem evenExtract_def (N n : ℕ) :
    evenExtract N n = ofRowBlocks fun _ : BlockIdx N ↦ (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- Row block entry evaluation of `evenExtract`. -/
@[simp, grind =] theorem rowBlockEntry_evenExtract (N n : ℕ) (j : BlockIdx N) :
    rowBlockEntry (evenExtract N n) j = 1 := by rw [evenExtract_def, rowBlockEntry_ofRowBlocks]

/-- `evenExtract N n` is the transpose of `hillStack N n`. -/
theorem evenExtract_eq_transpose (N n : ℕ) : evenExtract N n = (hillStack N n)ᵀ := by
  ext r ⟨j, s⟩; rw [← rowBlockEntry_apply (evenExtract N n), rowBlockEntry_evenExtract,
    Matrix.transpose_apply, ← colBlockEntry_apply (hillStack N n), colBlockEntry_hillStack]
  simp [Matrix.one_apply, eq_comm]

end OddMatrices

/-! ### Block decoupling and counterexamples -/

section BlockDecoupling

/-- Product equivalence splitting `BlockIdx (2 * N) × Fin n` into even and odd blocks. -/
def subhProdEquiv (N n : ℕ) :
    (BlockIdx (2 * N) × Fin n) ≃ (BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n) :=
  ((subhSplitEquiv N).prodCongr (Equiv.refl (Fin n))).trans
    (Equiv.sumProdDistrib (BlockIdx N) (OddBlockIdx N) (Fin n))

/-- Inverse of `subhProdEquiv N n` on `Sum.inl (k, r)`. -/
@[simp] theorem subhProdEquiv_symm_inl {N n : ℕ} (k : BlockIdx N) (r : Fin n) :
    (subhProdEquiv N n).symm (Sum.inl (k, r)) = (evenBlockIdx k, r) := rfl

/-- Inverse of `subhProdEquiv N n` on `Sum.inr (k, r)`. -/
@[simp] theorem subhProdEquiv_symm_inr {N n : ℕ} (k : OddBlockIdx N) (r : Fin n) :
    (subhProdEquiv N n).symm (Sum.inr (k, r)) = (oddBlockIdx k, r) := rfl

/-- Orthogonal permutation matrix $M$ reordering `BlockIdx (2 * N) × Fin n` into even and odd
blocks. -/
def subhPermMatrix (N n : ℕ) :
    Matrix ((BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n)) (BlockIdx (2 * N) × Fin n) ℂ :=
  Matrix.of fun a b ↦ if (subhProdEquiv N n).symm a = b then 1 else 0

/-- Definitional unfolding of `subhPermMatrix`. -/
theorem subhPermMatrix_def (N n : ℕ) : subhPermMatrix N n =
    Matrix.of fun a b ↦ if (subhProdEquiv N n).symm a = b then 1 else 0 := rfl

/-- Entrywise evaluation of `subhPermMatrix`. -/
@[simp, grind =] theorem subhPermMatrix_apply (N n : ℕ)
    (a : (BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n)) (b : BlockIdx (2 * N) × Fin n) :
    subhPermMatrix N n a b = if (subhProdEquiv N n).symm a = b then 1 else 0 := rfl

/-- Orthogonality of `subhPermMatrix`: `M * Mᵀ = 1`. -/
theorem subhPermMatrix_mul_transpose (N n : ℕ) :
    subhPermMatrix N n * (subhPermMatrix N n)ᵀ = 1 := by
  ext a₁ a₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsingle : ∀ b : BlockIdx (2 * N) × Fin n,
      subhPermMatrix N n a₁ b * (subhPermMatrix N n)ᵀ b a₂ =
        if b = (subhProdEquiv N n).symm a₁ then if a₁ = a₂ then (1 : ℂ) else 0 else 0 := by
    intro b; rw [Matrix.transpose_apply, subhPermMatrix_apply, subhPermMatrix_apply]
    by_cases hb : b = (subhProdEquiv N n).symm a₁
    · subst hb; simp [(subhProdEquiv N n).symm.injective.eq_iff, eq_comm]
    · simp [hb, eq_comm]
  simp_rw [hsingle]; simp

/-- Orthogonality of `subhPermMatrix`: `Mᵀ * M = 1`. -/
theorem subhPermMatrix_transpose_mul (N n : ℕ) :
    (subhPermMatrix N n)ᵀ * subhPermMatrix N n = 1 := by
  ext b₁ b₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsingle : ∀ a : (BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n),
      (subhPermMatrix N n)ᵀ b₁ a * subhPermMatrix N n a b₂ =
        if a = subhProdEquiv N n b₁ then if b₁ = b₂ then (1 : ℂ) else 0 else 0 := by
    intro a; rw [Matrix.transpose_apply, subhPermMatrix_apply, subhPermMatrix_apply]
    by_cases ha : a = subhProdEquiv N n b₁
    · subst ha; simp
    · have hne : (subhProdEquiv N n).symm a ≠ b₁ := fun heq ↦
        ha ((subhProdEquiv N n).symm_apply_eq.1 heq)
      simp [ha, hne]
  simp_rw [hsingle]; simp

private lemma subhPermMatrix_conj (N n : ℕ)
    (A : Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ) :
    subhPermMatrix N n * A * (subhPermMatrix N n)ᵀ =
      Matrix.reindex (subhProdEquiv N n) (subhProdEquiv N n) A := by
  ext a₁ a₂; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hright (b : BlockIdx (2 * N) × Fin n) :
      (A * (subhPermMatrix N n)ᵀ) b a₂ = A b ((subhProdEquiv N n).symm a₂) := by
    rw [Matrix.mul_apply]; refine (Finset.sum_eq_single ((subhProdEquiv N n).symm a₂)
      (fun c _ hc ↦ by simp [Matrix.transpose_apply, subhPermMatrix_apply, hc.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    simp [Matrix.transpose_apply, subhPermMatrix_apply]
  simp_rw [hright]; refine (Finset.sum_eq_single ((subhProdEquiv N n).symm a₁)
    (fun b _ hb ↦ by simp [subhPermMatrix_apply, hb.symm])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_; simp [subhPermMatrix_apply]

private lemma eq_transpose_mul_of_perm_conj {N n : ℕ}
    {A : Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ}
    {B : Matrix ((BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n))
      ((BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n)) ℂ}
    (h : subhPermMatrix N n * A * (subhPermMatrix N n)ᵀ = B) :
    A = (subhPermMatrix N n)ᵀ * B * subhPermMatrix N n := by
  calc
    A = ((subhPermMatrix N n)ᵀ * subhPermMatrix N n) * A *
        ((subhPermMatrix N n)ᵀ * subhPermMatrix N n) := by
      rw [subhPermMatrix_transpose_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (subhPermMatrix N n)ᵀ * (subhPermMatrix N n * A * (subhPermMatrix N n)ᵀ) *
        subhPermMatrix N n := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

private lemma evenBlockIdx_ne_odd {N : ℕ} (j : BlockIdx N) (k : OddBlockIdx N) :
    evenBlockIdx j ≠ oddBlockIdx k := by
  intro h; have := congrArg Subtype.val h; simp only [coe_evenBlockIdx, coe_oddBlockIdx] at this
  omega

private lemma evenBlockIdx_eq_iff {N : ℕ} {j k : BlockIdx N} :
    evenBlockIdx j = evenBlockIdx k ↔ j = k :=
  ⟨fun h ↦ Subtype.ext (by
    have := congrArg Subtype.val h; simp only [coe_evenBlockIdx] at this; omega), fun h ↦ h ▸ rfl⟩

private lemma oddBlockIdx_eq_iff {N : ℕ} {j k : OddBlockIdx N} :
    oddBlockIdx j = oddBlockIdx k ↔ j = k :=
  ⟨fun h ↦ Subtype.ext (by
    have := congrArg Subtype.val h; simp only [coe_oddBlockIdx] at this; omega), fun h ↦ h ▸ rfl⟩

/-- Orthogonal similarity block diagonalization of `subhHillMatrix` into
`Matrix.fromBlocks (hillMatrix N ω Jc) 0 0 (oddHillMatrix N ω Jc)`. -/
theorem subhPermMatrix_mul_subhHillMatrix_mul_transpose (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    subhPermMatrix N n * subhHillMatrix N ω Jc * (subhPermMatrix N n)ᵀ =
      Matrix.fromBlocks (hillMatrix N ω Jc) 0 0 (oddHillMatrix N ω Jc) := by
  rw [subhPermMatrix_conj]; ext a₁ a₂; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases a₁ with ⟨j, r⟩ | ⟨j, r⟩ <;> rcases a₂ with ⟨k, s⟩ | ⟨k, s⟩
  · simp only [subhProdEquiv_symm_inl, Matrix.fromBlocks_apply₁₁]
    rw [← blockEntry_apply (subhHillMatrix N ω Jc), blockEntry_subhHillMatrix,
      ← blockEntry_apply (hillMatrix N ω Jc), blockEntry_hillMatrix]
    simp only [coe_evenBlockIdx, Matrix.sub_apply, evenBlockIdx_eq_iff,
      show 2 * j.1 - 2 * k.1 = 2 * (j.1 - k.1) by ring, subhCoeff_two_mul]
    by_cases hjk : j = k <;> simp [*]
  · simp only [subhProdEquiv_symm_inl, subhProdEquiv_symm_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    rw [← blockEntry_apply (subhHillMatrix N ω Jc), blockEntry_subhHillMatrix, coe_evenBlockIdx,
      coe_oddBlockIdx, ite_eq_right_iff.2 (fun h ↦ absurd h (evenBlockIdx_ne_odd j k)), sub_zero,
      show 2 * j.1 - (2 * k.1 + 1) = 2 * (j.1 - k.1 - 1) + 1 by ring,
      subhCoeff_two_mul_add_one, Matrix.zero_apply]
  · simp only [subhProdEquiv_symm_inr, subhProdEquiv_symm_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    rw [← blockEntry_apply (subhHillMatrix N ω Jc), blockEntry_subhHillMatrix, coe_oddBlockIdx,
      coe_evenBlockIdx, ite_eq_right_iff.2 (fun h ↦ absurd h.symm (evenBlockIdx_ne_odd k j)),
      sub_zero, show 2 * j.1 + 1 - 2 * k.1 = 2 * (j.1 - k.1) + 1 by ring,
      subhCoeff_two_mul_add_one, Matrix.zero_apply]
  · simp only [subhProdEquiv_symm_inr, Matrix.fromBlocks_apply₂₂]
    rw [← blockEntry_apply (subhHillMatrix N ω Jc), blockEntry_subhHillMatrix, oddHillMatrix_apply]
    simp only [coe_oddBlockIdx, Matrix.sub_apply, oddBlockIdx_eq_iff,
      show 2 * j.1 + 1 - (2 * k.1 + 1) = 2 * (j.1 - k.1) by ring, subhCoeff_two_mul]
    by_cases hjk : j = k
    · subst hjk; by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]; push_cast; ring
      · simp [hrs, show ((j, r) : OddBlockIdx N × Fin n) ≠ (j, s) from fun h ↦
          hrs (congrArg Prod.snd h)]
    · simp [hjk, show ((j, r) : OddBlockIdx N × Fin n) ≠ (k, s) from fun h ↦
        hjk (congrArg Prod.fst h)]

/-- Block-diagonal factorization $\tilde{H} = M^T \mathrm{diag}(H, \hat{H}) M$. -/
theorem subhHillMatrix_eq_transpose_mul_fromBlocks (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) : subhHillMatrix N ω Jc = (subhPermMatrix N n)ᵀ *
      Matrix.fromBlocks (hillMatrix N ω Jc) 0 0 (oddHillMatrix N ω Jc) * subhPermMatrix N n :=
  eq_transpose_mul_of_perm_conj (subhPermMatrix_mul_subhHillMatrix_mul_transpose N ω Jc)

/-- Orthogonal similarity block diagonalization of `subhHillDiag` into
`Matrix.fromBlocks (hillDiag N n) 0 0 (oddHillDiag N n)`. -/
theorem subhPermMatrix_mul_subhHillDiag_mul_transpose (N n : ℕ) :
    subhPermMatrix N n * subhHillDiag N n * (subhPermMatrix N n)ᵀ =
      Matrix.fromBlocks (hillDiag N n) 0 0 (oddHillDiag N n) := by
  rw [subhPermMatrix_conj]; ext a₁ a₂; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases a₁ with ⟨j, r⟩ | ⟨j, r⟩ <;> rcases a₂ with ⟨k, s⟩ | ⟨k, s⟩
  · simp only [subhProdEquiv_symm_inl, Matrix.fromBlocks_apply₁₁]
    rw [← blockEntry_apply (subhHillDiag N n), blockEntry_subhHillDiag,
      ← blockEntry_apply (hillDiag N n), blockEntry_hillDiag]
    simp only [evenBlockIdx_eq_iff, coe_evenBlockIdx]; by_cases hjk : j = k <;> simp [*]
  · simp only [subhProdEquiv_symm_inl, subhProdEquiv_symm_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
    rw [← blockEntry_apply (subhHillDiag N n), blockEntry_subhHillDiag,
      ite_eq_right_iff.2 (fun h ↦ absurd h (evenBlockIdx_ne_odd j k)), Matrix.zero_apply]
  · simp only [subhProdEquiv_symm_inr, subhProdEquiv_symm_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    rw [← blockEntry_apply (subhHillDiag N n), blockEntry_subhHillDiag,
      ite_eq_right_iff.2 (fun h ↦ absurd h.symm (evenBlockIdx_ne_odd k j)), Matrix.zero_apply]
  · simp only [subhProdEquiv_symm_inr, Matrix.fromBlocks_apply₂₂]
    rw [← blockEntry_apply (subhHillDiag N n), blockEntry_subhHillDiag, oddHillDiag_apply]
    simp only [oddBlockIdx_eq_iff, coe_oddBlockIdx]; by_cases hjk : j = k
    · subst hjk; by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]; push_cast; ring
      · simp [hrs, show ((j, r) : OddBlockIdx N × Fin n) ≠ (j, s) from fun h ↦
          hrs (congrArg Prod.snd h)]
    · simp [hjk, show ((j, r) : OddBlockIdx N × Fin n) ≠ (k, s) from fun h ↦
        hjk (congrArg Prod.fst h)]

/-- Block-diagonal factorization $\tilde{D} = M^T \mathrm{diag}(D, \hat{D}) M$. -/
theorem subhHillDiag_eq_transpose_mul_fromBlocks (N n : ℕ) : subhHillDiag N n =
    (subhPermMatrix N n)ᵀ * Matrix.fromBlocks (hillDiag N n) 0 0 (oddHillDiag N n) *
      subhPermMatrix N n :=
  eq_transpose_mul_of_perm_conj (subhPermMatrix_mul_subhHillDiag_mul_transpose N n)

/-- Relation between `oddHillMatrix` and `hillMatrix` after dropping block row/column `N` and
subtracting `(1 / 2) * I * ω` on the diagonal. -/
theorem oddHillMatrix_eq_submatrix_sub (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    let emb : OddBlockIdx N × Fin n → BlockIdx N × Fin n := fun a ↦
      (⟨a.1.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 a.1.2).1,
        by linarith [(Finset.mem_Icc.1 a.1.2).2]⟩⟩, a.2)
    oddHillMatrix N ω Jc =
      (hillMatrix N ω Jc).submatrix emb emb - ((1 / 2 : ℂ) * Complex.I * (ω : ℂ)) • 1 := by
  intro emb; ext ⟨j, r⟩ ⟨k, s⟩
  rw [oddHillMatrix_apply, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ← blockEntry_apply (hillMatrix N ω Jc), blockEntry_hillMatrix]
  dsimp [emb]; by_cases hjk : j = k
  · subst hjk; by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]; ring
    · simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne hrs, smul_zero, sub_zero,
        show ((j, r) : OddBlockIdx N × Fin n) ≠ (j, s) from fun h ↦ hrs (congrArg Prod.snd h),
        mul_zero]
  · have h1 : (⟨j.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 j.2).1,
        by linarith [(Finset.mem_Icc.1 j.2).2]⟩⟩ : BlockIdx N) ≠
        ⟨k.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 k.2).1,
          by linarith [(Finset.mem_Icc.1 k.2).2]⟩⟩ :=
      fun h ↦ hjk (Subtype.ext (by simpa using congrArg Subtype.val h))
    have h2 : ((j, r) : OddBlockIdx N × Fin n) ≠ (k, s) := fun h ↦ hjk (congrArg Prod.fst h)
    simp only [ite_eq_right_iff.2 (fun h ↦ absurd h h1), ite_eq_right_iff.2 (fun h ↦ absurd h h2),
      Matrix.zero_apply, sub_zero, mul_zero]

/-- Relation between `oddHillDiag` and `hillDiag` after dropping block row/column `N`:
`oddHillDiag N n` adds `1 / 2` to the diagonal entries. -/
theorem oddHillDiag_eq_submatrix_add (N n : ℕ) :
    let emb : OddBlockIdx N × Fin n → BlockIdx N × Fin n := fun a ↦
      (⟨a.1.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 a.1.2).1,
        by linarith [(Finset.mem_Icc.1 a.1.2).2]⟩⟩, a.2)
    oddHillDiag N n = (hillDiag N n).submatrix emb emb + (1 / 2 : ℂ) • 1 := by
  intro emb; ext ⟨j, r⟩ ⟨k, s⟩
  rw [oddHillDiag_apply, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, ← blockEntry_apply (hillDiag N n), blockEntry_hillDiag]
  dsimp [emb]; by_cases hjk : j = k
  · subst hjk; by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, show ((j, r) : OddBlockIdx N × Fin n) ≠ (j, s) from fun h ↦
        hrs (congrArg Prod.snd h)]
  · have h1 : (⟨j.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 j.2).1,
        by linarith [(Finset.mem_Icc.1 j.2).2]⟩⟩ : BlockIdx N) ≠
        ⟨k.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 k.2).1,
          by linarith [(Finset.mem_Icc.1 k.2).2]⟩⟩ :=
      fun h ↦ hjk (Subtype.ext (by simpa using congrArg Subtype.val h))
    have h2 : ((j, r) : OddBlockIdx N × Fin n) ≠ (k, s) := fun h ↦ hjk (congrArg Prod.fst h)
    simp [h1, h2]

private lemma exp_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (D : Matrix β β ℂ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp D) := by
  ext (i | i) (j | j)
  · rw [Matrix.fromBlocks_apply₁₁]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ A (Sum.inl i) (Sum.inl j) i j fun k ↦ by
      rw [Matrix.fromBlocks_diagonal_pow, Matrix.fromBlocks_apply₁₁]
  · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hs := Matrix.exp_series_hasSum_exp_apply (Matrix.fromBlocks A 0 0 D)
      (Sum.inl i) (Sum.inr j)
    have h0 : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((Matrix.fromBlocks A 0 0 D) ^ k)
        (Sum.inl i) (Sum.inr j)) = 0 := by ext k; simp [Matrix.fromBlocks_diagonal_pow]
    rw [h0] at hs; exact hs.unique hasSum_zero
  · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hs := Matrix.exp_series_hasSum_exp_apply (Matrix.fromBlocks A 0 0 D)
      (Sum.inr i) (Sum.inl j)
    have h0 : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((Matrix.fromBlocks A 0 0 D) ^ k)
        (Sum.inr i) (Sum.inl j)) = 0 := by ext k; simp [Matrix.fromBlocks_diagonal_pow]
    rw [h0] at hs; exact hs.unique hasSum_zero
  · rw [Matrix.fromBlocks_apply₂₂]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq _ D (Sum.inr i) (Sum.inr j) i j fun k ↦ by
      rw [Matrix.fromBlocks_diagonal_pow, Matrix.fromBlocks_apply₂₂]

private lemma exp_subhPermMatrix_conj (N n : ℕ)
    (A : Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ) :
    subhPermMatrix N n * NormedSpace.exp A * (subhPermMatrix N n)ᵀ =
      NormedSpace.exp (subhPermMatrix N n * A * (subhPermMatrix N n)ᵀ) := by
  rw [subhPermMatrix_conj, subhPermMatrix_conj]; ext a₁ a₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Matrix.exp_apply_eq_of_forall_pow_apply_eq A
    (Matrix.reindex (subhProdEquiv N n) (subhProdEquiv N n) A)
    ((subhProdEquiv N n).symm a₁) ((subhProdEquiv N n).symm a₂) a₁ a₂ fun k ↦ ?_
  rw [← Matrix.coe_reindexAlgEquiv ℂ ℂ (subhProdEquiv N n), ← map_pow,
    Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma rowSumElim_mul_fromBlocks_mul_sumElim {α β γ : Type*} [Fintype α] [Fintype β]
    (C₁ : Matrix γ α ℂ) (C₂ : Matrix γ β ℂ) (A₁ : Matrix α α ℂ) (A₂ : Matrix β β ℂ)
    (Q₁ : Matrix α γ ℂ) (Q₂ : Matrix β γ ℂ) :
    Matrix.of (fun r a ↦ Sum.elim (C₁ r) (C₂ r) a) * Matrix.fromBlocks A₁ 0 0 A₂ *
        Matrix.of (Sum.elim Q₁ Q₂) = C₁ * A₁ * Q₁ + C₂ * A₂ * Q₂ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  change (∑ x, (∑ a₁, C₁ r a₁ * A₁ a₁ x) * Q₁ x s) +
      (∑ x, (∑ a₂, C₂ r a₂ * A₂ a₂ x) * Q₂ x s) = _
  rfl

private lemma perm_transpose_mul_perm_mul {N n : ℕ} {β : Type*}
    (X : Matrix (BlockIdx (2 * N) × Fin n) β ℂ) :
    (subhPermMatrix N n)ᵀ * (subhPermMatrix N n * X) = X := by
  rw [← Matrix.mul_assoc, subhPermMatrix_transpose_mul, Matrix.one_mul]

/-- Reordering the vertical identity stack `subhHillStack N n` by `subhPermMatrix N n` produces the
concatenated identity stacks `hillStack N n` and `oddHillStack N n`. -/
theorem subhPermMatrix_mul_subhHillStack (N n : ℕ) :
    subhPermMatrix N n * subhHillStack N n =
      Matrix.of (Sum.elim (hillStack N n) (oddHillStack N n)) := by
  ext (⟨j, r⟩ | ⟨k, r⟩) s <;> rw [Matrix.mul_apply]
  · refine (Finset.sum_eq_single (evenBlockIdx j, r)
      (fun b _ hb ↦ by simp [subhPermMatrix_apply, hb.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    simp only [subhPermMatrix_apply, subhProdEquiv_symm_inl, ↓reduceIte, one_mul, Matrix.of_apply]
    change subhHillStack N n (evenBlockIdx j, r) s = hillStack N n (j, r) s
    rw [← colBlockEntry_apply (subhHillStack N n), colBlockEntry_subhHillStack,
      ← colBlockEntry_apply (hillStack N n), colBlockEntry_hillStack]
  · refine (Finset.sum_eq_single (oddBlockIdx k, r)
      (fun b _ hb ↦ by simp [subhPermMatrix_apply, hb.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    simp only [subhPermMatrix_apply, subhProdEquiv_symm_inr, ↓reduceIte, one_mul, Matrix.of_apply]
    change subhHillStack N n (oddBlockIdx k, r) s = oddHillStack N n (k, r) s
    rw [← colBlockEntry_apply (subhHillStack N n), colBlockEntry_subhHillStack,
      oddHillStack_apply, Matrix.one_apply]

/-- Applying `(subhPermMatrix N n)ᵀ` to the concatenated even/odd identity stacks recovers
`subhHillStack N n`. -/
theorem subhPermMatrix_transpose_mul_blockStack (N n : ℕ) :
    (subhPermMatrix N n)ᵀ * Matrix.of (Sum.elim (hillStack N n) (oddHillStack N n)) =
      subhHillStack N n := by
  rw [← subhPermMatrix_mul_subhHillStack, perm_transpose_mul_perm_mul]

/-- Any block-level square reindexing of `subhPermMatrix N n` preserves the vertical identity stack
under both left multiplication by `P` and left multiplication by `Pᵀ`. -/
theorem subhPermMatrix_reindex_fixes_subhHillStack (N n : ℕ)
    (e : (BlockIdx N) ⊕ (OddBlockIdx N) ≃ BlockIdx (2 * N)) :
    let eProd : ((BlockIdx N × Fin n) ⊕ (OddBlockIdx N × Fin n)) ≃ (BlockIdx (2 * N) × Fin n) :=
      (Equiv.sumProdDistrib (BlockIdx N) (OddBlockIdx N) (Fin n)).symm.trans
        (e.prodCongr (Equiv.refl (Fin n)))
    let P : Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ :=
      Matrix.reindex eProd (Equiv.refl _) (subhPermMatrix N n)
    P * subhHillStack N n = subhHillStack N n ∧ Pᵀ * subhHillStack N n = subhHillStack N n := by
  intro eProd P
  have hP_apply (a b : BlockIdx (2 * N) × Fin n) :
      P a b = if (subhProdEquiv N n).symm (eProd.symm a) = b then 1 else 0 := rfl
  have hW_apply (b : BlockIdx (2 * N) × Fin n) (s : Fin n) :
      subhHillStack N n b s = if b.2 = s then 1 else 0 := by
    rw [← colBlockEntry_apply (subhHillStack N n), colBlockEntry_subhHillStack, Matrix.one_apply]
  have hsnd_eProd (a : BlockIdx (2 * N) × Fin n) :
      ((subhProdEquiv N n).symm (eProd.symm a)).2 = a.2 := by
    rcases a with ⟨j, r⟩
    cases h : e.symm j with
    | inl k =>
      have he : eProd.symm (j, r) = Sum.inl (k, r) := by
        simp [eProd, h]
      rw [he, subhProdEquiv_symm_inl]
    | inr k =>
      have he : eProd.symm (j, r) = Sum.inr (k, r) := by
        simp [eProd, h]
      rw [he, subhProdEquiv_symm_inr]
  have hsnd_eProd_fwd (b : BlockIdx (2 * N) × Fin n) :
      (eProd (subhProdEquiv N n b)).2 = b.2 := by
    let a := eProd (subhProdEquiv N n b)
    have h1 := hsnd_eProd a
    simpa [a] using h1.symm
  refine ⟨?_, ?_⟩
  · ext a s; rw [Matrix.mul_apply, hW_apply]
    refine (Finset.sum_eq_single ((subhProdEquiv N n).symm (eProd.symm a))
      (fun b _ hb ↦ by simp [hP_apply, hb.symm])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    simp only [hP_apply, ↓reduceIte, one_mul, hW_apply, hsnd_eProd]
  · ext a s; rw [Matrix.mul_apply, hW_apply]
    refine (Finset.sum_eq_single (eProd (subhProdEquiv N n a))
      (fun b _ hb ↦ by
        have hne : (subhProdEquiv N n).symm (eProd.symm b) ≠ a := fun heq ↦ by
          apply hb
          have h1 : eProd.symm b = subhProdEquiv N n a :=
            (subhProdEquiv N n).symm_apply_eq.1 heq
          exact (eProd.symm_apply_eq).1 h1
        simp [Matrix.transpose_apply, hP_apply, hne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    simp only [Matrix.transpose_apply, hP_apply, Equiv.symm_apply_apply, ↓reduceIte, one_mul,
      hW_apply, hsnd_eProd_fwd]

/-- Block-decoupled matrix-exponential representation of `subhHillQ N ω Jc t`:
`subhHillQ N ω Jc t = Mᵀ * diag(exp(i ω D t) * exp(H t), exp(i ω D̂ t) * exp(Ĥ t)) * M * W̃`. -/
theorem subhHillQ_eq_transpose_mul_fromBlocks_mul (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    subhHillQ N ω Jc t =
      (subhPermMatrix N n)ᵀ *
        Matrix.fromBlocks
          (NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
            NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) 0 0
          (NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • oddHillDiag N n) *
            NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) *
        (subhPermMatrix N n * subhHillStack N n) := by
  let M := subhPermMatrix N n; let c : ℂ := Complex.I * (ω : ℂ) * (t : ℂ)
  have hD : M * NormedSpace.exp (c • subhHillDiag N n) * Mᵀ = Matrix.fromBlocks
      (NormedSpace.exp (c • hillDiag N n)) 0 0 (NormedSpace.exp (c • oddHillDiag N n)) := by
    rw [exp_subhPermMatrix_conj, Matrix.mul_smul, Matrix.smul_mul,
      subhPermMatrix_mul_subhHillDiag_mul_transpose, Matrix.fromBlocks_smul]
    simp only [smul_zero, exp_fromBlocks_diag]
  have hH : M * NormedSpace.exp ((t : ℝ) • subhHillMatrix N ω Jc) * Mᵀ = Matrix.fromBlocks
      (NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) 0 0
      (NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) := by
    rw [exp_subhPermMatrix_conj, Matrix.mul_smul, Matrix.smul_mul,
      subhPermMatrix_mul_subhHillMatrix_mul_transpose, Matrix.fromBlocks_smul]
    simp only [smul_zero, exp_fromBlocks_diag]
  calc
    subhHillQ N ω Jc t = NormedSpace.exp (c • subhHillDiag N n) *
        NormedSpace.exp ((t : ℝ) • subhHillMatrix N ω Jc) * subhHillStack N n :=
      subhHillQ_eq_exp_subhHillDiag_mul N ω Jc t
    _ = Mᵀ * ((M * NormedSpace.exp (c • subhHillDiag N n) * Mᵀ) *
        (M * NormedSpace.exp ((t : ℝ) • subhHillMatrix N ω Jc) * Mᵀ)) *
        (M * subhHillStack N n) := by
      simp only [Matrix.mul_assoc, M, perm_transpose_mul_perm_mul]
    _ = Mᵀ * Matrix.fromBlocks
        (NormedSpace.exp (c • hillDiag N n) * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) 0 0
        (NormedSpace.exp (c • oddHillDiag N n) *
          NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) * (M * subhHillStack N n) := by
      rw [hD, hH, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Block-decoupled representation of `subharmonicKoopmanHill N ω Jc t` as the difference between
the original-size even-block expression and the shifted half-integer odd-block expression. -/
theorem subharmonicKoopmanHill_eq_block_sub (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    subharmonicKoopmanHill N ω Jc t =
      evenExtract N n * NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
          NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n -
        oddHillExtract N n *
          NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • oddHillDiag N n) *
          NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc) * oddHillStack N n := by
  let M := subhPermMatrix N n; let c : ℂ := Complex.I * (ω : ℂ) * (t : ℂ)
  have hC : subhExtract N n * Mᵀ =
      Matrix.of (fun r a ↦ Sum.elim (evenExtract N n r) ((-oddHillExtract N n) r) a) := by
    ext r (⟨j, s⟩ | ⟨k, s⟩) <;> rw [Matrix.mul_apply]
    · refine (Finset.sum_eq_single (evenBlockIdx j, s)
        (fun b _ hb ↦ by simp [M, Matrix.transpose_apply, subhPermMatrix_apply, hb.symm])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
      simp only [M, Matrix.transpose_apply, subhPermMatrix_apply, subhProdEquiv_symm_inl,
        ↓reduceIte, mul_one, Matrix.of_apply]
      change subhExtract N n r (evenBlockIdx j, s) = evenExtract N n r (j, s)
      rw [← rowBlockEntry_apply (subhExtract N n), rowBlockEntry_subhExtract,
        ← rowBlockEntry_apply (evenExtract N n), rowBlockEntry_evenExtract, coe_evenBlockIdx]
      simp
    · refine (Finset.sum_eq_single (oddBlockIdx k, s)
        (fun b _ hb ↦ by simp [M, Matrix.transpose_apply, subhPermMatrix_apply, hb.symm])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
      simp only [M, Matrix.transpose_apply, subhPermMatrix_apply, subhProdEquiv_symm_inr,
        ↓reduceIte, mul_one, Matrix.of_apply]
      change subhExtract N n r (oddBlockIdx k, s) = (-oddHillExtract N n) r (k, s)
      rw [← rowBlockEntry_apply (subhExtract N n), rowBlockEntry_subhExtract, coe_oddBlockIdx]
      simp only [show (2 * k.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte, Matrix.neg_apply,
        oddHillExtract_apply]
      simp [Matrix.one_apply]
  rw [subharmonicKoopmanHill_def, subhHillQ_eq_transpose_mul_fromBlocks_mul,
    subhPermMatrix_mul_subhHillStack]
  calc
    subhExtract N n *
        ((subhPermMatrix N n)ᵀ *
          Matrix.fromBlocks
            (NormedSpace.exp (c • hillDiag N n) * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) 0
            0 (NormedSpace.exp (c • oddHillDiag N n) *
              NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) *
          Matrix.of (Sum.elim (hillStack N n) (oddHillStack N n)))
      = (subhExtract N n * Mᵀ) *
          Matrix.fromBlocks
            (NormedSpace.exp (c • hillDiag N n) * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) 0
            0 (NormedSpace.exp (c • oddHillDiag N n) *
              NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) *
          Matrix.of (Sum.elim (hillStack N n) (oddHillStack N n)) := by
        simp only [M, Matrix.mul_assoc]
    _ = evenExtract N n *
          (NormedSpace.exp (c • hillDiag N n) * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc)) *
          hillStack N n +
        (-oddHillExtract N n) *
          (NormedSpace.exp (c • oddHillDiag N n) *
            NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc)) * oddHillStack N n := by
        rw [hC, rowSumElim_mul_fromBlocks_mul_sumElim]
    _ = evenExtract N n * NormedSpace.exp (c • hillDiag N n) *
          NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n -
        oddHillExtract N n * NormedSpace.exp (c • oddHillDiag N n) *
          NormedSpace.exp ((t : ℝ) • oddHillMatrix N ω Jc) * oddHillStack N n := by
        simp only [Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_assoc]

/-- The `(2, 2)` block of `subhHillMatrix 1 ω Jc` equals `Jc 0 - (I * ω) • 1` and differs from
`Jc 0 - (2 * I * ω) • 1` whenever `1 ≤ n` and `ω ≠ 0`. -/
theorem subhHillMatrix_bottom_right_ne_two_mul_erratum {n : ℕ} (hn : 1 ≤ n) {ω : ℝ}
    (hω : ω ≠ 0) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    let idx : BlockIdx (2 * 1) := ⟨2, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    blockEntry (subhHillMatrix 1 ω Jc) idx idx = Jc 0 - (Complex.I * (ω : ℂ)) • 1 ∧
      blockEntry (subhHillMatrix 1 ω Jc) idx idx ≠ Jc 0 - (2 * Complex.I * (ω : ℂ)) • 1 := by
  intro idx
  have hval : blockEntry (subhHillMatrix 1 ω Jc) idx idx = Jc 0 - (Complex.I * (ω : ℂ)) • 1 := by
    rw [blockEntry_subhHillMatrix, sub_self, show subhCoeff Jc 0 = Jc 0 from subhCoeff_two_mul Jc 0]
    simp only [↓reduceIte]; congr 2; dsimp [idx]; push_cast; ring
  refine ⟨hval, fun hne ↦ ?_⟩; rw [hval] at hne
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hne
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at hentry
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω) (by linear_combination hentry)

/-- At truncation order `N = 2` and `n = 1`, the `(-2, -2)` block of `subhHillDiag 2 1` equals
`(-1 : ℂ) • 1` and differs from `((2 : ℂ) - 1) • 1`. -/
theorem subhHillDiag_two_neg_two_erratum :
    let idx : BlockIdx (2 * 2) := ⟨-2, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    blockEntry (subhHillDiag 2 1) idx idx = (-1 : ℂ) • 1 ∧
      blockEntry (subhHillDiag 2 1) idx idx ≠ ((2 : ℂ) - 1) • 1 := by
  intro idx
  have hval : blockEntry (subhHillDiag 2 1) idx idx = (-1 : ℂ) • 1 := by
    rw [blockEntry_subhHillDiag]; simp [idx]
  refine ⟨hval, fun hne ↦ ?_⟩; rw [hval] at hne
  have hentry := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hne; norm_num at hentry

/-- Dropping the last block row and column of `hillDiag N n` and subtracting either
`(1 / 2) * I * ω` or `1 / 2` on the diagonal fails to equal `oddHillDiag N n` whenever `1 ≤ N`
and `1 ≤ n`. -/
theorem oddHillDiag_sub_half_I_omega_erratum {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (ω : ℝ) :
    let emb : OddBlockIdx N × Fin n → BlockIdx N × Fin n := fun a ↦
      (⟨a.1.1, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 a.1.2).1,
        by linarith [(Finset.mem_Icc.1 a.1.2).2]⟩⟩, a.2)
    (hillDiag N n).submatrix emb emb - ((1 / 2 : ℂ) * Complex.I * (ω : ℂ)) • 1 ≠
        oddHillDiag N n ∧
      (hillDiag N n).submatrix emb emb - (1 / 2 : ℂ) • 1 ≠ oddHillDiag N n := by
  intro emb
  let a₀ : OddBlockIdx N × Fin n := (⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨0, hn⟩)
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (fun M : Matrix (OddBlockIdx N × Fin n) (OddBlockIdx N × Fin n) ℂ ↦
      (M a₀ a₀).re) heq
    rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      ← blockEntry_apply (hillDiag N n), blockEntry_hillDiag, oddHillDiag_apply_eq] at h0
    simp [a₀] at h0
  · have h0 := congrArg (fun M : Matrix (OddBlockIdx N × Fin n) (OddBlockIdx N × Fin n) ℂ ↦
      (M a₀ a₀).re) heq
    rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      ← blockEntry_apply (hillDiag N n), blockEntry_hillDiag, oddHillDiag_apply_eq] at h0
    simp [a₀] at h0
    norm_num at h0

/-- On the real $T$-periodic system $J(t) = 2 \cos(\omega t)$ (`Jc ±1 = 1`), adding the even and
odd decoupled blocks at `t = 0` yields `5 ≠ 1 = subharmonicKoopmanHill 1 ω Jc 0`. -/
theorem subhBlock_plus_erratum_zero (ω : ℝ) :
    let Jc : ℤ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ if k = 1 ∨ k = -1 then 1 else 0
    evenExtract 1 1 * NormedSpace.exp (-(Complex.I * (ω : ℂ) * (0 : ℂ)) • hillDiag 1 1) *
        NormedSpace.exp ((0 : ℝ) • hillMatrix 1 ω Jc) * hillStack 1 1 +
      oddHillExtract 1 1 * NormedSpace.exp (-(Complex.I * (ω : ℂ) * (0 : ℂ)) • oddHillDiag 1 1) *
        NormedSpace.exp ((0 : ℝ) • oddHillMatrix 1 ω Jc) * oddHillStack 1 1 ≠
      subharmonicKoopmanHill 1 ω Jc 0 := by
  intro Jc
  rw [subharmonicKoopmanHill_zero]
  simp only [mul_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
  intro h; have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) h
  have h1 : (evenExtract 1 1 * hillStack 1 1) 0 0 = 3 := by
    rw [rowBlockEntry_mul_colBlocks]; simp [Int.card_Icc]
  have h2 : (oddHillExtract 1 1 * oddHillStack 1 1) 0 0 = 2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp [Int.card_Icc]
  rw [Matrix.add_apply, h1, h2, Matrix.one_apply_eq] at h00; norm_num at h00

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_deriv_entry_block_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (r s : Fin n) (C : Matrix (Fin n) ι ℂ) (W : Matrix ι (Fin n) ℂ) (A B : Matrix ι ι ℂ) :
    let g : ℝ → ℂ := fun t ↦
      (C * NormedSpace.exp ((t : ℝ) • (-A)) * NormedSpace.exp ((t : ℝ) • B) * W -
        C * NormedSpace.exp ((t : ℝ) • A) * NormedSpace.exp ((t : ℝ) • B) * W) r s
    HasDerivAt (deriv g) ((C * ((-4 : ℂ) • (A * B)) * W) r s) 0 := by
  intro g
  have hle (M : Matrix (Fin n) (Fin n) ℂ) : ‖M r s‖ ≤ ‖M‖ := by
    rw [Matrix.linfty_opNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
    exact (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ s)).trans
      (Finset.le_sup (f := fun i : Fin n ↦ ∑ j : Fin n, ‖M i j‖₊) (Finset.mem_univ r))
  let L₀ : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X ↦ (C * X * W) r s
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply] }
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := L₀.mkContinuous (‖C‖ * ‖W‖) fun X ↦
    (hle _).trans <| (Matrix.linfty_opNorm_mul _ _).trans <|
      (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)).trans_eq (by ring)
  let φ : Matrix ι ι ℂ → ℝ → Matrix ι ι ℂ := fun X t ↦
    NormedSpace.exp ((t : ℝ) • X) * NormedSpace.exp ((t : ℝ) • B)
  let φ' : Matrix ι ι ℂ → ℝ → Matrix ι ι ℂ := fun X t ↦
    X * NormedSpace.exp ((t : ℝ) • X) * NormedSpace.exp ((t : ℝ) • B) +
      NormedSpace.exp ((t : ℝ) • X) * (B * NormedSpace.exp ((t : ℝ) • B))
  have hφ (X : Matrix ι ι ℂ) (t : ℝ) : HasDerivAt (φ X) (φ' X t) t :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t)
  have hφ' (X : Matrix ι ι ℂ) : HasDerivAt (φ' X) (X * X + (2 : ℂ) • (X * B) + B * B) 0 := by
    have hX := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X 0
    have hB := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B 0
    refine (((hX.const_mul X).mul hB).add (hX.mul (hB.const_mul B))).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul, two_smul]; abel
  have hg_eq : g = fun t ↦ L (φ (-A) t - φ A t) := by
    funext t; rw [map_sub]; have hL (X : Matrix ι ι ℂ) : L X = (C * X * W) r s := rfl
    rw [hL, hL]; simp only [g, φ, Matrix.sub_apply, Matrix.mul_assoc]
  have hderiv_g : deriv g = fun t ↦ L (φ' (-A) t - φ' A t) := funext fun t ↦
    ((L.hasFDerivAt.comp_hasDerivAt t ((hφ (-A) t).sub (hφ A t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ congrFun hg_eq u)).deriv
  rw [hderiv_g]; refine (L.hasFDerivAt.comp_hasDerivAt 0 ((hφ' (-A)).sub (hφ' A))).congr_deriv ?_
  dsimp [L, L₀]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_neg, two_smul]
  rw [show (-4 : ℂ) • (A * B) = -(A * B + A * B + (A * B + A * B)) by
    ext i j; simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]; ring]
  abel_nf

/-- On the real $T$-periodic system $J(t) = 2 \cos(\omega t)$ (`0 < ω`, `Jc ±1 = 1`), replacing
`+i ω D t` and `+i ω D̂ t` with `-i ω D t` and `-i ω D̂ t` in the block-difference formula fails
even at `N = 1, n = 1`. -/
theorem subhBlock_neg_diag_sign_erratum {ω : ℝ} (hω : 0 < ω) :
    let Jc : ℤ → Matrix (Fin 1) (Fin 1) ℂ := fun k ↦ if k = 1 ∨ k = -1 then 1 else 0
    (fun t : ℝ ↦
      evenExtract 1 1 * NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag 1 1) *
          NormedSpace.exp ((t : ℝ) • hillMatrix 1 ω Jc) * hillStack 1 1 -
        oddHillExtract 1 1 * NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • oddHillDiag 1 1) *
          NormedSpace.exp ((t : ℝ) • oddHillMatrix 1 ω Jc) * oddHillStack 1 1) ≠
      subharmonicKoopmanHill 1 ω Jc := by
  intro Jc heq
  let A₁ := (Complex.I * (ω : ℂ)) • hillDiag 1 1; let B₁ := hillMatrix 1 ω Jc
  let A₂ := (Complex.I * (ω : ℂ)) • oddHillDiag 1 1; let B₂ := oddHillMatrix 1 ω Jc
  have hfn :
      (fun t : ℝ ↦
        (evenExtract 1 1 * NormedSpace.exp ((t : ℝ) • (-A₁)) * NormedSpace.exp ((t : ℝ) • B₁) *
            hillStack 1 1 -
          evenExtract 1 1 * NormedSpace.exp ((t : ℝ) • A₁) * NormedSpace.exp ((t : ℝ) • B₁) *
            hillStack 1 1) 0 0) =
      (fun t : ℝ ↦
        (oddHillExtract 1 1 * NormedSpace.exp ((t : ℝ) • (-A₂)) *
            NormedSpace.exp ((t : ℝ) • B₂) * oddHillStack 1 1 -
          oddHillExtract 1 1 * NormedSpace.exp ((t : ℝ) • A₂) *
            NormedSpace.exp ((t : ℝ) • B₂) * oddHillStack 1 1) 0 0) := by
    funext t
    have ht := congrArg (fun f : ℝ → Matrix (Fin 1) (Fin 1) ℂ ↦ (f t) 0 0) heq
    rw [subharmonicKoopmanHill_eq_block_sub] at ht
    have hs1 : (Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag 1 1 = (t : ℝ) • A₁ := by
      dsimp [A₁]; ext i j; simp [Complex.real_smul]; ring
    have hs2 : (Complex.I * (ω : ℂ) * (t : ℂ)) • oddHillDiag 1 1 = (t : ℝ) • A₂ := by
      dsimp [A₂]; ext i j; simp [Complex.real_smul]; ring
    have hn1 : -(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag 1 1 = (t : ℝ) • (-A₁) := by
      dsimp [A₁]; ext i j; simp [Complex.real_smul]; ring
    have hn2 : -(Complex.I * (ω : ℂ) * (t : ℂ)) • oddHillDiag 1 1 = (t : ℝ) • (-A₂) := by
      dsimp [A₂]; ext i j; simp [Complex.real_smul]; ring
    rw [hn1, hn2, hs1, hs2] at ht; simp only [Matrix.sub_apply] at ht ⊢; linear_combination ht
  have hd2 := congrArg (fun f : ℝ → ℂ ↦ deriv (deriv f) 0) hfn
  rw [(hasDerivAt_deriv_entry_block_sub 0 0 (evenExtract 1 1) (hillStack 1 1) A₁ B₁).deriv,
    (hasDerivAt_deriv_entry_block_sub 0 0 (oddHillExtract 1 1) (oddHillStack 1 1) A₂ B₂).deriv]
    at hd2
  have hIcc1 : (Finset.univ : Finset (BlockIdx 1)) = {⟨-1, Finset.mem_Icc.2 (by omega)⟩,
      ⟨0, Finset.mem_Icc.2 (by omega)⟩, ⟨1, Finset.mem_Icc.2 (by omega)⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff]; have := Finset.mem_Icc.1 hx; omega
  have hIcc2 : (Finset.univ : Finset (OddBlockIdx 1)) =
      {⟨-1, Finset.mem_Icc.2 (by omega)⟩, ⟨0, Finset.mem_Icc.2 (by omega)⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff]; have := Finset.mem_Icc.1 hx; omega
  have hv1 : (evenExtract 1 1 * ((-4 : ℂ) • (A₁ * B₁)) * hillStack 1 1) 0 0 =
      ((-8 * ω ^ 2 : ℝ) : ℂ) := by
    simp only [A₁, B₁, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hsum : ((evenExtract 1 1 * (hillDiag 1 1 * hillMatrix 1 ω Jc)) * hillStack 1 1) 0 0 =
        -(2 * Complex.I * (ω : ℂ)) := by
      rw [Matrix.mul_assoc (evenExtract 1 1), rowBlockEntry_mul_colBlocks, Matrix.sum_apply, hIcc1]
      simp [rowBlockEntry_evenExtract, colBlockEntry_mul, hillDiag_def,
        colBlockEntry_hillStack, hIcc1, blockEntry_hillMatrix, Jc]
      ring
    rw [hsum]
    calc
      (-4 : ℂ) * (Complex.I * (ω : ℂ) * -(2 * Complex.I * (ω : ℂ)))
        = 8 * Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = ((-8 * ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hv2 : (oddHillExtract 1 1 * ((-4 : ℂ) • (A₂ * B₂)) * oddHillStack 1 1) 0 0 =
      ((-2 * ω ^ 2 : ℝ) : ℂ) := by
    simp only [A₂, B₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hsum : ((oddHillExtract 1 1 * (oddHillDiag 1 1 * oddHillMatrix 1 ω Jc)) *
        oddHillStack 1 1) 0 0 = -(1 / 2 * Complex.I * (ω : ℂ)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, hIcc2]
      simp [Matrix.mul_apply, Fintype.sum_prod_type, hIcc2, oddHillExtract_apply,
        oddHillStack_apply, oddHillDiag_apply, oddHillMatrix_apply, Jc]
      ring
    rw [hsum]
    calc
      (-4 : ℂ) * (Complex.I * (ω : ℂ) * -(1 / 2 * Complex.I * (ω : ℂ)))
        = 2 * Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = ((-2 * ω ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  rw [hv1, hv2] at hd2
  have hre := congrArg Complex.re hd2
  simp only [Complex.ofReal_re] at hre
  nlinarith

end BlockDecoupling

end Papers.arxiv_2503_21318
