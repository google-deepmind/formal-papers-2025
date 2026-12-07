module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07004.EnergyProperties

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Regular Digraph Complement Spectrum, Energy Sum Formulas, and Complete Bipartite Example

Regular-complement spectrum and energy theory from Section 5 of *On the Spectrum and Energy of
Digraphs with Self-Loops* (`arXiv:2508.07004v2`) in `namespace Papers.«arxiv-2508.07004»`:
- `\label{lambda_complement_regular}` (lines 1124–1147):
  `eigenvaluesC_selfLoopComplement_of_isRegularOfDegree`.
- `\label{sum_of_E_and_E_comp}`, `\eqref{energy_sum_complement_1}`, and
  `\eqref{energy_sum_complement_2}` (lines 1218–1282): `regSpecS1`–`regSpecS3`,
  `exists_regular_eigenvalue_enum`, `energy_add_selfLoopComplement_of_regular_ge_half`,
  `energy_add_selfLoopComplement_of_regular_lt_half`, and their multiset counterparts.
- Looped complete bipartite example $\overleftrightarrow{(K_{n,n-1})_S}$ (lines 1284–1324):
  `loopedCompleteBipartite`, regularity, complement, spectrum, energy, and
  `regSpec_loopedCompleteBipartite_spec`.

-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial
open scoped Matrix

/-! ### 1. Block Elimination and Complement Spectrum of Regular Digraphs -/

section RegularComplementSpectrum

variable {V : Type*}

private def finSuccSumUnit (k : ℕ) : Fin (k + 1) ≃ Unit ⊕ Fin k :=
  ⟨Fin.cases (Sum.inl ()) Sum.inr, Sum.elim (fun _ ↦ 0) Fin.succ,
    fun i ↦ by refine Fin.cases ?_ ?_ i <;> simp, fun x ↦ by rcases x with ⟨⟩ | j <;> simp⟩
private def elimP (k : ℕ) : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℂ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ 1) 1
private def elimQ (k : ℕ) : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℂ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1
private lemma elimP_mul_elimQ (k : ℕ) : elimP k * elimQ k = 1 := by
  rw [elimP, elimQ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1 <;> ext <;> simp
private lemma elimQ_mul_elimP (k : ℕ) : elimQ k * elimP k = 1 := by
  rw [elimQ, elimP, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1 <;> ext <;> simp
private lemma charpoly_conj_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hPQ : P * Q = 1) (M : Matrix ι ι ℂ) :
    (Q * M * P).charpoly = M.charpoly := by
  rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, hPQ, mul_one]
private lemma elim_conj_of_row_sum {k : ℕ} (M : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℂ) (d : ℂ)
    (hrow : ∀ x, ∑ y, M x y = d) : elimQ k * M * elimP k = Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ d) M.toBlocks₁₂ 0
      (M.toBlocks₂₂ - (Matrix.of fun (_ : Fin k) (_ : Unit) ↦ (1 : ℂ)) * M.toBlocks₁₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [elimQ, elimP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1 : M.toBlocks₁₁ () () + ∑ j : Fin k, M.toBlocks₁₂ () j = d := by
    simpa [Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂] using hrow (Sum.inl ())
  have h2 (i : Fin k) : M.toBlocks₂₁ i () + ∑ j : Fin k, M.toBlocks₂₂ i j = d := by
    simpa [Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] using hrow (Sum.inr i)
  congr 1
  · ext ⟨⟩ ⟨⟩; simpa [Matrix.mul_apply] using h1
  · simp
  · ext i ⟨⟩; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_one, neg_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    change (-M.toBlocks₁₁ () () + M.toBlocks₂₁ i ()) +
      (-∑ j, M.toBlocks₁₂ () j + ∑ j, M.toBlocks₂₂ i j) = 0; linear_combination h2 i - h1
  · ext i j; simp [Matrix.mul_apply]; ring
private lemma roots_charpoly_neg_const_sub {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (δ : ℂ) :
    ((-δ • (1 : Matrix (Fin k) (Fin k) ℂ) - B).charpoly).roots =
      B.charpoly.roots.map fun z ↦ -δ - z := by
  obtain ⟨U, hU, hT₀⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular B
  have hUstar : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let Cmat : Matrix (Fin k) (Fin k) ℂ := -δ • 1 - B
  have hconj : star U * Cmat * U = -δ • 1 - star U * B * U := by
    dsimp [Cmat]; rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hUstar]
  have hT₁ : (star U * Cmat * U).IsUpperTriangular := by
    rw [hconj]; intro i j hij; have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.sub_apply, hT₀ hij, hne]
  rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT₁,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT₀,
    Multiset.map_map]; exact Multiset.map_congr rfl fun i _ ↦ by simp [hconj]
private lemma regular_add_deltaSigma_le_card [Fintype V] [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) : r + deltaSigma D ≤ Fintype.card V := by classical
  obtain ⟨v⟩ := ‹Nonempty V›; by_cases hσ : D.loopCount = 0
  · have hloop := (loopCount_eq_zero_iff_isLoopless D).mp hσ
    rw [deltaSigma_of_loopCount_eq_zero hσ, ← hreg.outDegree_eq v]
    have hlt : D.outDegree v < Fintype.card V := by
      rw [D.outDegree_eq_card_filter]; exact Finset.card_lt_card ⟨Finset.filter_subset _ _,
        fun hsub ↦ hloop v (Finset.mem_filter.mp (hsub (Finset.mem_univ v))).2⟩
    omega
  · rw [deltaSigma_of_loopCount_pos (Nat.pos_of_ne_zero hσ), add_zero]; exact hreg.le_card

/-- If `D` is an `r`-regular digraph on a nonempty finite vertex set `V` with eigenvalues
`r, λ₂, …, λₙ`, then `selfLoopComplement D` has complex eigenvalue multiset consisting of
`n - r - deltaSigma D` together with `-deltaSigma D - λ` for each remaining eigenvalue `λ`. -/
theorem eigenvaluesC_selfLoopComplement_of_isRegularOfDegree [Fintype V] [Nonempty V]
    {D : Digraph V} {r : ℕ} (hreg : D.IsRegularOfDegree r) :
    eigenvaluesC (selfLoopComplement D) =
      ((Fintype.card V : ℂ) - (r : ℂ) - (deltaSigma D : ℂ)) ::ₘ
        (((eigenvaluesC D).erase (r : ℂ)).map fun z ↦ -(deltaSigma D : ℂ) - z) := by classical
  let m : ℕ := Fintype.card V - 1
  have hm : m + 1 = Fintype.card V := Nat.succ_pred_eq_of_pos Fintype.card_pos
  let e : V ≃ Unit ⊕ Fin m :=
    (Fintype.equivFin V).trans ((finCongr hm.symm).trans (finSuccSumUnit m))
  let A := Matrix.reindex e e (D.adjMatrix ℂ)
  let Ac := Matrix.reindex e e ((selfLoopComplement D).adjMatrix ℂ)
  have hA_row (x : Unit ⊕ Fin m) : ∑ y, A x y = (r : ℂ) := by
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp fun v ↦ D.adjMatrix ℂ (e.symm x) v]; exact hreg.sum_adjMatrix_row ℂ _
  have hrc_le : r + deltaSigma D ≤ Fintype.card V := regular_add_deltaSigma_le_card hreg
  let rcC : ℂ := (Fintype.card V : ℂ) - (r : ℂ) - (deltaSigma D : ℂ)
  have hAc_row (x : Unit ⊕ Fin m) : ∑ y, Ac x y = rcC := by
    simp only [Ac, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm.sum_comp fun v ↦ (selfLoopComplement D).adjMatrix ℂ (e.symm x) v,
      (isRegularOfDegree_selfLoopComplement hreg).sum_adjMatrix_row ℂ (e.symm x),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  let onesCol : Matrix (Fin m) Unit ℂ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin m) (Fin m) ℂ := A.toBlocks₂₂ - onesCol * A.toBlocks₁₂
  have hBc : Ac.toBlocks₂₂ - onesCol * Ac.toBlocks₁₂ =
      -(deltaSigma D : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - B := by
    have hentry (x y : Unit ⊕ Fin m) :
        Ac x y = 1 - (deltaSigma D : ℂ) * (if x = y then 1 else 0) - A x y := by
      have h := congrFun (congrFun (adjMatrix_selfLoopComplement_add_adjMatrix D ℂ)
        (e.symm x)) (e.symm y)
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul, e.symm.injective.eq_iff] at h
      dsimp [Ac, A]; linear_combination h
    ext i j; simp only [B, onesCol, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_unique, one_mul, Matrix.toBlocks₂₂, Matrix.toBlocks₁₂, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hentry, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero]
    by_cases hij : i = j <;> simp [hij]; ring
  have hchar_u (c : ℂ) : (Matrix.of fun _ _ : Unit ↦ c).charpoly = X - C c := by
    rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, Matrix.of_apply]
  have hcpA : (D.adjMatrix ℂ).charpoly = (X - C (r : ℂ)) * B.charpoly := by
    rw [← Matrix.charpoly_reindex e (D.adjMatrix ℂ),
      ← charpoly_conj_of_mul_eq_one (elimP_mul_elimQ m) A,
      elim_conj_of_row_sum A (r : ℂ) hA_row, Matrix.charpoly_fromBlocks_zero₂₁, hchar_u]
  have hcpAc : ((selfLoopComplement D).adjMatrix ℂ).charpoly =
      (X - C rcC) * (-(deltaSigma D : ℂ) • 1 - B).charpoly := by
    rw [← Matrix.charpoly_reindex e ((selfLoopComplement D).adjMatrix ℂ),
      ← charpoly_conj_of_mul_eq_one (elimP_mul_elimQ m) Ac,
      elim_conj_of_row_sum Ac rcC hAc_row, hBc, Matrix.charpoly_fromBlocks_zero₂₁, hchar_u]
  have heigA : eigenvaluesC D = (r : ℂ) ::ₘ B.charpoly.roots := by
    rw [eigenvaluesC_def, hcpA,
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (Matrix.charpoly_monic B).ne_zero),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have heigAc : eigenvaluesC (selfLoopComplement D) =
      rcC ::ₘ (-(deltaSigma D : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - B).charpoly.roots := by
    rw [eigenvaluesC_def, hcpAc,
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (Matrix.charpoly_monic _).ne_zero),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]
  rw [heigAc, roots_charpoly_neg_const_sub, heigA, Multiset.erase_cons_head]

end RegularComplementSpectrum

/-! ### 2. Exact Energy Sum `E(D_S) + E(\overline{D_S})` for Regular Digraphs -/

section RegularEnergySum

variable {V : Type*} [Fintype V]

section RegSpecDefs
variable (D : Digraph V) (lam : Fin (Fintype.card V) → ℂ)

/-- Index set $S_1 = \{i \in [n] : \mathrm{Re}(\lambda_i) \ge \sigma / n\}$. -/
noncomputable def regSpecS1 : Finset (Fin (Fintype.card V)) :=
  Finset.univ.filter fun i ↦ (D.loopCount : ℝ) / (Fintype.card V : ℝ) ≤ (lam i).re
theorem regSpecS1_def : regSpecS1 D lam = Finset.univ.filter fun i ↦
    (D.loopCount : ℝ) / (Fintype.card V : ℝ) ≤ (lam i).re := by rfl
/-- Index set $S_2^{>0}$ ($-\sigma/n < \mathrm{Re}(\lambda_i) < \sigma/n$, shifted part $> 0$). -/
noncomputable def regSpecS2Pos : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦
  -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
  (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧
  0 < (lam i).re + ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
theorem regSpecS2Pos_def : regSpecS2Pos D lam = Finset.univ.filter fun i ↦
    -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
    (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧ 0 < (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by rfl
/-- Index set $S_2^{\le 0}$ ($-\sigma/n < \mathrm{Re}(\lambda_i) < \sigma/n$, shifted $\le 0$). -/
noncomputable def regSpecS2Nonpos : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦
  -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
  (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧
  (lam i).re + ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0
theorem regSpecS2Nonpos_def : regSpecS2Nonpos D lam = Finset.univ.filter fun i ↦
    -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
    (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧ (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0 := by rfl
/-- Index set $S_3^{>0}$ ($\mathrm{Re}(\lambda_i) \le -\sigma/n$, shifted part $> 0$). -/
noncomputable def regSpecS3Pos : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦
  (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧
  0 < (lam i).re + ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
theorem regSpecS3Pos_def : regSpecS3Pos D lam = Finset.univ.filter fun i ↦
    (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧ 0 < (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by rfl
/-- Index set $S_3^{\le 0}$ ($\mathrm{Re}(\lambda_i) \le -\sigma/n$, shifted part $\le 0$). -/
noncomputable def regSpecS3Nonpos : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦
  (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧
  (lam i).re + ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0
theorem regSpecS3Nonpos_def : regSpecS3Nonpos D lam = Finset.univ.filter fun i ↦
    (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧ (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0 := by rfl
/-- Union $S_2 = S_2^{>0} \cup S_2^{\le 0}$ of intermediate real-part eigenvalue indices. -/
noncomputable def regSpecS2 : Finset (Fin (Fintype.card V)) :=
  regSpecS2Pos D lam ∪ regSpecS2Nonpos D lam
theorem regSpecS2_def : regSpecS2 D lam = regSpecS2Pos D lam ∪ regSpecS2Nonpos D lam := by rfl
/-- Union $S_3 = S_3^{>0} \cup S_3^{\le 0}$ of lower real-part eigenvalue indices. -/
noncomputable def regSpecS3 : Finset (Fin (Fintype.card V)) :=
  regSpecS3Pos D lam ∪ regSpecS3Nonpos D lam
theorem regSpecS3_def : regSpecS3 D lam = regSpecS3Pos D lam ∪ regSpecS3Nonpos D lam := by rfl
end RegSpecDefs

section RegSpecMem
variable {D : Digraph V} {lam : Fin (Fintype.card V) → ℂ} {i : Fin (Fintype.card V)}
@[simp, grind =] theorem mem_regSpecS1_iff : i ∈ regSpecS1 D lam ↔
    (D.loopCount : ℝ) / (Fintype.card V : ℝ) ≤ (lam i).re := by simp [regSpecS1]
@[simp, grind =] theorem mem_regSpecS2Pos_iff : i ∈ regSpecS2Pos D lam ↔
    -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
      (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧ 0 < (lam i).re +
        ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by
  simp [regSpecS2Pos]
@[simp, grind =] theorem mem_regSpecS2Nonpos_iff : i ∈ regSpecS2Nonpos D lam ↔
    -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) < (lam i).re ∧
      (lam i).re < (D.loopCount : ℝ) / (Fintype.card V : ℝ) ∧ (lam i).re +
        ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0 := by
  simp [regSpecS2Nonpos]
@[simp, grind =] theorem mem_regSpecS3Pos_iff : i ∈ regSpecS3Pos D lam ↔
    (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧ 0 < (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by
  simp [regSpecS3Pos]
@[simp, grind =] theorem mem_regSpecS3Nonpos_iff : i ∈ regSpecS3Nonpos D lam ↔
    (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) ∧ (lam i).re +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤ 0 := by
  simp [regSpecS3Nonpos]
@[simp] theorem mem_regSpecS3_iff :
    i ∈ regSpecS3 D lam ↔ (lam i).re ≤ -((D.loopCount : ℝ) / (Fintype.card V : ℝ)) := by
  simp only [regSpecS3, Finset.mem_union, mem_regSpecS3Pos_iff, mem_regSpecS3Nonpos_iff]
  exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
    (lt_or_ge 0 ((lam i).re + ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) /
      (Fintype.card V : ℝ))).imp (fun h1 ↦ ⟨h, h1⟩) (fun h1 ↦ ⟨h, h1⟩)⟩
end RegSpecMem

/-- Every `r`-regular digraph `D` on a nonempty finite vertex set admits an eigenvalue enumeration
`lam : Fin (Fintype.card V) → ℂ` with `lam 0 = r` and `Finset.univ.val.map lam = eigenvaluesC D`.
-/
theorem exists_regular_eigenvalue_enum [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) : ∃ lam : Fin (Fintype.card V) → ℂ,
      Finset.univ.val.map lam = eigenvaluesC D ∧ lam ⟨0, Fintype.card_pos⟩ = (r : ℂ) := by
  classical
  have hr_mem : (r : ℂ) ∈ eigenvaluesC D := by
    simpa [spectralRadius_eq_of_isRegularOfDegree hreg] using spectralRadius_mem_eigenvaluesC D
  let L : List ℂ := (r : ℂ) :: ((eigenvaluesC D).erase (r : ℂ)).toList
  have hlen : L.length = Fintype.card V := by
    simp [L, Multiset.card_erase_of_mem hr_mem, Nat.sub_add_cancel Fintype.card_pos]
  refine ⟨fun i ↦ L.get (i.cast hlen.symm), ?_, rfl⟩
  have hlist : List.map (fun i : Fin (Fintype.card V) ↦ L.get (i.cast hlen.symm))
      (List.finRange (Fintype.card V)) = L := List.ext_get (by simp [hlen]) fun _ _ _ ↦ by simp
  rw [show (Finset.univ : Finset (Fin (Fintype.card V))).val = List.finRange (Fintype.card V)
    from rfl, Multiset.map_coe, hlist]
  dsimp [L]; rw [← Multiset.cons_coe, Multiset.coe_toList, Multiset.cons_erase hr_mem]

private lemma loop_density_add_compl [Nonempty V] (D : Digraph V) :
    (D.loopCount : ℝ) / (Fintype.card V : ℝ) +
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) = 1 := by
  rw [← add_div, add_sub_cancel, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
private lemma deltaSigma_add_compl_density [Nonempty V] (D : Digraph V) :
    (deltaSigma D : ℝ) + ((selfLoopComplement D).loopCount : ℝ) / (Fintype.card V : ℝ) =
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) := by
  by_cases hσ : D.loopCount = 0
  · rw [deltaSigma_of_loopCount_eq_zero hσ, loopCount_selfLoopComplement_of_zero hσ, hσ]
    simp
  · have hpos := Nat.pos_of_ne_zero hσ
    rw [deltaSigma_of_loopCount_pos hpos, loopCount_selfLoopComplement_of_pos hpos,
      Nat.cast_sub D.loopCount_le_card]; simp
private lemma regular_deg_bounds [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) : (D.loopCount : ℝ) / (Fintype.card V : ℝ) ≤ (r : ℝ) ∧
      ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ) ≤
        (Fintype.card V : ℝ) - (r : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : D.loopCount ≤ Fintype.card V * r := by
    have := nonLoopArcCount_add_loopCount_eq_arcCount D; have := hreg.arcCount_eq; omega
  refine ⟨(div_le_iff₀ hn_pos).mpr (by exact_mod_cast h1.trans_eq (Nat.mul_comm _ _)), ?_⟩
  by_cases hσ : D.loopCount = 0
  · have hrc := regular_add_deltaSigma_le_card hreg
    rw [deltaSigma_of_loopCount_eq_zero hσ] at hrc
    have hr_le : (r : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hrc
    rw [hσ, Nat.cast_zero, sub_zero, div_self hn_pos.ne']; linarith
  · have hpos := Nat.pos_of_ne_zero hσ; have hreg_c := isRegularOfDegree_selfLoopComplement hreg
    rw [deltaSigma_of_loopCount_pos hpos, Nat.sub_zero] at hreg_c
    have h2 : (selfLoopComplement D).loopCount ≤ Fintype.card V * (Fintype.card V - r) := by
      have := nonLoopArcCount_add_loopCount_eq_arcCount (selfLoopComplement D)
      have := hreg_c.arcCount_eq; omega
    rw [loopCount_selfLoopComplement_of_pos hpos] at h2
    have hcast : ((Fintype.card V - D.loopCount : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) * ((Fintype.card V - r : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub D.loopCount_le_card, Nat.cast_sub hreg.le_card] at hcast
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
private lemma sum_two_mul_add {ι : Type*} (S : Finset ι) (f g : ι → ℝ) (b : ℝ)
    (hfg : ∀ i ∈ S, f i = 2 * g i + b) :
    ∑ i ∈ S, f i = 2 * (∑ i ∈ S, g i) + (S.card : ℝ) * b := by
  rw [Finset.sum_congr rfl hfg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul]

private lemma energy_add_compl_master [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) (lam : Fin (Fintype.card V) → ℂ)
    (hlam : Finset.univ.val.map lam = eigenvaluesC D)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = (r : ℂ)) :
    let c := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
    let c' := ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
    let Pneg := Finset.univ.filter fun i ↦ (lam i).re < c ∧ (lam i).re + c' ≤ 0
    energy D + energy (selfLoopComplement D) = 2 * ((Fintype.card V : ℝ) - (r : ℝ) - 1) +
      2 * (∑ i ∈ regSpecS1 D lam ∪ Pneg, |(lam i).re|) +
      (2 * c) * ((Pneg.card : ℝ) - ((regSpecS1 D lam).card : ℝ) + 1) - 2 * (Pneg.card : ℝ) := by
  classical
  intro c c' Pneg; let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hc'_nn : 0 ≤ c' := div_nonneg (sub_nonneg.mpr
    (by exact_mod_cast D.loopCount_le_card)) hn_pos.le
  have hc_add : c + c' = 1 := loop_density_add_compl D
  have ⟨hr_ge, hrc_ge⟩ := regular_deg_bounds hreg
  have hcu : Finset.cons i₀ (Finset.univ.erase i₀) (Finset.notMem_erase _ _) = Finset.univ := by
    ext j; simp
  have hcons : eigenvaluesC D = (r : ℂ) ::ₘ ((Finset.univ.erase i₀).val.map lam) := by
    conv_lhs => rw [← hlam, ← hcu]
    rw [Finset.cons_val, Multiset.map_cons, hlam0]
  have hED : energy D = ((r : ℝ) - c) + ∑ i ∈ Finset.univ.erase i₀, |(lam i).re - c| := by
    rw [energy_def, hcons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
      Complex.natCast_re, abs_of_nonneg (sub_nonneg.mpr hr_ge)]; rfl
  have hEC : energy (selfLoopComplement D) = ((Fintype.card V : ℝ) - (r : ℝ) - c') +
      ∑ i ∈ Finset.univ.erase i₀, |(lam i).re + c'| := by
    rw [energy_def, eigenvaluesC_selfLoopComplement_of_isRegularOfDegree hreg, hcons,
      Multiset.erase_cons_head, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map,
      Multiset.map_map]
    let d := ((selfLoopComplement D).loopCount : ℝ) / (Fintype.card V : ℝ)
    have hδc : (deltaSigma D : ℝ) + d = c' := deltaSigma_add_compl_density D
    have hhead : |(((Fintype.card V : ℂ) - (r : ℂ) - (deltaSigma D : ℂ)).re - d)| =
        (Fintype.card V : ℝ) - (r : ℝ) - c' := by
      simp only [Complex.sub_re, Complex.natCast_re]
      rw [show (Fintype.card V : ℝ) - (r : ℝ) - (deltaSigma D : ℝ) - d =
        (Fintype.card V : ℝ) - (r : ℝ) - c' by linarith, abs_of_nonneg (sub_nonneg.mpr hrc_ge)]
    rw [hhead]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.comp_apply, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    rw [show -(deltaSigma D : ℝ) - (lam i).re - d = -((lam i).re + c') by linarith, abs_neg]
  have hi₀ : |(lam i₀).re - c| + |(lam i₀).re + c'| = 2 * (r : ℝ) + 1 - 2 * c := by
    have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    rw [hlam0, Complex.natCast_re, abs_of_nonneg (sub_nonneg.mpr hr_ge),
      abs_of_nonneg (by linarith)]; linarith
  have hfull := Finset.add_sum_erase Finset.univ
    (fun i ↦ |(lam i).re - c| + |(lam i).re + c'|) (Finset.mem_univ i₀)
  rw [hi₀, Finset.sum_add_distrib] at hfull
  let h (i : Fin (Fintype.card V)) : ℝ := |(lam i).re - c| + |(lam i).re + c'| - 1
  have hdisj : Disjoint (regSpecS1 D lam) Pneg := Finset.disjoint_left.mpr fun i ha hb ↦ by
    have h1 := mem_regSpecS1_iff.mp ha; have h2 := (Finset.mem_filter.mp hb).2.1
    dsimp [c] at h1 h2; linarith
  have hzero : ∑ i : Fin (Fintype.card V), h i = ∑ i ∈ regSpecS1 D lam ∪ Pneg, h i := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
    have hnot1 : ¬ c ≤ (lam i).re := fun hge ↦
      hnot (Finset.mem_union_left _ (mem_regSpecS1_iff.mpr hge))
    have hnot2 : ¬ (lam i).re + c' ≤ 0 := fun hle ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        not_le.mp hnot1, hle⟩))
    dsimp [h]; rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hS1 := sum_two_mul_add (regSpecS1 D lam) h (fun i ↦ |(lam i).re|) (-2 * c) fun i hi ↦ by
    have hge : c ≤ (lam i).re := mem_regSpecS1_iff.mp hi; dsimp [h]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hPn := sum_two_mul_add Pneg h (fun i ↦ |(lam i).re|) (2 * c - 2) fun i hi ↦ by
    have ⟨hlt, hle⟩ := (Finset.mem_filter.mp hi).2; dsimp [h]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hsum_g : ∑ i : Fin (Fintype.card V), (|(lam i).re - c| + |(lam i).re + c'|) =
      (Fintype.card V : ℝ) + ∑ i : Fin (Fintype.card V), h i := by
    simp [h, sub_eq_add_neg, Finset.sum_add_distrib]
  rw [hzero, Finset.sum_union hdisj, hS1, hPn] at hsum_g
  rw [hED, hEC, Finset.sum_union hdisj]; dsimp [c] at hfull ⊢; linarith

private lemma disj_S1_S2Nonpos (D : Digraph V) (lam : Fin (Fintype.card V) → ℂ) :
    Disjoint (regSpecS1 D lam) (regSpecS2Nonpos D lam) := by
  refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
  have := mem_regSpecS1_iff.mp h1; have := (mem_regSpecS2Nonpos_iff.mp h2).2.1; linarith
private lemma disj_S2Nonpos_S3 (D : Digraph V) (lam : Fin (Fintype.card V) → ℂ) :
    Disjoint (regSpecS2Nonpos D lam) (regSpecS3 D lam) := by
  refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
  have := (mem_regSpecS2Nonpos_iff.mp h1).1; have := mem_regSpecS3_iff.mp h2; linarith
private lemma disj_S1_S3Nonpos [Nonempty V] (D : Digraph V) (lam : Fin (Fintype.card V) → ℂ) :
    Disjoint (regSpecS1 D lam) (regSpecS3Nonpos D lam) := by
  refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ ?_
  have := mem_regSpecS1_iff.mp h1; have := (mem_regSpecS3Nonpos_iff.mp h2).2
  have := loop_density_add_compl D; linarith

/-- **Regular digraph complement energy sum for `n / 2 ≤ σ ≤ n`** (`Fintype.card V ≤ 2 * σ`). -/
theorem energy_add_selfLoopComplement_of_regular_ge_half [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) (hσ : Fintype.card V ≤ 2 * D.loopCount)
    (lam : Fin (Fintype.card V) → ℂ) (hlam : Finset.univ.val.map lam = eigenvaluesC D)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = (r : ℂ)) :
    energy D + energy (selfLoopComplement D) = 2 * ((Fintype.card V : ℝ) - (r : ℝ) - 1) +
      2 * (∑ i ∈ regSpecS1 D lam ∪ regSpecS2Nonpos D lam ∪ regSpecS3 D lam, |(lam i).re|) +
      (2 * (D.loopCount : ℝ) / (Fintype.card V : ℝ)) *
        ((regSpecS2Nonpos D lam).card + (regSpecS3 D lam).card - (regSpecS1 D lam).card + 1) -
      2 * ((regSpecS2Nonpos D lam).card + (regSpecS3 D lam).card) := by classical
  let c := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
  let c' := ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
  have hc_add : c + c' = 1 := loop_density_add_compl D
  have hc_half : (1 : ℝ) / 2 ≤ c := by
    dsimp [c]; rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
    linarith [show (Fintype.card V : ℝ) ≤ 2 * (D.loopCount : ℝ) by exact_mod_cast hσ]
  let Pneg := Finset.univ.filter fun i ↦ (lam i).re < c ∧ (lam i).re + c' ≤ 0
  have hPneg : Pneg = regSpecS2Nonpos D lam ∪ regSpecS3 D lam := by
    ext i; simp only [Pneg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_regSpecS2Nonpos_iff, mem_regSpecS3_iff]
    change ((lam i).re < c ∧ (lam i).re + c' ≤ 0) ↔
      (-c < (lam i).re ∧ (lam i).re < c ∧ (lam i).re + c' ≤ 0) ∨ (lam i).re ≤ -c
    exact ⟨fun ⟨hlt, hle⟩ ↦ (lt_or_ge (-c) (lam i).re).imp (fun hgt ↦ ⟨hgt, hlt, hle⟩) id,
      fun h ↦ h.elim (fun ⟨_, hlt, hle⟩ ↦ ⟨hlt, hle⟩) fun hle ↦ ⟨by linarith, by linarith⟩⟩
  have hmaster := energy_add_compl_master hreg lam hlam hlam0; dsimp only [Pneg, c, c'] at hPneg
  dsimp only at hmaster; rw [hmaster, hPneg, Finset.union_assoc,
    Finset.card_union_of_disjoint (disj_S2Nonpos_S3 D lam), Nat.cast_add, mul_div_assoc]

/-- **Regular digraph complement energy sum for `0 ≤ σ < n / 2`** (`2 * σ < Fintype.card V`). -/
theorem energy_add_selfLoopComplement_of_regular_lt_half [Nonempty V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) (hσ : 2 * D.loopCount < Fintype.card V)
    (lam : Fin (Fintype.card V) → ℂ) (hlam : Finset.univ.val.map lam = eigenvaluesC D)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = (r : ℂ)) :
    energy D + energy (selfLoopComplement D) = 2 * ((Fintype.card V : ℝ) - (r : ℝ) - 1) +
      2 * (∑ i ∈ regSpecS1 D lam ∪ regSpecS3Nonpos D lam, |(lam i).re|) +
      (2 * (D.loopCount : ℝ) / (Fintype.card V : ℝ)) *
        ((regSpecS3Nonpos D lam).card - (regSpecS1 D lam).card + 1) -
      2 * (regSpecS3Nonpos D lam).card := by classical
  let c := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
  let c' := ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
  have hc_add : c + c' = 1 := loop_density_add_compl D
  have hc_half : c < (1 : ℝ) / 2 := by
    dsimp [c]; rw [div_lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num)]
    linarith [show 2 * (D.loopCount : ℝ) < (Fintype.card V : ℝ) by exact_mod_cast hσ]
  let Pneg := Finset.univ.filter fun i ↦ (lam i).re < c ∧ (lam i).re + c' ≤ 0
  have hPneg : Pneg = regSpecS3Nonpos D lam := by
    ext i; simp only [Pneg, Finset.mem_filter, Finset.mem_univ, true_and, mem_regSpecS3Nonpos_iff]
    change ((lam i).re < c ∧ (lam i).re + c' ≤ 0) ↔ (lam i).re ≤ -c ∧ (lam i).re + c' ≤ 0
    exact ⟨fun ⟨_, hle⟩ ↦ ⟨by linarith, hle⟩, fun ⟨_, hle⟩ ↦ ⟨by linarith, hle⟩⟩
  have hmaster := energy_add_compl_master hreg lam hlam hlam0
  dsimp only [Pneg, c, c'] at hPneg; dsimp only at hmaster; rw [hmaster, hPneg, mul_div_assoc]

private lemma filter_eigenvaluesC_eq {D : Digraph V} {lam : Fin (Fintype.card V) → ℂ}
    (hlam : Finset.univ.val.map lam = eigenvaluesC D) (p : ℂ → Prop) [DecidablePred p] :
    (eigenvaluesC D).filter p = (Finset.univ.filter fun i ↦ p (lam i)).val.map lam := by
  rw [← hlam, Multiset.filter_map]; rfl

/-- Enumeration-free multiset form of the regular complement energy sum for `n / 2 ≤ σ ≤ n`. -/
theorem energy_add_selfLoopComplement_of_regular_ge_half_multiset [Nonempty V] {D : Digraph V}
    {r : ℕ} (hreg : D.IsRegularOfDegree r) (hσ : Fintype.card V ≤ 2 * D.loopCount) :
    let c := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
    let c' := ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
    let m1 := (eigenvaluesC D).filter fun z ↦ c ≤ z.re
    let m2n := (eigenvaluesC D).filter fun z ↦ -c < z.re ∧ z.re < c ∧ z.re + c' ≤ 0
    let m3 := (eigenvaluesC D).filter fun z ↦ z.re ≤ -c
    energy D + energy (selfLoopComplement D) = 2 * ((Fintype.card V : ℝ) - (r : ℝ) - 1) +
      2 * (((m1 + m2n + m3).map fun z ↦ |z.re|).sum) +
      2 * c * ((m2n.card : ℝ) + (m3.card : ℝ) - (m1.card : ℝ) + 1) -
      2 * ((m2n.card : ℝ) + (m3.card : ℝ)) := by classical
  obtain ⟨lam, hlam, hlam0⟩ := exists_regular_eigenvalue_enum hreg; intro c c' m1 m2n m3
  rw [energy_add_selfLoopComplement_of_regular_ge_half hreg hσ lam hlam hlam0]
  have h1 : m1 = (regSpecS1 D lam).val.map lam := filter_eigenvaluesC_eq hlam _
  have h2 : m2n = (regSpecS2Nonpos D lam).val.map lam := filter_eigenvaluesC_eq hlam _
  have h3 : m3 = (regSpecS3 D lam).val.map lam := by
    rw [show m3 = _ from filter_eigenvaluesC_eq hlam _]; congr 2; ext i; simp [c]
  have hdisj3 : Disjoint (regSpecS1 D lam ∪ regSpecS2Nonpos D lam) (regSpecS3 D lam) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ ha hc3 ↦ ?_,
      disj_S2Nonpos_S3 D lam⟩
    have hpos : 0 < c := div_pos (Nat.cast_pos.mpr (by have := Fintype.card_pos (α := V); omega))
      (Nat.cast_pos.mpr Fintype.card_pos)
    have := mem_regSpecS1_iff.mp ha; have := mem_regSpecS3_iff.mp hc3; dsimp [c] at *; linarith
  have hsum_eq : ((m1 + m2n + m3).map fun z ↦ |z.re|).sum =
      ∑ i ∈ regSpecS1 D lam ∪ regSpecS2Nonpos D lam ∪ regSpecS3 D lam, |(lam i).re| := by
    rw [h1, h2, h3, Finset.sum_union hdisj3, Finset.sum_union (disj_S1_S2Nonpos D lam)]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Finset.sum_map_val]; rfl
  rw [hsum_eq, h1, h2, h3, Multiset.card_map, Multiset.card_map, Multiset.card_map]
  simp only [c, Finset.card_def]; ring

/-- Enumeration-free multiset form of the regular complement energy sum for `0 ≤ σ < n / 2`. -/
theorem energy_add_selfLoopComplement_of_regular_lt_half_multiset [Nonempty V] {D : Digraph V}
    {r : ℕ} (hreg : D.IsRegularOfDegree r) (hσ : 2 * D.loopCount < Fintype.card V) :
    let c := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
    let c' := ((Fintype.card V : ℝ) - (D.loopCount : ℝ)) / (Fintype.card V : ℝ)
    let m1 := (eigenvaluesC D).filter fun z ↦ c ≤ z.re
    let m3n := (eigenvaluesC D).filter fun z ↦ z.re ≤ -c ∧ z.re + c' ≤ 0
    energy D + energy (selfLoopComplement D) = 2 * ((Fintype.card V : ℝ) - (r : ℝ) - 1) +
      2 * (((m1 + m3n).map fun z ↦ |z.re|).sum) +
      2 * c * ((m3n.card : ℝ) - (m1.card : ℝ) + 1) - 2 * (m3n.card : ℝ) := by classical
  obtain ⟨lam, hlam, hlam0⟩ := exists_regular_eigenvalue_enum hreg; intro c c' m1 m3n
  rw [energy_add_selfLoopComplement_of_regular_lt_half hreg hσ lam hlam hlam0]
  have h1 : m1 = (regSpecS1 D lam).val.map lam := filter_eigenvaluesC_eq hlam _
  have h3 : m3n = (regSpecS3Nonpos D lam).val.map lam := filter_eigenvaluesC_eq hlam _
  have hsum_eq : ((m1 + m3n).map fun z ↦ |z.re|).sum =
      ∑ i ∈ regSpecS1 D lam ∪ regSpecS3Nonpos D lam, |(lam i).re| := by
    rw [h1, h3, Finset.sum_union (disj_S1_S3Nonpos D lam)]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Finset.sum_map_val]; rfl
  rw [hsum_eq, h1, h3, Multiset.card_map, Multiset.card_map]; simp only [c, Finset.card_def]; ring

end RegularEnergySum

/-! ### 3. Looped Complete Bipartite Digraph $\overleftrightarrow{(K_{n,n-1})_S}$ -/

section LoopedCompleteBipartite

/-- The symmetrized complete bipartite digraph $\overleftrightarrow{(K_{n,n-1})_S}$ on
`Fin n ⊕ Fin (n - 1)` with self-loops on every left part vertex `Sum.inl u`. -/
def loopedCompleteBipartite (n : ℕ) : Digraph (Fin n ⊕ Fin (n - 1)) :=
  toDigraphWithLoops (completeBipartiteGraph (Fin n) (Fin (n - 1))) (Set.range Sum.inl)
theorem loopedCompleteBipartite_def (n : ℕ) : loopedCompleteBipartite n =
    toDigraphWithLoops (completeBipartiteGraph (Fin n) (Fin (n - 1))) (Set.range Sum.inl) := by
  rfl
@[simp] theorem loopedCompleteBipartite_adj_inl_inl {n : ℕ} (u v : Fin n) :
    (loopedCompleteBipartite n).Adj (.inl u) (.inl v) ↔ u = v := by simp [loopedCompleteBipartite]
@[simp] theorem loopedCompleteBipartite_adj_inl_inr {n : ℕ} (u : Fin n) (w : Fin (n - 1)) :
    (loopedCompleteBipartite n).Adj (.inl u) (.inr w) := by simp [loopedCompleteBipartite]
@[simp] theorem loopedCompleteBipartite_adj_inr_inl {n : ℕ} (w : Fin (n - 1)) (u : Fin n) :
    (loopedCompleteBipartite n).Adj (.inr w) (.inl u) := by simp [loopedCompleteBipartite]
@[simp] theorem loopedCompleteBipartite_adj_inr_inr {n : ℕ} (w₁ w₂ : Fin (n - 1)) :
    ¬ (loopedCompleteBipartite n).Adj (.inr w₁) (.inr w₂) := by simp [loopedCompleteBipartite]
/-- `loopedCompleteBipartite n` has exactly `n` self-loops (one on each left vertex). -/
@[simp] theorem loopCount_loopedCompleteBipartite (n : ℕ) :
    (loopedCompleteBipartite n).loopCount = n := by
  have hset : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin (n - 1))) =
      ((Finset.univ.map Function.Embedding.inl : Finset (Fin n ⊕ Fin (n - 1))) : Set _) := by
    ext x; simp [eq_comm]
  rw [loopedCompleteBipartite_def, hset, loopCount_toDigraphWithLoops, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ n`, `loopedCompleteBipartite n` is `n`-regular. -/
theorem isRegularOfDegree_loopedCompleteBipartite {n : ℕ} (hn : 1 ≤ n) :
    (loopedCompleteBipartite n).IsRegularOfDegree n := by classical
  have hsymm : (loopedCompleteBipartite n).IsSymmetric := isSymmetric_toDigraphWithLoops _ _
  have hout (x : Fin n ⊕ Fin (n - 1)) : (loopedCompleteBipartite n).outDegree x = n := by
    rw [Digraph.outDegree_eq_card_filter]; rcases x with u | w
    · have hfilt : (Finset.univ.filter fun y ↦ (loopedCompleteBipartite n).Adj (.inl u) y) =
          insert (.inl u) (Finset.univ.map Function.Embedding.inr) := by
        ext y; rcases y with v | z <;> simp [eq_comm]
      rw [hfilt, Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]; omega
    · have hfilt : (Finset.univ.filter fun y ↦ (loopedCompleteBipartite n).Adj (.inr w) y) =
          Finset.univ.map Function.Embedding.inl := by ext y; rcases y with v | z <;> simp
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  intro x; refine ⟨hout x, ?_⟩
  rw [← Digraph.outDegree_reverse, Digraph.isSymmetric_iff_reverse_eq.mp hsymm, hout x]

/-- For `1 ≤ n`, the self-loop complement of `loopedCompleteBipartite n` is the disjoint union of
$\overleftrightarrow{K_n}$ and $\widetilde{K_{n-1}}$, and is `(n - 1)`-regular. -/
theorem selfLoopComplement_loopedCompleteBipartite_spec {n : ℕ} (hn : 1 ≤ n) :
    (selfLoopComplement (loopedCompleteBipartite n)).IsRegularOfDegree (n - 1) ∧
    (∀ u v : Fin n, (selfLoopComplement (loopedCompleteBipartite n)).Adj (.inl u) (.inl v) ↔
      u ≠ v) ∧
    (∀ w₁ w₂ : Fin (n - 1),
      (selfLoopComplement (loopedCompleteBipartite n)).Adj (.inr w₁) (.inr w₂)) ∧
    (∀ (u : Fin n) (w : Fin (n - 1)),
      ¬ (selfLoopComplement (loopedCompleteBipartite n)).Adj (.inl u) (.inr w) ∧
      ¬ (selfLoopComplement (loopedCompleteBipartite n)).Adj (.inr w) (.inl u)) := by
  have hex : ∃ x : Fin n ⊕ Fin (n - 1), (loopedCompleteBipartite n).Adj x x :=
    ⟨.inl ⟨0, hn⟩, by simp⟩
  have hreg := isRegularOfDegree_selfLoopComplement (isRegularOfDegree_loopedCompleteBipartite hn)
  rw [deltaSigma_of_loopCount_pos (by simp; omega), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, show n + (n - 1) - n - 0 = n - 1 by omega] at hreg
  refine ⟨hreg, fun u v ↦ ?_, fun w₁ w₂ ↦ ?_, fun u w ↦ ?_⟩ <;> simp [selfLoopComplement_adj, hex]

private lemma elimQ_mul_ones_mul_elimP (p q : ℕ) :
    elimQ p * (Matrix.of fun (_ : Unit ⊕ Fin p) (_ : Unit ⊕ Fin q) ↦ (1 : ℂ)) * elimP q =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ ((q + 1 : ℕ) : ℂ)) (Matrix.of fun _ _ ↦ 1) 0 0 := by
  have hones : (Matrix.of fun (_ : Unit ⊕ Fin p) (_ : Unit ⊕ Fin q) ↦ (1 : ℂ)) =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) := by ext (⟨⟩ | _) (⟨⟩ | _) <;> rfl
  rw [hones, elimQ, elimP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1 <;> ext <;> simp [Matrix.mul_apply, add_comm]

/-- Exact complex eigenvalue multiset of `loopedCompleteBipartite n` for `2 ≤ n`:
$\{[n]^1, [1]^{n-1}, [0]^{n-2}, [1 - n]^1\}$. -/
theorem eigenvaluesC_loopedCompleteBipartite {n : ℕ} (hn : 2 ≤ n) :
    eigenvaluesC (loopedCompleteBipartite n) = {(n : ℂ)} + Multiset.replicate (n - 1) 1 +
      Multiset.replicate (n - 2) 0 + {(1 - (n : ℂ))} := by classical
  let a : ℕ := n - 1; let b : ℕ := n - 2
  have ha : a + 1 = n := by omega
  have hb : b + 1 = n - 1 := by omega
  let e₁ := Equiv.sumCongr ((finCongr ha.symm).trans (finSuccSumUnit a))
    ((finCongr hb.symm).trans (finSuccSumUnit b))
  let M₁ : Matrix ((Unit ⊕ Fin a) ⊕ (Unit ⊕ Fin b)) ((Unit ⊕ Fin a) ⊕ (Unit ⊕ Fin b)) ℂ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0
  have hM₁_eq : Matrix.reindex e₁ e₁ ((loopedCompleteBipartite n).adjMatrix ℂ) = M₁ := by
    ext (x | x) (y | y) <;> simp [M₁, e₁, Digraph.adjMatrix_apply, Matrix.one_apply]
  let P_tot := Matrix.fromBlocks (elimP a) 0 0 (elimP b)
  let Q_tot := Matrix.fromBlocks (elimQ a) 0 0 (elimQ b)
  have hPQ_tot : P_tot * Q_tot = 1 := by
    dsimp only [P_tot, Q_tot]; rw [Matrix.fromBlocks_multiply, elimP_mul_elimQ, elimP_mul_elimQ,
      ← Matrix.fromBlocks_one]; simp
  have hconj : Q_tot * M₁ * P_tot = Matrix.fromBlocks 1
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ ((b + 1 : ℕ) : ℂ)) (Matrix.of fun _ _ ↦ 1) 0 0)
      (Matrix.fromBlocks (Matrix.of fun _ _ ↦ ((a + 1 : ℕ) : ℂ)) (Matrix.of fun _ _ ↦ 1) 0 0)
      0 := by
    dsimp only [Q_tot, M₁, P_tot]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add,
      elimQ_mul_elimP, elimQ_mul_ones_mul_elimP]
  let e₂ := Equiv.sumSumSumComm Unit (Fin a) Unit (Fin b)
  let C₁₁ : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ ((n - 1 : ℕ) : ℂ))
      (Matrix.of fun _ _ ↦ (n : ℂ)) 0
  let C₁₂ : Matrix (Unit ⊕ Unit) (Fin a ⊕ Fin b) ℂ :=
    Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1) 0
  let C₂₂ := Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℂ) 0 0 (0 : Matrix (Fin b) (Fin b) ℂ)
  have hM₃_eq : Matrix.reindex e₂ e₂ (Q_tot * M₁ * P_tot) = Matrix.fromBlocks C₁₁ C₁₂ 0 C₂₂ := by
    rw [hconj, ha, hb]
    ext ((⟨⟩ | ⟨⟩) | (i | i)) ((⟨⟩ | ⟨⟩) | (j | j)) <;> simp [e₂, C₁₁, C₁₂, C₂₂, Matrix.one_apply]
  let eFin2 : Unit ⊕ Unit ≃ Fin 2 := ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1),
    fun i ↦ if i = 0 then .inl () else .inr (), fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl,
    fun i ↦ by fin_cases i <;> rfl⟩
  have hcp_C₁₁ : C₁₁.charpoly = (X - C (n : ℂ)) * (X - C (1 - (n : ℂ))) := by
    rw [← Matrix.charpoly_reindex eFin2 C₁₁, Matrix.charpoly, Matrix.det_fin_two]
    have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
      Matrix.charmatrix_apply_ne _ _ _ h10, Matrix.reindex_apply, Matrix.submatrix_apply, eFin2,
      Equiv.coe_fn_symm_mk, ↓reduceIte, h10, C₁₁, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, hn1, map_sub, map_one, map_zero]; ring
  have hcp_C₂₂ : C₂₂.charpoly = (X - 1) ^ (n - 1) * X ^ (n - 2) := by
    rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one, Matrix.charpoly_zero,
      Fintype.card_fin, Fintype.card_fin]
  have hcp_tot : ((loopedCompleteBipartite n).adjMatrix ℂ).charpoly =
      ((X - C (n : ℂ)) * (X - C (1 - (n : ℂ)))) * ((X - 1) ^ (n - 1) * X ^ (n - 2)) := by
    rw [← Matrix.charpoly_reindex e₁, hM₁_eq, ← charpoly_conj_of_mul_eq_one hPQ_tot M₁,
      ← Matrix.charpoly_reindex e₂, hM₃_eq, Matrix.charpoly_fromBlocks_zero₂₁, hcp_C₁₁, hcp_C₂₂]
  have hne1 : (X - C (n : ℂ)) * (X - C (1 - (n : ℂ))) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hne2 : ((X - 1 : ℂ[X]) ^ (n - 1)) * X ^ (n - 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : ℂ)))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [eigenvaluesC_def, hcp_tot, Polynomial.roots_mul (mul_ne_zero hne1 hne2),
    Polynomial.roots_mul hne1, Polynomial.roots_mul hne2, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_pow,
    show (X - 1 : ℂ[X]) = X - C 1 by simp, Polynomial.roots_X_sub_C, Polynomial.roots_X]
  simp only [Multiset.nsmul_singleton]; abel

/-- Exact complex eigenvalue multiset of `selfLoopComplement (loopedCompleteBipartite n)` for
`2 ≤ n`: $\{[n - 1]^1, [-1]^{n-1}, [0]^{n-2}, [n - 1]^1\}$. -/
theorem eigenvaluesC_selfLoopComplement_loopedCompleteBipartite {n : ℕ} (hn : 2 ≤ n) :
    eigenvaluesC (selfLoopComplement (loopedCompleteBipartite n)) = {((n : ℂ) - 1)} +
      Multiset.replicate (n - 1) (-1) + Multiset.replicate (n - 2) 0 + {((n : ℂ) - 1)} := by
  let _ : Nonempty (Fin n ⊕ Fin (n - 1)) := ⟨.inl ⟨0, by omega⟩⟩
  rw [eigenvaluesC_selfLoopComplement_of_isRegularOfDegree
    (isRegularOfDegree_loopedCompleteBipartite (by omega)),
    deltaSigma_of_loopCount_pos (by simp; omega), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    eigenvaluesC_loopedCompleteBipartite hn]
  have herase : ({(n : ℂ)} + Multiset.replicate (n - 1) 1 + Multiset.replicate (n - 2) 0 +
      {(1 - (n : ℂ))}).erase (n : ℂ) =
      Multiset.replicate (n - 1) 1 + Multiset.replicate (n - 2) 0 + {(1 - (n : ℂ))} := by
    rw [add_assoc, add_assoc, Multiset.singleton_add, Multiset.erase_cons_head, add_assoc]
  rw [herase]; simp only [Nat.cast_zero, neg_zero, zero_sub, sub_zero, Multiset.map_add,
    Multiset.map_replicate, Multiset.map_singleton, neg_sub]
  rw [show ((n : ℂ) + ((n : ℂ) - 1) - (n : ℂ)) = (n : ℂ) - 1 by ring, ← Multiset.singleton_add]
  abel

private lemma sum_four_multiset {n : ℕ} (hn : 2 ≤ n) (a b c d μ : ℝ) :
    ((({(a : ℂ)} + Multiset.replicate (n - 1) (b : ℂ) + Multiset.replicate (n - 2) (c : ℂ) +
      {(d : ℂ)}).map fun z ↦ |z.re - μ|).sum) =
      |a - μ| + ((n : ℝ) - 1) * |b - μ| + ((n : ℝ) - 2) * |c - μ| + |d - μ| := by
  simp [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]; ring
private lemma card_bipartite_real {n : ℕ} (hn : 2 ≤ n) :
    (Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ) = 2 * (n : ℝ) - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

/-- Exact closed-form energy of `loopedCompleteBipartite n` for `2 ≤ n`. -/
theorem energy_loopedCompleteBipartite {n : ℕ} (hn : 2 ≤ n) : energy (loopedCompleteBipartite n) =
    2 * (3 * (n : ℝ) - 1) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  rw [energy_def, eigenvaluesC_loopedCompleteBipartite hn, loopCount_loopedCompleteBipartite,
    card_bipartite_real hn]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hc_lt1 : (n : ℝ) / (2 * (n : ℝ) - 1) < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hc_nn : 0 ≤ (n : ℝ) / (2 * (n : ℝ) - 1) := div_nonneg (by linarith) hden_pos.le
  have hsum := sum_four_multiset hn (n : ℝ) 1 0 (1 - (n : ℝ)) ((n : ℝ) / (2 * (n : ℝ) - 1))
  simp only [Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_zero,
    Complex.ofReal_sub] at hsum
  rw [hsum, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  have : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Exact closed-form energy of `selfLoopComplement (loopedCompleteBipartite n)` for `2 ≤ n`. -/
theorem energy_selfLoopComplement_loopedCompleteBipartite {n : ℕ} (hn : 2 ≤ n) :
    energy (selfLoopComplement (loopedCompleteBipartite n)) =
      8 * ((n : ℝ) - 1) ^ 2 / (2 * (n : ℝ) - 1) := by
  have hpos : 0 < (loopedCompleteBipartite n).loopCount := by simp; omega
  rw [energy_def, eigenvaluesC_selfLoopComplement_loopedCompleteBipartite hn,
    loopCount_selfLoopComplement_of_pos hpos, loopCount_loopedCompleteBipartite,
    card_bipartite_real hn]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : ((Fintype.card (Fin n ⊕ Fin (n - 1)) - n : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show n + (n - 1) - n = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hc_lt : ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ≤ (n : ℝ) - 1 := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  have hc_nn : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := div_nonneg (by linarith) hden_pos.le
  have hsum := sum_four_multiset hn ((n : ℝ) - 1) (-1) 0 ((n : ℝ) - 1)
    (((n : ℝ) - 1) / (2 * (n : ℝ) - 1))
  simp only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_neg,
    Complex.ofReal_zero] at hsum
  rw [hsub, hsum, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  have : (n : ℝ) * 2 - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Exact closed-form energy sum for `loopedCompleteBipartite n` and its self-loop complement
(`2 ≤ n`). -/
theorem energy_add_selfLoopComplement_loopedCompleteBipartite {n : ℕ} (hn : 2 ≤ n) :
    energy (loopedCompleteBipartite n) + energy (selfLoopComplement (loopedCompleteBipartite n)) =
      2 * (7 * (n : ℝ) - 5) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  rw [energy_loopedCompleteBipartite hn, energy_selfLoopComplement_loopedCompleteBipartite hn]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  rw [← add_div, div_eq_div_iff hden hden]; ring

/-- Index-set cardinalities (`|S₁| = n`, `|S₂^{>0}| = n - 2`, `|S₂^{≤0}| = 0`, `|S₃| = 1`) and
regular complement energy-sum evaluation for `loopedCompleteBipartite n` (`2 ≤ n`). -/
theorem regSpec_loopedCompleteBipartite_spec {n : ℕ} (hn : 2 ≤ n)
    (lam : Fin (Fintype.card (Fin n ⊕ Fin (n - 1))) → ℂ)
    (hlam : Finset.univ.val.map lam = eigenvaluesC (loopedCompleteBipartite n))
    (hlam0 : lam ⟨0, by rw [Fintype.card_sum, Fintype.card_fin]; omega⟩ = (n : ℂ)) :
    let D := loopedCompleteBipartite n
    (regSpecS1 D lam).card = n ∧
      (regSpecS2Pos D lam).card = n - 2 ∧
      (regSpecS2Nonpos D lam).card = 0 ∧
      (regSpecS3 D lam).card = 1 ∧
      ∑ i ∈ regSpecS1 D lam ∪ regSpecS2Nonpos D lam ∪ regSpecS3 D lam, |(lam i).re| =
        3 * (n : ℝ) - 2 ∧
      2 * ((Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ) - (n : ℝ) - 1) +
        2 * (∑ i ∈ regSpecS1 D lam ∪ regSpecS2Nonpos D lam ∪ regSpecS3 D lam, |(lam i).re|) +
        (2 * (D.loopCount : ℝ) / (Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ)) *
          ((regSpecS2Nonpos D lam).card + (regSpecS3 D lam).card - (regSpecS1 D lam).card + 1) -
        2 * ((regSpecS2Nonpos D lam).card + (regSpecS3 D lam).card) =
        2 * (7 * (n : ℝ) - 5) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by classical
  intro D
  let _ : Nonempty (Fin n ⊕ Fin (n - 1)) := ⟨.inl ⟨0, by omega⟩⟩
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let c : ℝ := (D.loopCount : ℝ) / (Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ)
  let c' : ℝ := ((Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ) - (D.loopCount : ℝ)) /
    (Fintype.card (Fin n ⊕ Fin (n - 1)) : ℝ)
  have hc_eq : c = (n : ℝ) / (2 * (n : ℝ) - 1) := by
    dsimp [c, D]; rw [loopCount_loopedCompleteBipartite, card_bipartite_real hn]
  have hc'_eq : c' = ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
    dsimp [c', D]; rw [loopCount_loopedCompleteBipartite, card_bipartite_real hn]; ring_nf
  have hc_pos : 0 < c := by rw [hc_eq]; positivity
  have hc_lt1 : c < 1 := by rw [hc_eq, div_lt_one hden_pos]; linarith
  have hc'_pos : 0 < c' := by rw [hc'_eq]; exact div_pos (by linarith) hden_pos
  have h1n_le : 1 - (n : ℝ) ≤ -c := by linarith
  have hn_ge : c ≤ (n : ℝ) := by linarith
  have heig := eigenvaluesC_loopedCompleteBipartite hn
  have mfil_rep_pos {p : ℂ → Prop} [DecidablePred p] {k : ℕ} {z : ℂ} (hz : p z) :
      (Multiset.replicate k z).filter p = Multiset.replicate k z :=
    Multiset.filter_eq_self.mpr fun _ h ↦ (Multiset.mem_replicate.mp h).2 ▸ hz
  have mfil_rep_neg {p : ℂ → Prop} [DecidablePred p] {k : ℕ} {z : ℂ} (hz : ¬ p z) :
      (Multiset.replicate k z).filter p = 0 :=
    Multiset.filter_eq_nil.mpr fun _ h ↦ (Multiset.mem_replicate.mp h).2 ▸ hz
  have mfil_sing_pos {p : ℂ → Prop} [DecidablePred p] {z : ℂ} (hz : p z) :
      ({z} : Multiset ℂ).filter p = {z} := by simp [hz]
  have mfil_sing_neg {p : ℂ → Prop} [DecidablePred p] {z : ℂ} (hz : ¬ p z) :
      ({z} : Multiset ℂ).filter p = 0 := by simp [hz]
  have card_fil (p : ℂ → Prop) [DecidablePred p] (q : Fin (Fintype.card (Fin n ⊕ Fin (n - 1))) →
      Prop) [DecidablePred q] (hq : ∀ i, q i ↔ p (lam i)) :
      (Finset.univ.filter q).card = ((eigenvaluesC D).filter p).card := by
    rw [show Finset.univ.filter q = Finset.univ.filter (fun i ↦ p (lam i)) from by
        ext i; simp [hq],
      Finset.card_def, ← Multiset.card_map lam, ← filter_eigenvaluesC_eq hlam p]
  have hS1_fil : (eigenvaluesC D).filter (fun z : ℂ ↦ c ≤ z.re) =
      {(n : ℂ)} + Multiset.replicate (n - 1) 1 := by
    rw [heig, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      mfil_sing_pos (by simp only [Complex.natCast_re]; linarith),
      mfil_rep_pos (by simp only [Complex.one_re]; linarith),
      mfil_rep_neg (by simp only [Complex.zero_re]; linarith),
      mfil_sing_neg (by simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]; linarith),
      add_zero, add_zero]
  have hS2p_fil : (eigenvaluesC D).filter (fun z : ℂ ↦ -c < z.re ∧ z.re < c ∧ 0 < z.re + c') =
      Multiset.replicate (n - 2) 0 := by
    rw [heig, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      mfil_sing_neg (fun h ↦ by simp only [Complex.natCast_re] at h; linarith),
      mfil_rep_neg (fun h ↦ by simp only [Complex.one_re] at h; linarith),
      mfil_rep_pos (by
        simp only [Complex.zero_re, zero_add]; exact ⟨by linarith, hc_pos, hc'_pos⟩),
      mfil_sing_neg (fun h ↦ by
        simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at h; linarith),
      zero_add, zero_add, add_zero]
  have hS2n_fil :
      (eigenvaluesC D).filter (fun z : ℂ ↦ -c < z.re ∧ z.re < c ∧ z.re + c' ≤ 0) = 0 := by
    rw [heig, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      mfil_sing_neg (fun h ↦ by simp only [Complex.natCast_re] at h; linarith),
      mfil_rep_neg (fun h ↦ by simp only [Complex.one_re] at h; linarith),
      mfil_rep_neg (fun h ↦ by simp only [Complex.zero_re, zero_add] at h; linarith),
      mfil_sing_neg (fun h ↦ by
        simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re] at h; linarith)]; simp
  have hS3_fil : (eigenvaluesC D).filter (fun z : ℂ ↦ z.re ≤ -c) = {(1 - (n : ℂ))} := by
    rw [heig, Multiset.filter_add, Multiset.filter_add, Multiset.filter_add,
      mfil_sing_neg (by simp only [Complex.natCast_re]; linarith),
      mfil_rep_neg (by simp only [Complex.one_re]; linarith),
      mfil_rep_neg (by simp only [Complex.zero_re]; linarith),
      mfil_sing_pos (by simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]; linarith)]
    simp
  have hc1 : (regSpecS1 D lam).card = n := by
    rw [regSpecS1_def]
    exact (card_fil (fun z : ℂ ↦ c ≤ z.re) _ fun _ ↦ Iff.rfl).trans (by
      rw [hS1_fil, Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate]; omega)
  have hc2p : (regSpecS2Pos D lam).card = n - 2 := by
    rw [regSpecS2Pos_def]
    exact (card_fil (fun z : ℂ ↦ -c < z.re ∧ z.re < c ∧ 0 < z.re + c') _ fun _ ↦
      Iff.rfl).trans (by rw [hS2p_fil, Multiset.card_replicate])
  have hc2n : (regSpecS2Nonpos D lam).card = 0 := by
    rw [regSpecS2Nonpos_def]
    exact (card_fil (fun z : ℂ ↦ -c < z.re ∧ z.re < c ∧ z.re + c' ≤ 0) _ fun _ ↦
      Iff.rfl).trans (by rw [hS2n_fil, Multiset.card_zero])
  have hc3 : (regSpecS3 D lam).card = 1 := by
    rw [show regSpecS3 D lam = Finset.univ.filter fun i ↦ (lam i).re ≤ -c by ext i; simp [c]]
    exact (card_fil (fun z : ℂ ↦ z.re ≤ -c) _ fun _ ↦ Iff.rfl).trans (by
      rw [hS3_fil, Multiset.card_singleton])
  have hS2n_empty : regSpecS2Nonpos D lam = ∅ := Finset.card_eq_zero.mp hc2n
  have hsum_eq : ∑ i ∈ regSpecS1 D lam ∪ regSpecS2Nonpos D lam ∪ regSpecS3 D lam, |(lam i).re| =
      3 * (n : ℝ) - 2 := by
    rw [hS2n_empty, Finset.union_empty, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h3 ↦ by
      have h1' := mem_regSpecS1_iff.mp h1; have h3' := mem_regSpecS3_iff.mp h3
      change c ≤ _ at h1'; change _ ≤ -c at h3'; linarith)]
    have h1 : ∑ i ∈ regSpecS1 D lam, |(lam i).re| =
        (((eigenvaluesC D).filter fun z : ℂ ↦ c ≤ z.re).map fun z ↦ |z.re|).sum := by
      rw [show ((eigenvaluesC D).filter fun z : ℂ ↦ c ≤ z.re) = (regSpecS1 D lam).val.map lam from
        by simpa [regSpecS1_def, c] using filter_eigenvaluesC_eq hlam (fun z : ℂ ↦ c ≤ z.re),
        Multiset.map_map, Finset.sum_map_val]; rfl
    have h3 : ∑ i ∈ regSpecS3 D lam, |(lam i).re| =
        (((eigenvaluesC D).filter fun z : ℂ ↦ z.re ≤ -c).map fun z ↦ |z.re|).sum := by
      rw [show ((eigenvaluesC D).filter fun z : ℂ ↦ z.re ≤ -c) = (regSpecS3 D lam).val.map lam from
        by rw [filter_eigenvaluesC_eq hlam]; congr 2; ext i; simp [c],
        Multiset.map_map, Finset.sum_map_val]; rfl
    rw [h1, h3, hS1_fil, hS3_fil]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul,
      Complex.natCast_re, Complex.one_re, Complex.sub_re,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ n), abs_one,
      abs_of_nonpos (by linarith : 1 - (n : ℝ) ≤ 0), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hσ_half : Fintype.card (Fin n ⊕ Fin (n - 1)) ≤ 2 * D.loopCount := by
    simp only [D, Fintype.card_sum, Fintype.card_fin, loopCount_loopedCompleteBipartite]; omega
  refine ⟨hc1, hc2p, hc2n, hc3, hsum_eq, ?_⟩
  rw [← energy_add_selfLoopComplement_of_regular_ge_half
      (isRegularOfDegree_loopedCompleteBipartite (by omega)) hσ_half lam hlam hlam0,
    energy_add_selfLoopComplement_loopedCompleteBipartite hn]

end LoopedCompleteBipartite

end Papers.arxiv_2508_07004
