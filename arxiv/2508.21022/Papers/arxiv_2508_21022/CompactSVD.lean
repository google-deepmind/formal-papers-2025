module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2508_21022.Defs

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-Compact Singular Value Decomposition and Matrix Spectral Identities

This module develops rank-`J.rank` compact singular value decompositions (`IsRankCompactSVD`) for
real matrices `J : Matrix (Fin m) (Fin n) ℝ`, extension to full SVDs, and exact formulas for
Moore–Penrose pseudoinverses, fractional matrix powers, and column spaces for `arXiv:2508.21022v3`
under standard Lean axioms.

## Main declarations

- `IsRankCompactSVD`, `isRankCompactSVD_def`, `isRankCompactSVD_iff`: predicate characterizing a
  rank-`J.rank` compact SVD with nonincreasing strictly positive singular values.
- `toRankCompactSVD`, `isRankCompactSVD_toRankCompactSVD`, `exists_rankCompactSVD`,
  `canonicalRankCompactSVD`, `isRankCompactSVD_canonicalRankCompactSVD`: existence and canonical
  construction by truncating a full SVD.
- `IsRankCompactSVD.exists_fullSVD`, `IsRankCompactSVD.singularValues_eq`: orthonormal extension to
  a full SVD and agreement with `LinearMap.singularValues`.
- `IsRankCompactSVD.transpose_mul_self`, `IsRankCompactSVD.mul_transpose_self`,
  `IsRankCompactSVD.pinv_eq`, `IsRankCompactSVD.pinv_transpose_mul_self`,
  `IsRankCompactSVD.pinv_mul_transpose_self`,
  `IsRankCompactSVD.posSemidefRpow_half_pinv_transpose_mul_self`,
  `IsRankCompactSVD.posSemidefRpow_half_transpose_mul_self`: Gram, pseudoinverse, and square-root
  factorizations.
- `IsRankCompactSVD.range_V_eq_range_transpose`,
  `IsRankCompactSVD.mul_transpose_V_toEuclideanLin_of_mem_range`: characterization of `range(Jᵀ)`.

## Source correspondence

- `arXiv:2508.21022v3`, Appendix C, Appendix E, and
  Appendix F: compact SVD prerequisites.
-/

public section

namespace Papers.arxiv_2508_21022

open scoped BigOperators InnerProductSpace Matrix MatrixOrder

/-- Predicate asserting that `D : Matrix.CompactSVD m n e` is a rank-compact singular value
decomposition of `J : Matrix (Fin m) (Fin n) ℝ`, with inner dimension `e = J.rank` and
nonincreasing strictly positive singular values. -/
def IsRankCompactSVD {m n e : ℕ} (D : Matrix.CompactSVD m n e)
    (J : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  D.IsCompactSVD J ∧ e = J.rank ∧ Antitone D.s ∧ ∀ i, 0 < D.s i

/-- Definitional expansion of `IsRankCompactSVD`. -/
theorem isRankCompactSVD_def {m n e : ℕ} (D : Matrix.CompactSVD m n e)
    (J : Matrix (Fin m) (Fin n) ℝ) :
    IsRankCompactSVD D J =
      (D.IsCompactSVD J ∧ e = J.rank ∧ Antitone D.s ∧ ∀ i, 0 < D.s i) := by rfl

@[simp]
theorem isRankCompactSVD_iff {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} :
    IsRankCompactSVD D J ↔
      D.IsCompactSVD J ∧ e = J.rank ∧ Antitone D.s ∧ ∀ i, 0 < D.s i :=
  Iff.rfl

/-- Underlying `Matrix.CompactSVD.IsCompactSVD` witness from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.isCompactSVD {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    D.IsCompactSVD J :=
  hD.1

/-- Inner dimension equality `e = J.rank` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.rank_eq {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    e = J.rank :=
  hD.2.1

/-- Monotonicity (`Antitone D.s`) of singular values in `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.antitone_s {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    Antitone D.s :=
  hD.2.2.1

/-- Strict positivity of every singular value in `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.s_pos {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) (i : Fin e) :
    0 < D.s i :=
  hD.2.2.2 i

/-- Nonnegativity of every singular value in `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.s_nonneg {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) (i : Fin e) :
    0 ≤ D.s i :=
  (hD.s_pos i).le

/-- Matrix factorization `J = D.eval` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.eq_eval {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    J = D.eval :=
  hD.isCompactSVD.2.2.2

/-- Left column-orthonormality `D.Uᵀ * D.U = 1` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.U_transpose_mul_U {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    D.Uᵀ * D.U = 1 :=
  Matrix.isOrthonormalCols_iff.mp hD.isCompactSVD.1

/-- Right column-orthonormality `D.Vᵀ * D.V = 1` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.V_transpose_mul_V {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    D.Vᵀ * D.V = 1 :=
  Matrix.isOrthonormalCols_iff.mp hD.isCompactSVD.2.1

/-- Truncation of a full singular value decomposition `F : Matrix.FullSVD m n` to the leading
`J.rank` singular vectors and singular values. -/
noncomputable def toRankCompactSVD {m n : ℕ} (F : Matrix.FullSVD m n)
    (J : Matrix (Fin m) (Fin n) ℝ) : Matrix.CompactSVD m n J.rank :=
  ⟨F.U.submatrix id (Fin.castLE J.rank_le_height),
    fun k ↦ F.s ⟨k.1, lt_of_lt_of_le k.2 (le_min J.rank_le_height J.rank_le_width)⟩,
    F.V.submatrix id (Fin.castLE J.rank_le_width)⟩

/-- Definitional expansion of `toRankCompactSVD`. -/
theorem toRankCompactSVD_def {m n : ℕ} (F : Matrix.FullSVD m n) (J : Matrix (Fin m) (Fin n) ℝ) :
    toRankCompactSVD F J =
      ⟨F.U.submatrix id (Fin.castLE J.rank_le_height),
        fun k ↦ F.s ⟨k.1, lt_of_lt_of_le k.2 (le_min J.rank_le_height J.rank_le_width)⟩,
        F.V.submatrix id (Fin.castLE J.rank_le_width)⟩ := by rfl

@[simp]
theorem toRankCompactSVD_U {m n : ℕ} (F : Matrix.FullSVD m n) (J : Matrix (Fin m) (Fin n) ℝ) :
    (toRankCompactSVD F J).U = F.U.submatrix id (Fin.castLE J.rank_le_height) := by rfl

@[simp]
theorem toRankCompactSVD_s {m n : ℕ} (F : Matrix.FullSVD m n) (J : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin J.rank) :
    (toRankCompactSVD F J).s k =
      F.s ⟨k.1, lt_of_lt_of_le k.2 (le_min J.rank_le_height J.rank_le_width)⟩ := by rfl

@[simp]
theorem toRankCompactSVD_V {m n : ℕ} (F : Matrix.FullSVD m n) (J : Matrix (Fin m) (Fin n) ℝ) :
    (toRankCompactSVD F J).V = F.V.submatrix id (Fin.castLE J.rank_le_width) := by rfl

private lemma isOrthonormalCols_submatrix_castLE {p q : ℕ} (hpq : q ≤ p)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (Q.submatrix id (Fin.castLE hpq)).IsOrthonormalCols := by
  have hQgram : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab : (Qᵀ * Q) (Fin.castLE hpq a) (Fin.castLE hpq b) =
      (1 : Matrix (Fin p) (Fin p) ℝ) (Fin.castLE hpq a) (Fin.castLE hpq b) :=
    congrFun (congrFun hQgram _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hpq).eq_iff] using hab

/-- Truncating any full SVD of `J` to `J.rank` columns yields a rank-compact SVD of `J`. -/
theorem isRankCompactSVD_toRankCompactSVD {m n : ℕ} {F : Matrix.FullSVD m n}
    {J : Matrix (Fin m) (Fin n) ℝ} (hF : F.IsFullSVD J) :
    IsRankCompactSVD (toRankCompactSVD F J) J := by
  have hT : F.toThin.IsOrderedThinSVD J := hF.toOrderedThinSVD
  have hrank_min : J.rank ≤ min m n := le_min J.rank_le_height J.rank_le_width
  refine ⟨⟨isOrthonormalCols_submatrix_castLE J.rank_le_height hF.1,
    isOrthonormalCols_submatrix_castLE J.rank_le_width hF.2.1,
    fun k ↦ hF.2.2.1 _, ?_⟩, rfl, fun a b hab ↦ hF.2.2.2.1 (Fin.le_def.mp hab),
    fun k ↦ (hT.singularValues_pos_iff_lt_rank
      ⟨k.1, lt_of_lt_of_le k.2 hrank_min⟩).mpr k.2⟩
  ext i j
  rw [Matrix.CompactSVD.eval_apply]
  have hJeq : J i j = F.toThin.eval i j := by rw [hF.2.2.2.2, F.toThin_eval]
  rw [hJeq, Matrix.CompactSVD.eval_apply]
  symm
  rw [← Finset.sum_subset
    (s₁ := Finset.univ.filter fun b : Fin (min m n) ↦ b.1 < J.rank) (Finset.subset_univ _)]
  · symm
    refine Finset.sum_bij (fun b hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin J.rank → ℕ) h))
      (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hrank_min⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
      (fun b hb ↦ ?_)
    simp only [toRankCompactSVD_U, toRankCompactSVD_s, toRankCompactSVD_V,
      Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_V,
      Matrix.submatrix_apply, id_eq]
    rfl
  · intro b _ hb
    have hnot : ¬ b.1 < J.rank := by simpa using hb
    have hnot_pos : ¬ 0 < F.toThin.s b :=
      fun hp ↦ hnot ((hT.singularValues_pos_iff_lt_rank b).mp hp)
    have hzero : F.toThin.s b = 0 := le_antisymm (not_lt.mp hnot_pos) (hF.2.2.1 b)
    simp [hzero]

/-- Every real matrix `J` admits a rank-`J.rank` compact SVD. -/
theorem exists_rankCompactSVD {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    ∃ D : Matrix.CompactSVD m n J.rank, IsRankCompactSVD D J :=
  ⟨toRankCompactSVD (Matrix.canonicalFullSVD J) J,
    isRankCompactSVD_toRankCompactSVD (Matrix.isFullSVD_canonicalFullSVD J)⟩

/-- Canonical choice of rank-`J.rank` compact SVD of `J`. -/
noncomputable def canonicalRankCompactSVD {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.CompactSVD m n J.rank :=
  Classical.choose (exists_rankCompactSVD J)

/-- `canonicalRankCompactSVD J` satisfies `IsRankCompactSVD`. -/
theorem isRankCompactSVD_canonicalRankCompactSVD {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    IsRankCompactSVD (canonicalRankCompactSVD J) J :=
  Classical.choose_spec (exists_rankCompactSVD J)

private lemma exists_orthogonal_extending_orthonormalCols {p e : ℕ} (hep : e ≤ p)
    {Q : Matrix (Fin p) (Fin e) ℝ} (hQ : Q.IsOrthonormalCols) :
    ∃ M : Matrix (Fin p) (Fin p) ℝ,
      M ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      ∀ (i : Fin p) (k : Fin e), M i ⟨k.1, lt_of_lt_of_le k.2 hep⟩ = Q i k := by
  let v : Fin p → EuclideanSpace ℝ (Fin p) := fun a ↦
    if ha : a.1 < e then WithLp.toLp 2 (fun i ↦ Q i ⟨a.1, ha⟩) else 0
  let s : Set (Fin p) := {a : Fin p | a.1 < e}
  have hQgram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a.1 < e := ha
    have hb' : b.1 < e := hb
    have hentry := congrFun (congrFun hQgram ⟨a.1, ha'⟩) ⟨b.1, hb'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
    have heq_iff : (⟨a, ha⟩ : s) = ⟨b, hb⟩ ↔ (⟨a.1, ha'⟩ : Fin e) = ⟨b.1, hb'⟩ := by
      constructor
      · intro h; exact Fin.ext (congrArg (fun x : s ↦ x.1.1) h)
      · intro h; exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin e → ℕ) h))
    simpa only [Set.domRestrict_apply, v, dite_eq_left ha', dite_eq_left hb', PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, mul_comm, heq_iff] using hentry
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = Fintype.card (Fin p) := by
    rw [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i a ↦ (b a).ofLp i
  have hMTM : Mᵀ * M = 1 := by
    ext a c
    have horth : ⟪b a, b c⟫_ℝ = if a = c then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal a c
    simpa only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
  refine ⟨M, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr hMMT, fun i k ↦ ?_⟩
  have hmem : (⟨k.1, lt_of_lt_of_le k.2 hep⟩ : Fin p) ∈ s := k.2
  have hbk := hb ⟨k.1, lt_of_lt_of_le k.2 hep⟩ hmem
  simpa only [M, Matrix.of_apply, v, dite_eq_left k.2] using
    congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x.ofLp i) hbk

/-- Every rank-compact SVD `D` of `J` extends by orthonormal completion and zero singular-value
padding to a full SVD `F` of `J` whose leading `e` left and right singular vectors equal `D.U` and
`D.V`. -/
theorem IsRankCompactSVD.exists_fullSVD {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    ∃ F : Matrix.FullSVD m n,
      F.IsFullSVD J ∧
      (∀ (i : Fin m) (k : Fin e) (hk : k.1 < m), F.U i ⟨k.1, hk⟩ = D.U i k) ∧
      (∀ (j : Fin n) (k : Fin e) (hk : k.1 < n), F.V j ⟨k.1, hk⟩ = D.V j k) ∧
      (∀ (k : Fin e) (hk : k.1 < min m n), F.s ⟨k.1, hk⟩ = D.s k) := by
  have hem : e ≤ m := hD.rank_eq ▸ J.rank_le_height
  have hen : e ≤ n := hD.rank_eq ▸ J.rank_le_width
  obtain ⟨Umat, hUorth, hUext⟩ := exists_orthogonal_extending_orthonormalCols hem hD.1.1
  obtain ⟨Vmat, hVorth, hVext⟩ := exists_orthogonal_extending_orthonormalCols hen hD.1.2.1
  let s : Fin (min m n) → ℝ := fun k ↦ if hk : k.1 < e then D.s ⟨k.1, hk⟩ else 0
  let F : Matrix.FullSVD m n := ⟨Umat, s, Vmat⟩
  have hs_nn : ∀ k : Fin (min m n), 0 ≤ s k := fun k ↦ by
    dsimp only [s]
    split_ifs with hk
    · exact (hD.s_pos ⟨k.1, hk⟩).le
    · exact le_rfl
  have hs_anti : Antitone s := by
    intro a b hab
    dsimp only [s]
    by_cases ha : a.1 < e <;> by_cases hb : b.1 < e
    · simp only [dite_eq_left ha, dite_eq_left hb]
      exact hD.antitone_s (Fin.le_def.mp hab)
    · simp only [dite_eq_left ha, dite_eq_right hb]
      exact (hD.s_pos ⟨a.1, ha⟩).le
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hab) hb) ha
    · simp only [dite_eq_right ha, dite_eq_right hb, le_rfl]
  have heval : J = F.eval := by
    ext i j
    have hJ : J i j = D.eval i j := by rw [hD.eq_eval]
    rw [hJ, ← F.toThin_eval, Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
    symm
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun b : Fin (min m n) ↦ b.1 < e) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun b hb ↦ ⟨b.1, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin e → ℕ) h))
        (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 (le_min hem hen)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
        (fun b hb ↦ ?_)
      have hbe : b.1 < e := (Finset.mem_filter.mp hb).2
      have hU_eq := hUext i ⟨b.1, hbe⟩
      have hV_eq := hVext j ⟨b.1, hbe⟩
      simp only [F, s, dite_eq_left hbe, Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s,
        Matrix.FullSVD.toThin_V, Matrix.submatrix_apply, id_eq]
      exact congrArg₂ (· * ·) (congrArg (· * D.s ⟨b.1, hbe⟩) hU_eq) hV_eq
    · intro b _ hb
      have hnot : ¬ b.1 < e := by simpa using hb
      simp [F, s, hnot]
  refine ⟨F, ⟨hUorth, hVorth, hs_nn, hs_anti, heval⟩, fun i k _ ↦ hUext i k,
    fun j k _ ↦ hVext j k, fun k _ ↦ dite_eq_left k.2⟩

/-- The singular values in any rank-compact SVD `D` of `J` agree with the operator singular values
`J.toEuclideanLin.singularValues`. -/
theorem IsRankCompactSVD.singularValues_eq {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) (i : Fin e) :
    D.s i = J.toEuclideanLin.singularValues i.1 := by
  obtain ⟨F, hF, _, _, hs_eq⟩ := hD.exists_fullSVD
  have hmin : i.1 < min m n :=
    lt_of_lt_of_le i.2 (hD.rank_eq ▸ le_min J.rank_le_height J.rank_le_width)
  rw [← hs_eq i hmin, hF.singularValues_eq ⟨i.1, hmin⟩]

/-- Right Gram factorization `Jᵀ * J = D.V * diagonal (D.s ^ 2) * D.Vᵀ` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.transpose_mul_self {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    Jᵀ * J = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  conv_lhs => rw [hD.eq_eval]
  rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Vᵀ := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hsq : (fun i ↦ D.s i * D.s i) = fun i ↦ D.s i ^ 2 :=
            funext fun i ↦ (sq (D.s i)).symm
          rw [hsq]

/-- Left Gram factorization `J * Jᵀ = D.U * diagonal (D.s ^ 2) * D.Uᵀ` from `IsRankCompactSVD`. -/
theorem IsRankCompactSVD.mul_transpose_self {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    J * Jᵀ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  conv_lhs => rw [hD.eq_eval]
  rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * (Matrix.diagonal D.s * D.Uᵀ))
      = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) * Matrix.diagonal D.s * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.Uᵀ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ D.s i ^ 2) * D.Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hsq : (fun i ↦ D.s i * D.s i) = fun i ↦ D.s i ^ 2 :=
            funext fun i ↦ (sq (D.s i)).symm
          rw [hsq]

/-- Moore–Penrose pseudoinverse of `Q * diagonal d * Qᵀ` for column-orthonormal `Q` and nonzero
diagonal entries `d`. -/
theorem pinv_orthCols_diagonal {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    {d : Fin r → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Q * Matrix.diagonal d * Qᵀ).pinv = Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · have hmul : (Q * Matrix.diagonal d * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) =
        Q * Qᵀ := by
      calc (Q * Matrix.diagonal d * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ)
          = Q * Matrix.diagonal d * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Qᵀ := by
              rw [hQ, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = Q * Qᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) :=
                funext fun i ↦ mul_inv_cancel₀ (hd i)
              rw [h1, Matrix.diagonal_one, Matrix.mul_one]
    rw [hmul]
    calc (Q * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ)
        = Q * (Qᵀ * Q) * Matrix.diagonal d * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Qᵀ := by rw [hQ, Matrix.mul_one]
  · have hmul : (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ) =
        Q * Qᵀ := by
      calc (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ)
          = Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * Q) * Matrix.diagonal d * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d) * Qᵀ := by
              rw [hQ, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = Q * Qᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have h1 : (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ (1 : ℝ) :=
                funext fun i ↦ inv_mul_cancel₀ (hd i)
              rw [h1, Matrix.diagonal_one, Matrix.mul_one]
    rw [hmul]
    calc (Q * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ)
        = Q * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ := by rw [hQ, Matrix.mul_one]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    calc Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * (Q * (Matrix.diagonal d * Qᵀ))))
        = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * Q) * Matrix.diagonal d) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Qᵀ := by
            rw [hQ, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            have hcomm : (fun i ↦ (d i)⁻¹ * d i) = fun i ↦ d i * (d i)⁻¹ :=
              funext fun i ↦ mul_comm _ _
            rw [hcomm]
      _ = Q * (Matrix.diagonal d * (Qᵀ * (Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ)))) := by
            simp only [Matrix.mul_assoc]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    calc Q * (Matrix.diagonal d * (Qᵀ * (Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * Qᵀ))))
        = Q * (Matrix.diagonal d * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * Q) * Matrix.diagonal d) * Qᵀ := by
            rw [hQ, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            have hcomm : (fun i ↦ d i * (d i)⁻¹) = fun i ↦ (d i)⁻¹ * d i :=
              funext fun i ↦ mul_comm _ _
            rw [hcomm]
      _ = Q * (Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Qᵀ * (Q * (Matrix.diagonal d * Qᵀ)))) := by
            simp only [Matrix.mul_assoc]

/-- Moore–Penrose pseudoinverse formula `J⁺ = D.V * diagonal (D.s⁻¹) * D.Uᵀ` for a rank-compact
SVD `D` of `J`. -/
theorem IsRankCompactSVD.pinv_eq {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    J.pinv = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  have hs_ne : ∀ i, D.s i ≠ 0 := fun i ↦ (hD.s_pos i).ne'
  have hJG : J * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) = D.U * D.Uᵀ := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def]
    calc D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ)
        = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
            Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) * D.Uᵀ := by
            rw [hV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.U * D.Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun i ↦ D.s i * (D.s i)⁻¹) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ mul_inv_cancel₀ (hs_ne i)
            rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  have hGJ : (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ) * J = D.V * D.Vᵀ := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def]
    calc D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * D.U) *
            Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s) * D.Vᵀ := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun i ↦ (D.s i)⁻¹ * D.s i) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ inv_mul_cancel₀ (hs_ne i)
            rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hJG, hD.eq_eval, Matrix.CompactSVD.eval_def]
    conv_rhs => rw [hD.eq_eval, Matrix.CompactSVD.eval_def]
    calc D.U * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)
        = D.U * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal D.s * D.Vᵀ := by rw [hU, Matrix.mul_one]
  · rw [hGJ]
    calc D.V * D.Vᵀ * (D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ)
        = D.V * (D.Vᵀ * D.V) * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by rw [hV, Matrix.mul_one]
  · rw [hJG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hGJ, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Moore–Penrose pseudoinverse of `Jᵀ * J` in terms of a rank-compact SVD `D` of `J`. -/
theorem IsRankCompactSVD.pinv_transpose_mul_self {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    (Jᵀ * J).pinv = D.V * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Vᵀ := by
  rw [hD.transpose_mul_self]
  exact pinv_orthCols_diagonal hD.V_transpose_mul_V fun i ↦ pow_ne_zero 2 (hD.s_pos i).ne'

/-- Moore–Penrose pseudoinverse of `J * Jᵀ` in terms of a rank-compact SVD `D` of `J`. -/
theorem IsRankCompactSVD.pinv_mul_transpose_self {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    (J * Jᵀ).pinv = D.U * Matrix.diagonal (fun i ↦ (D.s i ^ 2)⁻¹) * D.Uᵀ := by
  rw [hD.mul_transpose_self]
  exact pinv_orthCols_diagonal hD.U_transpose_mul_U fun i ↦ pow_ne_zero 2 (hD.s_pos i).ne'

/-- Positive semidefiniteness of `Q * diagonal d * Qᵀ` when `∀ i, 0 ≤ d i`. -/
theorem posSemidef_orthCols_diagonal {p r : ℕ} (Q : Matrix (Fin p) (Fin r) ℝ)
    {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Q * Matrix.diagonal d * Qᵀ).PosSemidef := by
  let S : Matrix (Fin p) (Fin r) ℝ := Q * Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  have hfac : Q * Matrix.diagonal d * Qᵀ = S * Sᴴ := by
    simp only [S, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose]
    calc Q * Matrix.diagonal d * Qᵀ
        = Q * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsqrt : (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) = d :=
              funext fun i ↦ Real.mul_self_sqrt (hd i)
            rw [hsqrt]
      _ = Q * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
            (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Qᵀ) := by
            simp only [Matrix.mul_assoc]
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose S

private lemma posSemidefRpow_half_orthCols_diagonal {p r : ℕ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) {d : Fin r → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Matrix.posSemidefRpow (1 / 2) (Q * Matrix.diagonal (fun i ↦ d i ^ 2) * Qᵀ) =
      Q * Matrix.diagonal d * Qᵀ := by
  let A : Matrix (Fin p) (Fin p) ℝ := Q * Matrix.diagonal (fun i ↦ d i ^ 2) * Qᵀ
  let B : Matrix (Fin p) (Fin p) ℝ := Q * Matrix.diagonal d * Qᵀ
  let R : Matrix (Fin p) (Fin p) ℝ := Matrix.posSemidefRpow (1 / 2) A
  have hA_psd : A.PosSemidef := posSemidef_orthCols_diagonal Q fun i ↦ sq_nonneg (d i)
  have hB_psd : B.PosSemidef := posSemidef_orthCols_diagonal Q hd
  have hR_psd : R.PosSemidef := Matrix.posSemidefRpow_posSemidef hA_psd (1 / 2)
  have hRR : R * R = A := by
    change Matrix.posSemidefRpow (1 / 2) A * Matrix.posSemidefRpow (1 / 2) A = A
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA_psd, add_halves,
      Matrix.posSemidefRpow_one hA_psd.isHermitian]
  have hBB : B * B = A := by
    dsimp only [A, B]
    calc (Q * Matrix.diagonal d * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ)
        = Q * Matrix.diagonal d * (Qᵀ * Q) * Matrix.diagonal d * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal d * Matrix.diagonal d) * Qᵀ := by
            rw [hQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ d i ^ 2) * Qᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have hsq : (fun i ↦ d i * d i) = fun i ↦ d i ^ 2 :=
              funext fun i ↦ (sq (d i)).symm
            rw [hsq]
  exact (CFC.mul_self_eq_mul_self_iff R B
    (Matrix.nonneg_iff_posSemidef.mpr hR_psd)
    (Matrix.nonneg_iff_posSemidef.mpr hB_psd)).mp (hRR.trans hBB.symm)

/-- Square root of `(Jᵀ * J)⁺` via `posSemidefRpow (1 / 2)` in terms of a rank-compact SVD `D`. -/
theorem IsRankCompactSVD.posSemidefRpow_half_pinv_transpose_mul_self {m n e : ℕ}
    {D : Matrix.CompactSVD m n e} {J : Matrix (Fin m) (Fin n) ℝ}
    (hD : IsRankCompactSVD D J) :
    Matrix.posSemidefRpow (1 / 2) (Jᵀ * J).pinv =
      D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ := by
  have hrew : (fun i ↦ (D.s i ^ 2)⁻¹) = fun i ↦ ((D.s i)⁻¹) ^ 2 :=
    funext fun i ↦ (inv_pow (D.s i) 2).symm
  rw [hD.pinv_transpose_mul_self, hrew]
  exact posSemidefRpow_half_orthCols_diagonal hD.V_transpose_mul_V
    fun i ↦ inv_nonneg.mpr (hD.s_pos i).le

/-- Square root of `Jᵀ * J` via `posSemidefRpow (1 / 2)` in terms of a rank-compact SVD `D`. -/
theorem IsRankCompactSVD.posSemidefRpow_half_transpose_mul_self {m n e : ℕ}
    {D : Matrix.CompactSVD m n e} {J : Matrix (Fin m) (Fin n) ℝ}
    (hD : IsRankCompactSVD D J) :
    Matrix.posSemidefRpow (1 / 2) (Jᵀ * J) = D.V * Matrix.diagonal D.s * D.Vᵀ := by
  rw [hD.transpose_mul_self]
  exact posSemidefRpow_half_orthCols_diagonal hD.V_transpose_mul_V fun i ↦ (hD.s_pos i).le

/-- The column space of `D.V` equals `range(Jᵀ)` for any rank-compact SVD `D` of `J`. -/
theorem IsRankCompactSVD.range_V_eq_range_transpose {m n e : ℕ} {D : Matrix.CompactSVD m n e}
    {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J) :
    LinearMap.range D.V.toEuclideanLin = LinearMap.range Jᵀ.toEuclideanLin := by
  have hU : D.Uᵀ * D.U = 1 := hD.U_transpose_mul_U
  have hJT : Jᵀ = D.V * (Matrix.diagonal D.s * D.Uᵀ) := by
    conv_lhs => rw [hD.eq_eval]
    rw [Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
  have hVD : D.V = Jᵀ * (D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) := by
    rw [hJT]
    symm
    calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹))
        = D.V * (Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) := by
            simp only [Matrix.mul_assoc]
      _ = D.V := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have h1 : (fun i ↦ D.s i * (D.s i)⁻¹) = fun _ ↦ (1 : ℝ) :=
              funext fun i ↦ mul_inv_cancel₀ (hD.s_pos i).ne'
            rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)).toEuclideanLin z, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hVD]
  · rintro ⟨r, rfl⟩
    refine ⟨(Matrix.diagonal D.s * D.Uᵀ).toEuclideanLin r, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hJT]

/-- On `range(Jᵀ)`, `D.V * D.Vᵀ` acts as the identity and `D.Vᵀ` preserves the Euclidean norm. -/
theorem IsRankCompactSVD.mul_transpose_V_toEuclideanLin_of_mem_range {m n e : ℕ}
    {D : Matrix.CompactSVD m n e} {J : Matrix (Fin m) (Fin n) ℝ} (hD : IsRankCompactSVD D J)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    (D.V * D.Vᵀ).toEuclideanLin x = x ∧ ‖D.Vᵀ.toEuclideanLin x‖ = ‖x‖ := by
  have hV : D.Vᵀ * D.V = 1 := hD.V_transpose_mul_V
  rw [← hD.range_V_eq_range_transpose] at hx
  rcases hx with ⟨z, rfl⟩
  have hproj : (D.V * D.Vᵀ).toEuclideanLin (D.V.toEuclideanLin z) = D.V.toEuclideanLin z := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine ⟨hproj, ?_⟩
  have hsq : ‖D.Vᵀ.toEuclideanLin (D.V.toEuclideanLin z)‖ ^ 2 = ‖D.V.toEuclideanLin z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    rw [hproj]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end Papers.arxiv_2508_21022
end
