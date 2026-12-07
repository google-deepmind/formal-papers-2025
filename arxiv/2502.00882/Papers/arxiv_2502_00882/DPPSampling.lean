module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.ReBlocK
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.Order.Hom.PowersetCard

/-!
# Determinantal Point Process (`k`-DPP) Sampling for ReBlocK (Appendix E)

Formalizes Appendix E from Goldshlager, Hu, and Lin (`arXiv:2502.00882v3`):

1. **Regularized `k`-DPP (`eq:dpp`)**: `kDppSubmatrixDet`, `kDppPartitionFn`, `kDppPMF`,
   `kDppPMF_support_finite`, `kDppPMF_colSelectMatrix`.
2. **Expected weight matrix (`eq:53`)**: `dropIdx`, `dppSpectralWeight`,
   `dpp_expectedWeightMatrix_eq` (`W̄ = (1 / e_k(q)) • (U * diag(e_{k-1}(q_{-i})) * Uᵀ)`).
3. **Exact recovery (`eq:normal-1`)**: `dpp_expectedWeightMatrix_posDef`,
   `dpp_weightedLSSol_eq_pinv`, `dpp_weightedResidual_eq`, `dpp_range_expectedProjMatrix_eq`,
   `dpp_minPosSingularValue_pos`.
4. **Dereziński et al. Lemma 4.1 & spectral rate (`eq:alpha`)**: `tailKappaSq`, `dppApproxMatrix`,
   `dppApproxMatrix_inv_le_expectedWeightMatrix`, `dpp_minPosSingularValue_ge`.
5. **Theorem E.1 (`thm:dpp`)**: `maxEntrySq`, `dppLimitVar`, `dppLimitVar_le`,
   `dpp_expectation_converge`, `dpp_tailAverage_converge`, `dpp_main_theorem`.

## Source correspondence & errata

* `reblock_article.tex`: Appendix E, `arXiv:2502.00882v3`.
* Source discrepancies: None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix Polynomial
open scoped BigOperators MatrixOrder NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2502_00882

/-! ### 1. Regularized `k`-DPP sampling distribution (`eq:dpp`) -/

section KDppDefinition

private abbrev kSubsets (m k : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard k

private noncomputable def selEmb {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding

private lemma selEmb_inj {m k : ℕ} {s₁ s₂ : Finset (Fin m)} {hs₁ : s₁.card = k}
    {hs₂ : s₂.card = k} (h : selEmb s₁ hs₁ = selEmb s₂ hs₂) : s₁ = s₂ := by
  have hrng := Matrix.range_eq_of_colSelectMatrix_eq h
  change Set.range (s₁.orderEmbOfFin hs₁) = Set.range (s₂.orderEmbOfFin hs₂) at hrng
  rwa [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hrng

/-- Principal `k × k` minor `det(A_s A_sᵀ + (lam * k) • 1)` for a `k`-subset `s` of `Fin m`. -/
def kDppSubmatrixDet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (s : Finset (Fin m)) (hs : s.card = k) : ℝ :=
  let S := Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding
  ((Sᵀ * A) * (Sᵀ * A)ᵀ + (lam * k) • 1).det

/-- Definitional expansion of `kDppSubmatrixDet`. -/
theorem kDppSubmatrixDet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (s : Finset (Fin m)) (hs : s.card = k) :
    kDppSubmatrixDet A k lam s hs =
      let S := Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding
      ((Sᵀ * A) * (Sᵀ * A)ᵀ + (lam * k) • 1).det := rfl

/-- Each principal minor `kDppSubmatrixDet A k lam s hs` is strictly positive when `0 < lam` and
`1 ≤ k`. -/
theorem kDppSubmatrixDet_pos {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk1 : 1 ≤ k)
    (A : Matrix (Fin m) (Fin n) ℝ) (s : Finset (Fin m)) (hs : s.card = k) :
    0 < kDppSubmatrixDet A k lam s hs :=
  (posDef_self_mul_transpose_add_reblock_smul_one hlam hk1 ((selEmb s hs)ᵀ * A)).det_pos

/-- Partition function `Z_dpp = ∑_{|s| = k} det(A_s A_sᵀ + (lam * k) • 1)` (`eq:dpp`). -/
def kDppPartitionFn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
    if hs : s.card = k then kDppSubmatrixDet A k lam s hs else 0

/-- Definitional expansion of `kDppPartitionFn`. -/
theorem kDppPartitionFn_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ) :
    kDppPartitionFn A k lam =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        if hs : s.card = k then kDppSubmatrixDet A k lam s hs else 0 := rfl

/-- `kDppPartitionFn A k lam` is strictly positive whenever `0 < lam`, `1 ≤ k`, and `k ≤ m`. -/
theorem kDppPartitionFn_pos {m n k : ℕ} {lam : ℝ} (hlam : 0 < lam) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) : 0 < kDppPartitionFn A k lam := by
  rw [kDppPartitionFn_def]
  refine Finset.sum_pos (fun s hs ↦ ?_) (Finset.powersetCard_nonempty.mpr (by simpa using hkm))
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  rw [dite_eq_left hcard]; exact kDppSubmatrixDet_pos hlam hk1 A s hcard

/-- Normalization identity showing the `k`-DPP subset weights sum to `1` in `ℝ≥0∞`. -/
theorem sum_kDpp_weights_eq_one {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    ∑ s : (Finset.univ : Finset (Fin m)).powersetCard k, ENNReal.ofReal
      (kDppSubmatrixDet A k lam s.1 (Finset.mem_powersetCard.mp s.2).2 /
        kDppPartitionFn A k lam) = 1 := by
  have hZ : 0 < kDppPartitionFn A k lam := kDppPartitionFn_pos hlam hk1 hkm A
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
    div_nonneg (kDppSubmatrixDet_pos hlam hk1 A s.1 _).le hZ.le, ← Finset.sum_div]
  have hnum : ∑ s : kSubsets m k,
      kDppSubmatrixDet A k lam s.1 (Finset.mem_powersetCard.mp s.2).2 =
      kDppPartitionFn A k lam := by
    rw [kDppPartitionFn_def, ← Finset.sum_coe_sort (kSubsets m k)
      (fun s ↦ if hs : s.card = k then kDppSubmatrixDet A k lam s hs else 0)]
    exact Finset.sum_congr rfl fun s _ ↦ (dite_eq_left (Finset.mem_powersetCard.mp s.2).2).symm
  rw [hnum, div_self hZ.ne', ENNReal.ofReal_one]

/-- Regularized `k`-DPP probability mass function `k-DPP(A Aᵀ + (lam * k) • 1)` over `k`-subset
column-selection matrices (`eq:dpp`). -/
def kDppPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (lam : ℝ) (hlam : 0 < lam) : PMF (Matrix (Fin m) (Fin k) ℝ) :=
  (PMF.ofFintype
    (fun s : (Finset.univ : Finset (Fin m)).powersetCard k ↦ ENNReal.ofReal
      (kDppSubmatrixDet A k lam s.1 (Finset.mem_powersetCard.mp s.2).2 /
        kDppPartitionFn A k lam))
    (sum_kDpp_weights_eq_one A hk1 hkm hlam)).map fun s ↦
      Matrix.colSelectMatrix (Fin m)
        (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding

/-- Definitional expansion of `kDppPMF`. -/
theorem kDppPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (lam : ℝ) (hlam : 0 < lam) :
    kDppPMF A k hk1 hkm lam hlam =
      (PMF.ofFintype
        (fun s : (Finset.univ : Finset (Fin m)).powersetCard k ↦ ENNReal.ofReal
          (kDppSubmatrixDet A k lam s.1 (Finset.mem_powersetCard.mp s.2).2 /
            kDppPartitionFn A k lam))
        (sum_kDpp_weights_eq_one A hk1 hkm hlam)).map fun s ↦
          Matrix.colSelectMatrix (Fin m)
            (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2).toEmbedding := rfl

/-- `kDppPMF` has finite support. -/
theorem kDppPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (lam : ℝ) (hlam : 0 < lam) :
    (kDppPMF A k hk1 hkm lam hlam).support.Finite := by
  rw [kDppPMF_def, PMF.support_map]; exact (Set.toFinite _).image _

/-- Support membership characterization for `kDppPMF`. -/
theorem mem_support_kDppPMF_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (lam : ℝ) (hlam : 0 < lam) (S : Matrix (Fin m) (Fin k) ℝ) :
    S ∈ (kDppPMF A k hk1 hkm lam hlam).support ↔
      ∃ (s : Finset (Fin m)) (hs : s.card = k),
        Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding = S := by
  rw [kDppPMF_def, PMF.mem_support_map_iff]
  refine ⟨fun ⟨⟨s, hsP⟩, _, h⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hsP).2, h⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  have hpos := div_pos (kDppSubmatrixDet_pos hlam hk1 A s hs) (kDppPartitionFn_pos hlam hk1 hkm A)
  exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩,
    by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos], rfl⟩

/-- Exact probability formula `Pr[S] = det(A_s A_sᵀ + (lam * k) • 1) / Z_dpp` (`eq:dpp`). -/
theorem kDppPMF_colSelectMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (lam : ℝ) (hlam : 0 < lam) (s : Finset (Fin m)) (hs : s.card = k) :
    (kDppPMF A k hk1 hkm lam hlam
      (Matrix.colSelectMatrix (Fin m) (s.orderEmbOfFin hs).toEmbedding)).toReal =
      kDppSubmatrixDet A k lam s hs / kDppPartitionFn A k lam := by
  have hsP : s ∈ kSubsets m k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
  have heval : kDppPMF A k hk1 hkm lam hlam (selEmb s hs) =
      ENNReal.ofReal (kDppSubmatrixDet A k lam s hs / kDppPartitionFn A k lam) := by
    rw [kDppPMF_def, PMF.map_apply, tsum_fintype]
    refine (Finset.sum_eq_single ⟨s, hsP⟩ (fun ⟨s', hs'P⟩ _ hne ↦ ?_) (by simp)).trans (by
      simp [selEmb])
    exact ite_eq_right fun heq ↦ hne (Subtype.ext (selEmb_inj heq).symm)
  exact heval ▸ ENNReal.toReal_ofReal (div_nonneg (kDppSubmatrixDet_pos hlam hk1 A s hs).le
    (kDppPartitionFn_pos hlam hk1 hkm A).le)

end KDppDefinition

/-! ### 2. Expected weight matrix spectral identity (`eq:53`) -/

section ExpectedWeightFormula

/-- Vector `q_{-i} : Fin (m - 1) → ℝ` obtained by deleting coordinate `i` from `q : Fin m → ℝ`. -/
def dropIdx {m : ℕ} (q : Fin m → ℝ) (i : Fin m) : Fin (m - 1) → ℝ := fun j ↦
  if hm : 0 < m then
    q (Fin.cast (Nat.sub_add_cancel hm) ((Fin.cast (Nat.sub_add_cancel hm).symm i).succAbove j))
  else 0

/-- Definitional expansion of `dropIdx`. -/
theorem dropIdx_def {m : ℕ} (q : Fin m → ℝ) (i : Fin m) :
    dropIdx q i = fun j ↦ if hm : 0 < m then
      q (Fin.cast (Nat.sub_add_cancel hm) ((Fin.cast (Nat.sub_add_cancel hm).symm i).succAbove j))
    else 0 := rfl

/-- Regularized Gram eigenvalues `q_i = σ_i(A)^2 + lam * k` for `i < min m n` and `lam * k`
otherwise. -/
def dppSpectralWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (i : Fin m) : ℝ :=
  if hi : i.1 < min m n then (A.toEuclideanLin.singularValues (Fin.mk i.1 hi)) ^ 2 + lam * k
  else lam * k

/-- Definitional expansion of `dppSpectralWeight`. -/
theorem dppSpectralWeight_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (lam : ℝ)
    (i : Fin m) :
    dppSpectralWeight A k lam i = if hi : i.1 < min m n then
      (A.toEuclideanLin.singularValues (Fin.mk i.1 hi)) ^ 2 + lam * k else lam * k := rfl

private lemma dppSpectralWeight_pos {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (i : Fin m) : 0 < dppSpectralWeight A k lam i := by
  rw [dppSpectralWeight_def]; split_ifs <;> positivity

private lemma elemSymmSum_dropIdx_eq_sum_erase {m : ℕ} (hm : 0 < m)
    (q : Fin m → ℝ) (i : Fin m) (r : ℕ) :
    ProbabilityTheory.elemSymmSum (dropIdx q i) r =
      ∑ t ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard r, ∏ j ∈ t, q j := by
  rw [ProbabilityTheory.elemSymmSum_def]
  let i' : Fin ((m - 1) + 1) := Fin.cast (Nat.sub_add_cancel hm).symm i
  let emb : Fin (m - 1) ↪ Fin m := ⟨fun j ↦ Fin.cast (Nat.sub_add_cancel hm)
    (i'.succAbove j), fun _ _ h ↦ i'.succAbove_right_injective (Fin.cast_injective _ h)⟩
  have hmap : (Finset.univ : Finset (Fin (m - 1))).map emb =
      (Finset.univ : Finset (Fin m)).erase i := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, emb]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨fun hxi ↦ Fin.succAbove_ne i' j ?_, trivial⟩, fun ⟨hxi, _⟩ ↦ ?_⟩
    · apply Fin.cast_injective (Nat.sub_add_cancel hm); dsimp [i'] at hj ⊢; exact hj.trans hxi
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq
        (fun h ↦ hxi (Fin.cast_injective (Nat.sub_add_cancel hm).symm h))
      exact ⟨j, by dsimp [emb, i']; exact congrArg (Fin.cast (Nat.sub_add_cancel hm)) hj⟩
  rw [← hmap, Finset.powersetCard_map]
  refine Finset.sum_bij (fun t _ ↦ t.map emb) (fun t ht ↦ Finset.mem_map.mpr ⟨t, ht, rfl⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective emb h) (fun u hu ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hu; exact ⟨t, ht, rfl⟩) (fun t _ ↦ ?_)
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ ↦ by dsimp [dropIdx, emb, i']; rw [dite_eq_left hm]; rfl

private lemma kDppSubmatrixDet_eq_det_rowSelect {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (s : Finset (Fin m)) (hs : s.card = k) :
    let S := selEmb s hs
    kDppSubmatrixDet A k lam s hs = (Sᵀ * (A * Aᵀ + (lam * k) • 1) * S).det := by
  intro S; rw [kDppSubmatrixDet_def]; dsimp only [S, selEmb]; congr 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_colSelectMatrix_mul_self]
  simp only [Matrix.mul_assoc]

private lemma gram_add_smul_one_eq_svd {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    A * Aᵀ + (lam * k) • 1 = D.U * Matrix.diagonal (dppSpectralWeight A k lam) * D.Uᵀ := by
  have hsv := Matrix.FullSVD.IsFullSVD.singularValues_eq hD
  rcases hD with ⟨hU, hV, _, _, hA⟩
  have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU
  have hV1 : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hV
  have hAAt : A * Aᵀ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
    rw [hA, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D.Vᵀ D.V, hV1, Matrix.mul_one]
  have hdiag : D.sigmaMatrix * D.sigmaMatrixᵀ + (lam * k) • 1 =
      Matrix.diagonal (dppSpectralWeight A k lam) := by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.FullSVD.sigmaMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, dppSpectralWeight_def, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, mul_one]; by_cases hi : i.1 < min m n
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le hi (min_le_right m n)⟩]
        · simp [hsv ⟨i.1, hi⟩, sq]
        · intro l _ hl; simp [show i.1 ≠ l.1 from fun h ↦ hl (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hi, Finset.sum_eq_zero fun l _ ↦ by
          simp [show i.1 ≠ l.1 from fun h ↦ hi (Nat.lt_min.2 ⟨i.2, h ▸ l.2⟩)], zero_add]
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : i.1 = l.1
      · simp [hil, show j.1 ≠ l.1 from fun hjl ↦ hij (Fin.ext (hil.trans hjl.symm))]
      · simp [hil]
  calc A * Aᵀ + (lam * k) • (1 : Matrix (Fin m) (Fin m) ℝ)
      = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ +
          D.U * ((lam * k) • (1 : Matrix (Fin m) (Fin m) ℝ)) * D.Uᵀ := by
          rw [hAAt, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ + (lam * k) • 1) * D.Uᵀ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = D.U * Matrix.diagonal (dppSpectralWeight A k lam) * D.Uᵀ := by rw [hdiag]

private lemma det_rowSelect_mul_diagonal_mul_transpose {m k : ℕ} (d : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (s : Finset (Fin m)) (hs : s.card = k) :
    let S := selEmb s hs
    ((Sᵀ * U) * Matrix.diagonal d * (Sᵀ * U)ᵀ).det = ∑ T : Set.powersetCard (Fin m) k,
      (∏ j ∈ T.1, d j) * TauCeti.plucker (fun (r : Fin k) (j : Fin m) ↦
        U (s.orderEmbOfFin hs r) j) T ^ 2 := by
  intro S; let x : Fin k → Fin m → ℝ := fun r j ↦ U (s.orderEmbOfFin hs r) j
  let y : Fin k → Fin m → ℝ := fun r j ↦ d j * U (s.orderEmbOfFin hs r) j
  have hmat : (Sᵀ * U) * Matrix.diagonal d * (Sᵀ * U)ᵀ = Matrix.of x * (Matrix.of y)ᵀ := by
    ext r₁ r₂; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    have hrow (r : Fin k) (j : Fin m) : (Sᵀ * U) r j = U (s.orderEmbOfFin hs r) j := by
      simp [S, selEmb, Matrix.transpose_colSelectMatrix_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hrow, Matrix.of_apply, x, y]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmat, TauCeti.det_mul_transpose_eq_sum_plucker_mul]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  let e : Fin k ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm T
  have hpY : TauCeti.plucker y T = TauCeti.plucker x T * ∏ a : Fin k, d (e a) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, ← Matrix.det_diagonal, ← Matrix.det_mul]
    congr 1; ext r a; simp [Matrix.mul_apply, Matrix.diagonal_apply, x, y, e, mul_comm]
  rw [hpY, Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T d]; ring

private lemma sum_plucker_sq_orthogonal_left {m k : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (T : Set.powersetCard (Fin m) k) :
    ∑ s : kSubsets m k, TauCeti.plucker (fun (r : Fin k) (j : Fin m) ↦
      U (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 r) j) T ^ 2 = 1 := by
  let eT : Fin k ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm T
  let c : Fin k → Fin m → ℝ := fun a i ↦ U i (eT a)
  let eqv : kSubsets m k ≃ Set.powersetCard (Fin m) k :=
    { toFun := fun s ↦ ⟨s.1, Set.powersetCard.mem_iff.mpr (Finset.mem_powersetCard.mp s.2).2⟩
      invFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ s.1, Set.powersetCard.mem_iff.mp s.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hterm (s : kSubsets m k) : TauCeti.plucker (fun (r : Fin k) (j : Fin m) ↦
      U (s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 r) j) T =
      TauCeti.plucker c (eqv s) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, ← Matrix.det_transpose]; congr 1
  simp_rw [hterm]; rw [Fintype.sum_equiv eqv _ (fun s' ↦ TauCeti.plucker c s' ^ 2) (fun _ ↦ rfl)]
  have hcb : (Matrix.of c * (Matrix.of c)ᵀ).det =
      ∑ s' : Set.powersetCard (Fin m) k, TauCeti.plucker c s' ^ 2 := by
    simpa [sq] using TauCeti.det_mul_transpose_eq_sum_plucker_mul c c
  have hCC : Matrix.of c * (Matrix.of c)ᵀ = 1 := by
    have hUU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
    ext a₁ a₂; simpa [c, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      eT.injective.eq_iff] using congrFun (congrFun hUU (eT a₁)) (eT a₂)
  rw [← hcb, hCC, Matrix.det_one]

private lemma sum_det_rowSelect_diagonal {m k : ℕ} (d : Fin m → ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ∑ s : kSubsets m k, (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      ((Sᵀ * U) * Matrix.diagonal d * (Sᵀ * U)ᵀ).det) = ProbabilityTheory.elemSymmSum d k := by
  simp_rw [det_rowSelect_mul_diagonal_mul_transpose d U]
  rw [Finset.sum_comm, ProbabilityTheory.elemSymmSum_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [← Finset.mul_sum, sum_plucker_sq_orthogonal_left hU T, mul_one]

private lemma sum_det_rowSelect_hermitian {m k : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.IsHermitian) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ∑ s : kSubsets m k, (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      (Sᵀ * (U * H * Uᵀ) * S).det) = ProbabilityTheory.elemSymmSum hH.eigenvalues k := by
  let Q : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hH_spec : H = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hH.spectral_theorem
  have hrew (s : kSubsets m k) : (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      (Sᵀ * (U * H * Uᵀ) * S).det) = (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      ((Sᵀ * (U * Q)) * Matrix.diagonal hH.eigenvalues * (Sᵀ * (U * Q))ᵀ).det) := by
    dsimp only; congr 1; conv_lhs => rw [hH_spec]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  simp_rw [hrew]; exact sum_det_rowSelect_diagonal hH.eigenvalues (Submonoid.mul_mem _ hU hQ)

private lemma kDppPartitionFn_eq_elemSymmSum {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) : kDppPartitionFn A k lam =
      ProbabilityTheory.elemSymmSum (dppSpectralWeight A k lam) k := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  rw [kDppPartitionFn_def, ← Finset.sum_coe_sort (kSubsets m k)
    (fun s ↦ if hs : s.card = k then kDppSubmatrixDet A k lam s hs else 0)]
  have hrew (s : kSubsets m k) :
      (if hs : s.1.card = k then kDppSubmatrixDet A k lam s.1 hs else 0) =
      (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
       ((Sᵀ * D.U) * Matrix.diagonal (dppSpectralWeight A k lam) * (Sᵀ * D.U)ᵀ).det) := by
    have hs : s.1.card = k := (Finset.mem_powersetCard.mp s.2).2
    rw [dite_eq_left hs, kDppSubmatrixDet_eq_det_rowSelect, gram_add_smul_one_eq_svd A lam hD]
    dsimp only; congr 1; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  simp_rw [hrew]; exact sum_det_rowSelect_diagonal (dppSpectralWeight A k lam) hD.1

private lemma coeff_prod_X_add_C {m : ℕ} (d : Fin m → ℝ) (s : Finset (Fin m)) {k : ℕ}
    (hk : k ≤ s.card) : (∏ i ∈ s, (Polynomial.X + Polynomial.C (d i))).coeff (s.card - k) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, d i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [Finset.card_empty, nonpos_iff_eq_zero] at hk; subst hk; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]; cases k with
    | zero =>
      simp only [Nat.sub_zero, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
      have hmon : (∏ i ∈ insert a s, (Polynomial.X + Polynomial.C (d i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C (d i)
      have hdeg : (∏ i ∈ insert a s, (Polynomial.X + Polynomial.C (d i))).natDegree =
          s.card + 1 := by
        rw [Polynomial.natDegree_prod _ _ fun i _ ↦ Polynomial.X_add_C_ne_zero (d i)]
        simp [Finset.card_insert_of_notMem ha]
      rw [Finset.prod_insert ha] at hmon hdeg; rw [← hdeg, Polynomial.coeff_natDegree]
      exact hmon.leadingCoeff
    | succ r =>
      rw [Finset.card_insert_of_notMem ha] at hk
      have hrs : r ≤ s.card := Nat.succ_le_succ_iff.mp hk; rw [Nat.succ_sub_succ s.card r]
      have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert a)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rw [Finset.mem_powersetCard] at ht1; rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2; exact ha (ht1.1 (Finset.mem_insert_self a u))
      have hinj : Set.InjOn (insert a) ((s.powersetCard r : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by
        intro u hu v hv huv; rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
        simpa [Finset.erase_insert (fun hm' ↦ ha (hu.1 hm')),
          Finset.erase_insert (fun hm' ↦ ha (hv.1 hm'))] using
          congrArg (fun w : Finset (Fin m) ↦ w.erase a) huv
      have hRHS : ∑ t ∈ (insert a s).powersetCard (r + 1), ∏ i ∈ t, d i =
          (∑ t ∈ s.powersetCard (r + 1), ∏ i ∈ t, d i) +
            d a * ∑ u ∈ s.powersetCard r, ∏ i ∈ u, d i := by
        rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
          Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun u hu ↦
          Finset.prod_insert fun hm' ↦ ha ((Finset.mem_powersetCard.mp hu).1 hm')
      rw [hRHS, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih hrs]; congr 1
      rcases eq_or_lt_of_le hrs with rfl | hlt
      · simp [Finset.powersetCard_eq_empty.mpr (by omega : s.card < s.card + 1)]
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s.card - r ≠ 0)
        rw [hd', Polynomial.coeff_X_mul, ← show s.card - (r + 1) = d' by omega]; exact ih (by omega)

private lemma coeff_prod_erase_eq_elemSymmSum_dropIdx {m k : ℕ} (hm : 0 < m)
    (q : Fin m → ℝ) (i : Fin m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (Polynomial.X + Polynomial.C (q j))).coeff
      (m - k) = ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by
  have hcard : ((Finset.univ : Finset (Fin m)).erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsub : ((Finset.univ : Finset (Fin m)).erase i).card - (k - 1) = m - k := by omega
  rw [← hsub, coeff_prod_X_add_C q _ (by omega), elemSymmSum_dropIdx_eq_sum_erase hm]

private lemma det_add_smul_vecMulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsUnit M.det)
    (t : ℝ) (y : Fin k → ℝ) :
    (M + t • Matrix.vecMulVec y y).det = M.det * (1 + t * (y ⬝ᵥ (M⁻¹ *ᵥ y))) := by
  have hvec : t • Matrix.vecMulVec y y =
      Matrix.replicateCol Unit (t • y) * Matrix.replicateRow Unit y := by
    ext a b; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, mul_comm, mul_left_comm]
  rw [hvec, Matrix.det_add_replicateCol_mul_replicateRow hM,
    Matrix.det_unique (1 + Matrix.replicateRow Unit y * M⁻¹ * Matrix.replicateCol Unit (t • y))]
  congr 1; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma posDef_mul_diagonal_mul_transpose {k m : ℕ} {B : Matrix (Fin k) (Fin m) ℝ}
    (hBBt : B * Bᵀ = 1) {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) :
    (B * Matrix.diagonal q * Bᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hv' : Bᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv (by
      simpa [Matrix.mulVec_mulVec, hBBt] using congrArg (B *ᵥ ·) h0)
    have hrew : star v ⬝ᵥ ((B * Matrix.diagonal q * Bᵀ) *ᵥ v) =
        star (Bᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal q *ᵥ (Bᵀ *ᵥ v)) := by
      calc star v ⬝ᵥ ((B * Matrix.diagonal q * Bᵀ) *ᵥ v)
          = v ⬝ᵥ (B *ᵥ (Matrix.diagonal q *ᵥ (Bᵀ *ᵥ v))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, star_trivial]
        _ = (v ᵥ* B) ⬝ᵥ (Matrix.diagonal q *ᵥ (Bᵀ *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
        _ = star (Bᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal q *ᵥ (Bᵀ *ᵥ v)) := by
              rw [← Matrix.mulVec_transpose, star_trivial]
    rw [hrew]; exact (Matrix.PosDef.diagonal hq).dotProduct_mulVec_pos hv'

private lemma sum_det_mul_inv_quadForm_eq {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {q : Fin m → ℝ} (hq : ∀ i, 0 < q i) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (x : Fin m → ℝ) :
    ∑ s : kSubsets m k, (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      let B := Sᵀ * U; let M := B * Matrix.diagonal q * Bᵀ
      M.det * ((B *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (B *ᵥ x)))) =
      ∑ i : Fin m, ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) * x i ^ 2 := by
  have hm : 0 < m := lt_of_lt_of_le hk1 hkm
  let f (t : ℝ) : ℝ := ∑ s : kSubsets m k, (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
    let H_t := Matrix.diagonal q + t • Matrix.vecMulVec x x; (Sᵀ * (U * H_t * Uᵀ) * S).det)
  have hf_affine (t : ℝ) : f t = ProbabilityTheory.elemSymmSum q k +
      t * ∑ s : kSubsets m k, (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
        let B := Sᵀ * U; let M := B * Matrix.diagonal q * Bᵀ
        M.det * ((B *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (B *ᵥ x)))) := by
    have hterm (s : kSubsets m k) : (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
        let H_t := Matrix.diagonal q + t • Matrix.vecMulVec x x; (Sᵀ * (U * H_t * Uᵀ) * S).det) =
        (let S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
         let B := Sᵀ * U; let M := B * Matrix.diagonal q * Bᵀ
         M.det + t * (M.det * ((B *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (B *ᵥ x))))) := by
      dsimp only; set S := selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
      set B := Sᵀ * U; set M := B * Matrix.diagonal q * Bᵀ
      have hmat : Sᵀ * (U * (Matrix.diagonal q + t • Matrix.vecMulVec x x) * Uᵀ) * S =
          M + t • Matrix.vecMulVec (B *ᵥ x) (B *ᵥ x) := by
        have h1 : B * Matrix.vecMulVec x x * Bᵀ = Matrix.vecMulVec (B *ᵥ x) (B *ᵥ x) := by
          ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
            Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
        have h2 : Sᵀ * (U * (Matrix.diagonal q + t • Matrix.vecMulVec x x) * Uᵀ) * S =
            B * (Matrix.diagonal q + t • Matrix.vecMulVec x x) * Bᵀ := by
          simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1]
      have hBBt : B * Bᵀ = 1 := by
        have hU1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU
        calc (Sᵀ * U) * (Sᵀ * U)ᵀ = Sᵀ * (U * Uᵀ) * S := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [hU1, Matrix.mul_one]
            exact Matrix.transpose_colSelectMatrix_mul_self (m := Fin m) _
      have hM_pd : M.PosDef := posDef_mul_diagonal_mul_transpose hBBt hq
      rw [hmat, det_add_smul_vecMulVec ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)]; ring
    refine (Finset.sum_congr rfl fun s _ ↦ hterm s).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; exact sum_det_rowSelect_diagonal q hU
  have hf_poly (t : ℝ) : f t = ProbabilityTheory.elemSymmSum q k +
      t * ∑ i : Fin m, ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) * x i ^ 2 := by
    let H_t : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal q + t • Matrix.vecMulVec x x
    have hHt_herm : H_t.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_add,
        Matrix.diagonal_transpose, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    let P : ℝ[X] := ∏ r : Fin m, (Polynomial.X + Polynomial.C (hHt_herm.eigenvalues r))
    let Q : ℝ[X] := (∏ j : Fin m, (Polynomial.X + Polynomial.C (q j))) +
      Polynomial.C t * ∑ i : Fin m, Polynomial.C (x i ^ 2) *
        ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (Polynomial.X + Polynomial.C (q j))
    have hPQ_eval : ∀ X₀ ∈ Set.Ioi (0 : ℝ), P.eval X₀ = Q.eval X₀ := by
      intro X₀ hX₀; have hX₀_pos : 0 < X₀ := hX₀
      let Q₀ : Matrix (Fin m) (Fin m) ℝ := (hHt_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
      have hQ₀_orth : Q₀ * Q₀ᵀ = 1 := by
        simpa [Q₀, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hHt_herm.eigenvectorUnitary
      have hHt_spec : H_t = Q₀ * Matrix.diagonal hHt_herm.eigenvalues * Q₀ᵀ := by
        simpa [Q₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
          RCLike.ofReal_real_eq_id] using hHt_herm.spectral_theorem
      have hP_det : P.eval X₀ = (X₀ • (1 : Matrix (Fin m) (Fin m) ℝ) + H_t).det := by
        have hdiag_eq : X₀ • (1 : Matrix (Fin m) (Fin m) ℝ) + H_t =
            Q₀ * Matrix.diagonal (fun r ↦ X₀ + hHt_herm.eigenvalues r) * Q₀ᵀ := by
          conv_lhs =>
            rw [hHt_spec, show X₀ • (1 : Matrix (Fin m) (Fin m) ℝ) =
              Q₀ * (X₀ • (1 : Matrix (Fin m) (Fin m) ℝ)) * Q₀ᵀ by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ₀_orth]]
          rw [← Matrix.add_mul, ← Matrix.mul_add]
          congr 2; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring
        have hQ₀_det : Q₀.det * Q₀.det = 1 := by
          simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQ₀_orth
        rw [hdiag_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm _ Q₀.det,
          ← mul_assoc, mul_comm Q₀.det Q₀.det, hQ₀_det, one_mul, Matrix.det_diagonal]
        simp [P, Polynomial.eval_prod]
      let D_X : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun j ↦ X₀ + q j)
      have hDX_pd : D_X.PosDef := Matrix.PosDef.diagonal fun j ↦ add_pos hX₀_pos (hq j)
      have hDX_eq : X₀ • (1 : Matrix (Fin m) (Fin m) ℝ) + H_t = D_X + t • Matrix.vecMulVec x x := by
        rw [← add_assoc]; congr 1; ext i j
        simp [D_X, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]; split_ifs <;> ring
      have hDX_inv : D_X⁻¹ = Matrix.diagonal (fun j ↦ (X₀ + q j)⁻¹) := Matrix.inv_eq_right_inv (by
        rw [Matrix.diagonal_mul_diagonal]; ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with hij
        · subst hij; exact mul_inv_cancel₀ (add_pos hX₀_pos (hq i)).ne'
        · rfl)
      have hQ_det : Q.eval X₀ = (D_X + t • Matrix.vecMulVec x x).det := by
        rw [det_add_smul_vecMulVec ((Matrix.isUnit_iff_isUnit_det D_X).mp hDX_pd.isUnit),
          Matrix.det_diagonal, hDX_inv]
        have hinv_dot : x ⬝ᵥ (Matrix.diagonal (fun j ↦ (X₀ + q j)⁻¹) *ᵥ x) =
            ∑ i : Fin m, x i ^ 2 * (X₀ + q i)⁻¹ := by
          simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_assoc]
        rw [hinv_dot, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum]
        dsimp only [Q]; rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Finset.mul_sum, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(Finset.mul_prod_erase Finset.univ (fun j ↦ X₀ + q j) (Finset.mem_univ i)).symm]
        have hne : X₀ + q i ≠ 0 := (add_pos hX₀_pos (hq i)).ne'; field_simp [hne]
      rw [hP_det, hDX_eq, hQ_det]
    have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
      ((Set.Ioi_infinite (0 : ℝ)).mono fun X₀ hX₀ ↦ hPQ_eval X₀ hX₀)
    have hP_coeff : P.coeff (m - k) = ProbabilityTheory.elemSymmSum hHt_herm.eigenvalues k := by
      simpa [P, Finset.card_univ, Fintype.card_fin, ProbabilityTheory.elemSymmSum_def] using
        coeff_prod_X_add_C hHt_herm.eigenvalues Finset.univ
          (by simpa [Finset.card_univ, Fintype.card_fin] using hkm)
    have hQ_coeff : Q.coeff (m - k) = ProbabilityTheory.elemSymmSum q k +
        t * ∑ i : Fin m, ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) * x i ^ 2 := by
      have hcoeff_sum : (∑ i : Fin m, Polynomial.C (x i ^ 2) * ∏ j ∈ Finset.univ.erase i,
          (Polynomial.X + Polynomial.C (q j))).coeff (m - k) = ∑ i : Fin m,
          (Polynomial.C (x i ^ 2) * ∏ j ∈ Finset.univ.erase i,
            (Polynomial.X + Polynomial.C (q j))).coeff (m - k) := by
        rw [← Polynomial.lcoeff_apply, map_sum]; simp [Polynomial.lcoeff_apply]
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, hcoeff_sum]
      have h1 : (∏ j : Fin m, (Polynomial.X + Polynomial.C (q j))).coeff (m - k) =
          ProbabilityTheory.elemSymmSum q k := by
        simpa [Finset.card_univ, Fintype.card_fin, ProbabilityTheory.elemSymmSum_def] using
          coeff_prod_X_add_C q Finset.univ
            (by simpa [Finset.card_univ, Fintype.card_fin] using hkm)
      rw [h1]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_prod_erase_eq_elemSymmSum_dropIdx hm q i hk1 hkm, mul_comm]
    dsimp only [f]; rw [sum_det_rowSelect_hermitian hHt_herm hU, ← hP_coeff, hPQ, hQ_coeff]
  have h1 := (hf_affine 1).symm.trans (hf_poly 1); linarith

private lemma eq_of_isSymm_dotProduct_mulVec_eq {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hq : ∀ x : Fin m → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) :
    A = B := by
  ext i j
  have hdiag (r : Fin m) : A r r = B r r := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq (Pi.single r 1)
  have hsingle (M : Matrix (Fin m) (Fin m) ℝ) (r c : Fin m) :
      (Pi.single r (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single c 1) = M r c := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hexp (M : Matrix (Fin m) (Fin m) ℝ) : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
      (M *ᵥ (Pi.single i 1 + Pi.single j 1)) = M i i + M i j + M j i + M j j := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hsingle, hsingle, hsingle, hsingle]; ring
  have hpair := hq (Pi.single i 1 + Pi.single j 1)
  rw [hexp A, hexp B, hdiag i, hdiag j, show A j i = A i j from congrFun (congrFun hA i) j,
    show B j i = B i j from congrFun (congrFun hB i) j] at hpair; linarith

/-- **Equation `(5.3)` (`eq:53`)**: Exact spectral representation of the expected ReBlocK weight
matrix `W̄` under `kDppPMF`:
`W̄ = (1 / e_k(q)) • (U * diagonal (fun i ↦ e_{k-1}(q_{-i})) * Uᵀ)`. -/
theorem dpp_expectedWeightMatrix_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    let q := dppSpectralWeight A k lam
    expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam) =
      (1 / ProbabilityTheory.elemSymmSum q k) • (D.U *
        Matrix.diagonal (fun i ↦ ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1)) * D.Uᵀ) := by
  intro q; have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hD.1
  let ρ := kDppPMF A k hk1 hkm lam hlam; let hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  let emb : kSubsets m k → Matrix (Fin m) (Fin k) ℝ :=
    fun s ↦ selEmb s.1 (Finset.mem_powersetCard.mp s.2).2
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (selEmb_inj h)
  have himg_eq : Finset.univ.image emb = hfin.toFinset := by
    ext S; simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      mem_support_kDppPMF_iff]
    exact ⟨fun ⟨s, h⟩ ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2, h⟩,
      fun ⟨s, hs, h⟩ ↦ ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩, h⟩⟩
  rw [expectedWeightMatrix_eq_sum (reblockMassMatrix k n lam) A hfin, ← himg_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
  have hsum_rew : ∑ s : kSubsets m k, (ρ (emb s)).toReal •
        genWeightMatrix (reblockMassMatrix k n lam) A (emb s) =
      (1 / ProbabilityTheory.elemSymmSum q k) • (D.U * (∑ s : kSubsets m k,
        (let B := (emb s)ᵀ * D.U; let M := B * Matrix.diagonal q * Bᵀ
         M.det • (Bᵀ * M⁻¹ * B))) * D.Uᵀ) := by
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : s.1.card = k := (Finset.mem_powersetCard.mp s.2).2
    have hprob : (ρ (emb s)).toReal =
        kDppSubmatrixDet A k lam s.1 hs / ProbabilityTheory.elemSymmSum q k := by
      rw [← kDppPartitionFn_eq_elemSymmSum A lam]
      exact kDppPMF_colSelectMatrix A k hk1 hkm lam hlam s.1 hs
    have hdet_eq : kDppSubmatrixDet A k lam s.1 hs =
        (((emb s)ᵀ * D.U) * Matrix.diagonal q * ((emb s)ᵀ * D.U)ᵀ).det := by
      rw [kDppSubmatrixDet_eq_det_rowSelect, gram_add_smul_one_eq_svd A lam hD]
      dsimp only [emb, q]; congr 1
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
    have hmass_eq : reblockMassMatrix k n lam ((emb s)ᵀ * A) =
        (((emb s)ᵀ * D.U) * Matrix.diagonal q * ((emb s)ᵀ * D.U)ᵀ)⁻¹ := by
      rw [reblockMassMatrix_def]; congr 1
      have h1 : ((emb s)ᵀ * D.U) * Matrix.diagonal q * ((emb s)ᵀ * D.U)ᵀ =
          (emb s)ᵀ * (A * Aᵀ + (lam * k) • 1) * (emb s) := by
        rw [gram_add_smul_one_eq_svd A lam hD, Matrix.transpose_mul, Matrix.transpose_transpose]
        dsimp only [emb, q]; simp only [Matrix.mul_assoc]
      have hS1 : (emb s)ᵀ * (emb s) = 1 :=
        Matrix.transpose_colSelectMatrix_mul_self (m := Fin m) _
      rw [h1, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS1]; simp only [Matrix.mul_assoc]
    rw [genWeightMatrix_def, hprob, hdet_eq, hmass_eq, div_eq_inv_mul, one_div,
      mul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 2
    let B := (emb s)ᵀ * D.U; let M := B * Matrix.diagonal q * Bᵀ
    have hBt : Bᵀ = D.Uᵀ * emb s := by
      dsimp only [B]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    change emb s * M⁻¹ * (emb s)ᵀ = D.U * (Bᵀ * M⁻¹ * B) * D.Uᵀ
    calc emb s * M⁻¹ * (emb s)ᵀ
        = (D.U * D.Uᵀ) * emb s * M⁻¹ * (emb s)ᵀ * (D.U * D.Uᵀ) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = D.U * (D.Uᵀ * emb s * M⁻¹ * ((emb s)ᵀ * D.U)) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (Bᵀ * M⁻¹ * B) * D.Uᵀ := by rw [← hBt]
  rw [hsum_rew]; congr 1; congr 1; congr 1
  refine eq_of_isSymm_dotProduct_mulVec_eq ?_ ?_ fun x ↦ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only; let B := (emb s)ᵀ * D.U; let M := B * Matrix.diagonal q * Bᵀ
    have hM_symm : Mᵀ = M := by
      simp only [M, B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    change (M.det • (Bᵀ * M⁻¹ * B))ᵀ = M.det • (Bᵀ * M⁻¹ * B)
    rw [Matrix.transpose_smul]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      hM_symm, Matrix.mul_assoc]
  · exact Matrix.diagonal_transpose _
  · rw [Matrix.sum_mulVec, dotProduct_sum]
    have hterm (s : kSubsets m k) :
        x ⬝ᵥ (((let B := (emb s)ᵀ * D.U; let M := B * Matrix.diagonal q * Bᵀ
          M.det • (Bᵀ * M⁻¹ * B))) *ᵥ x) =
        (let B := (emb s)ᵀ * D.U; let M := B * Matrix.diagonal q * Bᵀ
         M.det * ((B *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (B *ᵥ x)))) := by
      dsimp only; set B := (emb s)ᵀ * D.U; set M := B * Matrix.diagonal q * Bᵀ
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    simp_rw [hterm]
    rw [sum_det_mul_inv_quadForm_eq hk1 hkm (dppSpectralWeight_pos A hk1 hlam) hD.1 x]
    simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dpp_expectedWeightMatrix_eq_diag {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam)
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    let q := dppSpectralWeight A k lam
    expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam) =
      D.U * Matrix.diagonal (fun i ↦ ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) /
        ProbabilityTheory.elemSymmSum q k) * D.Uᵀ := by
  intro q; rw [dpp_expectedWeightMatrix_eq A hk1 hkm hlam hD, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; dsimp only [q]; ext i j; simp [Matrix.smul_apply, Matrix.diagonal_apply, div_eq_inv_mul]

end ExpectedWeightFormula

/-! ### 3. Exact ordinary least-squares recovery `x^{(ρ)} = x^*` (`eq:normal-1`) -/

section ExactRecovery

/-- Every diagonal entry `e_{k-1}(q_{-i}) / e_k(q)` of the expected DPP weight matrix is
strictly positive. -/
theorem dpp_diagWeight_pos {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) (i : Fin m) :
    0 < ProbabilityTheory.elemSymmSum (dropIdx (dppSpectralWeight A k lam) i) (k - 1) /
      ProbabilityTheory.elemSymmSum (dppSpectralWeight A k lam) k := by
  have hm : 0 < m := lt_of_lt_of_le hk1 hkm
  exact div_pos (ProbabilityTheory.elemSymmSum_pos_of_pos
    (fun _ ↦ by simp only [dropIdx_def, dite_eq_left hm]; exact dppSpectralWeight_pos A hk1 hlam _)
    (by omega)) (ProbabilityTheory.elemSymmSum_pos_of_pos (dppSpectralWeight_pos A hk1 hlam) hkm)

/-- The expected `k`-DPP weight matrix `W̄` is symmetric positive definite. -/
theorem dpp_expectedWeightMatrix_posDef {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    (expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)).PosDef := by
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  rw [dpp_expectedWeightMatrix_eq_diag A hk1 hkm hlam hD]
  exact posDef_mul_diagonal_mul_transpose ((Matrix.mem_orthogonalGroup_iff _ _).mp hD.1)
    fun i ↦ dpp_diagWeight_pos A hk1 hkm hlam i

/-- **Exact recovery (`eq:normal-1`)**: Under `k`-DPP sampling, the minimal-norm weighted
least-squares limit `x^{(ρ)}` coincides identically with the ordinary minimal-norm least-squares
solution `x^* = A^+ b`. -/
theorem dpp_weightedLSSol_eq_pinv {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    weightedLSSol A b
      (expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)) =
      A.pinv.toEuclideanLin b := by
  let Wbar := expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)
  let xRho := weightedLSSol A b Wbar; let xStar := A.pinv.toEuclideanLin b
  have hW_pd : Wbar.PosDef := dpp_expectedWeightMatrix_posDef A hk1 hkm hlam
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A
  let d : Fin m → ℝ := fun i ↦ ProbabilityTheory.elemSymmSum
    (dropIdx (dppSpectralWeight A k lam) i) (k - 1) /
    ProbabilityTheory.elemSymmSum (dppSpectralWeight A k lam) k
  let dHat : Fin n → ℝ := fun j ↦ if hj : j.1 < m then d ⟨j.1, hj⟩ else 1
  have hdHat_pos (j : Fin n) : 0 < dHat j := by
    dsimp [dHat]; split_ifs; exacts [dpp_diagWeight_pos A hk1 hkm hlam _, zero_lt_one]
  have hSigmaD : D.sigmaMatrixᵀ * Matrix.diagonal d = Matrix.diagonal dHat * D.sigmaMatrixᵀ := by
    ext j i; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
      Matrix.FullSVD.sigmaMatrix_apply, dHat]
    by_cases hij : i.1 = j.1
    · rw [dite_eq_left hij, dite_eq_left (hij ▸ i.2), mul_comm,
        congrArg d (Fin.ext hij : (i : Fin m) = ⟨j.1, hij ▸ i.2⟩)]
    · rw [dite_eq_right hij]; split_ifs <;> simp
  have hU1 : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.1
  have hV1 : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.2.1
  have hAt_svd : Aᵀ = D.V * D.sigmaMatrixᵀ * D.Uᵀ := by
    conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hAtW : Aᵀ * Wbar = D.V * Matrix.diagonal dHat * D.sigmaMatrixᵀ * D.Uᵀ := by
    dsimp only [Wbar]; rw [dpp_expectedWeightMatrix_eq_diag A hk1 hkm hlam hD, hAt_svd]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D.Uᵀ D.U, hU1, Matrix.mul_one,
      Matrix.mul_assoc D.V D.sigmaMatrixᵀ (Matrix.diagonal _), show (fun i ↦
        ProbabilityTheory.elemSymmSum (dropIdx (dppSpectralWeight A k lam) i) (k - 1) /
        ProbabilityTheory.elemSymmSum (dppSpectralWeight A k lam) k) = d from rfl,
      hSigmaD, ← Matrix.mul_assoc]
  have hAtWA : Aᵀ * Wbar * A =
      D.V * Matrix.diagonal dHat * D.sigmaMatrixᵀ * D.sigmaMatrix * D.Vᵀ := by
    rw [hAtW]; conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc _ D.Uᵀ D.U, hU1, Matrix.mul_one]
  have hnorm_w : (Aᵀ * Wbar * A) *ᵥ xRho.ofLp = (Aᵀ * Wbar) *ᵥ b.ofLp := by
    have hr := congrArg WithLp.ofLp
      (transpose_mul_expectedWeightMatrix_mulVec_weightedResidual A b hW_pd.posSemidef)
    simp only [weightedResidual_def, map_sub, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, WithLp.ofLp_sub, WithLp.ofLp_zero, sub_eq_zero] at hr
    exact hr.symm
  rw [hAtWA, hAtW] at hnorm_w
  have hcancel := congrArg ((D.V * Matrix.diagonal (fun j ↦ (dHat j)⁻¹) * D.Vᵀ) *ᵥ ·) hnorm_w
  have hdHat_inv : Matrix.diagonal (fun j ↦ (dHat j)⁻¹) * Matrix.diagonal dHat = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (hdHat_pos i).ne'
    · rfl
  have hleft_cancel : (D.V * Matrix.diagonal (fun j ↦ (dHat j)⁻¹) * D.Vᵀ) *
      (D.V * Matrix.diagonal dHat * D.sigmaMatrixᵀ * D.sigmaMatrix * D.Vᵀ) = Aᵀ * A := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D.Vᵀ D.V, hV1, Matrix.mul_one,
      Matrix.mul_assoc D.V (Matrix.diagonal _) (Matrix.diagonal dHat), hdHat_inv, Matrix.mul_one,
      hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D.Uᵀ D.U, hU1, Matrix.mul_one]
  have hright_cancel : (D.V * Matrix.diagonal (fun j ↦ (dHat j)⁻¹) * D.Vᵀ) *
      (D.V * Matrix.diagonal dHat * D.sigmaMatrixᵀ * D.Uᵀ) = Aᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ D.Vᵀ D.V, hV1, Matrix.mul_one,
      Matrix.mul_assoc D.V (Matrix.diagonal _) (Matrix.diagonal dHat), hdHat_inv, Matrix.mul_one,
      ← hAt_svd]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft_cancel, hright_cancel] at hcancel
  have hnorm_star : (Aᵀ * A) *ᵥ xStar.ofLp = Aᵀ *ᵥ b.ofLp := by
    have hpinv : Aᵀ * (A * A.pinv) = Aᵀ := by
      have ht : (Aᵀ * (A * A.pinv))ᵀ = A := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.conjTranspose_eq_transpose_of_trivial,
          (Matrix.isHermitian_mul_pinv A).eq, Matrix.mul_pinv_mul_self]
      rw [← Matrix.transpose_transpose (Aᵀ * (A * A.pinv)), ht]
    dsimp [xStar]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hpinv]
  have hdiff_ker : xRho - xStar ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    have hzero : ⟪xRho - xStar, (Aᵀ * A).toEuclideanLin (xRho - xStar)⟫_ℝ = 0 := by
      have hv : (Aᵀ * A) *ᵥ (xRho.ofLp - xStar.ofLp) = 0 := by
        rw [Matrix.mulVec_sub, hcancel, hnorm_star, sub_self]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hv]
    have hnormA : ‖A.toEuclideanLin (xRho - xStar)‖ ^ 2 = 0 := by
      rwa [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormA)
  obtain ⟨z₁, hz₁⟩ := weightedLSSol_mem_range_transpose A b Wbar
  obtain ⟨z₂, hz₂⟩ := lsSol_mem_range_transpose A b
  have hdiff_orth : xRho - xStar ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw; dsimp only [xRho, xStar]
    rw [← hz₁, ← hz₂, ← map_sub, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      LinearMap.mem_ker.mp hw, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp hdiff_orth _ hdiff_ker))

/-- Weighted residual under `k`-DPP sampling coincides with the ordinary least-squares
residual `r = b - A x^*`. -/
theorem dpp_weightedResidual_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    weightedResidual A b
      (expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)) =
      b - A.toEuclideanLin (A.pinv.toEuclideanLin b) := by
  rw [weightedResidual_def, dpp_weightedLSSol_eq_pinv]

/-- Range coincidence `range(P̄) = range(Aᵀ)` for ReBlocK with `k`-DPP sampling. -/
theorem dpp_range_expectedProjMatrix_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    LinearMap.range (expectedProjMatrix (reblockMassMatrix k n lam) A
      (kDppPMF A k hk1 hkm lam hlam)).toEuclideanLin = LinearMap.range Aᵀ.toEuclideanLin := by
  let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
  let Pbar := expectedProjMatrix M A ρ; let Wbar := expectedWeightMatrix M A ρ
  have hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  have hW_pd : Wbar.PosDef := dpp_expectedWeightMatrix_posDef A hk1 hkm hlam
  have hsub : LinearMap.range Pbar.toEuclideanLin ≤ LinearMap.range Aᵀ.toEuclideanLin :=
    range_expectedProjMatrix_subset_range_transpose M A hfin
  have hinj : ∀ x ∈ LinearMap.range Aᵀ.toEuclideanLin, Pbar.toEuclideanLin x = 0 → x = 0 := by
    rintro x ⟨z, rfl⟩ hPx; by_contra hx_ne
    have hAx_ne : A.toEuclideanLin (Aᵀ.toEuclideanLin z) ≠ 0 := fun h0 ↦ by
      have hA_adj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      exact hx_ne (inner_self_eq_zero.mp (by
        rw [← LinearMap.adjoint_inner_right, ← hA_adj, h0, inner_zero_right]))
    have hquad : ⟪A.toEuclideanLin (Aᵀ.toEuclideanLin z),
        Wbar.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin z))⟫_ℝ = 0 := by
      have h0 : ⟪Aᵀ.toEuclideanLin z, Pbar.toEuclideanLin (Aᵀ.toEuclideanLin z)⟫_ℝ = 0 := by
        rw [hPx, inner_zero_right]
      dsimp only [Pbar, Wbar] at h0 ⊢
      rwa [expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul M A hfin,
        Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply,
        ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h0
    have hpos : 0 < ⟪A.toEuclideanLin (Aᵀ.toEuclideanLin z),
        Wbar.toEuclideanLin (A.toEuclideanLin (Aᵀ.toEuclideanLin z))⟫_ℝ := by
      have hdot := hW_pd.dotProduct_mulVec_pos fun h0 ↦ hAx_ne (WithLp.ofLp_injective (p := 2) h0)
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct_comm] using hdot
    linarith
  refine le_antisymm hsub fun y hy ↦ ?_
  let T : LinearMap.range Aᵀ.toEuclideanLin →ₗ[ℝ] LinearMap.range Aᵀ.toEuclideanLin :=
    { toFun := fun x ↦ ⟨Pbar.toEuclideanLin x.1, hsub ⟨x.1, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero T).mpr
    fun x hx ↦ Subtype.ext (hinj x.1 x.2 (congr_arg Subtype.val hx)))) ⟨y, hy⟩
  exact ⟨x.1, congr_arg Subtype.val hx⟩

/-- For `A ≠ 0`, `P̄ ≠ 0` and `0 < P̄.minPosSingularValue` under `k`-DPP sampling. -/
theorem dpp_minPosSingularValue_pos {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    let Pbar := expectedProjMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)
    Pbar ≠ 0 ∧ 0 < Pbar.minPosSingularValue := by
  intro Pbar; have hPne : Pbar ≠ 0 := by
    intro h0; have hrange := (dpp_range_expectedProjMatrix_eq A hk1 hkm hlam).symm
    change LinearMap.range Aᵀ.toEuclideanLin = LinearMap.range Pbar.toEuclideanLin at hrange
    rw [h0] at hrange; apply hA; ext i j
    have hmem : WithLp.toLp 2 (A i) ∈ LinearMap.range Aᵀ.toEuclideanLin :=
      ⟨EuclideanSpace.single i 1, WithLp.ofLp_injective (p := 2) (funext fun l ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])⟩
    obtain ⟨y, hy⟩ := hrange ▸ hmem
    exact congr_fun (congr_arg WithLp.ofLp (by simpa using hy.symm : WithLp.toLp 2 (A i) = 0)) j
  exact ⟨hPne, Matrix.minPosSingularValue_pos_iff.mpr hPne⟩

end ExactRecovery

/-! ### 4. Lemma 4.1 of Dereziński et al. and spectral lower bound (`eq:alpha`) -/

section SpectralLowerBound

/-- Tail singular-value condition number `κ_ℓ^2(A) = ∑_{j ≥ ℓ} σ_j(A)^2 / σ_{n_r}(A)^2`
(`eq:alpha`). -/
def tailKappaSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) : ℝ :=
  (∑ j : Fin (min m n) with ℓ ≤ j.1, (A.toEuclideanLin.singularValues j) ^ 2) /
    (A.minPosSingularValue ^ 2)

/-- Definitional expansion of `tailKappaSq`. -/
theorem tailKappaSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ℓ : ℕ) :
    tailKappaSq A ℓ = (∑ j : Fin (min m n) with ℓ ≤ j.1,
      (A.toEuclideanLin.singularValues j) ^ 2) / (A.minPosSingularValue ^ 2) := by
  dsimp only [tailKappaSq]

/-- Elementary symmetric polynomial double-counting inequality underlying Dereziński et al.
Lemma 4.1: `(k - ℓ) e_k(q) ≤ ((k - ℓ) q_i + ∑_{j ≥ ℓ} q_j) e_{k-1}(q_{-i})`. -/
theorem mul_elemSymmSum_le_add_sum_mul_elemSymmSum_dropIdx {m k ℓ : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hℓk : ℓ < k) {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j) (i : Fin m) :
    ((k - ℓ : ℕ) : ℝ) * ProbabilityTheory.elemSymmSum q k ≤
      (((k - ℓ : ℕ) : ℝ) * q i + ∑ j : Fin m with ℓ ≤ j.1, q j) *
        ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by
  have hm : 0 < m := lt_of_lt_of_le hk1 hkm; let P_k := kSubsets m k
  have hsplit : ProbabilityTheory.elemSymmSum q k =
      (∑ s ∈ P_k with i ∈ s, ∏ r ∈ s, q r) + (∑ s ∈ P_k with i ∉ s, ∏ r ∈ s, q r) := by
    rw [ProbabilityTheory.elemSymmSum_def]
    exact (Finset.sum_filter_add_sum_filter_not P_k (fun s ↦ i ∈ s) (fun s ↦ ∏ r ∈ s, q r)).symm
  have herase_bij : (∑ s ∈ P_k with i ∈ s, ∏ r ∈ s, q r) =
      q i * ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by
    symm; rw [elemSymmSum_dropIdx_eq_sum_erase hm, Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ insert i t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_powersetCard] at ht
      have hni : i ∉ t := fun hm' ↦ (Finset.mem_erase.mp (ht.1 hm')).1 rfl
      simp only [Finset.mem_filter, P_k, kSubsets, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_insert_self, and_true]; rw [Finset.card_insert_of_notMem hni, ht.2]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq; rw [Finset.mem_powersetCard] at ht₁ ht₂
      simpa [Finset.erase_insert (fun hm' ↦ (Finset.mem_erase.mp (ht₁.1 hm')).1 rfl),
        Finset.erase_insert (fun hm' ↦ (Finset.mem_erase.mp (ht₂.1 hm')).1 rfl)] using
        congrArg (fun w : Finset (Fin m) ↦ w.erase i) heq
    · intro s hs; simp only [Finset.mem_filter, P_k, kSubsets, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hs
      refine ⟨s.erase i, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i (Finset.subset_univ s),
          by rw [Finset.card_erase_of_mem hs.2, hs.1]⟩, Finset.insert_erase hs.2⟩
    · intro t ht; rw [Finset.mem_powersetCard] at ht
      exact (Finset.prod_insert (fun hm' ↦ (Finset.mem_erase.mp (ht.1 hm')).1 rfl)).symm
  have hnot_mem_bound : ((k - ℓ : ℕ) : ℝ) * (∑ s ∈ P_k with i ∉ s, ∏ r ∈ s, q r) ≤
      (∑ j : Fin m with ℓ ≤ j.1, q j) * ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by
    let Tail : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ ℓ ≤ j.1
    have hTail_compl_card : (Finset.univ \ Tail).card ≤ ℓ := by
      have hsub : Finset.univ \ Tail ⊆ Finset.univ.filter fun j : Fin m ↦ j.1 < ℓ := fun j hj ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, Tail,
          not_le] at hj ⊢; exact hj
      exact (Finset.card_le_card hsub).trans
        (by rw [Fin.card_filter_val_lt]; exact min_le_right m ℓ)
    have hstep1 : ((k - ℓ : ℕ) : ℝ) * (∑ s ∈ P_k with i ∉ s, ∏ r ∈ s, q r) ≤
        ∑ s ∈ P_k with i ∉ s, ∑ j ∈ s ∩ Tail, q j * ∏ r ∈ s.erase j, q r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
      have hscard : s.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
      have hcard_ge : k - ℓ ≤ (s ∩ Tail).card := by
        have hpart := Finset.card_sdiff_add_card_inter s Tail
        have hle_l : (s \ Tail).card ≤ ℓ := (Finset.card_le_card
          (Finset.sdiff_subset_sdiff (Finset.subset_univ s) le_rfl)).trans hTail_compl_card
        omega
      have hsum_eq : (∑ j ∈ s ∩ Tail, q j * ∏ r ∈ s.erase j, q r) =
          ∑ _j ∈ s ∩ Tail, ∏ r ∈ s, q r :=
        Finset.sum_congr rfl fun j hj ↦ Finset.mul_prod_erase s q (Finset.mem_inter.mp hj).1
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ge)
        (Finset.prod_nonneg fun r _ ↦ hq r)
    have hswap : (∑ s ∈ P_k with i ∉ s, ∑ j ∈ s ∩ Tail, q j * ∏ r ∈ s.erase j, q r) =
        ∑ j ∈ Tail.erase i, q j * ∑ t ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard
          (k - 1) with j ∉ t, ∏ r ∈ t, q r := by
      have h1 : (∑ s ∈ P_k with i ∉ s, ∑ j ∈ s ∩ Tail, q j * ∏ r ∈ s.erase j, q r) =
          ∑ s ∈ P_k with i ∉ s, ∑ j ∈ Tail.erase i,
            if j ∈ s then q j * ∏ r ∈ s.erase j, q r else 0 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hni : i ∉ s := (Finset.mem_filter.mp hs).2
        rw [← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hjs, hjt⟩ ↦ ⟨⟨fun hji ↦ hni (hji ▸ hjs), hjt⟩, hjs⟩,
          fun ⟨⟨_, hjt⟩, hjs⟩ ↦ ⟨hjs, hjt⟩⟩
      rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s.erase j) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, P_k, kSubsets, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hs ⊢
        refine ⟨⟨fun r hr ↦ ?_, ?_⟩, Finset.notMem_erase j s⟩
        · simp only [Finset.mem_erase] at hr ⊢
          exact ⟨fun hri ↦ hs.1.2 (hri ▸ hr.2), Finset.mem_univ r⟩
        · rw [Finset.card_erase_of_mem hs.2, hs.1.1]
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_filter] at hs₁ hs₂
        rw [← Finset.insert_erase hs₁.2, heq, Finset.insert_erase hs₂.2]
      · intro t ht; rw [Finset.mem_filter, Finset.mem_powersetCard] at ht
        rw [Finset.mem_erase] at hj
        have hni : i ∉ t := fun hm' ↦ (Finset.mem_erase.mp (ht.1.1 hm')).1 rfl
        refine ⟨insert j t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            by rw [Finset.card_insert_of_notMem ht.2, ht.1.2]; omega⟩,
           by simp [hj.1.symm, hni]⟩, Finset.mem_insert_self j t⟩, Finset.erase_insert ht.2⟩
      · intro _ _; rfl
    have hsub_le (j : Fin m) : (∑ t ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard
          (k - 1) with j ∉ t, ∏ r ∈ t, q r) ≤
        ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by
      rw [elemSymmSum_dropIdx_eq_sum_erase hm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun t _ _ ↦ Finset.prod_nonneg fun r _ ↦ hq r
    calc ((k - ℓ : ℕ) : ℝ) * (∑ s ∈ P_k with i ∉ s, ∏ r ∈ s, q r)
        ≤ ∑ j ∈ Tail.erase i, q j * ∑ t ∈ ((Finset.univ : Finset (Fin m)).erase i).powersetCard
            (k - 1) with j ∉ t, ∏ r ∈ t, q r := hstep1.trans_eq hswap
      _ ≤ ∑ j ∈ Tail.erase i, q j * ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsub_le j) (hq j)
      _ ≤ ∑ j ∈ Tail, q j * ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Tail) fun j _ _ ↦
            mul_nonneg (hq j) (ProbabilityTheory.elemSymmSum_nonneg_of_nonneg
              (fun r ↦ by simp only [dropIdx_def, dite_eq_left hm]; exact hq _) _)
      _ = (∑ j : Fin m with ℓ ≤ j.1, q j) *
            ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) := by rw [← Finset.sum_mul]
  rw [hsplit, mul_add, herase_bij]; linarith

/-- Approximation matrix `B_ℓ = U diag(q) Uᵀ + (1 / (k - ℓ)) (∑_{j ≥ ℓ} q_j) • 1` from
Dereziński et al. Lemma 4.1 (`app:dpp`). -/
def dppApproxMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k ℓ : ℕ) (lam : ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  U * Matrix.diagonal (dppSpectralWeight A k lam) * Uᵀ +
    ((1 / ((k - ℓ : ℕ) : ℝ)) * ∑ j : Fin m with ℓ ≤ j.1, dppSpectralWeight A k lam j) • 1

private lemma dppApproxMatrix_inv_eq_diag {m n k ℓ : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam) (hℓk : ℓ < k) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    let q := dppSpectralWeight A k lam
    let c := (1 / ((k - ℓ : ℕ) : ℝ)) * ∑ j : Fin m with ℓ ≤ j.1, q j
    (dppApproxMatrix A k ℓ lam U)⁻¹ = U * Matrix.diagonal (fun i ↦ (q i + c)⁻¹) * Uᵀ := by
  intro q c; have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ (dppSpectralWeight_pos A hk1 hlam j).le)
  have hU1 : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hU
  have hU1' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hU
  have hB_diag : dppApproxMatrix A k ℓ lam U = U * Matrix.diagonal (fun i ↦ q i + c) * Uᵀ := by
    have h1 : dppApproxMatrix A k ℓ lam U =
        U * Matrix.diagonal q * Uᵀ + U * (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * Uᵀ := by
      simp only [dppApproxMatrix, q, c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; split_ifs <;> ring
  rw [hB_diag]; refine Matrix.inv_eq_right_inv ?_; simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (U * _) Uᵀ U, hU1', Matrix.mul_one,
    Matrix.mul_assoc U (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have h1 : Matrix.diagonal (fun i ↦ (q i + c) * (q i + c)⁻¹) = 1 := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h
    · subst h; exact mul_inv_cancel₀ (add_pos_of_pos_of_nonneg
        (dppSpectralWeight_pos A hk1 hlam i) hc_nn).ne'
    · rfl
  rw [h1, Matrix.mul_one, hU1]

/-- **Lemma 4.1 of Dereziński et al. (`app:dpp`)**: For every `ℓ < k`, the inverse of the
approximation matrix `B_ℓ` is bounded above by `W̄` in the Loewner order (`B_ℓ⁻¹ ≤ W̄`). -/
theorem dppApproxMatrix_inv_le_expectedWeightMatrix {m n k ℓ : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam)
    (hℓk : ℓ < k) {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) :
    (dppApproxMatrix A k ℓ lam D.U)⁻¹ ≤
      expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam) := by
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let q := dppSpectralWeight A k lam
  let c : ℝ := (1 / ((k - ℓ : ℕ) : ℝ)) * ∑ j : Fin m with ℓ ≤ j.1, q j
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ (dppSpectralWeight_pos A hk1 hlam j).le)
  let d : Fin m → ℝ := fun i ↦
    ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) / ProbabilityTheory.elemSymmSum q k
  rw [dppApproxMatrix_inv_eq_diag A hk1 hlam hℓk hD.1,
    dpp_expectedWeightMatrix_eq_diag A hk1 hkm hlam hD, Matrix.le_iff,
    ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hdiag_psd : (Matrix.diagonal (fun i ↦ d i - (q i + c)⁻¹)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr ?_
    have hqc_pos : 0 < q i + c :=
      add_pos_of_pos_of_nonneg (dppSpectralWeight_pos A hk1 hlam i) hc_nn
    have hZ_pos : 0 < ProbabilityTheory.elemSymmSum q k :=
      ProbabilityTheory.elemSymmSum_pos_of_pos (dppSpectralWeight_pos A hk1 hlam) hkm
    rw [inv_eq_one_div, div_le_div_iff₀ hqc_pos hZ_pos, one_mul]
    have hmul := (div_le_div_iff_of_pos_right hkl_pos).mpr
      (mul_elemSymmSum_le_add_sum_mul_elemSymmSum_dropIdx hk1 hkm hℓk
        (fun j ↦ (dppSpectralWeight_pos A hk1 hlam j).le) i)
    have hlhs : ((k - ℓ : ℕ) : ℝ) * ProbabilityTheory.elemSymmSum q k / ((k - ℓ : ℕ) : ℝ) =
        ProbabilityTheory.elemSymmSum q k := mul_div_cancel_left₀ _ hkl_pos.ne'
    have hrhs : (((k - ℓ : ℕ) : ℝ) * q i + ∑ j : Fin m with ℓ ≤ j.1, q j) *
        ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) / ((k - ℓ : ℕ) : ℝ) =
        ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) * (q i + c) := by
      dsimp [c]; field_simp [hkl_pos.ne']
    rwa [hlhs, hrhs] at hmul
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag_psd.mul_mul_conjTranspose_same D.U

private lemma posSemidef_orth_diag_singularValues_eq {n : ℕ}
    {P V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ev : Fin n → ℝ} (hev : ∀ j, 0 ≤ ev j) (hP : P = V * Matrix.diagonal ev * Vᵀ)
    (i : Fin n) : P.toEuclideanLin.singularValues i = ev (Tuple.sortDesc ev i) := by
  let _ : Nonempty (Fin n) := ⟨i⟩; let π : Equiv.Perm (Fin n) := Tuple.sortDesc ev
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦ WithLp.toLp 2 (fun c ↦ V c (π r))
  have hV1 : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hV
  have he_ortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i₁ i₂
    simpa [e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, π.injective.eq_iff] using
      congrFun (congrFun hV1 (π i₁)) (π i₂)
  let b0 := basisOfOrthonormalOfCardEqFinrank he_ortho (by simp [finrank_euclideanSpace])
  have hb0 : ∀ r, b0 r = e r := fun r ↦ by simp [b0]
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = e from funext hb0]; exact he_ortho)
  have heig (r : Fin n) : P.toEuclideanLin (b r) = (ev (π r)) • b r := by
    rw [show b r = e r by simp [b, hb0]]; apply WithLp.ofLp_injective (p := 2); ext c
    have hcol : (Vᵀ *ᵥ (fun l ↦ V l (π r))) = Pi.single (π r) 1 := by
      ext a; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hV1 a) (π r)
    have hmv : (V * Matrix.diagonal ev * Vᵀ) *ᵥ (fun l ↦ V l (π r)) =
        V *ᵥ (Matrix.diagonal ev *ᵥ (Vᵀ *ᵥ (fun l ↦ V l (π r)))) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hP]; simp only [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hmv, hcol]
    have hsum : (V *ᵥ (Matrix.diagonal ev *ᵥ Pi.single (π r) (1 : ℝ))) c =
        V c (π r) * ev (π r) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply]
      rw [Finset.sum_eq_single (π r) (fun a _ ha ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hsum, mul_comm]
  have hP_herm : P.IsHermitian := by
    rw [hP, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hadj : LinearMap.adjoint P.toEuclideanLin = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP_herm.eq]
  have hgram (r : Fin n) :
      (LinearMap.adjoint P.toEuclideanLin ∘ₗ P.toEuclideanLin) (b r) = ((ev (π r)) ^ 2) • b r := by
    rw [LinearMap.comp_apply, hadj, heig r, map_smul, heig r, smul_smul, ← sq]
  have hanti_sq : Antitone (fun r : Fin n ↦ (ev (π r)) ^ 2) :=
    fun r₁ r₂ h ↦ pow_le_pow_left₀ (hev (π r₂)) (Tuple.antitone_sortDesc ev h) 2
  exact (sq_eq_sq₀ (P.toEuclideanLin.singularValues_nonneg i) (hev (π i))).mp
    (LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis P.toEuclideanLin b hanti_sq
      hgram i)

/-- **Equation `(5.9)` (`eq:alpha`)**: Spectral lower bound on `α = σ_min⁺(P̄)` for ReBlocK
with `k`-DPP sampling:
`α ≥ (k - ℓ) / ((k - ℓ) + κ_ℓ^2(A) + (m + k - 2 * ℓ) * (lam * k / σ_{n_r}^2))`. -/
theorem dpp_minPosSingularValue_ge {m n k ℓ : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) (hℓk : ℓ < k) :
    ((k - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) + tailKappaSq A ℓ +
        ((m + k - 2 * ℓ : ℕ) : ℝ) * (lam * k / A.minPosSingularValue ^ 2)) ≤
      (expectedProjMatrix (reblockMassMatrix k n lam) A
        (kDppPMF A k hk1 hkm lam hlam)).minPosSingularValue := by
  let Pbar := expectedProjMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)
  let Wbar := expectedWeightMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam)
  have hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD A; let q := dppSpectralWeight A k lam
  let c : ℝ := (1 / ((k - ℓ : ℕ) : ℝ)) * ∑ j : Fin m with ℓ ≤ j.1, q j
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_nn : 0 ≤ c := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ ↦ (dppSpectralWeight_pos A hk1 hlam j).le)
  let d : Fin m → ℝ := fun i ↦
    ProbabilityTheory.elemSymmSum (dropIdx q i) (k - 1) / ProbabilityTheory.elemSymmSum q k
  have hU1 : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.1
  have hW_diag : Wbar = D.U * Matrix.diagonal d * D.Uᵀ :=
    dpp_expectedWeightMatrix_eq_diag A hk1 hkm hlam hD
  have hd_lo (i : Fin m) : (q i + c)⁻¹ ≤ d i := by
    have hle := dppApproxMatrix_inv_le_expectedWeightMatrix A hk1 hkm hlam hℓk hD
    change (dppApproxMatrix A k ℓ lam D.U)⁻¹ ≤ Wbar at hle
    rw [dppApproxMatrix_inv_eq_diag A hk1 hlam hℓk hD.1, hW_diag, Matrix.le_iff] at hle
    have hconj := hle.conjTranspose_mul_mul_same D.U
    have hsimp : D.Uᴴ * (D.U * Matrix.diagonal d * D.Uᵀ -
        D.U * Matrix.diagonal (fun j ↦ (q j + c)⁻¹) * D.Uᵀ) * D.U =
        Matrix.diagonal (fun j ↦ d j - (q j + c)⁻¹) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.sub_mul, ← Matrix.mul_sub,
        Matrix.diagonal_sub]; simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ D.Uᵀ D.U, hU1, Matrix.mul_one, Matrix.one_mul]
    rw [hsimp] at hconj; simpa [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply] using
      hconj.dotProduct_mulVec_nonneg (Pi.single i 1)
  let ev : Fin n → ℝ := fun j ↦ if hj : j.1 < min m n then
    (A.toEuclideanLin.singularValues j.1) ^ 2 * d ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ else 0
  have hev_nn (j : Fin n) : 0 ≤ ev j := by
    dsimp [ev]; split_ifs with hj
    · exact mul_nonneg (sq_nonneg _) (dpp_diagWeight_pos A hk1 hkm hlam _).le
    · exact le_rfl
  have hP_diag : Pbar = D.V * Matrix.diagonal ev * D.Vᵀ := by
    have hsv := Matrix.FullSVD.IsFullSVD.singularValues_eq hD
    dsimp only [Pbar]; rw [expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul _ A hfin]
    change Aᵀ * Wbar * A = D.V * Matrix.diagonal ev * D.Vᵀ
    rw [hW_diag]; conv_lhs => rw [hD.2.2.2.2, Matrix.FullSVD.eval_def]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmid : D.sigmaMatrixᵀ * Matrix.diagonal d * D.sigmaMatrix = Matrix.diagonal ev := by
      ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, ev]
      rcases eq_or_ne j₁ j₂ with rfl | hij
      · simp only [↓reduceIte]; by_cases hj : j₁.1 < min m n
        · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j₁.1, lt_of_lt_of_le hj (min_le_left m n)⟩]
          · simp [hsv ⟨j₁.1, hj⟩]; ring
          · intro l _ hl; simp [show l.1 ≠ j₁.1 from fun h ↦ hl (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hj]; refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hlj : l.1 = j₁.1
          · exact absurd (Nat.lt_min.2 ⟨hlj ▸ l.2, hlj ▸ j₁.2⟩) hj
          · simp [hlj]
      · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hlj : l.1 = j₁.1
        · rw [dite_eq_right (fun h ↦ hij (Fin.ext (hlj.symm.trans h))), mul_zero]
        · simp [hlj]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (D.V * D.sigmaMatrixᵀ) D.Uᵀ D.U, hU1, Matrix.mul_one,
      Matrix.mul_assoc (D.V * D.sigmaMatrixᵀ * Matrix.diagonal d) D.Uᵀ D.U, hU1, Matrix.mul_one,
      Matrix.mul_assoc D.V D.sigmaMatrixᵀ (Matrix.diagonal d),
      Matrix.mul_assoc D.V (D.sigmaMatrixᵀ * Matrix.diagonal d) D.sigmaMatrix, hmid]
  obtain ⟨_, hα_pos⟩ := dpp_minPosSingularValue_pos hA hk1 hkm hlam
  have hP_rank_pos : 0 < Pbar.rank := by
    rw [Matrix.minPosSingularValue_def] at hα_pos
    have hlt := (LinearMap.singularValues_pos_iff_lt_finrank_range Pbar.toEuclideanLin).mp hα_pos
    rw [← Pbar.rank_eq_finrank_range_toEuclideanLin] at hlt; omega
  have hP_rank_le : Pbar.rank ≤ n := by
    rw [Pbar.rank_eq_finrank_range_toEuclideanLin]
    exact (LinearMap.finrank_range_le Pbar.toEuclideanLin).trans_eq
      (by simp [finrank_euclideanSpace])
  let r₀ : Fin n := ⟨Pbar.rank - 1, by omega⟩; let j₀ : Fin n := Tuple.sortDesc ev r₀
  have hα_eq : Pbar.minPosSingularValue = ev j₀ := by
    rw [Matrix.minPosSingularValue_def]
    exact posSemidef_orth_diag_singularValues_eq hD.2.1 hev_nn hP_diag r₀
  have hj₀_pos : 0 < ev j₀ := hα_eq ▸ hα_pos
  have hj₀_lt_min : j₀.1 < min m n := by
    by_contra hge; simp only [ev, dite_eq_right hge] at hj₀_pos; exact lt_irrefl 0 hj₀_pos
  have hj₀_lt_rank : j₀.1 < A.rank := by
    have hσ_pos : 0 < A.toEuclideanLin.singularValues j₀.1 := lt_of_le_of_ne
      (A.toEuclideanLin.singularValues_nonneg _) fun h0 ↦ by
        simp only [ev, dite_eq_left hj₀_lt_min, ← h0, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_mul] at hj₀_pos; exact lt_irrefl 0 hj₀_pos
    exact ((Matrix.FullSVD.IsFullSVD.toOrderedThinSVD hD).singularValues_pos_iff_lt_rank
      ⟨j₀.1, hj₀_lt_min⟩).mp
        ((Matrix.FullSVD.IsFullSVD.singularValues_eq hD ⟨j₀.1, hj₀_lt_min⟩).trans_gt hσ_pos)
  have hrank_pos : 0 < A.rank := lt_of_le_of_lt (Nat.zero_le _) hj₀_lt_rank
  have hσ_min_pos : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
  have hσ_le : A.minPosSingularValue ≤ A.toEuclideanLin.singularValues j₀.1 := by
    rw [Matrix.minPosSingularValue_def]; exact A.toEuclideanLin.singularValues_antitone (by omega)
  let i₀ : Fin m := ⟨j₀.1, lt_of_lt_of_le hj₀_lt_min (min_le_left m n)⟩
  have hev_j₀_ge : (A.toEuclideanLin.singularValues j₀.1) ^ 2 /
      ((A.toEuclideanLin.singularValues j₀.1) ^ 2 + lam * k + c) ≤ Pbar.minPosSingularValue := by
    rw [hα_eq]; simp only [ev, dite_eq_left hj₀_lt_min]
    have h1 := mul_le_mul_of_nonneg_left (hd_lo i₀)
      (sq_nonneg (A.toEuclideanLin.singularValues j₀.1))
    rwa [show q i₀ = (A.toEuclideanLin.singularValues j₀.1) ^ 2 + lam * k by
      simp only [q, dppSpectralWeight_def, i₀, dite_eq_left hj₀_lt_min], ← div_eq_mul_inv] at h1
  have hmon : A.minPosSingularValue ^ 2 / (A.minPosSingularValue ^ 2 + lam * k + c) ≤
      (A.toEuclideanLin.singularValues j₀.1) ^ 2 /
        ((A.toEuclideanLin.singularValues j₀.1) ^ 2 + lam * k + c) := by
    have hσ1_sq : 0 < A.minPosSingularValue ^ 2 := sq_pos_of_pos hσ_min_pos
    have hσ2_sq : A.minPosSingularValue ^ 2 ≤ (A.toEuclideanLin.singularValues j₀.1) ^ 2 :=
      pow_le_pow_left₀ hσ_min_pos.le hσ_le 2
    have hlkc : 0 < lam * k + c := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum_q : (∑ j : Fin m with ℓ ≤ j.1, q j) =
      (∑ j : Fin (min m n) with ℓ ≤ j.1, (A.toEuclideanLin.singularValues j) ^ 2) +
        ((m - ℓ : ℕ) : ℝ) * (lam * k) := by
    have hTailM_card : (Finset.univ.filter fun j : Fin m ↦ ℓ ≤ j.1).card = m - ℓ := by
      have hcompl := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (Finset.univ.filter fun j : Fin m ↦ ℓ ≤ j.1))
      rw [show Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ ℓ ≤ j.1) =
          Finset.univ.filter fun j : Fin m ↦ j.1 < ℓ by ext j; simp [not_le],
        Fin.card_filter_val_lt, min_eq_right (by omega : ℓ ≤ m),
        Finset.card_univ, Fintype.card_fin] at hcompl; omega
    have hsum_split : (∑ j : Fin m with ℓ ≤ j.1, q j) = (∑ j : Fin m with ℓ ≤ j.1,
        if j.1 < min m n then (A.toEuclideanLin.singularValues j.1) ^ 2 else 0) +
        ∑ _j : Fin m with ℓ ≤ _j.1, lam * k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [q, dppSpectralWeight_def, dite_eq_ite]; split_ifs <;> ring
    rw [hsum_split, Finset.sum_const, nsmul_eq_mul, hTailM_card]; congr 1; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin m) hj ↦
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (min m n))) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.1.2⟩
    · intro _ _ _ _ h; exact Fin.ext (congrArg (fun x : Fin (min m n) ↦ x.1) h)
    · intro j hj; have hj_le : ℓ ≤ j.1 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_left m n)⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj_le, j.2⟩
    · intro _ _; rfl
  have hfinal_eq : ((k - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) + tailKappaSq A ℓ +
        ((m + k - 2 * ℓ : ℕ) : ℝ) * (lam * k / A.minPosSingularValue ^ 2)) =
      A.minPosSingularValue ^ 2 / (A.minPosSingularValue ^ 2 + lam * k + c) := by
    have hσ_sq : 0 < A.minPosSingularValue ^ 2 := sq_pos_of_pos hσ_min_pos
    have hden_ne : A.minPosSingularValue ^ 2 + lam * k + c ≠ 0 := by positivity
    have hcast_mk : ((m + k - 2 * ℓ : ℕ) : ℝ) = ((k - ℓ : ℕ) : ℝ) + ((m - ℓ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + k - 2 * ℓ = (k - ℓ) + (m - ℓ))
    dsimp [c]; rw [tailKappaSq_def, hsum_q, hcast_mk]
    field_simp [hkl_pos.ne', hσ_sq.ne', hden_ne]; ring
  exact hfinal_eq.le.trans (hmon.trans hev_j₀_ge)

end SpectralLowerBound

/-! ### 5. Theorem E.1 (`thm:dpp`): Convergence and variance bounds for `k`-DPP ReBlocK -/

section TheoremEDPP

/-- Maximum squared coordinate `max_i r_i^2` of a real Euclidean vector `r`. -/
def maxEntrySq {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (r i) ^ 2) else 0

/-- Definitional expansion of `maxEntrySq`. -/
theorem maxEntrySq_def {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    maxEntrySq r = if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i ↦ (r i) ^ 2) else 0 := by dsimp only [maxEntrySq]

/-- `maxEntrySq r` is nonnegative for every vector `r`. -/
theorem maxEntrySq_nonneg {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) : 0 ≤ maxEntrySq r := by
  rw [maxEntrySq_def]; split_ifs with hm
  · exact (sq_nonneg _).trans (Finset.le_sup' (fun i ↦ (r i) ^ 2) (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl

/-- Every squared coordinate `(r i)^2` is at most `maxEntrySq r`. -/
theorem entry_sq_le_maxEntrySq {m : ℕ} (r : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (r i) ^ 2 ≤ maxEntrySq r := by
  rw [maxEntrySq_def]; split_ifs with hm
  exacts [Finset.le_sup' (fun i' ↦ (r i') ^ 2) (Finset.mem_univ i), absurd i.pos hm]

/-- Stationary variance term `V = 𝔼_{S ∼ ρ}[‖A_Sᵀ (A_S A_Sᵀ + (lam * k) • 1)⁻¹ r_S‖²]` for
`k`-DPP ReBlocK (`thm:dpp`). -/
def dppLimitVar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (lam : ℝ) (hlam : 0 < lam) : ℝ :=
  let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
  let r := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
  ∑ S ∈ (kDppPMF_support_finite A k hk1 hkm lam hlam).toFinset, (ρ S).toReal *
    ‖((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ r.ofLp))‖ ^ 2

/-- **Variance bound (`thm:dpp`)**: Under `k`-DPP sampling,
`V ≤ (1 / (4 * lam)) * max_i r_i^2`. -/
theorem dppLimitVar_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    dppLimitVar A b k hk1 hkm lam hlam ≤
      (1 / (4 * lam)) * maxEntrySq (b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) := by
  let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
  let hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  let r := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsum_one : ∑ S ∈ hfin.toFinset, (ρ S).toReal = 1 := by
    simpa using (PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))).symm
  have hterm (S : Matrix (Fin m) (Fin k) ℝ) (hS : S ∈ hfin.toFinset) :
      ‖((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ r.ofLp))‖ ^ 2 ≤
        (1 / (4 * lam)) * maxEntrySq r := by
    obtain ⟨s, hs, rfl⟩ := (mem_support_kDppPMF_iff A k hk1 hkm lam hlam S).mp
      (hfin.mem_toFinset.mp hS)
    let ι := (s.orderEmbOfFin hs).toEmbedding; let S₀ := Matrix.colSelectMatrix (Fin m) ι
    have hSr_sq : ‖(WithLp.toLp 2 (S₀ᵀ *ᵥ r.ofLp) : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤
        (k : ℝ) * maxEntrySq r := by
      have hnorm_eq : ‖(WithLp.toLp 2 (S₀ᵀ *ᵥ r.ofLp) : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
          ∑ j : Fin k, (r (ι j)) ^ 2 := by
        simpa [S₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          Matrix.norm_transpose_colSelectMatrix_toEuclideanLin_sq ι r
      rw [hnorm_eq]; exact (Finset.sum_le_sum fun j _ ↦ entry_sq_le_maxEntrySq r (ι j)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hop_le : ‖((S₀ᵀ * A)ᵀ * M (S₀ᵀ * A)).toEuclideanLin
          (WithLp.toLp 2 (S₀ᵀ *ᵥ r.ofLp))‖ ^ 2 ≤
        (1 / (4 * lam * k)) * ‖(WithLp.toLp 2 (S₀ᵀ *ᵥ r.ofLp) : EuclideanSpace ℝ (Fin k))‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((Matrix.norm_toEuclideanLin_le ((S₀ᵀ * A)ᵀ * M (S₀ᵀ * A))
        _).trans (mul_le_mul_of_nonneg_right
          (l2_opNorm_transpose_mul_reblockMassMatrix_le hlam hk1 (S₀ᵀ * A)) (norm_nonneg _)))
        2).trans_eq (by
          rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (mul_nonneg hlam.le hk_pos.le)]
          ring)
    exact hop_le.trans ((mul_le_mul_of_nonneg_left hSr_sq (by positivity)).trans_eq
      (by field_simp [hlam.ne', hk_pos.ne']))
  exact (Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hterm S hS)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, hsum_one, one_mul])

private lemma dpp_expectedProjMatrix_le_one {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {lam : ℝ} (hlam : 0 < lam) :
    expectedProjMatrix (reblockMassMatrix k n lam) A (kDppPMF A k hk1 hkm lam hlam) ≤ 1 := by
  have hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  have hsum_one : ∑ S ∈ hfin.toFinset, (kDppPMF A k hk1 hkm lam hlam S).toReal = 1 := by
    simpa using (PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))).symm
  rw [expectedProjMatrix_eq_sum _ A hfin]
  exact (Finset.sum_le_sum fun S _ ↦ smul_le_smul_of_nonneg_left
    (reblock_genProjMatrix_le_one hlam hk1 A S) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_smul, hsum_one, one_smul])

/-- **Theorem E.1 (`thm:dpp`, expectation convergence)**: For `x_0 ∈ range(Aᵀ)`, the expected
ReBlocK iterate under `k`-DPP sampling converges to `x^* = A^+ b` as
`‖𝔼[x_T] - x^*‖ ≤ (1 - α)^T ‖x_0 - x^*‖`. -/
theorem dpp_expectation_converge {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (kDppPMF A k hk1 hkm lam hlam).toMeasure μ) (T : ℕ) :
    let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    ‖(∫ ω, genIterate M A b x₀ S_seq T ω ∂μ) - A.pinv.toEuclideanLin b‖ ≤
      (1 - α) ^ T * ‖x₀ - A.pinv.toEuclideanLin b‖ := by
  intro M ρ α; have hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  have hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef := fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk1 (Sᵀ * A)
  rw [← dpp_weightedLSSol_eq_pinv A b hk1 hkm hlam,
    integral_genIterate_sub (measurable_reblockMassMatrix k n hlam hk1) A b hfin hM_psd x₀ hind
      hS_meas hS_law T]
  have hx_diff : x₀ - weightedLSSol A b (expectedWeightMatrix M A ρ) ∈
      LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin := by
    rw [dpp_range_expectedProjMatrix_eq A hk1 hkm hlam]
    exact Submodule.sub_mem _ hx₀ (weightedLSSol_mem_range_transpose A b _)
  exact norm_one_sub_pow_le_of_mem_range (posSemidef_expectedProjMatrix hfin hM_psd)
    (dpp_expectedProjMatrix_le_one A hk1 hkm hlam) hx_diff T

/-- **Theorem E.1 (`thm:dpp`, tail-average convergence)**: Mean-square convergence of tail-averaged
ReBlocK iterates under `k`-DPP sampling to `x^* = A^+ b`. -/
theorem dpp_tailAverage_converge {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (kDppPMF A k hk1 hkm lam hlam).toMeasure μ)
    {Tb T : ℕ} (hTb : Tb < T) :
    let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    ∫ ω, ‖tailAverage (genIterate M A b x₀ S_seq) Tb T ω - A.pinv.toEuclideanLin b‖ ^ 2 ∂μ ≤
      2 * (1 - α) ^ (Tb + 1) * ‖x₀ - A.pinv.toEuclideanLin b‖ ^ 2 +
        4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * dppLimitVar A b k hk1 hkm lam hlam := by
  intro M ρ α; have hfin := kDppPMF_support_finite A k hk1 hkm lam hlam
  have hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef := fun S _ ↦
    posSemidef_reblockMassMatrix hlam hk1 (Sᵀ * A)
  obtain ⟨hP_ne, hα_pos⟩ := dpp_minPosSingularValue_pos hA hk1 hkm hlam
  have hxRho_eq := dpp_weightedLSSol_eq_pinv A b hk1 hkm hlam
  have hrRho_eq := dpp_weightedResidual_eq A b hk1 hkm hlam
  have hV_nn : 0 ≤ dppLimitVar A b k hk1 hkm lam hlam :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [← hxRho_eq]
  exact (tailAverage_norm_sq_expect_le (B := 2 * ‖x₀ - A.pinv.toEuclideanLin b‖ ^ 2)
    (Vtilde := (2 / α) * dppLimitVar A b k hk1 hkm lam hlam)
    (measurable_reblockMassMatrix k n hlam hk1) A b hfin hM_psd hx₀
    (dpp_range_expectedProjMatrix_eq A hk1 hkm hlam)
    (dpp_expectedProjMatrix_le_one A hk1 hkm hlam) hind hS_meas hS_law
    (by positivity) (mul_nonneg (div_nonneg (by norm_num) hα_pos.le) hV_nn)
    (fun t ↦ (reblock_iterate_norm_sq_expect_le hlam hk1 A b hfin hx₀
      (dpp_range_expectedProjMatrix_eq A hk1 hkm hlam) hP_ne hind hS_meas hS_law t).trans_eq
      (by dsimp only [dppLimitVar, M, ρ, α]; rw [hxRho_eq, hrRho_eq]; ring))
    hTb).trans_eq (by dsimp only [M, ρ, α]; rw [hxRho_eq]; ring)

/-- **Theorem E.1 (`thm:dpp`)**: Combined convergence, variance, and spectral rate theorem for
ReBlocK with `k`-DPP sampling (`ρ = k-DPP(A Aᵀ + (lam * k) • 1)`). -/
theorem dpp_main_theorem {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) (kDppPMF A k hk1 hkm lam hlam).toMeasure μ)
    {Tb T : ℕ} (hTb : Tb < T) :
    let M := reblockMassMatrix k n lam; let ρ := kDppPMF A k hk1 hkm lam hlam
    let xStar := A.pinv.toEuclideanLin b; let r := b - A.toEuclideanLin xStar
    let α := (expectedProjMatrix M A ρ).minPosSingularValue
    let V := dppLimitVar A b k hk1 hkm lam hlam
    ‖(∫ ω, genIterate M A b x₀ S_seq T ω ∂μ) - xStar‖ ≤ (1 - α) ^ T * ‖x₀ - xStar‖ ∧
      ∫ ω, ‖tailAverage (genIterate M A b x₀ S_seq) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        2 * (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 4 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V ∧
      V ≤ (1 / (4 * lam)) * maxEntrySq r ∧
      ∀ ℓ < k, ((k - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) + tailKappaSq A ℓ +
        ((m + k - 2 * ℓ : ℕ) : ℝ) * (lam * k / A.minPosSingularValue ^ 2)) ≤ α :=
  ⟨dpp_expectation_converge hlam hk1 hkm A b hx₀ hind hS_meas hS_law T,
    dpp_tailAverage_converge hlam hk1 hkm hA b hx₀ hind hS_meas hS_law hTb,
    dppLimitVar_le A b k hk1 hkm hlam,
    fun _ hℓk ↦ dpp_minPosSingularValue_ge hA hk1 hkm hlam hℓk⟩

end TheoremEDPP

end Papers.arxiv_2502_00882
