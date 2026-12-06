module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Ekaterina A. Vassilieva, "A
   permutation based approach to the $q$-deformation of the Dynkin Operator", arXiv:2504.09709,
   https://arxiv.org/abs/2504.09709v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09709.SurvivorInvolution
public import PaperLib.RingTheory.HabiroRing.QAnalogue
import Papers.arxiv_2504_09709.QIntegers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Action of the Dynkin Operator and its $q$-Deformation on the $\mathbf{B}$-Basis

This module formalizes the expansion of `\mathbf{V}_{n,k} \mathbf{B}_I` and
`\mathbf{V}_n^{(q)} \mathbf{B}_I` in Solomon's `\mathbf{B}`-basis and the explicit three-matrix
example for `n = 7` from Grinberg and Vassilieva (`arXiv:2504.09709`, Section 2), under
standard Lean axioms.

## Main declarations

- **Action of `\mathbf{V}_{n,k}`**: `coeffB_dynkinPiece_mul_basisB_of_not_subset`,
  `coeffB_dynkinPiece_mul_basisB`, `dynkinPiece_mul_basisB`.
- **Concrete survivor-matrix example (`n = 7`)**: `example2_subsetSplitRight`, `example2Mat1`,
  `example2Mat2`, `example2Mat3`, `example2Mat1_isSurvivor`, `example2Mat2_isSurvivor`,
  `example2Mat3_isSurvivor`, `example2_survivorMatrices`, `example2_survivorEquiv_apply`,
  `example2_coeffB`.
- **Action of `\mathbf{V}_n^{(q)}`**: `dynkinQ_mem_descentSubalgebra`,
  `coeffB_dynkinQ_mul_basisB`, `coeffB_dynkinQ_mul_basisB_field`, `dynkinQ_mul_basisB`,
  `dynkinQ_mul_basisB_field`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 2.1 (`thm.vnk`, lines 373–488): `coeffB_dynkinPiece_mul_basisB_of_not_subset`,
  `coeffB_dynkinPiece_mul_basisB`, `dynkinPiece_mul_basisB`.
- Section 2.1 (Example 2, lines 466–485): `example2_subsetSplitRight`, `example2Mat1`,
  `example2Mat2`, `example2Mat3`, `example2_survivorMatrices`, `example2_survivorEquiv_apply`,
  `example2_coeffB`.
- Section 2.2 (`thm.vnq`, `equation.thm.vnq`, lines 494–535): `dynkinQ_mem_descentSubalgebra`,
  `coeffB_dynkinQ_mul_basisB`, `coeffB_dynkinQ_mul_basisB_field`, `dynkinQ_mul_basisB`,
  `dynkinQ_mul_basisB_field`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset
open QAnalogue

/-! ### 1. Action of the Dynkin Pieces on the `B`-Basis -/

section DynkinPieceAction

/-- The `\mathbf{B}_K`-coefficient of `\mathbf{V}_{n,m+1} \mathbf{B}_I` vanishes unless
`I \subseteq K`. -/
theorem coeffB_dynkinPiece_mul_basisB_of_not_subset (R : Type*) [CommRing R]
    {n : ℕ} (m : ℕ) (I K : Finset (Fin (n - 1))) (hIK : ¬ I ⊆ K) :
    coeffB R n K (dynkinPiece R n m * basisB R n I) = 0 := by
  rw [dynkinPiece_def, basisD_eq_sum_basisB, sum_mul, map_sum]
  refine sum_eq_zero fun J _ ↦ ?_
  rw [smul_mul_assoc, map_smul, coeffB_basisB_mul_basisB,
    contingencyMatrices_eq_empty_of_not_subset hIK, card_empty, Nat.cast_zero, smul_zero]

/-- For positive `k \le n` and `I \subseteq K`, the `\mathbf{B}_K`-coefficient of
`\mathbf{V}_{n,k} \mathbf{B}_I` equals `(-1)^{k + |K|} \sum_{U} (-1)^{|U|}` summed over
subsequences `U` of `\overline{K | I}` with `\Sigma U > n - k`. -/
theorem coeffB_dynkinPiece_mul_basisB (R : Type*) [CommRing R]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (I K : Finset (Fin (n - 1))) (hIK : I ⊆ K) :
    coeffB R n K (dynkinPiece R n (k - 1) * basisB R n I) =
      (-1 : R) ^ (k + K.card) *
        ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
            n - k < ∑ i ∈ U, (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ),
          (-1 : R) ^ U.card := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  rw [coeffB_dynkinPiece_mul_basisB_eq_sum_survivor R hk0 hkn I K hIK, mul_sum]
  refine sum_congr rfl fun U hU ↦ ?_
  rw [mem_filter] at hU
  have hUne : U.Nonempty := nonempty_of_ne_empty fun hemp ↦ by
    simp only [hemp, sum_empty, Nat.not_lt_zero] at hU
    exact hU.2
  let A := (survivorEquiv hn hIK).symm ⟨U, hUne⟩
  have hrec : (survivorEquiv hn hIK A).1 = U :=
    congrArg Subtype.val ((survivorEquiv hn hIK).apply_symm_apply ⟨U, hUne⟩)
  have hlast : n - k < A.1.lastColSum := by
    rw [survivorEquiv_apply_lastColSum hn hIK A, hrec]
    exact hU.2
  have hq_le : A.1.q ≤ k := A.1.q_le_of_lt_lastColSum hkn hlast
  rw [survivorEquiv_apply_q hn hIK A, hrec] at hq_le
  have hU_le : U.card ≤ K.card + 1 :=
    (by simpa using card_le_univ U : U.card ≤ (subsetSplitRight n K I).length).trans
      (by rw [length_subsetSplitRight hn hIK]; exact Nat.succ_le_succ (card_le_card hIK))
  have hexp : k - (2 + K.card - U.card) + 2 * (K.card + 1) = k + K.card + U.card := by omega
  calc (-1 : R) ^ (k - (2 + K.card - U.card))
      = (-1 : R) ^ (k - (2 + K.card - U.card)) * ((-1 : R) ^ 2) ^ (K.card + 1) := by
          rw [neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ (k - (2 + K.card - U.card) + 2 * (K.card + 1)) := by
          rw [← pow_mul, ← pow_add]
    _ = (-1 : R) ^ (k + K.card) * (-1 : R) ^ U.card := by
          rw [hexp, pow_add]

/-- Full `\mathbf{B}`-basis expansion of `\mathbf{V}_{n,k} \mathbf{B}_I` for `0 < k \le n`. -/
theorem dynkinPiece_mul_basisB (R : Type*) [CommRing R]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (I : Finset (Fin (n - 1))) :
    dynkinPiece R n (k - 1) * basisB R n I =
      ∑ K : Finset (Fin (n - 1)) with I ⊆ K,
        ((-1 : R) ^ (k + K.card) *
          ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
              n - k < ∑ i ∈ U, (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ),
            (-1 : R) ^ U.card) • basisB R n K := by
  have hmem : dynkinPiece R n (k - 1) * basisB R n I ∈ descentSubmodule R n := by
    rw [← mem_descentSubalgebra_iff, dynkinPiece_def]
    exact (descentSubalgebra R n).mul_mem (basisD_mem_descentSubalgebra R n _)
      (basisB_mem_descentSubalgebra R n I)
  rw [eq_sum_coeffB_smul_basisB R n hmem, ← sum_filter_add_sum_filter_not univ (I ⊆ ·)]
  have hzero :
      ∑ K ∈ univ.filter (fun K ↦ ¬ I ⊆ K),
        coeffB R n K (dynkinPiece R n (k - 1) * basisB R n I) • basisB R n K = 0 :=
    sum_eq_zero fun K hK ↦ by
      rw [coeffB_dynkinPiece_mul_basisB_of_not_subset R (k - 1) I K (mem_filter.mp hK).2,
        zero_smul]
  rw [hzero, add_zero]
  refine sum_congr rfl fun K hK ↦ ?_
  rw [coeffB_dynkinPiece_mul_basisB R hk0 hkn I K (mem_filter.mp hK).2]

end DynkinPieceAction

/-! ### 2. Concrete Survivor-Matrix Example (`n = 7`) -/

section Example2

private theorem descentSetToComp_eq {n : ℕ} (D : Finset (Fin (n - 1))) (α : List ℕ+)
    (hw : NSym.compWeight α = n) (h : ∀ j : Fin (n - 1), j ∈ D ↔
      ∃ k : Fin α.length, 1 ≤ k.1 ∧ NSym.compWeight (α.take k.1) = j.1 + 1) :
    DualEquivalence.descentSetToComp n D = α := by
  have hsymm : (DualEquivalence.descentSetCompEquiv n).symm ⟨α, hw⟩ = D := by
    ext j
    simp only [DualEquivalence.descentSetCompEquiv_symm_apply, mem_map,
      DualEquivalence.mem_compToDescentSet_iff, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨_, ⟨k, h1, h2, h3⟩, hfl⟩ ↦ (h j).mpr ⟨⟨k, h2⟩, h1, hfl ▸ h3⟩,
      fun hj ↦ let ⟨k, h1, h3⟩ := (h j).mp hj; ⟨⟨j.1, hw ▸ j.2⟩, ⟨k.1, h1, k.2, h3⟩, rfl⟩⟩
  exact (DualEquivalence.descentSetCompEquiv_apply n D).symm.trans
    (congrArg Subtype.val (hsymm ▸ (DualEquivalence.descentSetCompEquiv n).apply_symm_apply _))

private theorem example2_compI :
    DualEquivalence.descentSetToComp 7 ({2} : Finset (Fin 6)) = [(3 : ℕ+), 4] :=
  descentSetToComp_eq {2} [(3 : ℕ+), 4] rfl (by decide)

private theorem example2_compK :
    DualEquivalence.descentSetToComp 7 ({0, 2, 5} : Finset (Fin 6)) = [(1 : ℕ+), 2, 3, 1] :=
  descentSetToComp_eq {0, 2, 5} [(1 : ℕ+), 2, 3, 1] rfl (by decide)

private theorem example2_hlenI :
    (DualEquivalence.descentSetToComp 7 ({2} : Finset (Fin 6))).length = 2 := by
  rw [example2_compI]; rfl

/-- In the `n = 7` example with `K = {0, 2, 5}` (`comp(K) = [1, 2, 3, 1]`) and `I = {2}`
(`comp(I) = [3, 4]`), the rightmost splitting sequence `\overline{K | I}` is `[2, 1]`. -/
theorem example2_subsetSplitRight :
    subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6)) ({2} : Finset (Fin 6)) = [(2 : ℕ+), 1] := by
  have hIK : ({2} : Finset (Fin 6)) ⊆ {0, 2, 5} := by decide
  let α : List ℕ+ := [(1 : ℕ+), 2, 3, 1]
  let β : List ℕ+ := [(3 : ℕ+), 4]
  let L : List (List ℕ+) := [[(1 : ℕ+), 2], [(3 : ℕ+), 1]]
  have hRef : NSym.Coarsens α β := coarsens_iff_exists_flatten.mpr ⟨L, rfl, rfl⟩
  have hsplit : compSplit α β = L := compSplit_eq_of_witness (L := L) (β := β) rfl
  rw [subsetSplitRight_of_subset hIK, example2_compK, example2_compI]
  refine List.ext_getElem (by rw [length_compSplitRight hRef]; rfl) fun i hi1 hi2 ↦ ?_
  have hiL : i < (compSplit α β).length := by rw [compSplit_length hRef]; exact hi2
  rw [compSplitRight_getElem hRef i hi1 hiL]
  rcases i with _ | _ | i
  · simp [hsplit, L]
  · simp [hsplit, L]
  · simp at hi2

private theorem list_pnat_getElem_of_eq {l₁ l₂ : List ℕ+} (h : l₁ = l₂) (i : ℕ)
    (hi : i < l₁.length) : ((l₁[i] : ℕ+) : ℕ) = ((l₂[i]'(h ▸ hi) : ℕ+) : ℕ) := by
  subst h; rfl

private noncomputable def mkExample2Mat {q : ℕ} (M : Matrix (Fin 2) (Fin q) ℕ)
    (hrow : ∀ r : Fin 2, (∑ c, M r c) = (([(3 : ℕ+), 4][r.1] : ℕ+) : ℕ))
    (hrw : reducedReadingWord M = [(1 : ℕ+), 2, 3, 1])
    (hnz : ∀ c : Fin q, ∃ r : Fin 2, 0 < M r c) :
    NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6)) where
  q := q
  mat := Matrix.of fun r c ↦ M (r.cast example2_hlenI) c
  row_sum r := by
    change (∑ c, M (r.cast example2_hlenI) c) = _
    rw [hrow (r.cast example2_hlenI)]
    exact list_pnat_getElem_of_eq example2_compI.symm r.1 (r.cast example2_hlenI).2
  reading_word := by
    have hrw_cast : ∀ (p : ℕ) (hp : p = 2)
        (N : Matrix (Fin p) (Fin q) ℕ) (hN : N = Matrix.of fun r c ↦ M (r.cast hp) c),
        reducedReadingWord N = reducedReadingWord M := by
      rintro p rfl N rfl; rfl
    exact (hrw_cast _ example2_hlenI _ rfl).trans (hrw.trans example2_compK.symm)
  no_zero_col c := let ⟨r, hr⟩ := hnz c; ⟨r.cast example2_hlenI.symm, hr⟩

/-- First survivor matrix for `n = 7`, `I = {2}`, `K = {0, 2, 5}`:
`[[0, 0, 1, 2], [3, 1, 0, 0]]`. -/
@[nolint defsWithUnderscore]
noncomputable def example2Mat1 :
    NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6)) :=
  mkExample2Mat (Matrix.of ![![0, 0, 1, 2], ![3, 1, 0, 0]])
    (by decide)
    (by rw [reducedReadingWord_def]; simp_rw [rowNonzeroList_def]; decide)
    (by decide)

/-- Second survivor matrix for `n = 7`, `I = {2}`, `K = {0, 2, 5}`:
`[[0, 1, 2, 0], [3, 0, 0, 1]]`. -/
@[nolint defsWithUnderscore]
noncomputable def example2Mat2 :
    NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6)) :=
  mkExample2Mat (Matrix.of ![![0, 1, 2, 0], ![3, 0, 0, 1]])
    (by decide)
    (by rw [reducedReadingWord_def]; simp_rw [rowNonzeroList_def]; decide)
    (by decide)

/-- Third survivor matrix for `n = 7`, `I = {2}`, `K = {0, 2, 5}`:
`[[0, 1, 2], [3, 0, 1]]`. -/
@[nolint defsWithUnderscore]
noncomputable def example2Mat3 :
    NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6)) :=
  mkExample2Mat (Matrix.of ![![0, 1, 2], ![3, 0, 1]])
    (by decide)
    (by rw [reducedReadingWord_def]; simp_rw [rowNonzeroList_def]; decide)
    (by decide)

private theorem example2Mat1_q : example2Mat1.q = 4 := rfl
private theorem example2Mat2_q : example2Mat2.q = 4 := rfl
private theorem example2Mat3_q : example2Mat3.q = 3 := rfl

private theorem example2Mat1_lastColSum : example2Mat1.lastColSum = 2 := by
  rw [NoZeroColMatrix.lastColSum_of_pos (by rw [example2Mat1_q]; decide)]
  rw [Fintype.sum_equiv (finCongr example2_hlenI)
    (fun r ↦ example2Mat1.mat r ⟨example2Mat1.q - 1, Nat.sub_lt (by rw [example2Mat1_q]; decide)
      zero_lt_one⟩)
    (fun r : Fin 2 ↦ ![![0, 0, 1, 2], ![3, 1, 0, 0]] r ⟨3, by decide⟩) (fun _ ↦ rfl)]
  decide

private theorem example2Mat2_lastColSum : example2Mat2.lastColSum = 1 := by
  rw [NoZeroColMatrix.lastColSum_of_pos (by rw [example2Mat2_q]; decide)]
  rw [Fintype.sum_equiv (finCongr example2_hlenI)
    (fun r ↦ example2Mat2.mat r ⟨example2Mat2.q - 1, Nat.sub_lt (by rw [example2Mat2_q]; decide)
      zero_lt_one⟩)
    (fun r : Fin 2 ↦ ![![0, 1, 2, 0], ![3, 0, 0, 1]] r ⟨3, by decide⟩) (fun _ ↦ rfl)]
  decide

private theorem example2Mat3_lastColSum : example2Mat3.lastColSum = 3 := by
  rw [NoZeroColMatrix.lastColSum_of_pos (by rw [example2Mat3_q]; decide)]
  rw [Fintype.sum_equiv (finCongr example2_hlenI)
    (fun r ↦ example2Mat3.mat r ⟨example2Mat3.q - 1, Nat.sub_lt (by rw [example2Mat3_q]; decide)
      zero_lt_one⟩)
    (fun r : Fin 2 ↦ ![![0, 1, 2], ![3, 0, 1]] r ⟨2, by decide⟩) (fun _ ↦ rfl)]
  decide

private theorem example2_isSurvivor_aux {q₀ : ℕ}
    {A : NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6))}
    (hq : A.q = q₀) (M : Fin 2 → Fin q₀ → ℕ)
    (hmat : ∀ r c, A.mat r c = M (r.cast example2_hlenI) (c.cast hq))
    (f : Fin q₀ → Fin 2)
    (huniq : ∀ c : Fin q₀, c.1 + 1 < q₀ → ∀ r : Fin 2, 0 < M r c ↔ r = f c)
    (hanti : ∀ c₁ c₂ : Fin q₀, c₁ ≤ c₂ → f c₂ ≤ f c₁) :
    IsSurvivorMatrix A := by
  rw [isSurvivorMatrix_iff_unique_antitone]
  refine ⟨fun c ↦ (f (c.cast hq)).cast example2_hlenI.symm, fun c hc r' ↦ ?_,
    fun c₁ c₂ _ _ hle ↦ ?_⟩
  · rw [hmat, huniq (c.cast hq) (hq ▸ hc) (r'.cast example2_hlenI)]
    simp [Fin.ext_iff]
  · exact hanti (c₁.cast hq) (c₂.cast hq) hle

/-- `example2Mat1` is a survivor matrix. -/
theorem example2Mat1_isSurvivor : IsSurvivorMatrix example2Mat1 :=
  example2_isSurvivor_aux example2Mat1_q ![![0, 0, 1, 2], ![3, 1, 0, 0]] (fun _ _ ↦ rfl)
    ![1, 1, 0, 0] (by decide) (by decide)

/-- `example2Mat2` is a survivor matrix. -/
theorem example2Mat2_isSurvivor : IsSurvivorMatrix example2Mat2 :=
  example2_isSurvivor_aux example2Mat2_q ![![0, 1, 2, 0], ![3, 0, 0, 1]] (fun _ _ ↦ rfl)
    ![1, 0, 0, 0] (by decide) (by decide)

/-- `example2Mat3` is a survivor matrix. -/
theorem example2Mat3_isSurvivor : IsSurvivorMatrix example2Mat3 :=
  example2_isSurvivor_aux example2Mat3_q ![![0, 1, 2], ![3, 0, 1]] (fun _ _ ↦ rfl)
    ![1, 0, 0] (by decide) (by decide)

/-- The set of all survivor matrices in `\mathbb{N}^{\{2\}}_{\{0, 2, 5\}}` for `n = 7` is
precisely `{example2Mat1, example2Mat2, example2Mat3}`. -/
theorem example2_survivorMatrices :
    Finset.univ.filter (IsSurvivorMatrix (n := 7) (I := ({2} : Finset (Fin 6)))
      (K := ({0, 2, 5} : Finset (Fin 6)))) = {example2Mat1, example2Mat2, example2Mat3} := by
  symm
  have hIK : ({2} : Finset (Fin 6)) ⊆ {0, 2, 5} := by decide
  have hne12 : example2Mat1 ≠ example2Mat2 := fun h ↦ by
    obtain ⟨hq, hm⟩ := NoZeroColMatrix.ext_iff_val.mp h
    have h02 := hm ⟨0, by rw [example2_hlenI]; decide⟩ ⟨2, by change 2 < 4; decide⟩
    have hqrfl : hq = rfl := Subsingleton.elim hq rfl
    rw [hqrfl] at h02
    simp [example2Mat1, example2Mat2, mkExample2Mat] at h02
  have hne13 : example2Mat1 ≠ example2Mat3 := fun h ↦ by
    have hq := congrArg NoZeroColMatrix.q h
    simp [example2Mat1_q, example2Mat3_q] at hq
  have hne23 : example2Mat2 ≠ example2Mat3 := fun h ↦ by
    have hq := congrArg NoZeroColMatrix.q h
    simp [example2Mat2_q, example2Mat3_q] at hq
  have hsub : {example2Mat1, example2Mat2, example2Mat3} ⊆
      Finset.univ.filter (IsSurvivorMatrix (n := 7) (I := ({2} : Finset (Fin 6)))
        (K := ({0, 2, 5} : Finset (Fin 6)))) := by
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, example2Mat1_isSurvivor⟩
    · exact mem_filter.mpr ⟨mem_univ _, example2Mat2_isSurvivor⟩
    · exact mem_filter.mpr ⟨mem_univ _, example2Mat3_isSurvivor⟩
  have hcard_lhs : ({example2Mat1, example2Mat2, example2Mat3} :
      Finset (NoZeroColMatrix 7 ({2} : Finset (Fin 6)) ({0, 2, 5} : Finset (Fin 6)))).card = 3 := by
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
  have hlenR : (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6)) ({2} : Finset (Fin 6))).length =
      2 := by
    rw [example2_subsetSplitRight]; rfl
  have hcard_rhs :
      (Finset.univ.filter (IsSurvivorMatrix (n := 7) (I := ({2} : Finset (Fin 6)))
        (K := ({0, 2, 5} : Finset (Fin 6))))).card = 3 := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (survivorEquiv (n := 7) (by decide) hIK),
      Fintype.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr (finCongr hlenR))
        fun U ↦ by
          change U.Nonempty ↔ (U.map (finCongr hlenR).toEmbedding).Nonempty
          exact Finset.map_nonempty.symm),
      Fintype.card_subtype]
    decide
  exact eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])

/-- Under `survivorEquiv`, the three survivor matrices `example2Mat1`, `example2Mat2`,
`example2Mat3` correspond to the subsequences `{0}`, `{1}`, `{0, 1}` of `\overline{K | I}`. -/
theorem example2_survivorEquiv_apply :
    let hIK : ({2} : Finset (Fin 6)) ⊆ {0, 2, 5} := by decide
    let e := survivorEquiv (n := 7) (by decide) hIK
    let hlenR : (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
        ({2} : Finset (Fin 6))).length = 2 := by rw [example2_subsetSplitRight]; rfl
    let toFin2 := fun U : Finset (Fin (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
        ({2} : Finset (Fin 6))).length) ↦ U.map (finCongr hlenR).toEmbedding
    toFin2 (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1 = {0} ∧
    toFin2 (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1 = {1} ∧
    toFin2 (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1 = {0, 1} := by
  intro hIK e hlenR toFin2
  have hK : ({0, 2, 5} : Finset (Fin 6)).card = 3 := by decide
  have hmap_sum : ∀ U : Finset (Fin (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
      ({2} : Finset (Fin 6))).length),
      ∑ i ∈ U, (((subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
        ({2} : Finset (Fin 6)))[i.1] : ℕ+) : ℕ) =
        ∑ j ∈ toFin2 U, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ) := fun U ↦ by
    dsimp [toFin2]
    rw [sum_map]
    refine sum_congr rfl fun i _ ↦ ?_
    exact list_pnat_getElem_of_eq example2_subsetSplitRight i.1 i.isLt
  refine ⟨?_, ?_, ?_⟩
  · have hq := survivorEquiv_apply_q (n := 7) (by decide) hIK
      ⟨example2Mat1, example2Mat1_isSurvivor⟩
    have hs := survivorEquiv_apply_lastColSum (n := 7) (by decide) hIK
      ⟨example2Mat1, example2Mat1_isSurvivor⟩
    change example2Mat1.q = 2 + _ - (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1.card at hq
    change example2Mat1.lastColSum = _ at hs
    rw [example2Mat1_q, hK] at hq
    rw [example2Mat1_lastColSum, hmap_sum] at hs
    have hcard_map : (toFin2 (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1).card =
        (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1.card := Finset.card_map _
    have hcard_le : (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1.card ≤ 2 := by
      simpa [hlenR] using Finset.card_le_univ (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1
    have hc : (toFin2 (e ⟨example2Mat1, example2Mat1_isSurvivor⟩).1).card = 1 := by omega
    have hS : ∀ S : Finset (Fin 2), S.card = 1 →
        2 = ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ) → S = {0} := by decide
    exact hS _ hc hs
  · have hq := survivorEquiv_apply_q (n := 7) (by decide) hIK
      ⟨example2Mat2, example2Mat2_isSurvivor⟩
    have hs := survivorEquiv_apply_lastColSum (n := 7) (by decide) hIK
      ⟨example2Mat2, example2Mat2_isSurvivor⟩
    change example2Mat2.q = 2 + _ - (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1.card at hq
    change example2Mat2.lastColSum = _ at hs
    rw [example2Mat2_q, hK] at hq
    rw [example2Mat2_lastColSum, hmap_sum] at hs
    have hcard_map : (toFin2 (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1).card =
        (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1.card := Finset.card_map _
    have hcard_le : (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1.card ≤ 2 := by
      simpa [hlenR] using Finset.card_le_univ (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1
    have hc : (toFin2 (e ⟨example2Mat2, example2Mat2_isSurvivor⟩).1).card = 1 := by omega
    have hS : ∀ S : Finset (Fin 2), S.card = 1 →
        1 = ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ) → S = {1} := by decide
    exact hS _ hc hs
  · have hq := survivorEquiv_apply_q (n := 7) (by decide) hIK
      ⟨example2Mat3, example2Mat3_isSurvivor⟩
    change example2Mat3.q = 2 + _ - (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1.card at hq
    rw [example2Mat3_q, hK] at hq
    have hcard_map : (toFin2 (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1).card =
        (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1.card := Finset.card_map _
    have hcard_le : (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1.card ≤ 2 := by
      simpa [hlenR] using Finset.card_le_univ (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1
    have hc : (toFin2 (e ⟨example2Mat3, example2Mat3_isSurvivor⟩).1).card = 2 := by omega
    have hS : ∀ S : Finset (Fin 2), S.card = 2 → S = {0, 1} := by decide
    exact hS _ hc

/-- Explicit evaluation of `[\mathbf{B}_{\{0, 2, 5\}}] (\mathbf{V}_{7, k} \mathbf{B}_{\{2\}})`
for all `1 \le k \le 7` (in `Fin 6`): `1` at `k = 5`, `-1` at `k = 7`, and `0` otherwise. -/
theorem example2_coeffB (R : Type*) [CommRing R] {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ 7) :
    coeffB R 7 ({0, 2, 5} : Finset (Fin 6))
        (dynkinPiece R 7 (k - 1) * basisB R 7 ({2} : Finset (Fin 6))) =
      if k = 5 then 1 else if k = 7 then -1 else 0 := by
  have hIK : ({2} : Finset (Fin 6)) ⊆ {0, 2, 5} := by decide
  have hK : ({0, 2, 5} : Finset (Fin 6)).card = 3 := by decide
  have hlenR : (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
      ({2} : Finset (Fin 6))).length = 2 := by rw [example2_subsetSplitRight]; rfl
  rw [coeffB_dynkinPiece_mul_basisB R hk0 hkn {2} {0, 2, 5} hIK, hK]
  have hbij :
      (∑ U : Finset (Fin (subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
            ({2} : Finset (Fin 6))).length) with
          7 - k < ∑ i ∈ U, (((subsetSplitRight 7 ({0, 2, 5} : Finset (Fin 6))
            ({2} : Finset (Fin 6)))[i.1] : ℕ+) : ℕ),
        (-1 : R) ^ U.card) =
      ∑ S : Finset (Fin 2) with 7 - k < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ),
        (-1 : R) ^ S.card := by
    refine sum_bij (fun U _ ↦ U.map (finCongr hlenR).toEmbedding) ?_ ?_ ?_ ?_
    · intro U hU
      rw [mem_filter] at hU ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [sum_map]
      refine lt_of_lt_of_eq hU.2 (sum_congr rfl fun i _ ↦ ?_)
      exact list_pnat_getElem_of_eq example2_subsetSplitRight i.1 i.isLt
    · intro U₁ _ U₂ _ hEq
      exact Finset.map_injective _ hEq
    · intro S hS
      rw [mem_filter] at hS
      refine ⟨S.map (finCongr hlenR.symm).toEmbedding, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [sum_map]
        refine lt_of_lt_of_eq hS.2 (sum_congr rfl fun j _ ↦ ?_)
        exact list_pnat_getElem_of_eq example2_subsetSplitRight.symm j.1 j.isLt
      · ext j; simp
    · intro U _; simp
  rw [hbij]
  have hsum0 : (∑ S : Finset (Fin 2) with 0 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ),
      (-1 : R) ^ S.card) = -1 := by
    have hf : (Finset.univ.filter fun S : Finset (Fin 2) ↦
        0 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ)) = {{0}, {1}, {0, 1}} := by decide
    rw [hf, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      card_singleton, card_singleton, show ({0, 1} : Finset (Fin 2)).card = 2 from by decide]
    ring
  have hsum1 : (∑ S : Finset (Fin 2) with 1 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ),
      (-1 : R) ^ S.card) = 0 := by
    have hf : (Finset.univ.filter fun S : Finset (Fin 2) ↦
        1 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ)) = {{0}, {0, 1}} := by decide
    rw [hf, sum_insert (by decide), sum_singleton, card_singleton,
      show ({0, 1} : Finset (Fin 2)).card = 2 from by decide]
    ring
  have hsum2 : (∑ S : Finset (Fin 2) with 2 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ),
      (-1 : R) ^ S.card) = 1 := by
    have hf : (Finset.univ.filter fun S : Finset (Fin 2) ↦
        2 < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ)) = {{0, 1}} := by decide
    rw [hf, sum_singleton, show ({0, 1} : Finset (Fin 2)).card = 2 from by decide]
    ring
  have hsum_ge3 : ∀ m : ℕ, 3 ≤ m →
      (∑ S : Finset (Fin 2) with m < ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ),
        (-1 : R) ^ S.card) = 0 := fun m hm ↦ by
    have hle3 : ∀ S : Finset (Fin 2), ∑ j ∈ S, (([(2 : ℕ+), 1][j.1] : ℕ+) : ℕ) ≤ 3 := by decide
    rw [filter_eq_empty_iff.mpr fun S _ hlt ↦ by have := hle3 S; omega, sum_empty]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hsum_ge3 _ (by decide)]; simp
  · rw [hsum_ge3 _ (by decide)]; simp
  · rw [hsum_ge3 _ (by decide)]; simp
  · rw [hsum_ge3 _ (by decide)]; simp
  · rw [hsum2]; norm_num
  · rw [hsum1]; simp
  · rw [hsum0]; norm_num

end Example2

/-! ### 3. Action of the $q$-Deformed Dynkin Operator on the `B`-Basis -/

section DynkinQAction

private theorem sum_getElem_eq_compWeight :
    ∀ α : List ℕ+, ∑ r : Fin α.length, ((α[r.1] : ℕ+) : ℕ) = NSym.compWeight α
  | [] => by simp
  | a :: t => by
      let f : Fin (t.length + 1) → ℕ := fun r ↦ (((a :: t)[r.1] : ℕ+) : ℕ)
      change ∑ r, f r = NSym.compWeight (a :: t)
      rw [Fin.sum_univ_succ, NSym.compWeight_cons, ← sum_getElem_eq_compWeight t]
      rfl

private theorem sum_subsetSplitRight_le {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))}
    (hIK : I ⊆ K) (U : Finset (Fin (subsetSplitRight n K I).length)) :
    ∑ i ∈ U, (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ) ≤ n := by
  by_cases hUne : U.Nonempty
  · let A := (survivorEquiv hn hIK).symm ⟨U, hUne⟩
    have hrec : (survivorEquiv hn hIK A).1 = U :=
      congrArg Subtype.val ((survivorEquiv hn hIK).apply_symm_apply ⟨U, hUne⟩)
    rw [← hrec, ← survivorEquiv_apply_lastColSum hn hIK A]
    have hq : 0 < A.1.q := A.1.pos_q_of_pos hn
    rw [A.1.lastColSum_of_pos hq]
    let cLast : Fin A.1.q := ⟨A.1.q - 1, Nat.sub_lt hq Nat.zero_lt_one⟩
    calc ∑ r, A.1.mat r cLast
        ≤ ∑ r, ∑ c, A.1.mat r c := sum_le_sum fun r _ ↦
            single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ cLast)
      _ = ∑ r, (((DualEquivalence.descentSetToComp n I)[r.1] : ℕ+) : ℕ) :=
            sum_congr rfl fun r _ ↦ A.1.row_sum r
      _ = n := by
            rw [sum_getElem_eq_compWeight, DualEquivalence.compWeight_descentSetToComp]
  · rw [not_nonempty_iff_eq_empty.mp hUne, sum_empty]
    exact Nat.zero_le n

/-- For every `n : ℕ` and `q : k`, `\mathbf{V}_n^{(q)}` belongs to Solomon's descent algebra
`descentSubalgebra k n`. -/
theorem dynkinQ_mem_descentSubalgebra (k : Type*) [CommRing k] (n : ℕ) (q : k) :
    dynkinQ k n q ∈ descentSubalgebra k n := by
  rw [mem_descentSubalgebra_iff, descentSubmodule_eq_span_basisD]
  exact dynkinQ_mem_span_basisD k n q

/-- Expansion of the `\mathbf{B}_K`-coefficient of `\mathbf{V}_n^{(q)} \mathbf{B}_I` over any
commutative ring `k` with `0 < n` and invertible `q`. -/
theorem coeffB_dynkinQ_mul_basisB (k : Type*) [CommRing k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq : IsUnit q) (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n q * basisB k n I) =
      if I ⊆ K then
        (-1 : k) ^ K.card * q ^ (n - 1) * (1 - Ring.inverse q) ^ I.card *
          ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt (Ring.inverse q) (v : ℕ)).prod
      else 0 := by
  by_cases hIK : I ⊆ K
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hIK h]
    let s : Finset (Fin (subsetSplitRight n K I).length) → ℕ := fun U ↦
      ∑ i ∈ U, (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ)
    have hm (m : Fin n) :
        coeffB k n K (((-q) ^ m.1 • dynkinPiece k n m.1) * basisB k n I) =
          (-1 : k) ^ (K.card + 1) * (q ^ m.1 *
            ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
                n - (m.1 + 1) < s U,
              (-1 : k) ^ U.card) := by
      have hc := coeffB_dynkinPiece_mul_basisB k (Nat.succ_pos m.1) m.isLt I K hIK
      change coeffB k n K (dynkinPiece k n m.1 * basisB k n I) =
          (-1 : k) ^ (m.1 + 1 + K.card) *
            ∑ U : Finset (Fin (subsetSplitRight n K I).length) with n - (m.1 + 1) < s U,
              (-1 : k) ^ U.card at hc
      rw [smul_mul_assoc, map_smul, smul_eq_mul, hc]
      have hneg : (-q) ^ m.1 * (-1 : k) ^ (m.1 + 1 + K.card) =
          (-1 : k) ^ (K.card + 1) * q ^ m.1 := by
        rw [neg_eq_neg_one_mul, mul_pow,
          show m.1 + 1 + K.card = m.1 + (K.card + 1) by omega, pow_add]
        calc ((-1 : k) ^ m.1 * q ^ m.1) * ((-1 : k) ^ m.1 * (-1 : k) ^ (K.card + 1))
            = (((-1 : k) ^ 2) ^ m.1) * (-1 : k) ^ (K.card + 1) * q ^ m.1 := by
                rw [← pow_mul, mul_comm 2 m.1, pow_mul]; ring
          _ = (-1 : k) ^ (K.card + 1) * q ^ m.1 := by rw [neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc, hneg, mul_assoc]
    have hinner (U : Finset (Fin (subsetSplitRight n K I).length)) :
        ∑ m : Fin n with n - (m.1 + 1) < s U, q ^ m.1 =
          q ^ (n - 1) * qInt (Ring.inverse q) (s U) := by
      rw [qInt_def, mul_sum]
      refine sum_bij (fun m _ ↦ n - 1 - m.1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [mem_filter] at hm
        rw [mem_range]
        have hm_lt : m.1 < n := m.isLt
        omega
      · intro m₁ _ m₂ _ hEq
        exact Fin.ext (by have := m₁.isLt; have := m₂.isLt; omega)
      · intro j hj
        rw [mem_range] at hj
        have hsle : s U ≤ n := sum_subsetSplitRight_le hn hIK U
        refine ⟨⟨n - 1 - j, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by dsimp; omega⟩
        change n - (n - 1 - j + 1) < s U
        omega
      · intro m _
        have hm_le : m.1 ≤ n - 1 := Nat.le_pred_of_lt m.isLt
        have hexp : n - 1 = m.1 + (n - 1 - m.1) := by omega
        calc q ^ m.1
            = q ^ m.1 * (q ^ (n - 1 - m.1) * Ring.inverse q ^ (n - 1 - m.1)) := by
                rw [← mul_pow, Ring.mul_inverse_cancel q hq, one_pow, mul_one]
          _ = q ^ (n - 1) * Ring.inverse q ^ (n - 1 - m.1) := by
                rw [← mul_assoc, ← pow_add, ← hexp]
    let S : List ℕ := (subsetSplitRight n K I).map PNat.val
    have hSne : S ≠ [] := mt List.map_eq_nil_iff.mp (subsetSplitRight_ne_nil hn hIK)
    have hlenS : S.length = (subsetSplitRight n K I).length := List.length_map _
    have hsumS :
        ∑ U : Finset (Fin (subsetSplitRight n K I).length),
            (-1 : k) ^ U.card * qInt (Ring.inverse q) (s U) =
          ∑ U : Finset (Fin S.length),
            (-1 : k) ^ U.card * qInt (Ring.inverse q) (∑ i ∈ U, S[i]) := by
      refine sum_bij (fun U _ ↦ U.map (finCongr hlenS.symm).toEmbedding)
        (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Finset.map_injective _ h)
        (fun U _ ↦ ⟨U.map (finCongr hlenS).toEmbedding, mem_univ _, by ext i; simp⟩)
        (fun U _ ↦ ?_)
      rw [card_map]
      congr 2
      rw [sum_map]
      refine sum_congr rfl fun i _ ↦ ?_
      change (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ) = S[i.1]'(hlenS.symm ▸ i.2)
      dsimp only [S]
      exact (List.getElem_map (f := PNat.val)).symm
    have hmapS : S.map (qInt (Ring.inverse q)) =
        (subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt (Ring.inverse q) (v : ℕ) := by
      dsimp only [S]; rw [List.map_map]; rfl
    rw [dynkinQ_eq_sum_dynkinPiece, sum_mul, map_sum]
    simp_rw [hm, ← mul_sum]
    have hswap :
        (∑ m : Fin n, q ^ m.1 * ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
            n - (m.1 + 1) < s U, (-1 : k) ^ U.card) =
          q ^ (n - 1) * ∑ U : Finset (Fin (subsetSplitRight n K I).length),
            (-1 : k) ^ U.card * qInt (Ring.inverse q) (s U) := by
      calc ∑ m : Fin n, q ^ m.1 * ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
              n - (m.1 + 1) < s U, (-1 : k) ^ U.card
          = ∑ m : Fin n, ∑ U : Finset (Fin (subsetSplitRight n K I).length),
              if n - (m.1 + 1) < s U then (-1 : k) ^ U.card * q ^ m.1 else 0 := by
            refine sum_congr rfl fun m _ ↦ ?_
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun U _ ↦ ?_
            split_ifs <;> simp [mul_comm]
        _ = ∑ U : Finset (Fin (subsetSplitRight n K I).length),
              ∑ m : Fin n, if n - (m.1 + 1) < s U then (-1 : k) ^ U.card * q ^ m.1 else 0 :=
            sum_comm
        _ = ∑ U : Finset (Fin (subsetSplitRight n K I).length),
              (-1 : k) ^ U.card * (q ^ (n - 1) * qInt (Ring.inverse q) (s U)) := by
            refine sum_congr rfl fun U _ ↦ ?_
            rw [← sum_filter, ← mul_sum, hinner U]
        _ = q ^ (n - 1) * ∑ U : Finset (Fin (subsetSplitRight n K I).length),
              (-1 : k) ^ U.card * qInt (Ring.inverse q) (s U) := by
            rw [mul_sum]
            refine sum_congr rfl fun U _ ↦ ?_
            ring
    rw [hswap, hsumS, sum_subseq_qInt_eq_neg_prod_qInt (Ring.inverse q) hSne, hlenS,
      length_subsetSplitRight hn hIK, Nat.add_sub_cancel, hmapS, pow_succ]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIK]
    rw [dynkinQ_eq_sum_dynkinPiece, sum_mul, map_sum]
    refine sum_eq_zero fun m _ ↦ ?_
    rw [smul_mul_assoc, map_smul, coeffB_dynkinPiece_mul_basisB_of_not_subset k m.1 I K hIK,
      smul_zero]

/-- Field specialization of `coeffB_dynkinQ_mul_basisB` for `0 < n` and `q ≠ 0`, expressing
`Ring.inverse q` as `q⁻¹`. -/
theorem coeffB_dynkinQ_mul_basisB_field (k : Type*) [Field k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq : q ≠ 0) (I K : Finset (Fin (n - 1))) :
    coeffB k n K (dynkinQ k n q * basisB k n I) =
      if I ⊆ K then
        (-1 : k) ^ K.card * q ^ (n - 1) * (1 - q⁻¹) ^ I.card *
          ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod
      else 0 := by
  rw [coeffB_dynkinQ_mul_basisB k hn hq.isUnit I K, Ring.inverse_eq_inv']

/-- Full `\mathbf{B}`-basis expansion of `\mathbf{V}_n^{(q)} \mathbf{B}_I` over any commutative
ring `k` with `0 < n` and invertible `q`. -/
theorem dynkinQ_mul_basisB (k : Type*) [CommRing k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq : IsUnit q) (I : Finset (Fin (n - 1))) :
    dynkinQ k n q * basisB k n I =
      ∑ K : Finset (Fin (n - 1)) with I ⊆ K,
        ((-1 : k) ^ K.card * q ^ (n - 1) * (1 - Ring.inverse q) ^ I.card *
          ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt (Ring.inverse q) (v : ℕ)).prod) •
            basisB k n K := by
  have hmem : dynkinQ k n q * basisB k n I ∈ descentSubmodule k n :=
    (mem_descentSubalgebra_iff k n _).mp
      ((descentSubalgebra k n).mul_mem (dynkinQ_mem_descentSubalgebra k n q)
        (basisB_mem_descentSubalgebra k n I))
  rw [eq_sum_coeffB_smul_basisB k n hmem, ← sum_filter_add_sum_filter_not univ (I ⊆ ·)]
  have hzero :
      ∑ K ∈ univ.filter (fun K ↦ ¬ I ⊆ K),
        coeffB k n K (dynkinQ k n q * basisB k n I) • basisB k n K = 0 :=
    sum_eq_zero fun K hK ↦ by
      rw [coeffB_dynkinQ_mul_basisB k hn hq I K,
        ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hK).2, zero_smul]
  rw [hzero, add_zero]
  refine sum_congr rfl fun K hK ↦ ?_
  rw [coeffB_dynkinQ_mul_basisB k hn hq I K,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_filter.mp hK).2 h]

/-- Field specialization of `dynkinQ_mul_basisB` for `0 < n` and `q ≠ 0`. -/
theorem dynkinQ_mul_basisB_field (k : Type*) [Field k]
    {n : ℕ} (hn : 0 < n) {q : k} (hq : q ≠ 0) (I : Finset (Fin (n - 1))) :
    dynkinQ k n q * basisB k n I =
      ∑ K : Finset (Fin (n - 1)) with I ⊆ K,
        ((-1 : k) ^ K.card * q ^ (n - 1) * (1 - q⁻¹) ^ I.card *
          ((subsetSplitRight n K I).map fun v : ℕ+ ↦ qInt q⁻¹ (v : ℕ)).prod) • basisB k n K := by
  rw [dynkinQ_mul_basisB k hn hq.isUnit I, Ring.inverse_eq_inv']

end DynkinQAction

end Papers.arxiv_2504_09709
