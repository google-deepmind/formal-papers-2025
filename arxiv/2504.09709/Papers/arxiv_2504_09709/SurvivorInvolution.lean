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

public import Papers.arxiv_2504_09709.DescentAlgebra
public import Papers.arxiv_2504_09709.DynkinOperator

/-!
# Survivor Involution on No-Zero-Column Contingency Matrices

Formalizes no-zero-column contingency matrices `\mathbb{N}^I_K`, the sign-reversing split/merge
involution `survivorFlip`, the bijection `survivorEquiv` from survivor matrices to nonempty
subsequences of `\overline{K | I}`, and `coeffB_dynkinPiece_mul_basisB_eq_sum_survivor` from
Grinberg–Vassilieva (`arXiv:2504.09709`, Section 2.1, lines 384–464), under standard Lean axioms.

## Main declarations

- `NoZeroColMatrix`, `NoZeroColMatrix.lastColSum`, `NoZeroColMatrix.q_le_of_lt_lastColSum`,
  `noZeroColEquiv`, `coeffB_dynkinPiece_mul_basisB_eq_sum_noZeroCol` (`equation.sum_A`).
- `IsSplittable`, `IsMergeable`, `IsSurvivorMatrix`, `isSurvivorMatrix_iff_unique_antitone`,
  `survivorFlip`, `survivorFlip_involutive`, `survivorFlip_eq_self_iff`,
  `survivorFlip_lastColSum`, `survivorFlip_q_parity`, `neg_one_pow_survivorFlip`.
- `survivorEquiv`, `survivorEquiv_apply_q` (`equation.colA`), `survivorEquiv_apply_lastColSum`,
  `coeffB_dynkinPiece_mul_basisB_eq_sum_survivor`.

## Source correspondence

Compiled source `20241107GrinbergVassilieva.tex`
(`arXiv:2504.09709`):
- Section 2.1 (`thm.vnk` proof, lines 384–464, `equation.sum_A`, `equation.colA`):
  `NoZeroColMatrix`, `noZeroColEquiv`, `coeffB_dynkinPiece_mul_basisB_eq_sum_noZeroCol`,
  `IsSplittable`, `IsMergeable`, `IsSurvivorMatrix`, `survivorFlip`, `survivorEquiv`,
  `coeffB_dynkinPiece_mul_basisB_eq_sum_survivor`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_09709

open Finset

private abbrev Row (n : ℕ) (I : Finset (Fin (n - 1))) :=
  Fin (DualEquivalence.descentSetToComp n I).length

/-! ### 1. No-Zero-Column Contingency Matrices `\mathbb{N}^I_K` (`L384–408`) -/

section NoZeroColMatrices

/-- A no-zero-column contingency matrix `A ∈ \mathbb{N}^I_K`: a nonnegative integer matrix with
`q` columns, row sums `comp(I)`, reduced reading word `comp(K)`, and no zero column. -/
@[ext]
structure NoZeroColMatrix (n : ℕ) (I K : Finset (Fin (n - 1))) where
  /-- Number of columns of the matrix. -/
  q : ℕ
  /-- Nonnegative integer matrix entries indexed by rows `comp(I)` and columns `Fin q`. -/
  mat : Matrix (Fin (DualEquivalence.descentSetToComp n I).length) (Fin q) ℕ
  /-- Each row sums to the corresponding part of `comp(I)`. -/
  row_sum : ∀ r, (∑ c, mat r c) = ((DualEquivalence.descentSetToComp n I)[r.1] : ℕ)
  /-- The reduced reading word equals `comp(K)`. -/
  reading_word : reducedReadingWord mat = DualEquivalence.descentSetToComp n K
  /-- Every column contains at least one positive entry. -/
  no_zero_col : ∀ c : Fin q, ∃ r, 0 < mat r c

attribute [nolint defsWithUnderscore] NoZeroColMatrix.q NoZeroColMatrix.mat

/-- Extensionality characterization of `NoZeroColMatrix` avoiding `HEq`. -/
theorem NoZeroColMatrix.ext_iff_val {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A B : NoZeroColMatrix n I K} :
    A = B ↔ ∃ hq : A.q = B.q, ∀ r (c : Fin A.q), A.mat r c = B.mat r (c.cast hq) :=
  ⟨by rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩,
   fun ⟨hq, hm⟩ ↦ by cases A; cases B; dsimp at hq hm; subst hq; congr; ext r c; exact hm r c⟩

private theorem sum_all_entries_eq {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : ∑ r : Row n I, ∑ c : Fin A.q, A.mat r c = n := by
  rw [← compWeight_reducedReadingWord A.mat, A.reading_word,
    DualEquivalence.compWeight_descentSetToComp]

private theorem col_sum_pos {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (c : Fin A.q) : 0 < ∑ r, A.mat r c :=
  let ⟨r, hr⟩ := A.no_zero_col c
  lt_of_lt_of_le hr (single_le_sum (f := fun r ↦ A.mat r c) (fun _ _ ↦ Nat.zero_le _) (mem_univ r))

/-- Any `A : NoZeroColMatrix n I K` has at most `n` columns. -/
theorem NoZeroColMatrix.q_le {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : A.q ≤ n := by
  calc A.q = ∑ _c : Fin A.q, 1 := by simp
    _ ≤ ∑ c : Fin A.q, ∑ r, A.mat r c := sum_le_sum fun c _ ↦ col_sum_pos A c
    _ = ∑ r, ∑ c : Fin A.q, A.mat r c := sum_comm
    _ = n := sum_all_entries_eq A

/-- Any entry of `A : NoZeroColMatrix n I K` is at most `n`. -/
theorem NoZeroColMatrix.mat_le {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (r : Fin (DualEquivalence.descentSetToComp n I).length)
    (c : Fin A.q) : A.mat r c ≤ n :=
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c)).trans
    ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)).trans_eq (sum_all_entries_eq A))

/-- When `0 < n`, every `A : NoZeroColMatrix n I K` has at least one column. -/
theorem NoZeroColMatrix.pos_q_of_pos {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : 0 < A.q := by_contra fun hq ↦ by
  have hsum := sum_all_entries_eq A
  have : IsEmpty (Fin A.q) := (Nat.eq_zero_of_not_pos hq) ▸ Fin.isEmpty; simp at hsum; omega

/-- Decidable equality on `NoZeroColMatrix n I K`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqNoZeroColMatrix {n : ℕ} {I K : Finset (Fin (n - 1))} :
    DecidableEq (NoZeroColMatrix n I K) := fun A B ↦
  if h : A.q = B.q then
    have : Decidable (∀ (r : Fin (DualEquivalence.descentSetToComp n I).length) (c : Fin A.q),
        A.mat r c = B.mat r (c.cast h)) :=
      @Nat.decidableForallFin _ _ fun _ ↦ @Nat.decidableForallFin _ _ fun _ ↦ inferInstance
    decidable_of_iff (∀ r (c : Fin A.q), A.mat r c = B.mat r (c.cast h))
      ⟨fun hm ↦ NoZeroColMatrix.ext_iff_val.mpr ⟨h, hm⟩, fun heq r c ↦ by subst heq; rfl⟩
  else isFalse fun heq ↦ h (congrArg NoZeroColMatrix.q heq)

/-- Finiteness of `NoZeroColMatrix n I K`. -/
@[nolint defsWithUnderscore]
noncomputable instance instFintypeNoZeroColMatrix {n : ℕ} {I K : Finset (Fin (n - 1))} :
    Fintype (NoZeroColMatrix n I K) := by
  let embed : NoZeroColMatrix n I K → Fin (n + 1) ×
      (Fin (DualEquivalence.descentSetToComp n I).length → Fin (n + 1) → Fin (n + 1)) := fun A ↦
    (⟨A.q, Nat.lt_succ_of_le A.q_le⟩, fun r c ↦
      if hc : c.1 < A.q then ⟨A.mat r ⟨c.1, hc⟩, Nat.lt_succ_of_le (A.mat_le r _)⟩ else 0)
  refine Fintype.ofInjective embed fun A B h ↦ ?_
  have hq : A.q = B.q := congrArg (fun p ↦ p.1.1) h
  refine NoZeroColMatrix.ext_iff_val.mpr ⟨hq, fun r c ↦ ?_⟩
  have hfn := congrArg (fun p ↦ (p.2 r ⟨c.1, lt_of_lt_of_le c.isLt (Nat.le_succ_of_le A.q_le)⟩).1)
    h
  dsimp only [embed] at hfn; rwa [dite_eq_left c.isLt, dite_eq_left (hq ▸ c.isLt)] at hfn

/-- The sum `∑ A^\star` of entries in the rightmost column of `A : NoZeroColMatrix n I K`
(`0` if `A.q = 0`). -/
@[nolint defsWithUnderscore]
def NoZeroColMatrix.lastColSum {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : ℕ :=
  if h : 0 < A.q then ∑ r, A.mat r ⟨A.q - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- Evaluation of `A.lastColSum` when `0 < A.q`. -/
theorem NoZeroColMatrix.lastColSum_of_pos {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} (hq : 0 < A.q) :
    A.lastColSum = ∑ r, A.mat r ⟨A.q - 1, Nat.sub_lt hq Nat.zero_lt_one⟩ := by
  rw [NoZeroColMatrix.lastColSum, dite_eq_left hq]

/-- Vanishing of `A.lastColSum` when `A.q = 0`. -/
@[simp]
theorem NoZeroColMatrix.lastColSum_of_zero {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} (hq : A.q = 0) : A.lastColSum = 0 := by
  rw [NoZeroColMatrix.lastColSum, dite_eq_right (by omega)]

/-- If `k ≤ n` and `n - k < A.lastColSum`, then `A.q ≤ k`. -/
theorem NoZeroColMatrix.q_le_of_lt_lastColSum {n k : ℕ} (hkn : k ≤ n)
    {I K : Finset (Fin (n - 1))} {A : NoZeroColMatrix n I K} (hlast : n - k < A.lastColSum) :
    A.q ≤ k := by
  have hq : 0 < A.q := by_contra fun h0 ↦ by
    rw [A.lastColSum_of_zero (Nat.eq_zero_of_not_pos h0)] at hlast; omega
  let cLast : Fin A.q := ⟨A.q - 1, Nat.sub_lt hq Nat.zero_lt_one⟩
  have hsum : (∑ c ∈ Finset.univ.erase cLast, ∑ r, A.mat r c) + A.lastColSum = n := by
    rw [A.lastColSum_of_pos hq, add_comm, add_sum_erase _ (fun c ↦ ∑ r, A.mat r c) (mem_univ cLast)]
    exact sum_comm.trans (sum_all_entries_eq A)
  have hle : A.q - 1 ≤ ∑ c ∈ Finset.univ.erase cLast, ∑ r, A.mat r c := by
    calc A.q - 1 = ∑ _c ∈ Finset.univ.erase cLast, 1 := by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ cLast), card_fin]
      _ ≤ _ := sum_le_sum fun c _ ↦ Nat.succ_le_of_lt (col_sum_pos A c)
  omega

section
variable {n : ℕ} {I K : Finset (Fin (n - 1))}

private theorem rowNonzeroList_reindex {q₁ q₂ : ℕ} (hq : q₁ = q₂) (v : Fin q₂ → ℕ) :
    rowNonzeroList (fun c : Fin q₁ ↦ v (c.cast hq)) = rowNonzeroList v := by subst hq; rfl

private theorem compWeight_eq_sum_map : ∀ l : List ℕ+, NSym.compWeight l = (l.map PNat.val).sum
  | [] => rfl | _ :: t => by simp [NSym.compWeight_cons, compWeight_eq_sum_map t]

private def colCompOfNoZeroCol (A : NoZeroColMatrix n I K) : List ℕ+ :=
  (List.finRange A.q).map fun c ↦ Nat.toPNat (∑ r, A.mat r c) (col_sum_pos A c)

private theorem compWeight_colCompOfNoZeroCol (A : NoZeroColMatrix n I K) :
    NSym.compWeight (colCompOfNoZeroCol A) = n := by
  rw [compWeight_eq_sum_map, colCompOfNoZeroCol, List.map_map]
  simp only [Nat.toPNat, ← Fin.sum_univ_def]; exact sum_comm.trans (sum_all_entries_eq A)

private noncomputable def noZeroColJ (A : NoZeroColMatrix n I K) : Finset (Fin (n - 1)) :=
  (DualEquivalence.descentSetCompEquiv n).symm
    ⟨colCompOfNoZeroCol A, compWeight_colCompOfNoZeroCol A⟩

private theorem descentSetToComp_noZeroColJ (A : NoZeroColMatrix n I K) :
    DualEquivalence.descentSetToComp n (noZeroColJ A) = colCompOfNoZeroCol A :=
  (DualEquivalence.descentSetCompEquiv_apply n _).symm.trans
    (congrArg Subtype.val ((DualEquivalence.descentSetCompEquiv n).apply_symm_apply _))

private noncomputable def noZeroColToPair (A : NoZeroColMatrix n I K) :
    (J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K} :=
  have hcomp := descentSetToComp_noZeroColJ A
  have hlen : (DualEquivalence.descentSetToComp n (noZeroColJ A)).length = A.q := by
    rw [hcomp, colCompOfNoZeroCol, List.length_map, List.length_finRange]
  ⟨noZeroColJ A, ⟨Matrix.of fun r c ↦ A.mat r (c.cast hlen), mem_contingencyMatrices_iff.mpr <|
    isContingencyMatrix_iff.mpr
      ⟨fun r ↦ (Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl).trans (A.row_sum r),
       fun c ↦ by
         have hc : c.1 < A.q := hlen ▸ c.isLt
         have h1 : ((colCompOfNoZeroCol A)[c.1]'(by simp [colCompOfNoZeroCol, hc]) : ℕ) =
             ∑ r, A.mat r ⟨c.1, hc⟩ := by
           simp only [colCompOfNoZeroCol, List.getElem_map, List.getElem_finRange]; rfl
         exact (rfl : ∑ r, Matrix.of (fun r c ↦ A.mat r (c.cast hlen)) r c = _).trans
           (h1.symm.trans (congrArg PNat.val (List.getElem_of_eq hcomp c.isLt)).symm),
       by have hrw : reducedReadingWord (Matrix.of fun r c ↦ A.mat r (c.cast hlen)) =
            reducedReadingWord A.mat := by
            generalize (DualEquivalence.descentSetToComp n (noZeroColJ A)).length = q₁ at hlen
            subst hlen; rfl
          exact hrw.trans A.reading_word⟩⟩⟩

private def pairToNoZeroCol
    (p : (J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K}) :
    NoZeroColMatrix n I K where
  q := (DualEquivalence.descentSetToComp n p.1).length
  mat := p.2.1
  row_sum := (isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp p.2.2)).1
  reading_word := (isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp p.2.2)).2.2
  no_zero_col c := by_contra fun hnone ↦ by
    push Not at hnone
    have hpos : 0 < ∑ r, p.2.1 r c :=
      (isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp p.2.2)).2.1 c ▸
        ((DualEquivalence.descentSetToComp n p.1)[c.1]).pos
    have h0 : ∑ r, p.2.1 r c = 0 := sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hnone r)
    omega

private theorem pairToNoZeroCol_injective :
    Function.Injective (pairToNoZeroCol (n := n) (I := I) (K := K)) := by
  rintro ⟨J₁, ⟨M₁, hM1⟩⟩ ⟨J₂, ⟨M₂, hM2⟩⟩ heq
  have hM1' := isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp hM1)
  have hM2' := isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp hM2)
  obtain ⟨hq, hmat⟩ := NoZeroColMatrix.ext_iff_val.mp heq
  have hJ : J₁ = J₂ := (DualEquivalence.descentSetCompEquiv n).injective <| Subtype.ext <| by
    simp only [DualEquivalence.descentSetCompEquiv_apply]
    exact List.ext_getElem hq fun i hi1 hi2 ↦ PNat.eq <| by
      rw [← hM1'.2.1 ⟨i, hi1⟩, ← hM2'.2.1 ⟨i, hi2⟩]; exact sum_congr rfl fun r _ ↦ hmat r ⟨i, hi1⟩
  subst hJ; obtain rfl : M₁ = M₂ := by ext r c; exact hmat r c
  rfl

private theorem length_noZeroColToPair_fst (A : NoZeroColMatrix n I K) :
    (DualEquivalence.descentSetToComp n (noZeroColToPair A).1).length = A.q := by
  change (DualEquivalence.descentSetToComp n (noZeroColJ A)).length = A.q
  rw [descentSetToComp_noZeroColJ, colCompOfNoZeroCol, List.length_map, List.length_finRange]

end

/-- Canonical bijection between `\bigsqcup_{J \subseteq [n-1]} \mathbb{N}^{I, J}_K` and
`\mathbb{N}^I_K` when `0 < n`. -/
@[nolint defsWithUnderscore]
noncomputable def noZeroColEquiv {n : ℕ} (_hn : 0 < n) (I K : Finset (Fin (n - 1))) :
    ((J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K}) ≃
      NoZeroColMatrix n I K where
  toFun := pairToNoZeroCol
  invFun := noZeroColToPair
  left_inv _ := pairToNoZeroCol_injective <|
    NoZeroColMatrix.ext_iff_val.mpr ⟨length_noZeroColToPair_fst _, fun _ _ ↦ rfl⟩
  right_inv A := NoZeroColMatrix.ext_iff_val.mpr ⟨length_noZeroColToPair_fst A, fun _ _ ↦ rfl⟩

/-- Under `noZeroColEquiv`, `A.q = J.card + 1`. -/
theorem noZeroColEquiv_apply_q {n : ℕ} (hn : 0 < n) (I K : Finset (Fin (n - 1)))
    (p : (J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K}) :
    (noZeroColEquiv hn I K p).q = p.1.card + 1 :=
  length_descentSetToComp hn p.1

/-- Under `noZeroColEquiv`, `A.lastColSum` equals the last part of `comp(J)`. -/
theorem noZeroColEquiv_apply_lastColSum {n : ℕ} (hn : 0 < n) (I K : Finset (Fin (n - 1)))
    (p : (J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K}) :
    (noZeroColEquiv hn I K p).lastColSum =
      ((DualEquivalence.descentSetToComp n p.1).getLast
        (descentSetToComp_ne_nil_of_pos hn p.1) : ℕ) := by
  have hne := descentSetToComp_ne_nil_of_pos hn p.1
  rw [NoZeroColMatrix.lastColSum_of_pos ((noZeroColEquiv hn I K p).pos_q_of_pos hn)]
  change (∑ r, p.2.1 r ⟨(DualEquivalence.descentSetToComp n p.1).length - 1,
      Nat.sub_lt (List.length_pos_of_ne_nil hne) zero_lt_one⟩) = _
  rw [(isContingencyMatrix_iff.mp (mem_contingencyMatrices_iff.mp p.2.2)).2.1 _,
    List.getLast_eq_getElem hne]

/-- For `0 < k ≤ n`, `n - k < A.lastColSum` corresponds to `J ⊆ prefixSet n (k - 1)`. -/
theorem lt_lastColSum_noZeroColEquiv_iff {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) (hkn : k ≤ n)
    (I K : Finset (Fin (n - 1)))
    (p : (J : Finset (Fin (n - 1))) × {M // M ∈ contingencyMatrices n I J K}) :
    n - k < (noZeroColEquiv hn I K p).lastColSum ↔ p.1 ⊆ prefixSet n (k - 1) := by
  rw [noZeroColEquiv_apply_lastColSum hn I K p,
    ← n_sub_lt_getLast_descentSetToComp_iff hn hk0 hkn p.1]
  exact ⟨fun h _ hj ↦ mem_prefixSet_iff.mpr (by have := h _ hj; omega),
    fun h _ hj ↦ by have := mem_prefixSet_iff.mp (h hj); omega⟩

/-- Equation (`equation.sum_A`):
`[\mathbf{B}_K] (\mathbf{V}_{n,k} \mathbf{B}_I) =
\sum_{A \in \mathbb{N}^I_K,\, \Sigma A^\star > n - k} (-1)^{k - \col(A)}`. -/
theorem coeffB_dynkinPiece_mul_basisB_eq_sum_noZeroCol (R : Type*) [CommRing R]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (I K : Finset (Fin (n - 1))) :
    coeffB R n K (dynkinPiece R n (k - 1) * basisB R n I) =
      ∑ A : NoZeroColMatrix n I K with n - k < A.lastColSum, (-1 : R) ^ (k - A.q) := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  have hcardP : (prefixSet n (k - 1)).card = k - 1 := by rw [card_prefixSet]; omega
  rw [dynkinPiece_def, basisD_eq_sum_basisB, sum_mul, map_sum]
  calc ∑ J ∈ (prefixSet n (k - 1)).powerset,
        coeffB R n K (((-1 : R) ^ ((prefixSet n (k - 1)).card - J.card) • basisB R n J) *
          basisB R n I)
      = ∑ J ∈ (prefixSet n (k - 1)).powerset,
          ∑ _M ∈ contingencyMatrices n I J K, (-1 : R) ^ (k - (J.card + 1)) := by
        refine sum_congr rfl fun J hJ ↦ ?_
        have hle : J.card ≤ k - 1 := hcardP ▸ card_le_card (mem_powerset.mp hJ)
        rw [smul_mul_assoc, map_smul, coeffB_basisB_mul_basisB, smul_eq_mul, hcardP,
          sum_const, nsmul_eq_mul, mul_comm, show k - 1 - J.card = k - (J.card + 1) by omega]
    _ = ∑ p ∈ (prefixSet n (k - 1)).powerset.sigma (contingencyMatrices n I · K),
          (-1 : R) ^ (k - (p.1.card + 1)) := sum_sigma' _ _ _
    _ = ∑ A : NoZeroColMatrix n I K with n - k < A.lastColSum, (-1 : R) ^ (k - A.q) :=
        sum_bij (fun p hp ↦ noZeroColEquiv hn I K ⟨p.1, ⟨p.2, (mem_sigma.mp hp).2⟩⟩)
          (fun p hp ↦ mem_filter.mpr ⟨mem_univ _,
            (lt_lastColSum_noZeroColEquiv_iff hn hk0 hkn I K _).mpr
              (mem_powerset.mp (mem_sigma.mp hp).1)⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ hEq ↦ by
            obtain ⟨rfl, hM⟩ := Sigma.ext_iff.mp ((noZeroColEquiv hn I K).injective hEq)
            obtain rfl := congrArg Subtype.val (eq_of_heq hM); rfl)
          (fun A hA ↦ by
            obtain ⟨⟨J, ⟨M, hM⟩⟩, hrec⟩ := (noZeroColEquiv hn I K).surjective A
            exact ⟨⟨J, M⟩, mem_sigma.mpr ⟨mem_powerset.mpr
              ((lt_lastColSum_noZeroColEquiv_iff hn hk0 hkn I K _).mp
                (hrec ▸ (mem_filter.mp hA).2)), hM⟩, hrec⟩)
          fun _ _ ↦ by rw [noZeroColEquiv_apply_q]

end NoZeroColMatrices

/-! ### 2. Sign-Reversing Split/Merge Involution (`L410–445`) -/

section SplitMergeInvolution

section
variable {n : ℕ} {I K : Finset (Fin (n - 1))}

private def posRows (A : NoZeroColMatrix n I K) (c : Fin A.q) : Finset (Row n I) :=
  Finset.univ.filter fun r ↦ 0 < A.mat r c

private def topPosRow (A : NoZeroColMatrix n I K) (c : Fin A.q) : Row n I :=
  (posRows A c).min' (let ⟨r, hr⟩ := A.no_zero_col c; ⟨r, by simp [posRows, hr]⟩)

private theorem mat_topPosRow_pos (A : NoZeroColMatrix n I K) (c : Fin A.q) :
    0 < A.mat (topPosRow A c) c := (mem_filter.mp (min'_mem (posRows A c) _)).2

private theorem topPosRow_le {A : NoZeroColMatrix n I K} {c : Fin A.q} {r : Row n I}
    (hr : 0 < A.mat r c) : topPosRow A c ≤ r :=
  min'_le (posRows A c) r (mem_filter.mpr ⟨mem_univ _, hr⟩)

private theorem topPosRow_eq_of_le {A : NoZeroColMatrix n I K} {c : Fin A.q} {r₀ : Row n I}
    (hpos : 0 < A.mat r₀ c) (hle : ∀ r, 0 < A.mat r c → r₀ ≤ r) : topPosRow A c = r₀ :=
  le_antisymm (topPosRow_le hpos) (hle _ (mat_topPosRow_pos A c))

private theorem eq_topPosRow_of_card_one {A : NoZeroColMatrix n I K} {c : Fin A.q}
    (h1 : (posRows A c).card = 1) {r : Row n I} (hr : 0 < A.mat r c) : r = topPosRow A c := by
  obtain ⟨r₀, hr₀⟩ := card_eq_one.mp h1
  have h1' : r ∈ posRows A c := mem_filter.mpr ⟨mem_univ _, hr⟩
  have h2' : topPosRow A c ∈ posRows A c := min'_mem _ _
  rw [hr₀, mem_singleton] at h1' h2'; exact h1'.trans h2'.symm

private theorem card_posRows_eq_one {A : NoZeroColMatrix n I K} {c : Fin A.q}
    (hc : c.1 + 1 < A.q) (hns : ¬ (c.1 + 1 < A.q ∧ 2 ≤ (posRows A c).card)) :
    (posRows A c).card = 1 := by
  have hle : (posRows A c).card ≤ 1 := Nat.lt_succ_iff.mp (lt_of_not_ge fun h2 ↦ hns ⟨hc, h2⟩)
  have hpos : 0 < (posRows A c).card :=
    card_pos.mpr (let ⟨r, hr⟩ := A.no_zero_col c; ⟨r, by simp [posRows, hr]⟩)
  omega

end

/-- Column `c` of `A` is splittable if it is not the rightmost column and has at least two
positive entries. -/
@[nolint defsWithUnderscore]
def IsSplittable {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (c : Fin A.q) : Prop :=
  c.1 + 1 < A.q ∧ 2 ≤ (Finset.univ.filter fun r ↦ 0 < A.mat r c).card

/-- Definitional characterization of `IsSplittable`. -/
theorem isSplittable_iff {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} {c : Fin A.q} :
    IsSplittable A c ↔
      c.1 + 1 < A.q ∧ 2 ≤ (Finset.univ.filter fun r ↦ 0 < A.mat r c).card :=
  Iff.rfl

/-- Decidability of `IsSplittable`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsSplittable {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (c : Fin A.q) : Decidable (IsSplittable A c) :=
  decidable_of_iff _ isSplittable_iff.symm

/-- Column `c` (paired with `c + 1`) of `A` is mergeable if `c + 1` is not the rightmost column,
column `c` has a unique positive entry (at row `r₀`), and every positive entry of column `c + 1`
lies strictly below `r₀`. -/
@[nolint defsWithUnderscore]
def IsMergeable {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (c : Fin A.q) : Prop :=
  c.1 + 2 < A.q ∧ (Finset.univ.filter fun r ↦ 0 < A.mat r c).card = 1 ∧
    ∀ (hc : c.1 + 1 < A.q) r₀ r₁,
      0 < A.mat r₀ c → 0 < A.mat r₁ ⟨c.1 + 1, hc⟩ → r₀ < r₁

/-- Definitional characterization of `IsMergeable`. -/
theorem isMergeable_iff {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} {c : Fin A.q} :
    IsMergeable A c ↔
      c.1 + 2 < A.q ∧ (Finset.univ.filter fun r ↦ 0 < A.mat r c).card = 1 ∧
        ∀ (hc : c.1 + 1 < A.q) r₀ r₁,
          0 < A.mat r₀ c → 0 < A.mat r₁ ⟨c.1 + 1, hc⟩ → r₀ < r₁ :=
  Iff.rfl

/-- Decidability of `IsMergeable`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsMergeable {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) (c : Fin A.q) : Decidable (IsMergeable A c) :=
  if hc : c.1 + 2 < A.q then
    have hc1 : c.1 + 1 < A.q := Nat.lt_of_succ_lt hc
    have : Decidable (∀ r₀ r₁ : Fin (DualEquivalence.descentSetToComp n I).length,
        0 < A.mat r₀ c → 0 < A.mat r₁ ⟨c.1 + 1, hc1⟩ → r₀ < r₁) :=
      @Nat.decidableForallFin _ _ fun _ ↦ @Nat.decidableForallFin _ _ fun _ ↦ inferInstance
    decidable_of_iff ((Finset.univ.filter fun r ↦ 0 < A.mat r c).card = 1 ∧
        ∀ r₀ r₁, 0 < A.mat r₀ c → 0 < A.mat r₁ ⟨c.1 + 1, hc1⟩ → r₀ < r₁)
      (isMergeable_iff.trans
        ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2 hc1⟩, fun ⟨h1, h2⟩ ↦ ⟨hc, h1, fun _ ↦ h2⟩⟩).symm
  else isFalse fun hm ↦ hc (isMergeable_iff.mp hm).1

/-- A matrix `A : NoZeroColMatrix n I K` is a survivor matrix if it has no splittable column
and no mergeable adjacent pair of columns. -/
@[nolint defsWithUnderscore]
def IsSurvivorMatrix {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : Prop :=
  ∀ c : Fin A.q, ¬ IsSplittable A c ∧ ¬ IsMergeable A c

/-- Definitional characterization of `IsSurvivorMatrix`. -/
theorem isSurvivorMatrix_iff {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} :
    IsSurvivorMatrix A ↔ ∀ c : Fin A.q, ¬ IsSplittable A c ∧ ¬ IsMergeable A c :=
  Iff.rfl

/-- Decidability of `IsSurvivorMatrix`. -/
@[nolint defsWithUnderscore]
instance instDecidableIsSurvivorMatrix {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : Decidable (IsSurvivorMatrix A) :=
  decidable_of_iff (∀ c : Fin A.q, ¬ IsSplittable A c ∧ ¬ IsMergeable A c)
    isSurvivorMatrix_iff.symm

/-- Characterization of survivor matrices: every non-last column `c` has a unique positive entry
at row `r(c)`, and `r` is antitone (`c₁ ≤ c₂ → r(c₂) ≤ r(c₁)`). -/
theorem isSurvivorMatrix_iff_unique_antitone {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} :
    IsSurvivorMatrix A ↔
      ∃ r : Fin A.q → Fin (DualEquivalence.descentSetToComp n I).length,
        (∀ c : Fin A.q, c.1 + 1 < A.q → ∀ r', 0 < A.mat r' c ↔ r' = r c) ∧
        (∀ c₁ c₂ : Fin A.q, c₁.1 + 1 < A.q → c₂.1 + 1 < A.q → c₁ ≤ c₂ → r c₂ ≤ r c₁) := by
  constructor
  · intro hsurv
    refine ⟨topPosRow A, fun c hc r' ↦
      ⟨eq_topPosRow_of_card_one (card_posRows_eq_one hc (hsurv c).1),
        fun h ↦ h ▸ mat_topPosRow_pos A c⟩, fun c₁ c₂ hc₁ hc₂ hle ↦ ?_⟩
    have hstep : ∀ d (_ : c₁.1 + d + 1 < A.q),
        topPosRow A ⟨c₁.1 + d, by omega⟩ ≤ topPosRow A c₁ := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
          intro hcd
          let cm : Fin A.q := ⟨c₁.1 + d, by omega⟩
          let cn : Fin A.q := ⟨c₁.1 + d + 1, by omega⟩
          have h1 := card_posRows_eq_one (by dsimp [cm]; omega) (hsurv cm).1
          have h2 := card_posRows_eq_one (by dsimp [cn]; omega) (hsurv cn).1
          have hnm := (hsurv cm).2; rw [isMergeable_iff, not_and, not_and] at hnm
          have hnot := hnm (by dsimp [cm]; omega) h1; push Not at hnot
          obtain ⟨_, s₀, s₁, hs₀, hs₁, hsle⟩ := hnot
          rw [eq_topPosRow_of_card_one h1 hs₀, eq_topPosRow_of_card_one h2 hs₁] at hsle
          exact hsle.trans (ih (by omega))
    simpa [show (⟨c₁.1 + (c₂.1 - c₁.1), by omega⟩ : Fin A.q) = c₂ from
      Fin.ext (Nat.add_sub_of_le hle)] using hstep (c₂.1 - c₁.1) (by omega)
  · rintro ⟨r, huniq, hanti⟩ c; constructor
    · rintro ⟨hc, hcard⟩
      have hf : posRows A c = {r c} := by ext r'; simp [posRows, huniq c hc r']
      change 2 ≤ (posRows A c).card at hcard; rw [hf, card_singleton] at hcard; omega
    · rintro ⟨hc2, _, hlt⟩
      have hc1 : c.1 + 1 < A.q := Nat.lt_of_succ_lt hc2
      exact absurd (hlt hc1 (r c) (r ⟨c.1 + 1, hc1⟩) ((huniq c hc1 (r c)).mpr rfl)
        ((huniq _ hc2 _).mpr rfl)) (not_lt_of_ge (hanti c ⟨c.1 + 1, hc1⟩ hc1 hc2 (Nat.le_succ _)))

section
variable {n : ℕ} {I K : Finset (Fin (n - 1))}

private abbrev ins0 {q : ℕ} (i : Fin (q + 1)) (v : Fin q → ℕ) : Fin (q + 1) → ℕ :=
  i.insertNth (α := fun _ ↦ ℕ) 0 v

private theorem ins0_apply_same {q : ℕ} (i : Fin (q + 1)) (v : Fin q → ℕ) : ins0 i v i = 0 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℕ) i 0 v

private theorem ins0_apply_succAbove {q : ℕ} (i : Fin (q + 1)) (v : Fin q → ℕ) (j : Fin q) :
    ins0 i v (i.succAbove j) = v j := Fin.insertNth_apply_succAbove (α := fun _ ↦ ℕ) i 0 v j

private theorem rowNonzeroList_cons {q : ℕ} (a : ℕ) (v : Fin q → ℕ) :
    rowNonzeroList (Fin.cons a v) =
      if h : 0 < a then Nat.toPNat a h :: rowNonzeroList v else rowNonzeroList v := by
  rw [rowNonzeroList_def, List.finRange_succ, List.filterMap_cons, Fin.cons_zero]
  split_ifs <;> simp [rowNonzeroList_def, List.filterMap_map]

private theorem rowNonzeroList_insertNth_zero :
    ∀ {q : ℕ} (i : Fin (q + 1)) (v : Fin q → ℕ), rowNonzeroList (ins0 i v) = rowNonzeroList v
  | q, i, v => Fin.cases (by
      rw [rowNonzeroList_def, List.finRange_succ, List.filterMap_cons, ins0_apply_same,
        dite_eq_right (lt_irrefl 0), List.filterMap_map]
      simp only [Function.comp_def, ← Fin.succAbove_zero, ins0_apply_succAbove,
        ← rowNonzeroList_def]) (fun i' ↦ by
      cases q with
      | zero => exact Fin.elim0 i'
      | succ _ =>
          rw [← Fin.cons_self_tail v, ins0, Fin.insertNth_succ_cons, rowNonzeroList_cons,
            rowNonzeroList_cons]
          split_ifs
          · exact congrArg _ (rowNonzeroList_insertNth_zero i' (Fin.tail v))
          · exact rowNonzeroList_insertNth_zero i' (Fin.tail v)) i

private theorem sum_insertNth_zero {q : ℕ} (i : Fin (q + 1)) (v : Fin q → ℕ) :
    ∑ j : Fin (q + 1), ins0 i v j = ∑ j : Fin q, v j := by
  rw [Fin.sum_univ_succAbove _ i, ins0_apply_same, zero_add]
  exact sum_congr rfl fun j _ ↦ ins0_apply_succAbove i v j

private theorem succAbove_castSucc_eq_succ {q : ℕ} {c j : Fin q} (hne : j ≠ c) :
    c.castSucc.succAbove j = c.succ.succAbove j := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
      Fin.succAbove_of_castSucc_lt _ _
        ((Fin.castSucc_lt_castSucc_iff.mpr hlt).trans Fin.castSucc_lt_succ)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
      Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hgt)]

private theorem succAbove_val_eq {q₁ q₂ : ℕ} (hq : q₁ = q₂) {i₁ : Fin (q₁ + 1)}
    {i₂ : Fin (q₂ + 1)} (hi : i₁.1 = i₂.1) {j₁ : Fin q₁} {j₂ : Fin q₂} (hj : j₁.1 = j₂.1) :
    (i₁.succAbove j₁).1 = (i₂.succAbove j₂).1 := by
  subst hq; obtain rfl := Fin.ext hi; obtain rfl := Fin.ext hj; rfl

private theorem ins0_eq_of_val_eq {q₁ q₂ : ℕ} (hq : q₁ = q₂) (i₁ : Fin (q₁ + 1))
    (i₂ : Fin (q₂ + 1)) (hi : i₁.1 = i₂.1) (v₁ : Fin q₁ → ℕ) (v₂ : Fin q₂ → ℕ)
    (hv : ∀ k : Fin q₁, v₁ k = v₂ (k.cast hq)) (k₁ : Fin (q₁ + 1)) (k₂ : Fin (q₂ + 1))
    (hk : k₁.1 = k₂.1) : ins0 i₁ v₁ k₁ = ins0 i₂ v₂ k₂ := by
  subst hq; obtain rfl := Fin.ext hi; obtain rfl := Fin.ext hk; congr 1; ext k; exact hv k

private def splitIdx (A : NoZeroColMatrix n I K) (c : Fin A.q) (r : Row n I) : Fin (A.q + 1) :=
  if r = topPosRow A c then c.succ else c.castSucc

private noncomputable def splitCol (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) : NoZeroColMatrix n I K where
  q := A.q + 1
  mat := Matrix.of fun r j ↦ ins0 (splitIdx A c r) (fun k ↦ A.mat r k) j
  row_sum r := (sum_insertNth_zero _ _).trans (A.row_sum r)
  reading_word := by
    rw [reducedReadingWord_def, ← A.reading_word, reducedReadingWord_def]
    exact congrArg List.flatten <| List.map_congr_left fun r _ ↦ rowNonzeroList_insertNth_zero _ _
  no_zero_col c' := by
    rcases eq_or_ne c' c.castSucc with rfl | hne1
    · refine ⟨topPosRow A c, ?_⟩
      simp only [Matrix.of_apply, splitIdx, ite_true]
      rw [← Fin.succAbove_of_castSucc_lt c.succ c Fin.castSucc_lt_succ, ins0_apply_succAbove]
      exact mat_topPosRow_pos A c
    · rcases eq_or_ne c' c.succ with rfl | hne2
      · obtain ⟨r₁, hr₁mem, hr₁ne⟩ :=
          exists_mem_ne (lt_of_lt_of_le (by decide) hs.2) (topPosRow A c)
        refine ⟨r₁, ?_⟩
        simp only [Matrix.of_apply, splitIdx, ite_eq_right_iff.mpr fun h ↦ absurd h hr₁ne]
        rw [← Fin.succAbove_of_le_castSucc c.castSucc c le_rfl, ins0_apply_succAbove]
        exact (mem_filter.mp hr₁mem).2
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne1
        have hjne : j ≠ c := fun h ↦ hne2 (h ▸ Fin.succAbove_of_le_castSucc c.castSucc c le_rfl)
        obtain ⟨r, hr⟩ := A.no_zero_col j; refine ⟨r, ?_⟩
        simp only [Matrix.of_apply, splitIdx]; split_ifs
        · rwa [succAbove_castSucc_eq_succ hjne, ins0_apply_succAbove]
        · rwa [ins0_apply_succAbove]

private theorem splitCol_mat_c (A : NoZeroColMatrix n I K) (c : Fin A.q) (hs : IsSplittable A c)
    (r : Row n I) (c' : Fin (splitCol A c hs).q) (hc' : c'.1 = c.1) :
    (splitCol A c hs).mat r c' = if r = topPosRow A c then A.mat r c else 0 := by
  have hc'eq : c' = c.castSucc := Fin.ext hc'; subst hc'eq
  simp only [splitCol, Matrix.of_apply, splitIdx]; split_ifs
  · rw [← Fin.succAbove_of_castSucc_lt c.succ c Fin.castSucc_lt_succ, ins0_apply_succAbove]
  · exact ins0_apply_same _ _

private theorem splitCol_mat_succ (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (r : Row n I) (c' : Fin (splitCol A c hs).q) (hc' : c'.1 = c.1 + 1) :
    (splitCol A c hs).mat r c' = if r = topPosRow A c then 0 else A.mat r c := by
  have hc'eq : c' = c.succ := Fin.ext hc'; subst hc'eq
  simp only [splitCol, Matrix.of_apply, splitIdx]; split_ifs
  · exact ins0_apply_same _ _
  · rw [← Fin.succAbove_of_le_castSucc c.castSucc c le_rfl, ins0_apply_succAbove]

private theorem splitCol_mat_succAbove (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (r : Row n I) {j : Fin A.q} (hj : j ≠ c) :
    (splitCol A c hs).mat r (c.castSucc.succAbove j) = A.mat r j := by
  simp only [splitCol, Matrix.of_apply, splitIdx]; split_ifs
  · rw [succAbove_castSucc_eq_succ hj, ins0_apply_succAbove]
  · rw [ins0_apply_succAbove]

private theorem splitCol_mat_eq_of_lt (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (r : Row n I) (j : Fin (splitCol A c hs).q) (hj : j.1 < c.1) :
    (splitCol A c hs).mat r j = A.mat r ⟨j.1, by omega⟩ := by
  let jA : Fin A.q := ⟨j.1, by omega⟩
  rw [← splitCol_mat_succAbove A c hs r (Fin.ne_of_lt hj)]
  congr 1; exact Fin.ext (by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hj)]; rfl)

private theorem splitCol_lastColSum (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) : (splitCol A c hs).lastColSum = A.lastColSum := by
  have hq : 0 < A.q := by have := hs.1; omega
  rw [NoZeroColMatrix.lastColSum_of_pos (Nat.succ_pos A.q), NoZeroColMatrix.lastColSum_of_pos hq]
  let cLast : Fin A.q := ⟨A.q - 1, Nat.sub_lt hq Nat.zero_lt_one⟩
  have hcLast : c < cLast := by change c.1 < A.q - 1; have := hs.1; omega
  refine sum_congr rfl fun r _ ↦ ?_
  rw [show (⟨(splitCol A c hs).q - 1, Nat.sub_lt (Nat.succ_pos A.q) zero_lt_one⟩ :
      Fin (splitCol A c hs).q) = c.castSucc.succAbove cLast from Fin.ext (by
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hcLast.le)]
    change (A.q + 1) - 1 = (A.q - 1) + 1; omega)]
  exact splitCol_mat_succAbove A c hs r hcLast.ne'

private theorem splitCol_isMergeable (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (c' : Fin (splitCol A c hs).q) (hc' : c'.1 = c.1) :
    IsMergeable (splitCol A c hs) c' := by
  let r₀ := topPosRow A c
  have hfilt : (Finset.univ.filter fun r ↦ 0 < (splitCol A c hs).mat r c') = {r₀} := by
    ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, splitCol_mat_c A c hs r c' hc']
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ h ▸ mat_topPosRow_pos A c⟩
    · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h0 ↦ absurd h0 h⟩
  refine ⟨by change c'.1 + 2 < A.q + 1; have := hs.1; omega, by rw [hfilt, card_singleton],
    fun hc1 s₀ s₁ hs₀ hs₁ ↦ ?_⟩
  have hs0 : s₀ = r₀ := mem_singleton.mp (by rw [← hfilt, mem_filter]; exact ⟨mem_univ _, hs₀⟩)
  subst hs0; rw [splitCol_mat_succ A c hs s₁ _ (by dsimp; omega)] at hs₁
  split_ifs at hs₁ with hsr
  · exact absurd hs₁ (lt_irrefl 0)
  · exact lt_of_le_of_ne (topPosRow_le hs₁) (Ne.symm hsr)

private theorem splitCol_topPosRow (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (c' : Fin (splitCol A c hs).q) (hc' : c'.1 = c.1) :
    topPosRow (splitCol A c hs) c' = topPosRow A c :=
  topPosRow_eq_of_le
    (by simp only [splitCol_mat_c A c hs _ c' hc', ite_true]; exact mat_topPosRow_pos A c)
    fun r hr ↦ by
      rw [splitCol_mat_c A c hs r c' hc'] at hr; split_ifs at hr with h
      · exact h ▸ le_rfl
      · exact absurd hr (lt_irrefl 0)

private def mergeIdx (A : NoZeroColMatrix n I K) (c : Fin A.q) (hm : IsMergeable A c)
    (r : Row n I) : Fin ((A.q - 1) + 1) :=
  let c₀ : Fin (A.q - 1) := ⟨c.1, by have := hm.1; omega⟩
  if r = topPosRow A c then c₀.succ else c₀.castSucc

private def mergeRow (A : NoZeroColMatrix n I K) (c : Fin A.q) (hm : IsMergeable A c)
    (r : Row n I) : Fin (A.q - 1) → ℕ :=
  (mergeIdx A c hm r).removeNth fun j ↦
    A.mat r (j.cast (Nat.sub_add_cancel (by have := hm.1; omega)))

private theorem ins0_mergeRow (A : NoZeroColMatrix n I K) (c : Fin A.q) (hm : IsMergeable A c)
    (r : Row n I) :
    ins0 (mergeIdx A c hm r) (mergeRow A c hm r) =
      fun j : Fin ((A.q - 1) + 1) ↦
        A.mat r (j.cast (Nat.sub_add_cancel (by have := hm.1; omega))) := by
  have h0 : A.mat r ((mergeIdx A c hm r).cast (Nat.sub_add_cancel (by have := hm.1; omega))) =
      0 := by
    simp only [mergeIdx]; split_ifs with hr
    · subst hr; exact by_contra fun hnz ↦ lt_irrefl _ (hm.2.2 _ (topPosRow A c) (topPosRow A c)
        (mat_topPosRow_pos A c) (Nat.pos_of_ne_zero hnz))
    · exact by_contra fun hnz ↦ hr (eq_topPosRow_of_card_one hm.2.1 (Nat.pos_of_ne_zero hnz))
  rw [mergeRow, ins0, Fin.insertNth_removeNth]
  exact Function.update_eq_iff.mpr ⟨h0.symm, fun _ _ ↦ rfl⟩

private noncomputable def mergeCol (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) : NoZeroColMatrix n I K where
  q := A.q - 1
  mat := Matrix.of fun r j ↦ mergeRow A c hm r j
  row_sum r := by
    have hq : (A.q - 1) + 1 = A.q := Nat.sub_add_cancel (by have := hm.1; omega)
    change (∑ j, mergeRow A c hm r j) = _
    rw [← sum_insertNth_zero (mergeIdx A c hm r), ins0_mergeRow A c hm r]
    exact (Fintype.sum_equiv (finCongr hq) (fun j ↦ A.mat r (j.cast hq))
      (A.mat r) fun _ ↦ rfl).trans (A.row_sum r)
  reading_word := by
    rw [reducedReadingWord_def, ← A.reading_word, reducedReadingWord_def]
    exact congrArg List.flatten <| List.map_congr_left fun r _ ↦ by
      change rowNonzeroList (mergeRow A c hm r) = rowNonzeroList (A.mat r)
      rw [← rowNonzeroList_insertNth_zero (mergeIdx A c hm r), ins0_mergeRow A c hm r]
      exact rowNonzeroList_reindex _ (A.mat r)
  no_zero_col j := by
    have hq : (A.q - 1) + 1 = A.q := Nat.sub_add_cancel (by have := hm.1; omega)
    let c₀ : Fin (A.q - 1) := ⟨c.1, by have := hm.1; omega⟩
    rcases eq_or_ne j c₀ with rfl | hjne
    · refine ⟨topPosRow A c, ?_⟩
      change 0 < mergeRow A c hm (topPosRow A c) c₀
      simp only [mergeRow, mergeIdx, ite_true, Fin.removeNth]
      rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]; exact mat_topPosRow_pos A c
    · obtain ⟨r, hr⟩ := A.no_zero_col ((c₀.castSucc.succAbove j).cast hq)
      refine ⟨r, ?_⟩
      change 0 < mergeRow A c hm r j; simp only [mergeRow, mergeIdx, Fin.removeNth]; split_ifs
      · rwa [← succAbove_castSucc_eq_succ hjne]
      · exact hr

private theorem mergeCol_mat_c (A : NoZeroColMatrix n I K) (c : Fin A.q) (hm : IsMergeable A c)
    (r : Row n I) (c' : Fin (mergeCol A c hm).q) (hc' : c'.1 = c.1) :
    (mergeCol A c hm).mat r c' =
      if r = topPosRow A c then A.mat r c else A.mat r ⟨c.1 + 1, Nat.lt_of_succ_lt hm.1⟩ := by
  let c₀ : Fin (A.q - 1) := ⟨c.1, by have := hm.1; omega⟩
  change mergeRow A c hm r ⟨c'.1, c'.isLt⟩ = _
  rw [show (⟨c'.1, c'.isLt⟩ : Fin (A.q - 1)) = c₀ from Fin.ext hc']
  simp only [mergeRow, mergeIdx, Fin.removeNth]; split_ifs
  · rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl

private theorem mergeCol_mat_ne (A : NoZeroColMatrix n I K) (c : Fin A.q) (hm : IsMergeable A c)
    (r : Row n I) (j : Fin (A.q - 1)) (hj : j.1 ≠ c.1) :
    mergeRow A c hm r j = A.mat r
      ((Fin.castSucc (⟨c.1, by have := hm.1; omega⟩ : Fin (A.q - 1))).succAbove j |>.cast
        (Nat.sub_add_cancel (by have := hm.1; omega))) := by
  have hjne : j ≠ ⟨c.1, by have := hm.1; omega⟩ := fun h ↦ hj (congrArg Fin.val h)
  simp only [mergeRow, mergeIdx, Fin.removeNth]; split_ifs
  · rw [← succAbove_castSucc_eq_succ hjne]
  · rfl

private theorem mergeCol_mat_eq_of_lt (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) (r : Row n I) (j : Fin (mergeCol A c hm).q) (hj : j.1 < c.1) :
    (mergeCol A c hm).mat r j = A.mat r ⟨j.1, by have := hm.1; omega⟩ := by
  let c₀ : Fin (A.q - 1) := ⟨c.1, by have := hm.1; omega⟩
  let j' : Fin (A.q - 1) := ⟨j.1, j.isLt⟩
  change mergeRow A c hm r j' = _
  rw [mergeCol_mat_ne A c hm r j' (Nat.ne_of_lt hj), Fin.succAbove_of_castSucc_lt _ _
    (Fin.castSucc_lt_castSucc_iff.mpr (show j' < c₀ from hj))]; rfl

private theorem mergeCol_lastColSum (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) : (mergeCol A c hm).lastColSum = A.lastColSum := by
  have hqA : 0 < A.q := by have := hm.1; omega
  have hqB : 0 < (mergeCol A c hm).q := by change 0 < A.q - 1; have := hm.1; omega
  rw [NoZeroColMatrix.lastColSum_of_pos hqB, NoZeroColMatrix.lastColSum_of_pos hqA]
  let c₀ : Fin (A.q - 1) := ⟨c.1, by have := hm.1; omega⟩
  let cLast : Fin (A.q - 1) := ⟨A.q - 2, by change 0 < A.q - 1 at hqB; omega⟩
  have hcLast : c₀ < cLast := by change c.1 < A.q - 2; have := hm.1; omega
  refine sum_congr rfl fun r _ ↦ ?_
  change mergeRow A c hm r cLast = _
  rw [mergeCol_mat_ne A c hm r cLast (Fin.val_ne_iff.mpr hcLast.ne'),
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hcLast.le)]
  congr 1; ext; change A.q - 2 + 1 = A.q - 1; omega

private theorem mergeCol_isSplittable (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) (c' : Fin (mergeCol A c hm).q) (hc' : c'.1 = c.1) :
    IsSplittable (mergeCol A c hm) c' := by
  have hc1 : c.1 + 1 < A.q := Nat.lt_of_succ_lt hm.1
  obtain ⟨r₁, hr₁⟩ := A.no_zero_col ⟨c.1 + 1, hc1⟩
  have hlt : topPosRow A c < r₁ := hm.2.2 hc1 (topPosRow A c) r₁ (mat_topPosRow_pos A c) hr₁
  have hr0 : 0 < (mergeCol A c hm).mat (topPosRow A c) c' := by
    simp only [mergeCol_mat_c A c hm _ c' hc', ite_true]; exact mat_topPosRow_pos A c
  have hr1B : 0 < (mergeCol A c hm).mat r₁ c' := by
    rw [mergeCol_mat_c A c hm _ c' hc', ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne']; exact hr₁
  have hsub : ({topPosRow A c, r₁} : Finset _) ⊆
      Finset.univ.filter fun r ↦ 0 < (mergeCol A c hm).mat r c' := fun r hr ↦ by
    rcases mem_insert.mp hr with rfl | hr <;> [simp [hr0]; (rw [mem_singleton.mp hr]; simp [hr1B])]
  exact ⟨by change c'.1 + 1 < A.q - 1; have := hm.1; omega,
    by simpa [card_pair hlt.ne] using card_le_card hsub⟩

private theorem mergeCol_topPosRow (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) (c' : Fin (mergeCol A c hm).q) (hc' : c'.1 = c.1) :
    topPosRow (mergeCol A c hm) c' = topPosRow A c :=
  topPosRow_eq_of_le
    (by simp only [mergeCol_mat_c A c hm _ c' hc', ite_true]; exact mat_topPosRow_pos A c)
    fun r hr ↦ by
      rw [mergeCol_mat_c A c hm r c' hc'] at hr; split_ifs at hr with h
      · exact h ▸ le_rfl
      · exact (hm.2.2 (by have := hm.1; omega) (topPosRow A c) r (mat_topPosRow_pos A c) hr).le

private theorem mergeCol_splitCol (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hs : IsSplittable A c) (c' : Fin (splitCol A c hs).q) (hc' : c'.1 = c.1)
    (hm : IsMergeable (splitCol A c hs) c') : mergeCol (splitCol A c hs) c' hm = A := by
  refine NoZeroColMatrix.ext_iff_val.mpr ⟨rfl, fun r j ↦ ?_⟩
  have hidx : (mergeIdx (splitCol A c hs) c' hm r).1 = (splitIdx A c r).1 := by
    simp only [mergeIdx, splitIdx, splitCol_topPosRow A c hs c' hc']; split_ifs <;> simp [hc']
  let j' : Fin ((splitCol A c hs).q - 1) := ⟨j.1, j.isLt⟩
  change (splitCol A c hs).mat r (((mergeIdx (splitCol A c hs) c' hm r).succAbove j').cast _) = _
  rw [show (((mergeIdx (splitCol A c hs) c' hm r).succAbove j').cast
      (Nat.sub_add_cancel (by have := hm.1; omega)) : Fin (splitCol A c hs).q) =
      (splitIdx A c r).succAbove j from Fin.ext (succAbove_val_eq rfl hidx rfl)]
  exact ins0_apply_succAbove (splitIdx A c r) (fun k ↦ A.mat r k) j

private theorem splitCol_mergeCol (A : NoZeroColMatrix n I K) (c : Fin A.q)
    (hm : IsMergeable A c) (c' : Fin (mergeCol A c hm).q) (hc' : c'.1 = c.1)
    (hs : IsSplittable (mergeCol A c hm) c') : splitCol (mergeCol A c hm) c' hs = A := by
  have hq : (A.q - 1) + 1 = A.q := Nat.sub_add_cancel (by have := hm.1; omega)
  refine NoZeroColMatrix.ext_iff_val.mpr ⟨hq, fun r j ↦ ?_⟩
  have hidx : (splitIdx (mergeCol A c hm) c' r).1 = (mergeIdx A c hm r).1 := by
    simp only [splitIdx, mergeIdx, mergeCol_topPosRow A c hm c' hc']; split_ifs <;> simp [hc']
  let j' : Fin ((A.q - 1) + 1) := ⟨j.1, j.isLt⟩
  exact (ins0_eq_of_val_eq (rfl : (mergeCol A c hm).q = A.q - 1) _ _ hidx
      (fun k ↦ (mergeCol A c hm).mat r k) (mergeRow A c hm r) (fun _ ↦ rfl) j j' rfl).trans
    ((congrFun (ins0_mergeRow A c hm r) j').trans (congrArg (A.mat r) (Fin.ext rfl)))

private def activeCols (A : NoZeroColMatrix n I K) : Finset (Fin A.q) :=
  Finset.univ.filter fun c ↦ IsSplittable A c ∨ IsMergeable A c

private theorem mem_activeCols (A : NoZeroColMatrix n I K) (c : Fin A.q) :
    c ∈ activeCols A ↔ IsSplittable A c ∨ IsMergeable A c := by simp [activeCols]

private theorem activeCols_nonempty_iff (A : NoZeroColMatrix n I K) :
    (activeCols A).Nonempty ↔ ¬ IsSurvivorMatrix A := by
  simp only [activeCols, Finset.Nonempty, mem_filter, mem_univ, true_and, IsSurvivorMatrix]
  push Not; simp [or_iff_not_imp_left]

private theorem activeCols_min'_eq (A B : NoZeroColMatrix n I K) (c : Fin A.q) (cB : Fin B.q)
    (hc_eq : cB.1 = c.1) (hcA : c.1 + 1 < A.q) (hcB : cB.1 + 1 < B.q)
    (hmin : ∀ j : Fin A.q, j < c → j ∉ activeCols A) (hcB_mem : cB ∈ activeCols B)
    (hcol_lt : ∀ r (j : Fin B.q) (hj : j.1 < c.1), B.mat r j = A.mat r ⟨j.1, by omega⟩)
    (hbridge : ∀ r₁, 0 < A.mat r₁ c → ∃ r₂, 0 < B.mat r₂ cB ∧ r₂ ≤ r₁) :
    (activeCols B).min' ⟨cB, hcB_mem⟩ = cB := by
  refine le_antisymm (min'_le _ _ hcB_mem) (by_contra fun hlt ↦ ?_)
  let j := (activeCols B).min' ⟨cB, hcB_mem⟩
  have hjc : j.1 < c.1 := hc_eq ▸ (lt_of_not_ge hlt)
  let jA : Fin A.q := ⟨j.1, by omega⟩
  have hnotA := hmin jA hjc; rw [mem_activeCols, not_or] at hnotA
  have hcol : ∀ r, B.mat r j = A.mat r jA := fun r ↦ hcol_lt r j hjc
  rcases (mem_activeCols B j).mp (min'_mem _ ⟨cB, hcB_mem⟩) with hsB | hmB
  · exact hnotA.1 ⟨by change j.1 + 1 < A.q; omega, by simpa only [hcol] using hsB.2⟩
  · refine hnotA.2 ⟨by change j.1 + 2 < A.q; omega, by simpa only [hcol] using hmB.2.1,
      fun hc1 s₀ s₁ hs₀ hs₁ ↦ ?_⟩
    have hs₀B : 0 < B.mat s₀ j := (hcol s₀).symm ▸ hs₀
    by_cases hlt1 : j.1 + 1 < c.1
    · exact hmB.2.2 (by omega) s₀ s₁ hs₀B (hcol_lt s₁ ⟨j.1 + 1, by omega⟩ hlt1 ▸ hs₁)
    · have heq : j.1 + 1 = c.1 := by omega
      rw [show (⟨jA.1 + 1, hc1⟩ : Fin A.q) = c from Fin.ext heq] at hs₁
      obtain ⟨r₂, hr₂pos, hr₂le⟩ := hbridge s₁ hs₁
      have hcb_eq : (⟨j.1 + 1, by omega⟩ : Fin B.q) = cB := Fin.ext (heq.trans hc_eq.symm)
      exact lt_of_lt_of_le (hmB.2.2 (by omega) s₀ r₂ hs₀B (hcb_eq.symm ▸ hr₂pos)) hr₂le

end

/-- The sign-reversing split/merge involution on `NoZeroColMatrix n I K`: picks the leftmost
splittable or mergeable column and splits or merges it, fixing survivor matrices. -/
@[nolint defsWithUnderscore]
noncomputable def survivorFlip {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : NoZeroColMatrix n I K :=
  if h : (activeCols A).Nonempty then
    let c := (activeCols A).min' h
    if hs : IsSplittable A c then splitCol A c hs
    else mergeCol A c (((mem_activeCols A c).mp (min'_mem (activeCols A) h)).resolve_left hs)
  else A

/-- `survivorFlip` is an involution. -/
theorem survivorFlip_involutive {n : ℕ} {I K : Finset (Fin (n - 1))} :
    Function.Involutive (survivorFlip (n := n) (I := I) (K := K)) := by
  intro A; by_cases hA : (activeCols A).Nonempty
  · let c := (activeCols A).min' hA
    have hminA : ∀ j : Fin A.q, j < c → j ∉ activeCols A := fun j hj hm ↦
      not_lt_of_ge (min'_le (activeCols A) j hm) hj
    by_cases hs : IsSplittable A c
    · have hflA : survivorFlip A = splitCol A c hs := by
        rw [survivorFlip, dite_eq_left hA, dite_eq_left hs]
      let B := splitCol A c hs; let cB : Fin B.q := c.castSucc.cast rfl
      have hmB : IsMergeable B cB := splitCol_isMergeable A c hs cB rfl
      have hB_mem : cB ∈ activeCols B := (mem_activeCols B cB).mpr (Or.inr hmB)
      have hcB : (activeCols B).min' ⟨cB, hB_mem⟩ = cB :=
        activeCols_min'_eq A B c cB rfl hs.1 (by change c.1 + 1 < A.q + 1; omega) hminA hB_mem
          (fun r j hj ↦ splitCol_mat_eq_of_lt A c hs r j hj) fun _ _ ↦ ⟨topPosRow A c,
            by dsimp only [B]; simp only [splitCol_mat_c A c hs _ cB rfl, ite_true]
               exact mat_topPosRow_pos A c, topPosRow_le ‹_›⟩
      have hnsB : ¬ IsSplittable B ((activeCols B).min' ⟨cB, hB_mem⟩) := by
        rw [hcB]; rintro ⟨_, h2⟩; have h1 := hmB.2.1; omega
      rw [hflA, survivorFlip, dite_eq_left ⟨cB, hB_mem⟩, dite_eq_right hnsB]
      exact (by congr 1 : mergeCol B _ _ = mergeCol B cB hmB).trans
        (mergeCol_splitCol A c hs cB rfl _)
    · have hm : IsMergeable A c :=
        ((mem_activeCols A c).mp (min'_mem (activeCols A) hA)).resolve_left hs
      have hflA : survivorFlip A = mergeCol A c hm := by
        rw [survivorFlip, dite_eq_left hA, dite_eq_right hs]
      let B := mergeCol A c hm
      let cB : Fin B.q := (⟨c.1, by have := hm.1; omega⟩ : Fin (A.q - 1)).cast rfl
      have hsB : IsSplittable B cB := mergeCol_isSplittable A c hm cB rfl
      have hB_mem : cB ∈ activeCols B := (mem_activeCols B cB).mpr (Or.inl hsB)
      have hcB : (activeCols B).min' ⟨cB, hB_mem⟩ = cB :=
        activeCols_min'_eq A B c cB rfl (Nat.lt_of_succ_lt hm.1)
          (by change c.1 + 1 < A.q - 1; have := hm.1; omega) hminA hB_mem
          (fun r j hj ↦ mergeCol_mat_eq_of_lt A c hm r j hj) fun r₁ hr₁ ↦ ⟨r₁, by
            rw [eq_topPosRow_of_card_one hm.2.1 hr₁]
            dsimp only [B]; simp only [mergeCol_mat_c A c hm _ cB rfl, ite_true]
            exact mat_topPosRow_pos A c, le_rfl⟩
      have hsB_min : IsSplittable B ((activeCols B).min' ⟨cB, hB_mem⟩) := hcB.symm ▸ hsB
      rw [hflA, survivorFlip, dite_eq_left ⟨cB, hB_mem⟩, dite_eq_left hsB_min]
      exact (by congr 1 : splitCol B _ _ = splitCol B cB hsB).trans
        (splitCol_mergeCol A c hm cB rfl _)
  · rw [show survivorFlip A = A from by rw [survivorFlip, dite_eq_right hA],
      survivorFlip, dite_eq_right hA]

/-- `survivorFlip` preserves the last column sum. -/
theorem survivorFlip_lastColSum {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : (survivorFlip A).lastColSum = A.lastColSum := by
  by_cases hA : (activeCols A).Nonempty
  · by_cases hs : IsSplittable A ((activeCols A).min' hA)
    · rw [survivorFlip, dite_eq_left hA, dite_eq_left hs, splitCol_lastColSum]
    · rw [survivorFlip, dite_eq_left hA, dite_eq_right hs, mergeCol_lastColSum]
  · rw [survivorFlip, dite_eq_right hA]

/-- On a non-survivor matrix, `survivorFlip` changes the column count by `± 1`. -/
theorem survivorFlip_q_parity {n : ℕ} {I K : Finset (Fin (n - 1))}
    {A : NoZeroColMatrix n I K} (h : ¬ IsSurvivorMatrix A) :
    (survivorFlip A).q = A.q + 1 ∨ A.q = (survivorFlip A).q + 1 := by
  have hA : (activeCols A).Nonempty := (activeCols_nonempty_iff A).mpr h
  by_cases hs : IsSplittable A ((activeCols A).min' hA)
  · left; rw [survivorFlip, dite_eq_left hA, dite_eq_left hs]; rfl
  · right; have hm := ((mem_activeCols A _).mp (min'_mem (activeCols A) hA)).resolve_left hs
    rw [survivorFlip, dite_eq_left hA, dite_eq_right hs]
    change A.q = A.q - 1 + 1; have := hm.1; omega

/-- `survivorFlip` fixes `A` if and only if `A` is a survivor matrix. -/
theorem survivorFlip_eq_self_iff {n : ℕ} {I K : Finset (Fin (n - 1))}
    (A : NoZeroColMatrix n I K) : survivorFlip A = A ↔ IsSurvivorMatrix A :=
  ⟨fun heq ↦ by_contra fun hns ↦ by
    rcases survivorFlip_q_parity hns with h1 | h2 <;>
      have hq := congrArg NoZeroColMatrix.q heq <;> omega,
   fun hsurv ↦ by
    rw [survivorFlip, dite_eq_right (by rw [activeCols_nonempty_iff]; exact not_not.mpr hsurv)]⟩

/-- Sign reversal under `survivorFlip` for non-survivors with `n - k < A.lastColSum`. -/
theorem neg_one_pow_survivorFlip (R : Type*) [Ring R] {n k : ℕ} (hkn : k ≤ n)
    {I K : Finset (Fin (n - 1))} {A : NoZeroColMatrix n I K}
    (hlast : n - k < A.lastColSum) (hns : ¬ IsSurvivorMatrix A) :
    (-1 : R) ^ (k - (survivorFlip A).q) = - (-1 : R) ^ (k - A.q) := by
  have hqA : A.q ≤ k := A.q_le_of_lt_lastColSum hkn hlast
  have hqB : (survivorFlip A).q ≤ k :=
    (survivorFlip A).q_le_of_lt_lastColSum hkn ((survivorFlip_lastColSum A).symm ▸ hlast)
  rcases survivorFlip_q_parity hns with h1 | h2
  · rw [h1, show k - A.q = (k - (A.q + 1)) + 1 by omega, pow_succ', neg_one_mul, neg_neg]
  · rw [h2, show k - (survivorFlip A).q = (k - ((survivorFlip A).q + 1)) + 1 by omega,
      pow_succ', neg_one_mul]

end SplitMergeInvolution

/-! ### 3. Survivor Bijection and Reduced Sum Formula (`L445–488`) -/

section SurvivorBijection

section
variable {n : ℕ} {I K : Finset (Fin (n - 1))}

private theorem length_subsetSplit (hIK : I ⊆ K) :
    (subsetSplit n K I).length = (DualEquivalence.descentSetToComp n I).length := by
  rw [subsetSplit_of_subset hIK,
    compSplit_length ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]

private theorem length_subsetSplitRight_eq (hIK : I ⊆ K) :
    (subsetSplitRight n K I).length = (DualEquivalence.descentSetToComp n I).length := by
  rw [subsetSplitRight_of_subset hIK,
    length_compSplitRight ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]

private def toIdx (hIK : I ⊆ K) (r : Row n I) : Fin (subsetSplitRight n K I).length :=
  r.cast (length_subsetSplitRight_eq hIK).symm

private def rowList (hIK : I ⊆ K) (r : Row n I) : List ℕ+ :=
  (subsetSplit n K I)[r.1]'(by rw [length_subsetSplit hIK]; exact r.2)

private def lastVal (hIK : I ⊆ K) (r : Row n I) : ℕ :=
  ((subsetSplitRight n K I)[r.1]'(by rw [length_subsetSplitRight_eq hIK]; exact r.2) : ℕ)

private theorem rowList_ne_nil (hIK : I ⊆ K) (r : Row n I) : rowList hIK r ≠ [] := by
  rw [rowList, List.getElem_of_eq (subsetSplit_of_subset hIK) _]
  exact compSplit_getElem_ne_nil ((subset_iff_coarsens_descentSetToComp K I).mp hIK)
    (by rw [compSplit_length ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]; exact r.2)

private theorem rowList_getLast (hIK : I ⊆ K) (r : Row n I) :
    ((rowList hIK r).getLast (rowList_ne_nil hIK r) : ℕ) = lastVal hIK r := by
  let hRef := (subset_iff_coarsens_descentSetToComp K I).mp hIK
  exact congrArg PNat.val <| (List.getLast_congr (rowList_ne_nil hIK r) _
    (List.getElem_of_eq (subsetSplit_of_subset hIK) _)).trans
    ((compSplitRight_getElem hRef r.1 (by rw [length_compSplitRight hRef]; exact r.2)
      (by rw [compSplit_length hRef]; exact r.2)).symm.trans
      (List.getElem_of_eq (subsetSplitRight_of_subset hIK).symm _))

private theorem rowList_compWeight (hIK : I ⊆ K) (r : Row n I) :
    NSym.compWeight (rowList hIK r) = ((DualEquivalence.descentSetToComp n I)[r.1] : ℕ) := by
  rw [rowList, List.getElem_of_eq (subsetSplit_of_subset hIK) _]
  exact compSplit_getElem_compWeight ((subset_iff_coarsens_descentSetToComp K I).mp hIK)
    (by rw [compSplit_length ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]; exact r.2) r.2

private theorem map_rowList_eq_subsetSplit (hIK : I ⊆ K) :
    (List.finRange (DualEquivalence.descentSetToComp n I).length).map (rowList hIK) =
      subsetSplit n K I :=
  List.ext_getElem (by rw [List.length_map, List.length_finRange, length_subsetSplit hIK])
    fun _ _ _ ↦ by simp [rowList]

private theorem sum_rowList_length (hn : 0 < n) (hIK : I ⊆ K) :
    ∑ r : Row n I, (rowList hIK r).length = K.card + 1 := by
  rw [Fin.sum_univ_def]
  change ((List.finRange _).map (List.length ∘ rowList hIK)).sum = _
  rw [← List.map_map, map_rowList_eq_subsetSplit hIK, ← List.length_flatten,
    subsetSplit_of_subset hIK,
    compSplit_flatten ((subset_iff_coarsens_descentSetToComp K I).mp hIK),
    length_descentSetToComp hn K]

private theorem noZeroCol_rowNonzeroList (hIK : I ⊆ K) (A : NoZeroColMatrix n I K) (r : Row n I) :
    rowNonzeroList (A.mat r) = rowList hIK r :=
  (rowNonzeroList_reindex _ (A.mat r)).symm.trans
    ((row_nonzero_eq_subsetSplit (noZeroColToPair A).2.2 r).trans (List.getElem_of_eq rfl _))

private theorem rowNonzeroList_snoc {q : ℕ} (v : Fin (q + 1) → ℕ) :
    rowNonzeroList v = rowNonzeroList (fun j : Fin q ↦ v j.castSucc) ++
      (if h : 0 < v (Fin.last q) then [Nat.toPNat (v (Fin.last q)) h] else []) := by
  rw [rowNonzeroList_def, List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  simp only [Function.comp_def, ← rowNonzeroList_def, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

private theorem card_filter_pos_eq_length_rowNonzeroList :
    ∀ {q : ℕ} (v : Fin q → ℕ),
      (Finset.univ.filter fun j : Fin q ↦ 0 < v j).card = (rowNonzeroList v).length
  | 0, _ => by simp [rowNonzeroList_def]
  | _ + 1, v => by
      rw [Fin.card_filter_univ_succ, ← Fin.cons_self_tail v, rowNonzeroList_cons, Fin.cons_zero]
      split_ifs <;>
        simpa [Fin.cons_succ] using card_filter_pos_eq_length_rowNonzeroList (Fin.tail v)

private def off {p : ℕ} (cnt : Fin p → ℕ) (r : Fin p) : ℕ := ∑ r' : Fin p with r < r', cnt r'

private theorem off_zero_add {p : ℕ} (hp : 0 < p) (cnt : Fin p → ℕ) :
    off cnt ⟨0, hp⟩ + cnt ⟨0, hp⟩ = ∑ r : Fin p, cnt r := by
  have hfilt : (Finset.univ.filter fun r' : Fin p ↦ ⟨0, hp⟩ < r') = Finset.univ.erase ⟨0, hp⟩ := by
    ext r'; simp [Fin.lt_def, Fin.ext_iff, Nat.pos_iff_ne_zero]
  rw [off, hfilt, add_comm, add_sum_erase _ cnt (mem_univ _)]

private theorem off_pred {p : ℕ} (cnt : Fin p → ℕ) {r : Fin p} (hr : 0 < r.1) :
    off cnt ⟨r.1 - 1, by omega⟩ = off cnt r + cnt r := by
  have hfilt : (Finset.univ.filter fun s : Fin p ↦ ⟨r.1 - 1, by omega⟩ < s) =
      insert r (Finset.univ.filter fun s : Fin p ↦ r < s) := by
    ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  rw [off, off, hfilt, sum_insert (by simp), add_comm]

private theorem off_add_le_off {p : ℕ} (cnt : Fin p → ℕ) {r₁ r₂ : Fin p} (h : r₁ < r₂) :
    off cnt r₂ + cnt r₂ ≤ off cnt r₁ := by
  rw [off, off, add_comm, ← sum_insert (by simp : r₂ ∉ _)]
  exact sum_le_sum_of_subset fun s hs ↦ by
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hs ⊢; exact hs.elim (· ▸ h) h.trans

private theorem off_add_le_tot {p : ℕ} (cnt : Fin p → ℕ) (r : Fin p) :
    off cnt r + cnt r ≤ ∑ s : Fin p, cnt s := by
  rw [off, add_comm, ← sum_insert (by simp : r ∉ _)]; exact sum_le_sum_of_subset (subset_univ _)

private theorem exists_unique_interval {p : ℕ} (hp : 0 < p) (cnt : Fin p → ℕ) {c : ℕ}
    (hc : c < ∑ r : Fin p, cnt r) : ∃! r : Fin p, off cnt r ≤ c ∧ c < off cnt r + cnt r := by
  let S : Finset (Fin p) := Finset.univ.filter fun r ↦ off cnt r ≤ c
  have hlast : (⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ : Fin p) ∈ S := mem_filter.mpr ⟨mem_univ _, by
    rw [off, filter_eq_empty_iff.mpr fun s _ ↦
      not_lt_of_ge (show s.1 ≤ p - 1 by have := s.isLt; omega)]; simp⟩
  let r₀ := S.min' ⟨_, hlast⟩
  have hr0_le : off cnt r₀ ≤ c := (mem_filter.mp (min'_mem S ⟨_, hlast⟩)).2
  have hlt : c < off cnt r₀ + cnt r₀ := by_contra fun hge ↦ by
    have hle : off cnt r₀ + cnt r₀ ≤ c := not_lt.mp hge
    by_cases hr0 : r₀.1 = 0
    · rw [show r₀ = ⟨0, hp⟩ from Fin.ext hr0, off_zero_add hp cnt] at hle; omega
    · have hmin := min'_le S ⟨r₀.1 - 1, by omega⟩
        (mem_filter.mpr ⟨mem_univ _, by rw [off_pred cnt (Nat.pos_of_ne_zero hr0)]; exact hle⟩)
      change r₀.1 ≤ r₀.1 - 1 at hmin; omega
  refine ⟨r₀, ⟨hr0_le, hlt⟩, fun r₁ ⟨h1a, h1b⟩ ↦ ?_⟩
  rcases lt_trichotomy r₁ r₀ with hlt1 | rfl | hgt1
  · have := off_add_le_off cnt hlt1; omega
  · rfl
  · have := off_add_le_off cnt hgt1; omega

private def intervalVec (q a : ℕ) (l : List ℕ+) : Fin q → ℕ :=
  fun j ↦ if h : a ≤ j.1 ∧ j.1 < a + l.length then (l[j.1 - a]'(by omega) : ℕ) else 0

private theorem intervalVec_zero_cons (q : ℕ) (x : ℕ+) (t : List ℕ+) :
    intervalVec (q + 1) 0 (x :: t) = Fin.cons (x : ℕ) (intervalVec q 0 t) := by
  ext j; refine Fin.cases (by simp [intervalVec]) (fun j' ↦ ?_) j
  simp only [Fin.cons_succ, intervalVec, Fin.val_succ, List.length_cons]
  split_ifs <;> first | (simp; done) | omega

private theorem intervalVec_succ (q a : ℕ) (l : List ℕ+) :
    intervalVec (q + 1) (a + 1) l = Fin.cons 0 (intervalVec q a l) := by
  ext j; refine Fin.cases (by simp [intervalVec]) (fun j' ↦ ?_) j
  simp only [Fin.cons_succ, intervalVec, Fin.val_succ]
  split_ifs <;> first | (simp [Nat.succ_sub_succ_eq_sub]; done) | omega

private theorem rowNonzeroList_intervalVec :
    ∀ (q a : ℕ) (l : List ℕ+), a + l.length ≤ q → rowNonzeroList (intervalVec q a l) = l
  | q, a, [], _ => by
      rw [show intervalVec q a [] = fun _ ↦ 0 from funext fun j ↦ by simp [intervalVec],
        rowNonzeroList_def]
      induction q with
      | zero => rfl
      | succ _ _ =>
          rw [List.finRange_succ, List.filterMap_cons, dite_eq_right (lt_irrefl 0),
            List.filterMap_map]; simp
  | 0, _, _ :: _, hle => by simp at hle
  | q + 1, 0, x :: t, hle => by
      rw [intervalVec_zero_cons, rowNonzeroList_cons, dite_eq_left x.pos,
        rowNonzeroList_intervalVec q 0 t (by simp at hle; omega)]; rfl
  | q + 1, a + 1, x :: t, hle => by
      rw [intervalVec_succ, rowNonzeroList_cons, dite_eq_right (lt_irrefl 0),
        rowNonzeroList_intervalVec q a (x :: t) (by simp at hle ⊢; omega)]

private theorem eq_intervalVec_of_supp :
    ∀ (q a : ℕ) (l : List ℕ+) (v : Fin q → ℕ),
      a + l.length ≤ q → rowNonzeroList v = l →
      (∀ j : Fin q, 0 < v j ↔ a ≤ j.1 ∧ j.1 < a + l.length) → v = intervalVec q a l
  | 0, _, _, _, _, _, _ => funext fun j ↦ Fin.elim0 j
  | q + 1, 0, [], v, _, _, hsupp => by
      rw [show intervalVec (q + 1) 0 [] = fun _ ↦ 0 from funext fun j ↦ by simp [intervalVec]]
      ext j; have hz := hsupp j; simp only [List.length_nil, add_zero, Nat.not_lt_zero, and_false,
        iff_false] at hz; exact Nat.eq_zero_of_not_pos hz
  | q + 1, 0, x :: t, v, hle, hrow, hsupp => by
      have hv0 : 0 < v 0 := (hsupp 0).mpr ⟨Nat.zero_le _, by simp⟩
      rw [← Fin.cons_self_tail v, rowNonzeroList_cons, dite_eq_left hv0, List.cons.injEq] at hrow
      have htail := eq_intervalVec_of_supp q 0 t (Fin.tail v) (by simp at hle; omega) hrow.2
        fun j ↦ by have hs := hsupp j.succ; simp only [Fin.tail, Fin.val_succ, List.length_cons,
          Nat.zero_le, true_and] at hs ⊢; omega
      rw [← Fin.cons_self_tail v, show v 0 = (x : ℕ) from congrArg PNat.val hrow.1, htail,
        intervalVec_zero_cons]
  | q + 1, a + 1, l, v, hle, hrow, hsupp => by
      have hv0 : ¬ 0 < v 0 := fun h ↦ by have := (hsupp 0).mp h; simp at this
      rw [← Fin.cons_self_tail v, rowNonzeroList_cons, dite_eq_right hv0] at hrow
      have htail := eq_intervalVec_of_supp q a l (Fin.tail v) (by omega) hrow fun j ↦ by
        have hs := hsupp j.succ; simp only [Fin.tail, Fin.val_succ] at hs ⊢; omega
      rw [← Fin.cons_self_tail v, Nat.eq_zero_of_not_pos hv0, htail, intervalVec_succ]

private theorem mem_iff_lt_card_of_downward_closed {m : ℕ} (D : Finset (Fin m))
    (hd : ∀ ⦃a b : Fin m⦄, a ≤ b → b ∈ D → a ∈ D) (j : Fin m) : j ∈ D ↔ j.1 < D.card := by
  constructor
  · intro hj
    have := card_le_card fun a ha ↦ hd (mem_Iic.mp ha) hj; rw [Fin.card_Iic] at this; omega
  · intro hlt; by_contra hnot
    have := card_le_card (s := D) (t := Finset.Iio j) fun a ha ↦
      mem_Iio.mpr <| lt_of_not_ge fun hja ↦ hnot (hd hja ha)
    rw [Fin.card_Iio] at this; omega

private theorem card_filter_pred_rowOf {q p : ℕ} (f : Fin q → Fin p) (P : Fin p → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun j ↦ P (f j)).card =
      ∑ r ∈ Finset.univ.filter P, (Finset.univ.filter fun j ↦ f j = r).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)
    fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩]
  exact sum_congr rfl fun r hr ↦ congrArg card (by
    ext j; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ (mem_filter.mp hr).2, h⟩⟩)

private def remList (hIK : I ⊆ K) (U : Finset (Fin (subsetSplitRight n K I).length))
    (r : Row n I) : List ℕ+ :=
  if toIdx hIK r ∈ U then (rowList hIK r).dropLast else rowList hIK r

private def cntU (hIK : I ⊆ K) (U : Finset (Fin (subsetSplitRight n K I).length))
    (r : Row n I) : ℕ := (remList hIK U r).length

private def qInit (hIK : I ⊆ K) (U : Finset (Fin (subsetSplitRight n K I).length)) : ℕ :=
  ∑ r : Row n I, cntU hIK U r

private def mkSurvivorMat (hIK : I ⊆ K) (U : Finset (Fin (subsetSplitRight n K I).length)) :
    Matrix (Row n I) (Fin (qInit hIK U + 1)) ℕ :=
  Matrix.of fun r c ↦
    if hc : c.1 < qInit hIK U then
      intervalVec (qInit hIK U) (off (cntU hIK U) r) (remList hIK U r) ⟨c.1, hc⟩
    else if toIdx hIK r ∈ U then lastVal hIK r else 0

private theorem mkSurvivorMat_castSucc (hIK : I ⊆ K)
    (U : Finset (Fin (subsetSplitRight n K I).length)) (r : Row n I) (j : Fin (qInit hIK U)) :
    mkSurvivorMat hIK U r j.castSucc =
      intervalVec (qInit hIK U) (off (cntU hIK U) r) (remList hIK U r) j := by
  simp only [mkSurvivorMat, Matrix.of_apply, Fin.val_castSucc, dite_eq_left j.isLt]

private theorem mkSurvivorMat_last (hIK : I ⊆ K)
    (U : Finset (Fin (subsetSplitRight n K I).length)) (r : Row n I) :
    mkSurvivorMat hIK U r (Fin.last (qInit hIK U)) =
      if toIdx hIK r ∈ U then lastVal hIK r else 0 := by
  simp only [mkSurvivorMat, Matrix.of_apply, Fin.val_last, dite_eq_right (lt_irrefl (qInit hIK U))]

private theorem rowNonzeroList_mkSurvivorMat (hIK : I ⊆ K)
    (U : Finset (Fin (subsetSplitRight n K I).length)) (r : Row n I) :
    rowNonzeroList (fun c ↦ mkSurvivorMat hIK U r c) = rowList hIK r := by
  rw [rowNonzeroList_snoc, show rowNonzeroList (fun j : Fin (qInit hIK U) ↦
      mkSurvivorMat hIK U r j.castSucc) = remList hIK U r from by
    simp_rw [mkSurvivorMat_castSucc]; exact rowNonzeroList_intervalVec _ _ _ (off_add_le_tot _ r),
    mkSurvivorMat_last]
  by_cases hrU : toIdx hIK r ∈ U
  · have hpos : 0 < lastVal hIK r := PNat.pos _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hrU h, dite_eq_left hpos, remList,
      ite_eq_left_iff.mpr fun h ↦ absurd hrU h,
      show Nat.toPNat (lastVal hIK r) hpos = (rowList hIK r).getLast (rowList_ne_nil hIK r) from
        PNat.eq (rowList_getLast hIK r).symm]
    exact List.dropLast_append_getLast (rowList_ne_nil hIK r)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrU, dite_eq_right (lt_irrefl 0),
      List.append_nil, remList, ite_eq_right_iff.mpr fun h ↦ absurd h hrU]

private noncomputable def mkSurvivor (hn : 0 < n) (hIK : I ⊆ K)
    (U : {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty}) :
    {A : NoZeroColMatrix n I K // IsSurvivorMatrix A} :=
  have hp : 0 < (DualEquivalence.descentSetToComp n I).length :=
    List.length_pos_of_ne_nil (descentSetToComp_ne_nil_of_pos hn I)
  let A : NoZeroColMatrix n I K :=
    { q := qInit hIK U.1 + 1
      mat := mkSurvivorMat hIK U.1
      row_sum r := by
        rw [← compWeight_rowNonzeroList (fun c ↦ mkSurvivorMat hIK U.1 r c),
          rowNonzeroList_mkSurvivorMat, rowList_compWeight]
      reading_word := by
        rw [reducedReadingWord_def,
          show ((List.finRange _).map fun r ↦ rowNonzeroList (mkSurvivorMat hIK U.1 r)) =
            subsetSplit n K I from (List.map_congr_left fun r _ ↦
              rowNonzeroList_mkSurvivorMat hIK U.1 r).trans (map_rowList_eq_subsetSplit hIK),
          subsetSplit_of_subset hIK,
          compSplit_flatten ((subset_iff_coarsens_descentSetToComp K I).mp hIK)]
      no_zero_col c := by
        by_cases hc : c.1 < qInit hIK U.1
        · obtain ⟨r, hr, _⟩ := exists_unique_interval hp (cntU hIK U.1) hc
          refine ⟨r, ?_⟩
          rw [show c = (⟨c.1, hc⟩ : Fin (qInit hIK U.1)).castSucc from Fin.ext rfl,
            mkSurvivorMat_castSucc, intervalVec, dite_eq_left (by simpa [cntU] using hr)]
          exact PNat.pos _
        · obtain ⟨i, hi⟩ := U.2; refine ⟨i.cast (length_subsetSplitRight_eq hIK), ?_⟩
          rw [show c = Fin.last (qInit hIK U.1) from Fin.ext (by simp; have := c.isLt; omega),
            mkSurvivorMat_last, ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [toIdx] using hi) h]
          exact PNat.pos _ }
  ⟨A, isSurvivorMatrix_iff_unique_antitone.mpr <| by
    let rowOf (c : Fin A.q) : Row n I :=
      if hc : c.1 < qInit hIK U.1 then (exists_unique_interval hp (cntU hIK U.1) hc).choose
      else ⟨0, hp⟩
    have hspec (c : Fin A.q) (hc : c.1 < qInit hIK U.1) :
        off (cntU hIK U.1) (rowOf c) ≤ c.1 ∧
          c.1 < off (cntU hIK U.1) (rowOf c) + cntU hIK U.1 (rowOf c) := by
      simp only [rowOf, dite_eq_left hc]
      exact (exists_unique_interval hp (cntU hIK U.1) hc).choose_spec.1
    refine ⟨rowOf, fun c hc r' ↦ ?_, fun c₁ c₂ hc₁ hc₂ hle ↦ ?_⟩
    · have hc' : c.1 < qInit hIK U.1 := by change c.1 + 1 < qInit hIK U.1 + 1 at hc; omega
      have hcast : c = (⟨c.1, hc'⟩ : Fin (qInit hIK U.1)).castSucc := Fin.ext rfl
      change 0 < mkSurvivorMat hIK U.1 r' c ↔ r' = rowOf c
      refine ⟨fun hpos ↦ ?_, fun h ↦ ?_⟩
      · conv_rhs at hpos => rw [hcast, mkSurvivorMat_castSucc, intervalVec]
        split_ifs at hpos with hmem
        · exact ((exists_unique_interval hp (cntU hIK U.1) hc').choose_spec.2 r' hmem).trans
            (by simp [rowOf, dite_eq_left hc'])
        · exact absurd hpos (lt_irrefl 0)
      · subst h; conv_rhs => rw [hcast, mkSurvivorMat_castSucc, intervalVec]
        rw [dite_eq_left (by simpa [← hcast, cntU] using hspec c hc')]; exact PNat.pos _
    · have hc1 : c₁.1 < qInit hIK U.1 := by change c₁.1 + 1 < qInit hIK U.1 + 1 at hc₁; omega
      have hc2 : c₂.1 < qInit hIK U.1 := by change c₂.1 + 1 < qInit hIK U.1 + 1 at hc₂; omega
      by_contra hlt; have := off_add_le_off (cntU hIK U.1) (not_le.mp hlt)
      have := (hspec c₁ hc1).1; have := (hspec c₂ hc2).2; have : c₁.1 ≤ c₂.1 := hle; omega⟩

private theorem mkSurvivor_q (hn : 0 < n) (hIK : I ⊆ K)
    (U : {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty}) :
    (mkSurvivor hn hIK U).1.q = 2 + K.card - U.1.card := by
  change qInit hIK U.1 + 1 = _
  have hsum := sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦ show
      cntU hIK U.1 r + (if toIdx hIK r ∈ U.1 then 1 else 0) = (rowList hIK r).length from by
    simp only [cntU, remList]; split_ifs
    · have := List.length_pos_of_ne_nil (rowList_ne_nil hIK r); rw [List.length_dropLast]; omega
    · omega
  rw [sum_add_distrib, sum_rowList_length hn hIK,
    Fintype.sum_equiv (finCongr (length_subsetSplitRight_eq hIK).symm)
      (fun r ↦ if toIdx hIK r ∈ U.1 then 1 else 0)
      (fun i ↦ if i ∈ U.1 then 1 else 0) fun _ ↦ rfl] at hsum
  simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] at hsum
  have hUle : U.1.card ≤ K.card + 1 :=
    (by simpa using card_le_univ U.1 : U.1.card ≤ (subsetSplitRight n K I).length).trans
      (by rw [length_subsetSplitRight hn hIK]; exact Nat.succ_le_succ (card_le_card hIK))
  change qInit hIK U.1 + U.1.card = K.card + 1 at hsum; omega

private theorem mkSurvivor_lastColSum (hn : 0 < n) (hIK : I ⊆ K)
    (U : {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty}) :
    (mkSurvivor hn hIK U).1.lastColSum = ∑ i ∈ U.1, ((subsetSplitRight n K I)[i.1] : ℕ) := by
  have hq : 0 < (mkSurvivor hn hIK U).1.q := (mkSurvivor hn hIK U).1.pos_q_of_pos hn
  rw [NoZeroColMatrix.lastColSum_of_pos hq]
  have hlast : (⟨(mkSurvivor hn hIK U).1.q - 1, Nat.sub_lt hq zero_lt_one⟩ :
      Fin (mkSurvivor hn hIK U).1.q) = Fin.last (qInit hIK U.1) :=
    Fin.ext (by change (qInit hIK U.1 + 1) - 1 = qInit hIK U.1; simp)
  simp_rw [fun r ↦ (by change mkSurvivorMat hIK U.1 r _ = _; rw [hlast, mkSurvivorMat_last] :
    (mkSurvivor hn hIK U).1.mat r ⟨(mkSurvivor hn hIK U).1.q - 1, Nat.sub_lt hq zero_lt_one⟩ =
      if toIdx hIK r ∈ U.1 then lastVal hIK r else 0)]
  rw [Fintype.sum_equiv (finCongr (length_subsetSplitRight_eq hIK).symm)
      (fun r : Row n I ↦ if toIdx hIK r ∈ U.1 then lastVal hIK r else 0)
      (fun i ↦ if i ∈ U.1 then ((subsetSplitRight n K I)[i.1] : ℕ) else 0) fun _ ↦ rfl,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

private def UOfSurvivor (hn : 0 < n) (hIK : I ⊆ K)
    (A : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A}) :
    {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty} :=
  ⟨Finset.univ.filter fun i : Fin (subsetSplitRight n K I).length ↦
      0 < A.1.mat (i.cast (length_subsetSplitRight_eq hIK))
        ⟨A.1.q - 1, Nat.sub_lt (A.1.pos_q_of_pos hn) zero_lt_one⟩,
    let ⟨r, hr⟩ := A.1.no_zero_col ⟨A.1.q - 1, Nat.sub_lt (A.1.pos_q_of_pos hn) zero_lt_one⟩
    ⟨toIdx hIK r, by simp [toIdx, hr]⟩⟩

private theorem UOfSurvivor_mkSurvivor (hn : 0 < n) (hIK : I ⊆ K)
    (U : {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty}) :
    UOfSurvivor hn hIK (mkSurvivor hn hIK U) = U := by
  ext i; simp only [UOfSurvivor, mem_filter, mem_univ, true_and]
  have hq : 0 < (mkSurvivor hn hIK U).1.q := (mkSurvivor hn hIK U).1.pos_q_of_pos hn
  have hlast : (⟨(mkSurvivor hn hIK U).1.q - 1, Nat.sub_lt hq zero_lt_one⟩ :
      Fin (mkSurvivor hn hIK U).1.q) = Fin.last (qInit hIK U.1) :=
    Fin.ext (by change (qInit hIK U.1 + 1) - 1 = qInit hIK U.1; simp)
  change 0 < mkSurvivorMat hIK U.1 (i.cast (length_subsetSplitRight_eq hIK)) _ ↔ i ∈ U.1
  rw [hlast, mkSurvivorMat_last]; split_ifs with h
  · exact ⟨fun _ ↦ by simpa [toIdx] using h, fun _ ↦ PNat.pos _⟩
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h0 ↦ absurd (by simpa [toIdx] using h0) h⟩

private theorem mkSurvivor_UOfSurvivor (hn : 0 < n) (hIK : I ⊆ K)
    (A : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A}) :
    mkSurvivor hn hIK (UOfSurvivor hn hIK A) = A := by
  let U := UOfSurvivor hn hIK A; have hqpos : 0 < A.1.q := A.1.pos_q_of_pos hn
  let qA' := A.1.q - 1; have hqA : qA' + 1 = A.1.q := Nat.sub_add_cancel hqpos
  let cLast : Fin A.1.q := ⟨qA', Nat.sub_lt hqpos zero_lt_one⟩
  let vInit (r : Row n I) : Fin qA' → ℕ := fun j ↦ A.1.mat r ⟨j.1, by omega⟩
  have hrU_iff (r : Row n I) : toIdx hIK r ∈ U.1 ↔ 0 < A.1.mat r cLast := by
    simp [U, UOfSurvivor, toIdx, cLast, qA']
  have hrow_and_last (r : Row n I) : rowNonzeroList (vInit r) = remList hIK U.1 r ∧
      A.1.mat r cLast = if toIdx hIK r ∈ U.1 then lastVal hIK r else 0 := by
    let v : Fin (qA' + 1) → ℕ := fun j ↦ A.1.mat r (j.cast hqA)
    have hv_eq : rowNonzeroList v = rowList hIK r :=
      (rowNonzeroList_reindex hqA (A.1.mat r)).trans (noZeroCol_rowNonzeroList hIK A.1 r)
    rw [rowNonzeroList_snoc v] at hv_eq; rw [remList]; split_ifs with hmem
    · have hpos : 0 < A.1.mat r cLast := (hrU_iff r).mp hmem
      change (rowNonzeroList (vInit r) ++
        if h : 0 < A.1.mat r cLast then [Nat.toPNat (A.1.mat r cLast) h] else []) =
        rowList hIK r at hv_eq
      rw [dite_eq_left hpos] at hv_eq
      refine ⟨by have hdrop := congrArg List.dropLast hv_eq; rwa [List.dropLast_concat] at hdrop,
        ?_⟩
      exact (congrArg PNat.val ((List.getLast_congr (rowList_ne_nil hIK r) _ hv_eq.symm).trans
        (List.getLast_append_singleton _))).symm.trans (rowList_getLast hIK r)
    · have hpos : ¬ 0 < A.1.mat r cLast := fun h ↦ hmem ((hrU_iff r).mpr h)
      change (rowNonzeroList (vInit r) ++
        if h : 0 < A.1.mat r cLast then [Nat.toPNat (A.1.mat r cLast) h] else []) =
        rowList hIK r at hv_eq
      rw [dite_eq_right hpos, List.append_nil] at hv_eq
      exact ⟨hv_eq, Nat.eq_zero_of_not_pos hpos⟩
  obtain ⟨rowA, huniqA, hantiA⟩ := isSurvivorMatrix_iff_unique_antitone.mp A.2
  let rowOf : Fin qA' → Row n I := fun j ↦ rowA ⟨j.1, by omega⟩
  have huniq (j : Fin qA') (r : Row n I) : 0 < vInit r j ↔ r = rowOf j :=
    huniqA ⟨j.1, by omega⟩ (by dsimp; omega) r
  have hanti ⦃j₁ j₂ : Fin qA'⦄ (hle : j₁ ≤ j₂) : rowOf j₂ ≤ rowOf j₁ :=
    hantiA ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) hle
  have hcnt (r : Row n I) :
      (Finset.univ.filter fun j : Fin qA' ↦ rowOf j = r).card = cntU hIK U.1 r := by
    have hfilt : (Finset.univ.filter fun j : Fin qA' ↦ rowOf j = r) =
        Finset.univ.filter fun j : Fin qA' ↦ 0 < vInit r j := by
      ext j; simp only [mem_filter, mem_univ, true_and, huniq j r, eq_comm]
    rw [hfilt, card_filter_pos_eq_length_rowNonzeroList, (hrow_and_last r).1, cntU]
  have hqInit : qInit hIK U.1 = qA' := by
    have hcard := card_filter_pred_rowOf rowOf (fun _ ↦ True)
    simp only [filter_true, card_fin] at hcard
    rw [qInit, hcard]; exact sum_congr rfl fun r _ ↦ (hcnt r).symm
  have hmat_init (r : Row n I) :
      vInit r = intervalVec qA' (off (cntU hIK U.1) r) (remList hIK U.1 r) := by
    let Dlt : Finset (Fin qA') := Finset.univ.filter fun j ↦ r < rowOf j
    let Dle : Finset (Fin qA') := Finset.univ.filter fun j ↦ r ≤ rowOf j
    have hDlt_card : Dlt.card = off (cntU hIK U.1) r := by
      dsimp only [Dlt]; rw [card_filter_pred_rowOf, off]; exact sum_congr rfl fun r' _ ↦ hcnt r'
    have hDle_card : Dle.card = off (cntU hIK U.1) r + cntU hIK U.1 r := by
      have hpart : (Finset.univ.filter fun r' : Row n I ↦ r ≤ r') =
          insert r (Finset.univ.filter fun r' ↦ r < r') := by
        ext r'; simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_eq_or_lt, eq_comm]
      dsimp only [Dle]; rw [card_filter_pred_rowOf, hpart, sum_insert (by simp), hcnt, add_comm]
      exact congrArg (· + cntU hIK U.1 r) (sum_congr rfl fun r' _ ↦ hcnt r')
    have hDlt_mem (j : Fin qA') : j ∈ Dlt ↔ j.1 < off (cntU hIK U.1) r :=
      hDlt_card ▸ mem_iff_lt_card_of_downward_closed Dlt (fun _ _ hab hb ↦
        mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hb).2 (hanti hab)⟩) j
    have hDle_mem (j : Fin qA') : j ∈ Dle ↔ j.1 < off (cntU hIK U.1) r + cntU hIK U.1 r :=
      hDle_card ▸ mem_iff_lt_card_of_downward_closed Dle (fun _ _ hab hb ↦
        mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hb).2 (hanti hab)⟩) j
    refine eq_intervalVec_of_supp qA' (off (cntU hIK U.1) r) (remList hIK U.1 r) (vInit r)
      (hqInit ▸ off_add_le_tot _ r) (hrow_and_last r).1 fun j ↦ ?_
    rw [huniq j r, eq_comm, le_antisymm_iff]
    exact and_congr (by rw [← not_lt, ← not_lt (a := j.1), ← hDlt_mem j]; simp [Dlt])
      (by simpa [Dle, cntU] using hDle_mem j)
  refine Subtype.ext (NoZeroColMatrix.ext_iff_val.mpr ⟨by change qInit hIK U.1 + 1 = A.1.q; omega,
    fun r c ↦ ?_⟩)
  change mkSurvivorMat hIK U.1 r c = A.1.mat r (c.cast _)
  by_cases hc : c.1 < qInit hIK U.1
  · have hc' : c.1 < qA' := hqInit ▸ hc
    conv_lhs => rw [show c = (⟨c.1, hc⟩ : Fin (qInit hIK U.1)).castSucc from Fin.ext rfl,
      mkSurvivorMat_castSucc]
    conv_rhs => rw [show c.cast (by change qInit hIK U.1 + 1 = A.1.q; omega) =
      ⟨(⟨c.1, hc'⟩ : Fin qA').1, by omega⟩ from Fin.ext rfl]
    change _ = vInit r ⟨c.1, hc'⟩; rw [hmat_init r]; simp only [intervalVec]
  · have hc_eq : c.1 = qInit hIK U.1 := by have : c.1 < qInit hIK U.1 + 1 := c.isLt; omega
    conv_lhs => rw [show c = Fin.last (qInit hIK U.1) from Fin.ext hc_eq, mkSurvivorMat_last]
    conv_rhs => rw [show c.cast (by change qInit hIK U.1 + 1 = A.1.q; omega) = cLast from
      Fin.ext (hc_eq.trans hqInit), (hrow_and_last r).2]

end

/-- Canonical bijection (`equation.colA` correspondence) between survivor matrices in
`\mathbb{N}^I_K` and nonempty subsequences `U` of `\overline{K | I}` when `0 < n` and
`I \subseteq K`. -/
@[nolint defsWithUnderscore]
noncomputable def survivorEquiv {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))}
    (hIK : I ⊆ K) :
    {A : NoZeroColMatrix n I K // IsSurvivorMatrix A} ≃
      {U : Finset (Fin (subsetSplitRight n K I).length) // U.Nonempty} where
  toFun := UOfSurvivor hn hIK
  invFun := mkSurvivor hn hIK
  left_inv := mkSurvivor_UOfSurvivor hn hIK
  right_inv := UOfSurvivor_mkSurvivor hn hIK

/-- Equation (`equation.colA`): for a survivor matrix `A` corresponding to `U`,
`\col(A) = 2 + |K| - |U|`. -/
theorem survivorEquiv_apply_q {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))} (hIK : I ⊆ K)
    (A : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A}) :
    A.1.q = 2 + K.card - (survivorEquiv hn hIK A).1.card :=
  ((congrArg (fun X : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A} ↦ X.1.q)
    ((survivorEquiv hn hIK).left_inv A)).symm).trans
      (mkSurvivor_q hn hIK (survivorEquiv hn hIK A))

/-- For a survivor matrix `A` corresponding to `U`, the rightmost column sum `\Sigma A^\star`
equals the sum of the entries of `\overline{K | I}` indexed by `U`. -/
theorem survivorEquiv_apply_lastColSum {n : ℕ} (hn : 0 < n) {I K : Finset (Fin (n - 1))}
    (hIK : I ⊆ K) (A : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A}) :
    A.1.lastColSum = ∑ i ∈ (survivorEquiv hn hIK A).1, ((subsetSplitRight n K I)[i.1] : ℕ) :=
  ((congrArg (fun X : {A : NoZeroColMatrix n I K // IsSurvivorMatrix A} ↦ X.1.lastColSum)
    ((survivorEquiv hn hIK).left_inv A)).symm).trans
      (mkSurvivor_lastColSum hn hIK (survivorEquiv hn hIK A))

/-- Survivor-reduced expansion of `[\mathbf{B}_K](\mathbf{V}_{n,k} \mathbf{B}_I)` over
subsequences `U` of `\overline{K | I}` with `\Sigma U > n - k`. -/
theorem coeffB_dynkinPiece_mul_basisB_eq_sum_survivor (R : Type*) [CommRing R]
    {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) (I K : Finset (Fin (n - 1))) (hIK : I ⊆ K) :
    coeffB R n K (dynkinPiece R n (k - 1) * basisB R n I) =
      ∑ U : Finset (Fin (subsetSplitRight n K I).length) with
          n - k < ∑ i ∈ U, (((subsetSplitRight n K I)[i.1] : ℕ+) : ℕ),
        (-1 : R) ^ (k - (2 + K.card - U.card)) := by
  have hn : 0 < n := lt_of_lt_of_le hk0 hkn
  rw [coeffB_dynkinPiece_mul_basisB_eq_sum_noZeroCol R hk0 hkn I K]
  let S := Finset.univ.filter fun A : NoZeroColMatrix n I K ↦ n - k < A.lastColSum
  rw [← sum_filter_add_sum_filter_not S IsSurvivorMatrix]
  have hcancel : ∑ A ∈ S.filter (fun A ↦ ¬ IsSurvivorMatrix A), (-1 : R) ^ (k - A.q) = 0 := by
    refine sum_involution (fun A _ ↦ survivorFlip A) ?_ ?_ ?_ ?_
    · intro A hA; rw [mem_filter, mem_filter] at hA
      rw [neg_one_pow_survivorFlip R hkn hA.1.2 hA.2, add_neg_cancel]
    · intro A hA _; rw [mem_filter] at hA; exact (survivorFlip_eq_self_iff A).not.mpr hA.2
    · intro A hA; rw [mem_filter, mem_filter] at hA
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
        rw [survivorFlip_lastColSum]; exact hA.1.2⟩, fun hsurv ↦ ?_⟩
      have heq := (survivorFlip_eq_self_iff (survivorFlip A)).mpr hsurv
      rw [survivorFlip_involutive A] at heq
      exact hA.2 ((survivorFlip_eq_self_iff A).mp heq.symm)
    · intro A _; exact survivorFlip_involutive A
  rw [hcancel, add_zero]
  refine sum_bij (fun A hA ↦ (survivorEquiv hn hIK ⟨A, (mem_filter.mp hA).2⟩).1) ?_ ?_ ?_ ?_
  · intro A hA; have hA' := mem_filter.mp hA; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← survivorEquiv_apply_lastColSum hn hIK ⟨A, hA'.2⟩]; exact (mem_filter.mp hA'.1).2
  · intro _ _ _ _ hEq
    exact congrArg Subtype.val ((survivorEquiv hn hIK).injective (Subtype.ext hEq))
  · intro U hU; rw [mem_filter] at hU
    have hUne : U.Nonempty := nonempty_of_ne_empty fun hemp ↦ by
      simp only [hemp, sum_empty, Nat.not_lt_zero] at hU; exact hU.2
    let A := (survivorEquiv hn hIK).symm ⟨U, hUne⟩
    have hrec : (survivorEquiv hn hIK A).1 = U :=
      congrArg Subtype.val ((survivorEquiv hn hIK).apply_symm_apply ⟨U, hUne⟩)
    refine ⟨A.1, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, A.2⟩, hrec⟩
    rw [survivorEquiv_apply_lastColSum hn hIK A, hrec]; exact hU.2
  · intro A hA; rw [survivorEquiv_apply_q hn hIK ⟨A, (mem_filter.mp hA).2⟩]

end SurvivorBijection

end Papers.arxiv_2504_09709
