module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geraldo A. Barbosa, "Polar Coding and
   Linear Decoding", arXiv:2507.19695, https://arxiv.org/abs/2507.19695. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19695.Encoding
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases

/-!
# Linear Decoding of Polar Codes over Erasure and Bit-Flip Channels, and Repeated Transmission

This module formalizes the linear-equation decoding framework, its exact algebraic decodability
characterization, minimum-distance single-trial guarantees, erasure position dependence, bit-flip
system analysis, and geometric repeated-transmission expectation from Geraldo A. Barbosa, *"Polar
Coding and Linear Decoding"* (`arXiv:2507.19695`, `paper.md`, lines
261–312, 581–587, 614–851, Eqs. (11), (33)), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2507_19695.erasureDecodeSolutions`,
  `Papers.arxiv_2507_19695.IsUniquelyErasureDecodable`,
  `Papers.arxiv_2507_19695.erasureSubmatrix`:
  solution set of the BEC linear decoding system (Eq. (11), `Reduce[y[ur] == yreceived, ur]`),
  unique-decodability predicate, and restricted active-row / unerased-column submatrix $G_{A, E^c}$.
* `Papers.arxiv_2507_19695.bitFlipDecodeSolutions`,
  `Papers.arxiv_2507_19695.maskedFlipDecodeSolutions`:
  unmasked additive bit-flip linear system ($y = x + e$, Eq. (33)) and masked-position linear
  system corresponding to `ReplacePart[x, tflip] == ReplacePart[y, tflip]` (`paper.md`, lines
  662–668).
* `Papers.arxiv_2507_19695.becLinearDecodeFailProb`:
  exact single-trial BEC linear-decoding failure probability over i.i.d. erasure patterns.

## Main results

* `Papers.arxiv_2507_19695.isUniquelyErasureDecodable_iff_linearIndependent_rows`,
  `Papers.arxiv_2507_19695.isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in`:
  exact algebraic equivalence between unique linear decoding, linear independence of the rows of
  $G_{A, E^c}$, and absence of nonzero codewords supported inside $E$.
* `Papers.arxiv_2507_19695.isUniquelyErasureDecodable_empty`,
  `Papers.arxiv_2507_19695.isUniquelyErasureDecodable_of_card_lt_hammingMinDist`,
  `Papers.arxiv_2507_19695.halfRate_single_erasure_decodable`,
  `Papers.arxiv_2507_19695.not_isUniquelyErasureDecodable_of_card_gt`:
  noiseless exact recovery, minimum-distance single-trial guarantee, guaranteed single-erasure
  decodability of the paper's half-rate polar codes (explaining the 0-fail regime of Table 1),
  and rank failure bound.
* `Papers.arxiv_2507_19695.halfRate_even_erasures_decodable`,
  `Papers.arxiv_2507_19695.halfRate_erasure_position_dependence`:
  any pattern of even-index erasures is uniquely decodable, whereas erasing $\{0, 1\}$ fails,
  establishing exact position dependence of linear decoding at fixed erasure weight $2$
  (`paper.md`, line 827).
* `Papers.arxiv_2507_19695.bitFlipDecodeSolutions_eq_singleton_iff`,
  `Papers.arxiv_2507_19695.maskedFlipDecodeSolutions_eq_erasureDecodeSolutions`:
  exact behavior of unmasked vs. masked bit-flip linear systems.
* `Papers.arxiv_2507_19695.tsum_geometric_transmissions`,
  `Papers.arxiv_2507_19695.expected_transmissions_becLinearDecode`:
  exact geometric expectation $\mathbb{E}[T] = 1 / (1 - p_{\mathrm{fail}})$ for repeated
  independent transmissions (`paper.md`, line 829).
-/

public section

noncomputable section

open Finset Matrix TauCeti
open scoped BigOperators

namespace Papers.arxiv_2507_19695

/-! ### 1. BEC linear-equation decoding and exact algebraic decodability (Eq. (11)) -/

/-- Solution set of the BEC linear decoding system (`Reduce[y[ur] == yreceived, ur]`, `paper.md`,
Eq. (11), line 285): all candidate pre-encoding vectors $u' \in \mathbb{F}_2^N$ matching the known
frozen bits $f$ outside $A$ and matching the received word $y$ on all unerased coordinates
$j \notin E$. -/
def erasureDecodeSolutions {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) (f : Fin N → ZMod 2) (E : Finset (Fin N))
    (y : Fin N → ZMod 2) : Set (Fin N → ZMod 2) :=
  { u' | (∀ i ∉ A, u' i = f i) ∧ (∀ j ∉ E, (u' ᵥ* G) j = y j) }

/-- Unique linear decodability of erasure pattern $E$: for every frozen-bit assignment $f$ and
every valid message vector $u$ matching $f$ outside $A$, linear decoding uniquely recovers $u$ from
the unerased coordinates of $u G$. -/
def IsUniquelyErasureDecodable {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) (E : Finset (Fin N)) : Prop :=
  ∀ (f u : Fin N → ZMod 2), (∀ i ∉ A, u i = f i) →
    erasureDecodeSolutions G A f E (u ᵥ* G) = {u}

/-- Restricted generator submatrix $G_{A, E^c}$ on information rows $A$ and unerased columns
$E^c$. -/
def erasureSubmatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A E : Finset (Fin N)) : Matrix A { j : Fin N // j ∉ E } (ZMod 2) :=
  G.submatrix Subtype.val Subtype.val

/-- Consistency: the transmitted vector $u$ always lies in the BEC linear-decoding solution set. -/
theorem self_mem_erasureDecodeSolutions {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) {f u : Fin N → ZMod 2} (hf : ∀ i ∉ A, u i = f i) (E : Finset (Fin N)) :
    u ∈ erasureDecodeSolutions G A f E (u ᵥ* G) :=
  ⟨hf, fun _ _ ↦ rfl⟩

/-- **Exact algebraic criterion for BEC linear decoding**: an erasure pattern $E$ is uniquely
linearly decodable if and only if the rows of the active-row / unerased-column submatrix
$G_{A, E^c}$ are linearly independent over $\mathbb{F}_2$. -/
theorem isUniquelyErasureDecodable_iff_linearIndependent_rows {N : ℕ}
    (G : Matrix (Fin N) (Fin N) (ZMod 2)) (A E : Finset (Fin N)) :
    IsUniquelyErasureDecodable G A E ↔
      LinearIndependent (ZMod 2) (erasureSubmatrix G A E).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hdec c hc
    let u : Fin N → ZMod 2 := fun i ↦ if h : i ∈ A then c ⟨i, h⟩ else 0
    have hmem : u ∈ erasureDecodeSolutions G A 0 E (0 ᵥ* G) := by
      refine ⟨fun i hi ↦ by simp [u, hi], fun j hj ↦ ?_⟩
      rw [zero_vecMul, Pi.zero_apply]
      have hcj := congrFun hc ⟨j, hj⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, erasureSubmatrix,
        submatrix_apply, Pi.zero_apply] at hcj
      rw [← hcj]
      simp only [vecMul, dotProduct]
      calc
        ∑ i : Fin N, u i * G i j = ∑ i ∈ A, u i * G i j := by
          refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
          intro i _ hi; simp [u, hi]
        _ = ∑ r ∈ A.attach, u r.1 * G r.1 j := (Finset.sum_attach A _).symm
        _ = ∑ r : A, c r * G r.1 j := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [u, r.2]
    have huniq := hdec 0 0 (fun _ _ ↦ rfl)
    rw [huniq, Set.mem_singleton_iff] at hmem
    intro r
    have hr := congrFun hmem r.1
    simpa [u, r.2] using hr
  · intro hli f u hf
    ext u'
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf', hy'⟩
      let d : A → ZMod 2 := fun r ↦ u' r.1 - u r.1
      have hd_zero : ∑ r : A, d r • (erasureSubmatrix G A E).row r = 0 := by
        ext ⟨j, hj⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          erasureSubmatrix, submatrix_apply, Pi.zero_apply]
        have hdiff : ((u' - u) ᵥ* G) j = 0 := by
          rw [sub_vecMul, Pi.sub_apply, hy' j hj, sub_self]
        rw [← hdiff]
        simp only [vecMul, dotProduct, Pi.sub_apply]
        calc
          ∑ r : A, (u' r.1 - u r.1) * G r.1 j
            = ∑ r ∈ A.attach, (u' r.1 - u r.1) * G r.1 j := by rw [Finset.univ_eq_attach]
          _ = ∑ i ∈ A, (u' i - u i) * G i j :=
                Finset.sum_attach A (fun i ↦ (u' i - u i) * G i j)
          _ = ∑ i : Fin N, (u' i - u i) * G i j := by
                refine Finset.sum_subset (Finset.subset_univ A) ?_
                intro i _ hi
                rw [hf' i hi, hf i hi, sub_self, zero_mul]
      have h0 := hli d hd_zero
      ext i
      by_cases hi : i ∈ A
      · exact sub_eq_zero.mp (h0 ⟨i, hi⟩)
      · rw [hf' i hi, hf i hi]
    · rintro rfl
      exact self_mem_erasureDecodeSolutions G A hf E

/-- **Codeword-support criterion for BEC linear decoding**: whenever $G$ is invertible, an erasure
pattern $E$ is uniquely linearly decodable if and only if no nonzero codeword of the generated
linear code `(G.submatrix Subtype.val id).generatedBy` has support contained inside $E$. -/
theorem isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A E : Finset (Fin N)) :
    IsUniquelyErasureDecodable G A E ↔
      ∀ c ∈ (G.submatrix (Subtype.val : A → Fin N) id).generatedBy,
        (∀ j ∉ E, c j = 0) → c = 0 := by
  classical
  obtain ⟨uG, huG⟩ := hG
  have hmul_inv : G * (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val = 1 := by
    rw [← huG]; exact uG.mul_inv
  rw [isUniquelyErasureDecodable_iff_linearIndependent_rows, Fintype.linearIndependent_iff]
  constructor
  · intro hli c hc hvanish
    rw [Matrix.mem_generatedBy_iff] at hc
    rcases hc with ⟨a, rfl⟩
    have ha0 : a = 0 := by
      funext r
      refine hli a ?_ r
      ext ⟨j, hj⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, erasureSubmatrix,
        vecMul, dotProduct] using hvanish j hj
    rw [ha0, zero_vecMul]
  · intro hno a ha
    have hc_mem : a ᵥ* G.submatrix (Subtype.val : A → Fin N) id ∈
        (G.submatrix (Subtype.val : A → Fin N) id).generatedBy :=
      Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hc_zero : a ᵥ* G.submatrix (Subtype.val : A → Fin N) id = 0 := by
      apply hno _ hc_mem
      intro j hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, erasureSubmatrix,
        vecMul, dotProduct] using congrFun ha ⟨j, hj⟩
    let v : Fin N → ZMod 2 := fun i ↦ if h : i ∈ A then a ⟨i, h⟩ else 0
    have hvG : v ᵥ* G = 0 := by
      ext j
      rw [← congrFun hc_zero j]
      simp only [vecMul, dotProduct, submatrix_apply, id_eq]
      calc
        ∑ i : Fin N, v i * G i j = ∑ i ∈ A, v i * G i j := by
          refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
          intro i _ hi; simp [v, hi]
        _ = ∑ r ∈ A.attach, v r.1 * G r.1 j := (Finset.sum_attach A _).symm
        _ = ∑ r : A, a r * G r.1 j := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [v, r.2]
    have hv0 : v = 0 := by
      calc
        v = v ᵥ* (1 : Matrix (Fin N) (Fin N) (ZMod 2)) := (vecMul_one v).symm
        _ = v ᵥ* (G * (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val) := by rw [hmul_inv]
        _ = (v ᵥ* G) ᵥ* (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val :=
              (vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hvG, zero_vecMul]
    intro r
    simpa [v, r.2] using congrFun hv0 r.1

/-- **Noiseless exact recovery**: for any invertible generator $G$, linear decoding with zero
erasures ($E = \emptyset$) uniquely recovers every message $u$. -/
theorem isUniquelyErasureDecodable_empty {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A : Finset (Fin N)) :
    IsUniquelyErasureDecodable G A ∅ := by
  rw [isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in hG]
  intro c _ hvanish
  ext j
  exact hvanish j (Finset.notMem_empty j)

/-- **Minimum-distance single-trial recovery guarantee**: whenever $G$ is invertible and the
erasure count $|E|$ is strictly less than the minimum Hamming distance of the generated polar
code, BEC linear decoding uniquely recovers the message in a single trial. -/
theorem isUniquelyErasureDecodable_of_card_lt_hammingMinDist {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A E : Finset (Fin N))
    (hE : E.card < Set.hammingMinDist
      ((G.submatrix (Subtype.val : A → Fin N) id).generatedBy : Set (Fin N → ZMod 2))) :
    IsUniquelyErasureDecodable G A E := by
  rw [isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in hG]
  intro c hc hvanish
  by_contra hc0
  have hsub : Finset.univ.filter (fun j : Fin N ↦ c j ≠ 0) ⊆ E := by
    intro j hj
    by_contra hjE
    exact (Finset.mem_filter.mp hj).2 (hvanish j hjE)
  have hwt_le : hammingNorm c ≤ E.card := Finset.card_le_card hsub
  have hd_le : Set.hammingMinDist
      ((G.submatrix (Subtype.val : A → Fin N) id).generatedBy : Set (Fin N → ZMod 2)) ≤
      hammingNorm c :=
    Set.hammingMinDist_le_hammingNorm
      (G.submatrix (Subtype.val : A → Fin N) id).generatedBy.zero_mem hc hc0
  omega

/-- **Single-erasure guarantee for the paper's half-rate polar codes** (`paper.md`, Table 1):
for every $n \ge 0$ ($N = 2^{n+1}$) and every erasure pattern $E$ with $|E| \le 1$, linear
decoding uniquely recovers the message under both Eq. (20) ($G$) and Eq. (17) ($G_p$). -/
theorem halfRate_single_erasure_decodable (n : ℕ) {E : Finset (Fin (2 ^ (n + 1)))}
    (hE : E.card ≤ 1) :
    IsUniquelyErasureDecodable (polarGeneratorShuffle n) (halfRateInfoSet n) E ∧
    IsUniquelyErasureDecodable (polarGeneratorPerm (n + 1)) (halfRateInfoSet n) E := by
  have hd := hammingMinDist_halfRate_polarCode n
  constructor
  · apply isUniquelyErasureDecodable_of_card_lt_hammingMinDist (isUnit_polarGeneratorShuffle n)
    rw [← polarLinearCode_eq_generatedBy]
    omega
  · apply isUniquelyErasureDecodable_of_card_lt_hammingMinDist (isUnit_polarGeneratorPerm (n + 1))
    rw [← polarLinearCode_eq_generatedBy]
    omega

/-- **Rank / Singleton failure bound**: if more than $N - |A|$ codeword positions are erased
(so fewer than $|A|$ equations remain), unique linear decoding is impossible. -/
theorem not_isUniquelyErasureDecodable_of_card_gt {N : ℕ}
    (G : Matrix (Fin N) (Fin N) (ZMod 2)) (A E : Finset (Fin N))
    (hE : N - A.card < E.card) :
    ¬ IsUniquelyErasureDecodable G A E := by
  intro hdec
  have hli := (isUniquelyErasureDecodable_iff_linearIndependent_rows G A E).mp hdec
  have hcard_le := hli.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype, Fintype.card_coe] at hcard_le
  simp only [Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hcard_le
  have hleE : E.card ≤ N := (Finset.card_le_univ E).trans_eq (Fintype.card_fin N)
  omega

/-! ### 2. Erasure position dependence at fixed erasure count (`paper.md`, line 827) -/

/-- For the paper's half-rate polar code at any block length $N = 2^{n+1}$, **any** erasure set
$E$ consisting solely of even-indexed coordinates (up to $N / 2$ erasures!) is uniquely linearly
decodable. -/
theorem halfRate_even_erasures_decodable (n : ℕ) {E : Finset (Fin (2 ^ (n + 1)))}
    (hEven : ∀ j ∈ E, j.1 % 2 = 0) :
    IsUniquelyErasureDecodable (polarGeneratorShuffle n) (halfRateInfoSet n) E ∧
    IsUniquelyErasureDecodable (polarGeneratorPerm (n + 1)) (halfRateInfoSet n) E := by
  have hkey : ∀ c ∈ polarLinearCode (polarTransformMatrix (n + 1)) (oddRowInfoSet n),
      (∀ j ∉ E, c j = 0) → c = 0 := by
    intro c hc hvanish
    rw [mem_polarLinearCode_iff] at hc
    rcases hc with ⟨u, hu, rfl⟩
    let uOdd : Fin (2 ^ n) → ZMod 2 := fun r ↦ u (finProdTwoEquiv n (r, 1))
    have hu_even : ∀ r : Fin (2 ^ n), u (finProdTwoEquiv n (r, 0)) = 0 := fun r ↦ by
      apply hu
      rw [mem_oddRowInfoSet_iff]
      simp only [finProdTwoEquiv_apply, Fin.val_zero, add_zero]
      omega
    have hodd_vecMul : uOdd ᵥ* polarTransformMatrix n = 0 := by
      ext col
      have hnotE : finProdTwoEquiv n (col, 1) ∉ E := by
        intro hmem
        have hev := hEven _ hmem
        simp only [finProdTwoEquiv_apply, Fin.val_one] at hev
        omega
      have h0 := hvanish (finProdTwoEquiv n (col, 1)) hnotE
      have hcomp := polarTransformMatrix_succ_submatrix_finProdTwoEquiv n
      rw [Pi.zero_apply, ← h0]
      simp only [vecMul, dotProduct]
      rw [← (finProdTwoEquiv n).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fin.sum_univ_two, hu_even r, zero_mul, zero_add]
      have hent := congrFun (congrFun hcomp (r, 1)) (col, 1)
      simp only [submatrix_apply, kroneckerMap_apply, arikanKernel_apply, Fin.val_one,
        one_ne_zero, false_and, ↓reduceIte, mul_one] at hent
      rw [hent]
    have huOdd_zero : uOdd = 0 := by
      calc
        uOdd = (uOdd ᵥ* polarTransformMatrix n) ᵥ* polarTransformMatrix n :=
          (vecMul_polarTransformMatrix_vecMul n uOdd).symm
        _ = 0 := by rw [hodd_vecMul, zero_vecMul]
    have hu_zero : u = 0 := by
      ext i
      rw [← (finProdTwoEquiv n).apply_symm_apply i]
      rcases (finProdTwoEquiv n).symm i with ⟨r, a⟩
      fin_cases a
      · exact hu_even r
      · exact congrFun huOdd_zero r
    rw [hu_zero, zero_vecMul]
  have heq := halfRate_polarCode_perm_eq_shuffle n
  constructor
  · rw [isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in
      (isUnit_polarGeneratorShuffle n)]
    intro c hc hvanish
    rw [← polarLinearCode_eq_generatedBy, heq.2] at hc
    exact hkey c hc hvanish
  · rw [isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in
      (isUnit_polarGeneratorPerm (n + 1))]
    intro c hc hvanish
    rw [← polarLinearCode_eq_generatedBy, heq.1] at hc
    exact hkey c hc hvanish

/-- **Position dependence of linear decoding** (`paper.md`, line 827): for every block length
$N = 2^{n+1} \ge 4$ ($n \ge 1$), there exist two erasure sets $E_{\mathrm{good}} = \{0, 2\}$ and
$E_{\mathrm{bad}} = \{0, 1\}$ of the **same** cardinality $2$ such that $E_{\mathrm{good}}$ is
uniquely linearly decodable while $E_{\mathrm{bad}}$ fails unique decoding. -/
theorem halfRate_erasure_position_dependence {n : ℕ} (hn : 1 ≤ n) :
    ∃ E_good E_bad : Finset (Fin (2 ^ (n + 1))),
      E_good.card = 2 ∧ E_bad.card = 2 ∧
      IsUniquelyErasureDecodable (polarGeneratorShuffle n) (halfRateInfoSet n) E_good ∧
      ¬ IsUniquelyErasureDecodable (polarGeneratorShuffle n) (halfRateInfoSet n) E_bad := by
  have h4 : 4 ≤ 2 ^ (n + 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  let p0 : Fin (2 ^ (n + 1)) := ⟨0, by omega⟩
  let p1 : Fin (2 ^ (n + 1)) := ⟨1, by omega⟩
  let p2 : Fin (2 ^ (n + 1)) := ⟨2, by omega⟩
  have h02 : p0 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p0, p2] at this
  have h01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; simp [p0, p1] at this
  refine ⟨{p0, p2}, {p0, p1}, Finset.card_pair h02, Finset.card_pair h01, ?_, ?_⟩
  · refine (halfRate_even_erasures_decodable n ?_).1
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rfl
    · rw [Finset.mem_singleton.mp hj']
      simp [p2]
  · rw [isUniquelyErasureDecodable_iff_no_nonzero_codeword_supported_in
      (isUnit_polarGeneratorShuffle n)]
    push Not
    refine ⟨(polarTransformMatrix (n + 1)).row p1, ?_, ?_, ?_⟩
    · rw [← polarLinearCode_eq_generatedBy, (halfRate_polarCode_perm_eq_shuffle n).2,
        mem_polarLinearCode_iff]
      refine ⟨Pi.single p1 (1 : ZMod 2), fun i hi ↦ ?_, ?_⟩
      · exact Pi.single_eq_of_ne (M := fun _ : Fin (2 ^ (n + 1)) ↦ ZMod 2)
          (fun heq : i = p1 ↦ hi (by rw [heq, mem_oddRowInfoSet_iff]; simp [p1])) (1 : ZMod 2)
      · ext j; simp [vecMul, dotProduct, Pi.single_apply]
    · intro j hj
      rw [Matrix.row_apply, polarTransformMatrix_eq_zero_iff_testBit]
      intro hbit
      apply hj
      have hj_le : j.1 ≤ 1 := by
        by_contra hgt
        have hgt1 : 2 ≤ j.1 := by omega
        have hex : ∃ k ≥ 1, j.1.testBit k = true := by
          have hdiv_pos : 0 < j.1 / 2 := by omega
          have hne0 : j.1 / 2 ≠ 0 := hdiv_pos.ne'
          by_contra hall
          push Not at hall
          have hzero : j.1 / 2 = 0 := by
            refine Nat.eq_of_testBit_eq fun m ↦ ?_
            rw [Nat.zero_testBit, Nat.testBit_div_two]
            have hfalse := hall (m + 1) (by omega)
            cases h : j.1.testBit (m + 1)
            · rfl
            · exact (hfalse h).elim
          exact hne0 hzero
        rcases hex with ⟨k, hk1, hjk⟩
        have h1k := hbit k hjk
        have hk_false : (1 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (by
            calc
              1 < 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1)
        change (1 : ℕ).testBit k = true at h1k
        rw [hk_false] at h1k
        contradiction
      have hj_cases : j = p0 ∨ j = p1 := by
        have : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hj_cases with rfl | rfl <;> simp
    · intro h0
      have hp1 := congrFun h0 p1
      simp [Matrix.row_apply, polarTransformMatrix_diag] at hp1

/-! ### 3. Unmasked vs. masked bit-flip linear systems (Eq. (33), lines 642–688) -/

/-- Unmasked linear decoding system for an additive bit-flip channel $y = x + e$ over $\mathbb{F}_2$
(`paper.md`, Eq. (33)): solutions $u'$ matching frozen bits $f$ outside $A$ and satisfying
$u' G = y$ at every coordinate. -/
def bitFlipDecodeSolutions {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) (f y : Fin N → ZMod 2) : Set (Fin N → ZMod 2) :=
  { u' | (∀ i ∉ A, u' i = f i) ∧ u' ᵥ* G = y }

/-- **Unmasked bit-flip system consistency characterization**: for any generator matrix $G$,
transmitted vector $u$ matching $f$ off $A$, and additive error $e \in \mathbb{F}_2^N$, the
unmasked linear system $u' G = u G + e$ is consistent iff $e$ is itself a codeword in
`G_A.generatedBy`. -/
theorem bitFlipDecodeSolutions_nonempty_iff {N : ℕ}
    (G : Matrix (Fin N) (Fin N) (ZMod 2)) (A : Finset (Fin N))
    {f u : Fin N → ZMod 2} (hf : ∀ i ∉ A, u i = f i) (e : Fin N → ZMod 2) :
    (bitFlipDecodeSolutions G A f (u ᵥ* G + e)).Nonempty ↔
      e ∈ (G.submatrix (Subtype.val : A → Fin N) id).generatedBy := by
  classical
  constructor
  · rintro ⟨u', hf', hy'⟩
    rw [Matrix.mem_generatedBy_iff]
    refine ⟨fun r ↦ u' r.1 - u r.1, ?_⟩
    ext j
    have hdiff : ((u' - u) ᵥ* G) j = e j := by
      rw [sub_vecMul, Pi.sub_apply, hy', Pi.add_apply, add_sub_cancel_left]
    rw [← hdiff]
    simp only [vecMul, dotProduct, submatrix_apply, id_eq, Pi.sub_apply]
    calc
      ∑ r : A, (u' r.1 - u r.1) * G r.1 j
        = ∑ r ∈ A.attach, (u' r.1 - u r.1) * G r.1 j := by rw [Finset.univ_eq_attach]
      _ = ∑ i ∈ A, (u' i - u i) * G i j :=
            Finset.sum_attach A (fun i ↦ (u' i - u i) * G i j)
      _ = ∑ i : Fin N, (u' i - u i) * G i j := by
            refine Finset.sum_subset (Finset.subset_univ A) ?_
            intro i _ hi
            rw [hf' i hi, hf i hi, sub_self, zero_mul]
  · intro he
    rw [Matrix.mem_generatedBy_iff] at he
    rcases he with ⟨a, ha⟩
    let δ : Fin N → ZMod 2 := fun i ↦ if h : i ∈ A then a ⟨i, h⟩ else 0
    have hδG : δ ᵥ* G = e := by
      rw [← ha]
      ext j
      simp only [vecMul, dotProduct, submatrix_apply, id_eq]
      calc
        ∑ i : Fin N, δ i * G i j = ∑ i ∈ A, δ i * G i j := by
          refine (Finset.sum_subset (Finset.subset_univ A) ?_).symm
          intro i _ hi; simp [δ, hi]
        _ = ∑ r ∈ A.attach, δ r.1 * G r.1 j := (Finset.sum_attach A _).symm
        _ = ∑ r : A, a r * G r.1 j := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [δ, r.2]
    refine ⟨u + δ, fun i hi ↦ by simp [δ, hi, hf i hi], ?_⟩
    rw [add_vecMul, hδG]

/-- Unmasked linear decoding recovers the true message $u$ iff the additive error vector $e$ is
identically zero. -/
theorem bitFlipDecodeSolutions_eq_singleton_iff {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A : Finset (Fin N))
    {f u : Fin N → ZMod 2} (hf : ∀ i ∉ A, u i = f i) (e : Fin N → ZMod 2) :
    bitFlipDecodeSolutions G A f (u ᵥ* G + e) = {u} ↔ e = 0 := by
  obtain ⟨uG, huG⟩ := hG
  have hmul_inv : G * (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val = 1 := by
    rw [← huG]; exact uG.mul_inv
  constructor
  · intro h
    have hmem : u ∈ bitFlipDecodeSolutions G A f (u ᵥ* G + e) := by rw [h]; rfl
    have heq : u ᵥ* G = u ᵥ* G + e := hmem.2
    exact (add_left_cancel (by simpa using heq.symm : u ᵥ* G + e = u ᵥ* G + 0))
  · rintro rfl
    ext u'
    simp only [Set.mem_singleton_iff, add_zero, bitFlipDecodeSolutions, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hy⟩
      calc
        u' = u' ᵥ* (1 : Matrix (Fin N) (Fin N) (ZMod 2)) := (vecMul_one u').symm
        _ = (u' ᵥ* G) ᵥ* (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val := by
              rw [vecMul_vecMul, hmul_inv]
        _ = (u ᵥ* G) ᵥ* (uG⁻¹ : (Matrix (Fin N) (Fin N) (ZMod 2))ˣ).val := by rw [hy]
        _ = u := by rw [vecMul_vecMul, hmul_inv, vecMul_one]
    · rintro rfl
      exact ⟨hf, rfl⟩

/-- Masked flip-position linear system matching the paper's Gaussian-flip Mathematica code
(`yef = ReplacePart[x, tflip]`, `ye = ReplacePart[y, tflip]`, `Reduce[yef == ye, ...]`,
`paper.md`, lines 662–668): both sides are overwritten with `mask j` at flipped positions
$j \in E$. -/
def maskedFlipDecodeSolutions {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) (f : Fin N → ZMod 2) (E : Finset (Fin N))
    (mask y : Fin N → ZMod 2) : Set (Fin N → ZMod 2) :=
  { u' | (∀ i ∉ A, u' i = f i) ∧
      (fun j ↦ if j ∈ E then mask j else (u' ᵥ* G) j) =
      (fun j ↦ if j ∈ E then mask j else y j) }

/-- **Equivalence of masked bit-flip decoding and BEC erasure decoding**: replacing flipped
coordinates $E$ with the same value `mask j` on both sides of the linear system yields the exact
same solution set as BEC erasure decoding on $E$. -/
theorem maskedFlipDecodeSolutions_eq_erasureDecodeSolutions {N : ℕ}
    (G : Matrix (Fin N) (Fin N) (ZMod 2)) (A : Finset (Fin N)) (f : Fin N → ZMod 2)
    (E : Finset (Fin N)) (mask y : Fin N → ZMod 2) :
    maskedFlipDecodeSolutions G A f E mask y = erasureDecodeSolutions G A f E y := by
  ext u'
  simp only [maskedFlipDecodeSolutions, erasureDecodeSolutions, Set.mem_ofPred_eq, funext_iff]
  constructor
  · rintro ⟨hf, hfun⟩
    refine ⟨hf, fun j hj ↦ ?_⟩
    simpa [hj] using hfun j
  · rintro ⟨hf, hrec⟩
    refine ⟨hf, fun j ↦ ?_⟩
    by_cases hj : j ∈ E
    · simp [hj]
    · simp [hj, hrec j hj]

/-! ### 4. Repeated transmission and geometric expectation (`paper.md`, line 829) -/

/-- Exact single-trial BEC linear-decoding failure probability for generator $G$, information set
$A$, and i.i.d. erasure probability $\epsilon$. -/
noncomputable def becLinearDecodeFailProb {N : ℕ} (G : Matrix (Fin N) (Fin N) (ZMod 2))
    (A : Finset (Fin N)) (ε : ℝ) : ℝ :=
  ∑ E : Finset (Fin N),
    @ite ℝ (IsUniquelyErasureDecodable G A E) (Classical.propDecidable _)
      0 (ε ^ E.card * (1 - ε) ^ (N - E.card))

private lemma sum_bernoulli_subsets (N : ℕ) (p : ℝ) :
    ∑ E : Finset (Fin N), p ^ E.card * (1 - p) ^ (N - E.card) = 1 := by
  have hbin := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at hbin
  have hcard_sum :
      ∑ E : Finset (Fin N), p ^ E.card * (1 - p) ^ (N - E.card) =
        ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin N))))
      (t := Finset.range (N + 1))
      (g := fun E : Finset (Fin N) ↦ E.card)
      (f := fun E : Finset (Fin N) ↦ p ^ E.card * (1 - p) ^ (N - E.card))
      (fun E _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ E).trans_eq (by simp))))
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ E ∈ Finset.univ.filter (fun E : Finset (Fin N) ↦ E.card = k),
        p ^ E.card * (1 - p) ^ (N - E.card) = p ^ k * (1 - p) ^ (N - k) := by
      intro E hE
      rw [(Finset.mem_filter.mp hE).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpow : Finset.univ.filter (fun E : Finset (Fin N) ↦ E.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin N)) := by
      ext E
      simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard_sum]
  refine Eq.trans ?_ hbin.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For any invertible generator $G$ and erasure probability $\epsilon \in [0, 1)$, the
single-trial BEC linear-decoding failure probability lies in $[0, 1)$ (in fact $\le 1 -
(1 - \epsilon)^N$). -/
theorem becLinearDecodeFailProb_mem_Ico {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A : Finset (Fin N))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    0 ≤ becLinearDecodeFailProb G A ε ∧ becLinearDecodeFailProb G A ε < 1 := by
  classical
  have h1ε : 0 < 1 - ε := sub_pos.mpr h1
  constructor
  · rw [becLinearDecodeFailProb]
    refine Finset.sum_nonneg fun E _ ↦ ?_
    split_ifs
    · exact le_rfl
    · positivity
  · calc
      becLinearDecodeFailProb G A ε
        < ∑ E : Finset (Fin N), ε ^ E.card * (1 - ε) ^ (N - E.card) := by
          rw [becLinearDecodeFailProb]
          apply Finset.sum_lt_sum
          · intro E _
            split_ifs
            · positivity
            · exact le_rfl
          · refine ⟨∅, Finset.mem_univ ∅, ?_⟩
            simp only [isUniquelyErasureDecodable_empty hG A, ↓reduceIte, Finset.card_empty,
              pow_zero, Nat.sub_zero, one_mul]
            positivity
      _ = 1 := sum_bernoulli_subsets N ε

/-- **Exact geometric series for repeated transmission** (`paper.md`, line 829): for single-trial
failure probability $p_f \in [0, 1)$, the expected number of independent transmissions until the
first successful decoding is $\sum_{k=0}^\infty (k + 1) p_f^k (1 - p_f) = \frac{1}{1 - p_f}$. -/
theorem hasSum_geometric_transmissions {p_f : ℝ} (h0 : 0 ≤ p_f) (h1 : p_f < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (p_f ^ k * (1 - p_f))) (1 / (1 - p_f)) := by
  have hgeom : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * p_f ^ k) ((1 - p_f) ^ 2)⁻¹ := by
    have hmul := hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖p_f‖ < 1 by rw [Real.norm_of_nonneg h0]; exact h1)
    have hbase := hasSum_geometric_of_lt_one h0 h1
    have hadd := hmul.add hbase
    have hsum_val : p_f / (1 - p_f) ^ 2 + (1 - p_f)⁻¹ = ((1 - p_f) ^ 2)⁻¹ := by
      have hne : 1 - p_f ≠ 0 := (sub_pos.mpr h1).ne'
      field_simp [hne]
      ring
    rw [hsum_val] at hadd
    refine hadd.congr_fun fun k ↦ by ring
  have hscaled := hgeom.mul_right (1 - p_f)
  have hval : ((1 - p_f) ^ 2)⁻¹ * (1 - p_f) = 1 / (1 - p_f) := by
    have hne : 1 - p_f ≠ 0 := (sub_pos.mpr h1).ne'
    field_simp [hne]
  rw [hval] at hscaled
  refine hscaled.congr_fun fun k ↦ by
    push_cast
    ring

/-- **Expected number of repeated transmissions** (`paper.md`, line 829):
$\sum_{k=0}^{\infty} (k + 1) p_f^k (1 - p_f) = \frac{1}{1 - p_f}$. -/
theorem tsum_geometric_transmissions {p_f : ℝ} (h0 : 0 ≤ p_f) (h1 : p_f < 1) :
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (p_f ^ k * (1 - p_f)) = 1 / (1 - p_f) :=
  (hasSum_geometric_transmissions h0 h1).tsum_eq

/-- For any invertible generator $G$, information set $A$, and BEC erasure probability
$\epsilon \in [0, 1)$, the expected number of independent repeated transmissions to first
successful BEC linear decoding equals `1 / (1 - becLinearDecodeFailProb G A ε)` and is at least
$1$. -/
theorem expected_transmissions_becLinearDecode {N : ℕ}
    {G : Matrix (Fin N) (Fin N) (ZMod 2)} (hG : IsUnit G) (A : Finset (Fin N))
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) *
      (becLinearDecodeFailProb G A ε ^ k * (1 - becLinearDecodeFailProb G A ε))) =
      1 / (1 - becLinearDecodeFailProb G A ε) ∧
    1 ≤ 1 / (1 - becLinearDecodeFailProb G A ε) := by
  have hmem := becLinearDecodeFailProb_mem_Ico hG A h0 h1
  refine ⟨tsum_geometric_transmissions hmem.1 hmem.2, ?_⟩
  rw [one_le_div (sub_pos.mpr hmem.2)]
  linarith [hmem.1]

/-- Unconditional non-degenerate witness on the $N = 8$ half-rate polar code (`G[8]`, `paper.md`,
line 435): any single erasure decodes uniquely, erasure position dependence holds at weight $2$,
and at $\epsilon = 1 / 4$ the expected number of repeated transmissions is strictly greater than
$1$. -/
theorem linear_decoding_eight_witness :
    (∀ E : Finset (Fin 8), E.card ≤ 1 →
      IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E) ∧
    (∃ E_good E_bad : Finset (Fin 8),
      E_good.card = 2 ∧ E_bad.card = 2 ∧
      IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E_good ∧
      ¬ IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E_bad) ∧
    0 < becLinearDecodeFailProb (polarGeneratorShuffle 2) (halfRateInfoSet 2) (1 / 4) ∧
    becLinearDecodeFailProb (polarGeneratorShuffle 2) (halfRateInfoSet 2) (1 / 4) < 1 := by
  classical
  have hpos_dep := halfRate_erasure_position_dependence (n := 2) (by omega)
  have hmem := becLinearDecodeFailProb_mem_Ico (isUnit_polarGeneratorShuffle 2)
    (halfRateInfoSet 2) (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨fun E hE ↦ (halfRate_single_erasure_decodable 2 hE).1, hpos_dep, ?_, hmem.2⟩
  rcases hpos_dep with ⟨_, E_bad, _, _, _, hbad⟩
  rw [becLinearDecodeFailProb]
  have hterm_pos : (0 : ℝ) <
      (if IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E_bad
       then 0
       else (1 / 4 : ℝ) ^ E_bad.card * (1 - (1 / 4 : ℝ)) ^ (2 ^ (2 + 1) - E_bad.card)) := by
    simp only [hbad, ↓reduceIte]
    positivity
  have hle :
      (if IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E_bad
       then 0
       else (1 / 4 : ℝ) ^ E_bad.card * (1 - (1 / 4 : ℝ)) ^ (2 ^ (2 + 1) - E_bad.card)) ≤
      ∑ E : Finset (Fin (2 ^ (2 + 1))),
        if IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E
        then 0
        else (1 / 4 : ℝ) ^ E.card * (1 - (1 / 4 : ℝ)) ^ (2 ^ (2 + 1) - E.card) := by
    apply Finset.single_le_sum (f := fun E : Finset (Fin (2 ^ (2 + 1))) ↦
      if IsUniquelyErasureDecodable (polarGeneratorShuffle 2) (halfRateInfoSet 2) E
      then (0 : ℝ)
      else (1 / 4 : ℝ) ^ E.card * (1 - (1 / 4 : ℝ)) ^ (2 ^ (2 + 1) - E.card))
    · intro E _
      split_ifs <;> positivity
    · exact Finset.mem_univ E_bad
  exact lt_of_lt_of_le hterm_pos hle

end Papers.arxiv_2507_19695
