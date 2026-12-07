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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2502_19914.DihedralPowerGraph

/-!
# Five-Part Equitable Partition of the Power Graph of $D_{2pq}$

This module constructs the canonical five-part equitable vertex partition
$\{V_1, V_2, V_3, V_4, V_5\}$ of `DihedralGroup (p * q)` (order `2 * p * q`) for distinct primes
`p` and `q`, where:
- $V_1 = \{e\}$ has cardinality $1$,
- $V_2 = \{a^i : \gcd(i, pq) = 1\}$ has cardinality $\phi(pq) = (p - 1)(q - 1)$,
- $V_3 = \{a^{kp} : 1 \le k \le q - 1\}$ has cardinality $q - 1$,
- $V_4 = \{a^{lq} : 1 \le l \le p - 1\}$ has cardinality $p - 1$,
- $V_5 = \{a^i b : 0 \le i < pq\}$ has cardinality $pq$.

It proves the exact adjacency rules, vertex degrees, and simultaneous reindexing of the adjacency,
Laplacian, and signless Laplacian matrices of `dihedralPowerGraph (p * q)` into
`Matrix.shiftedBlockEquitableMatrix`.

## Main declarations

- `Papers.arxiv_2502_19914.dihedralPQBlockSizes`,
  `Papers.arxiv_2502_19914.dihedralPQAdjIntra`,
  `Papers.arxiv_2502_19914.dihedralPQAdjInter`,
  `Papers.arxiv_2502_19914.dihedralPQLapDiag`,
  `Papers.arxiv_2502_19914.dihedralPQLapIntra`,
  `Papers.arxiv_2502_19914.dihedralPQLapInter`: block parameters for the five-part equitable
  partition of `dihedralPowerGraph (p * q)`.
- `Papers.arxiv_2502_19914.dihedralPQPartitionEquiv`: explicit bijection between
  `Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)` and `DihedralGroup (p * q)`.
- `Papers.arxiv_2502_19914.reindex_dihedralPowerAdjMatrix_pq`,
  `Papers.arxiv_2502_19914.reindex_dihedralPowerLapMatrix_pq`,
  `Papers.arxiv_2502_19914.reindex_dihedralPowerSignlessLapMatrix_pq`: simultaneous block-diagonal
  equitable representations of $A(\mathcal{G}_{D_{2pq}})$, $\mathcal{L}(\mathcal{G}_{D_{2pq}})$,
  and $\mathcal{SL}(\mathcal{G}_{D_{2pq}})$.

## Source correspondence

Formalizes the vertex partition, adjacency matrix block decomposition,
degree matrix, Laplacian matrix, and signless Laplacian matrix in Section 4 of
`main.tex` (`arXiv:2502.19914v2`).

## Formalization Notes

In `main.tex` (`arXiv:2502.19914v2`), the displayed block Laplacian
matrix in Section 4 (line 428) omits the minus sign on the `(5, 1)` block (printing
`J_{pq × 1}` instead of `-J_{pq × 1}`), whereas the subsequent quotient matrix `B` uses `-1` in
entry `(5, 1)`. Here `dihedralPQLapInter` records the exact entry `-1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2502_19914

/-! ### 1. Block Parameters for the Five-Part Partition of $D_{2pq}$ -/

section Parameters

/-- The block sizes `[1, (p - 1) * (q - 1), q - 1, p - 1, p * q]` of the five-part vertex
partition `{V₁, V₂, V₃, V₄, V₅}` of `DihedralGroup (p * q)`. -/
def dihedralPQBlockSizes (p q : ℕ) : Fin 5 → ℕ :=
  ![1, (p - 1) * (q - 1), q - 1, p - 1, p * q]

/-- Definitional expansion of `dihedralPQBlockSizes`. -/
theorem dihedralPQBlockSizes_def (p q : ℕ) :
    dihedralPQBlockSizes p q = ![1, (p - 1) * (q - 1), q - 1, p - 1, p * q] := by
  unfold dihedralPQBlockSizes; rfl

/-- Entrywise evaluation of `dihedralPQBlockSizes`. -/
@[simp]
theorem dihedralPQBlockSizes_apply (p q : ℕ) (i : Fin 5) :
    dihedralPQBlockSizes p q i = ![1, (p - 1) * (q - 1), q - 1, p - 1, p * q] i := by
  unfold dihedralPQBlockSizes; rfl

/-- Each block size in `dihedralPQBlockSizes p q` is at least `1` when `p` and `q` are prime. -/
theorem one_le_dihedralPQBlockSizes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : Fin 5) :
    1 ≤ dihedralPQBlockSizes p q i := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpq1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hpq2 : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  fin_cases i <;> simp <;> omega

/-- Intra-block off-diagonal adjacency entries `[0, 1, 1, 1, 0]` on `{V₁, V₂, V₃, V₄, V₅}`. -/
def dihedralPQAdjIntra : Fin 5 → ℝ :=
  ![0, 1, 1, 1, 0]

/-- Definitional expansion of `dihedralPQAdjIntra`. -/
theorem dihedralPQAdjIntra_def :
    dihedralPQAdjIntra = ![0, 1, 1, 1, 0] := by
  unfold dihedralPQAdjIntra; rfl

/-- Entrywise evaluation of `dihedralPQAdjIntra`. -/
@[simp]
theorem dihedralPQAdjIntra_apply (i : Fin 5) :
    dihedralPQAdjIntra i = ![0, 1, 1, 1, 0] i := by
  unfold dihedralPQAdjIntra; rfl

/-- Inter-block adjacency matrix between distinct blocks among `{V₁, V₂, V₃, V₄, V₅}`. -/
def dihedralPQAdjInter : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 1, 1, 1;
     1, 0, 1, 1, 0;
     1, 1, 0, 0, 0;
     1, 1, 0, 0, 0;
     1, 0, 0, 0, 0]

/-- Definitional expansion of `dihedralPQAdjInter`. -/
theorem dihedralPQAdjInter_def :
    dihedralPQAdjInter =
      !![0, 1, 1, 1, 1;
         1, 0, 1, 1, 0;
         1, 1, 0, 0, 0;
         1, 1, 0, 0, 0;
         1, 0, 0, 0, 0] := by
  unfold dihedralPQAdjInter; rfl

/-- Entrywise evaluation of `dihedralPQAdjInter`. -/
@[simp]
theorem dihedralPQAdjInter_apply (i j : Fin 5) :
    dihedralPQAdjInter i j =
      !![0, 1, 1, 1, 1;
         1, 0, 1, 1, 0;
         1, 1, 0, 0, 0;
         1, 1, 0, 0, 0;
         1, 0, 0, 0, 0] i j := by
  unfold dihedralPQAdjInter; rfl

/-- Vertex degrees `[2pq - 1, pq - 1, pq - p, pq - q, 1]` on `{V₁, V₂, V₃, V₄, V₅}`. -/
def dihedralPQLapDiag (p q : ℕ) : Fin 5 → ℝ :=
  ![2 * ((p : ℝ) * q) - 1, (p : ℝ) * q - 1, (p : ℝ) * q - p, (p : ℝ) * q - q, 1]

/-- Definitional expansion of `dihedralPQLapDiag`. -/
theorem dihedralPQLapDiag_def (p q : ℕ) :
    dihedralPQLapDiag p q =
      ![2 * ((p : ℝ) * q) - 1, (p : ℝ) * q - 1, (p : ℝ) * q - p, (p : ℝ) * q - q, 1] := by
  unfold dihedralPQLapDiag; rfl

/-- Entrywise evaluation of `dihedralPQLapDiag`. -/
@[simp]
theorem dihedralPQLapDiag_apply (p q : ℕ) (i : Fin 5) :
    dihedralPQLapDiag p q i =
      ![2 * ((p : ℝ) * q) - 1, (p : ℝ) * q - 1, (p : ℝ) * q - p, (p : ℝ) * q - q, 1] i := by
  unfold dihedralPQLapDiag; rfl

/-- Intra-block off-diagonal Laplacian entries `[0, -1, -1, -1, 0]` on `{V₁, V₂, V₃, V₄, V₅}`. -/
def dihedralPQLapIntra : Fin 5 → ℝ :=
  ![0, -1, -1, -1, 0]

/-- Definitional expansion of `dihedralPQLapIntra`. -/
theorem dihedralPQLapIntra_def :
    dihedralPQLapIntra = ![0, -1, -1, -1, 0] := by
  unfold dihedralPQLapIntra; rfl

/-- Entrywise evaluation of `dihedralPQLapIntra`. -/
@[simp]
theorem dihedralPQLapIntra_apply (i : Fin 5) :
    dihedralPQLapIntra i = ![0, -1, -1, -1, 0] i := by
  unfold dihedralPQLapIntra; rfl

/-- Inter-block Laplacian matrix between distinct blocks among `{V₁, V₂, V₃, V₄, V₅}`. -/
def dihedralPQLapInter : Matrix (Fin 5) (Fin 5) ℝ :=
  !![ 0, -1, -1, -1, -1;
     -1,  0, -1, -1,  0;
     -1, -1,  0,  0,  0;
     -1, -1,  0,  0,  0;
     -1,  0,  0,  0,  0]

/-- Definitional expansion of `dihedralPQLapInter`. -/
theorem dihedralPQLapInter_def :
    dihedralPQLapInter =
      !![ 0, -1, -1, -1, -1;
         -1,  0, -1, -1,  0;
         -1, -1,  0,  0,  0;
         -1, -1,  0,  0,  0;
         -1,  0,  0,  0,  0] := by
  unfold dihedralPQLapInter; rfl

/-- Entrywise evaluation of `dihedralPQLapInter`. -/
@[simp]
theorem dihedralPQLapInter_apply (i j : Fin 5) :
    dihedralPQLapInter i j =
      !![ 0, -1, -1, -1, -1;
         -1,  0, -1, -1,  0;
         -1, -1,  0,  0,  0;
         -1, -1,  0,  0,  0;
         -1,  0,  0,  0,  0] i j := by
  unfold dihedralPQLapInter; rfl

end Parameters

/-! ### 2. Number-Theoretic Helpers on `ZMod (p * q)` -/

section ZModHelpers

private lemma neZero_mul_of_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : NeZero (p * q) :=
  ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩

private lemma zmod_mem_zmultiples_iff_gcd_dvd {n : ℕ} [NeZero n] (i j : ZMod n) :
    i ∈ AddSubgroup.zmultiples j ↔ Nat.gcd j.val n ∣ i.val := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    let m : ℕ := (k % (n : ℤ)).toNat
    have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    have hm_int : (m : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hn_pos.ne')
    have hdiv : (n : ℤ) ∣ k - (m : ℤ) := by
      rw [hm_int]
      exact ⟨k / n, by have := Int.emod_add_mul_ediv k n; linarith⟩
    have h0 : ((k - (m : ℤ) : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hdiv
    rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at h0
    have hval : ((m : ZMod n) * j).val = (m % n * j.val) % n := by
      rw [ZMod.val_mul, ZMod.val_natCast]
    have hcast : (k • j : ZMod n) = (m : ZMod n) * j := by
      simp only [zsmul_eq_mul, h0]
    rw [hcast, hval]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right j.val n)).mpr
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left j.val n) _)
  · rintro ⟨c, hc⟩
    refine ⟨(c : ℤ) * Nat.gcdA j.val n, ?_⟩
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hbez : (Nat.gcd j.val n : ℤ) =
        (j.val : ℤ) * Nat.gcdA j.val n + (n : ℤ) * Nat.gcdB j.val n :=
      Nat.gcd_eq_gcd_ab j.val n
    have hbez_mod : ((Nat.gcd j.val n : ℕ) : ZMod n) = j * (Nat.gcdA j.val n : ZMod n) := by
      have h := congrArg (Int.cast : ℤ → ZMod n) hbez
      simpa [ZMod.natCast_self] using h
    calc
      ((c : ZMod n) * (Nat.gcdA j.val n : ZMod n)) * j
        = (c : ZMod n) * (j * (Nat.gcdA j.val n : ZMod n)) := by ring
      _ = (c : ZMod n) * ((Nat.gcd j.val n : ℕ) : ZMod n) := by rw [← hbez_mod]
      _ = ((Nat.gcd j.val n * c : ℕ) : ZMod n) := by push_cast; ring
      _ = (i.val : ZMod n) := by rw [← hc]
      _ = i := ZMod.natCast_zmod_val i

private lemma zmod_powerGraph_adj_iff_gcd_dvd {n : ℕ} [NeZero n] (i j : ZMod n) :
    (zmodPowerGraph n).Adj (Multiplicative.ofAdd i) (Multiplicative.ofAdd j) ↔
      i ≠ j ∧ (Nat.gcd j.val n ∣ i.val ∨ Nat.gcd i.val n ∣ j.val) := by
  simp only [zmodPowerGraph_adj, Group.powerGraph_adj, ne_eq,
    Multiplicative.ofAdd.injective.ne_iff, Subgroup.mem_zpowers_iff]
  have h1 : (∃ k : ℤ, Multiplicative.ofAdd j ^ k = Multiplicative.ofAdd i) ↔
      i ∈ AddSubgroup.zmultiples j := by
    simp only [AddSubgroup.mem_zmultiples_iff, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff]
  have h2 : (∃ k : ℤ, Multiplicative.ofAdd i ^ k = Multiplicative.ofAdd j) ↔
      j ∈ AddSubgroup.zmultiples i := by
    simp only [AddSubgroup.mem_zmultiples_iff, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff]
  rw [h1, h2, zmod_mem_zmultiples_iff_gcd_dvd, zmod_mem_zmultiples_iff_gcd_dvd]

private def zmodCoprimeFinset (p q : ℕ) [NeZero (p * q)] : Finset (ZMod (p * q)) :=
  Finset.univ.filter fun i : ZMod (p * q) ↦ Nat.Coprime i.val (p * q)

private lemma card_zmodCoprimeFinset {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let : NeZero (p * q) := neZero_mul_of_prime hp hq
    (zmodCoprimeFinset p q).card = (p - 1) * (q - 1) := by
  intro hn0
  have hbij : (zmodCoprimeFinset p q).card =
      (Finset.filter (Nat.Coprime · (p * q)) (Finset.range (p * q))).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [zmodCoprimeFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.val_lt, hi⟩
    · intro i₁ _ i₂ _ h
      exact ZMod.val_injective (p * q) h
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨(m : ZMod (p * q)), ?_, ZMod.val_natCast_of_lt hm.1⟩
      simp only [zmodCoprimeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt hm.1]
      exact hm.2
  have hcomm : Finset.filter (Nat.Coprime · (p * q)) (Finset.range (p * q)) =
      Finset.filter (Nat.Coprime (p * q)) (Finset.range (p * q)) := by
    ext x
    simp [Nat.coprime_comm]
  rw [hbij, hcomm, ← Nat.totient_eq_card_coprime, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr
    (fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))),
    Nat.totient_prime hp, Nat.totient_prime hq]

private noncomputable def zmodCoprimeEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    [NeZero (p * q)] :
    Fin ((p - 1) * (q - 1)) ≃ zmodCoprimeFinset p q :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact card_zmodCoprimeFinset hp hq hpq)).symm

private def zmodMulPElem (p q : ℕ) (k : Fin (q - 1)) : ZMod (p * q) :=
  (((k.1 + 1) * p : ℕ) : ZMod (p * q))

private def zmodMulQElem (p q : ℕ) (l : Fin (p - 1)) : ZMod (p * q) :=
  (((l.1 + 1) * q : ℕ) : ZMod (p * q))

private lemma zmodMulPElem_val {p q : ℕ} (hp : p.Prime)
    (k : Fin (q - 1)) :
    (zmodMulPElem p q k).val = (k.1 + 1) * p := by
  have hk : k.1 + 1 < q := by have := k.2; omega
  have hlt : (k.1 + 1) * p < p * q := by
    rw [mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hk hp.pos
  exact ZMod.val_natCast_of_lt hlt

private lemma zmodMulQElem_val {p q : ℕ} (hq : q.Prime)
    (l : Fin (p - 1)) :
    (zmodMulQElem p q l).val = (l.1 + 1) * q := by
  have hl : l.1 + 1 < p := by have := l.2; omega
  have hlt : (l.1 + 1) * q < p * q := Nat.mul_lt_mul_of_pos_right hl hq.pos
  exact ZMod.val_natCast_of_lt hlt

private lemma gcd_zmodMulPElem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (k : Fin (q - 1)) :
    Nat.gcd (zmodMulPElem p q k).val (p * q) = p := by
  rw [zmodMulPElem_val hp k, mul_comm p q, Nat.gcd_mul_right,
    Nat.Coprime.gcd_eq_one, one_mul]
  refine (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hle : q ≤ k.1 + 1 := Nat.le_of_dvd (Nat.succ_pos k.1) hdvd
  have := k.2
  omega

private lemma gcd_zmodMulQElem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (l : Fin (p - 1)) :
    Nat.gcd (zmodMulQElem p q l).val (p * q) = q := by
  rw [zmodMulQElem_val hq l, Nat.gcd_mul_right,
    Nat.Coprime.gcd_eq_one, one_mul]
  refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hle : p ≤ l.1 + 1 := Nat.le_of_dvd (Nat.succ_pos l.1) hdvd
  have := l.2
  omega

end ZModHelpers

/-! ### 3. Explicit Five-Part Partition Equivalence -/

section PartitionEquiv

private noncomputable def dihedralPQPartitionFun {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)) → DihedralGroup (p * q)
  | ⟨0, _⟩ => DihedralGroup.r 0
  | ⟨1, k⟩ =>
    let : NeZero (p * q) := neZero_mul_of_prime hp hq
    DihedralGroup.r (zmodCoprimeEquiv hp hq hpq k).1
  | ⟨2, k⟩ => DihedralGroup.r (zmodMulPElem p q k)
  | ⟨3, l⟩ => DihedralGroup.r (zmodMulQElem p q l)
  | ⟨4, m⟩ => DihedralGroup.sr ((m.1 : ℕ) : ZMod (p * q))

private lemma dihedralPQPartitionFun_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    Function.Injective (dihedralPQPartitionFun hp hq hpq) := by
  let : NeZero (p * q) := neZero_mul_of_prime hp hq
  have hpq_gt1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have h1_ne_0 : ∀ k : Fin ((p - 1) * (q - 1)), (zmodCoprimeEquiv hp hq hpq k).1 ≠ 0 := by
    intro k h0
    have hcop := (Finset.mem_filter.mp (zmodCoprimeEquiv hp hq hpq k).2).2
    rw [h0, ZMod.val_zero, Nat.coprime_zero_left] at hcop
    omega
  have h2_ne_0 : ∀ k : Fin (q - 1), zmodMulPElem p q k ≠ 0 := by
    intro k h0
    have hv := zmodMulPElem_val hp k
    rw [h0, ZMod.val_zero] at hv
    exact absurd hv.symm (Nat.mul_ne_zero (Nat.succ_ne_zero k.1) hp.ne_zero)
  have h3_ne_0 : ∀ l : Fin (p - 1), zmodMulQElem p q l ≠ 0 := by
    intro l h0
    have hv := zmodMulQElem_val hq l
    rw [h0, ZMod.val_zero] at hv
    exact absurd hv.symm (Nat.mul_ne_zero (Nat.succ_ne_zero l.1) hq.ne_zero)
  have h1_ne_2 : ∀ (k₁ : Fin ((p - 1) * (q - 1))) (k₂ : Fin (q - 1)),
      (zmodCoprimeEquiv hp hq hpq k₁).1 ≠ zmodMulPElem p q k₂ := by
    intro k₁ k₂ heq
    have hcop := (Finset.mem_filter.mp (zmodCoprimeEquiv hp hq hpq k₁).2).2
    have hgcd := congrArg (fun x : ZMod (p * q) ↦ Nat.gcd x.val (p * q)) heq
    rw [hcop.gcd_eq_one, gcd_zmodMulPElem hp hq k₂] at hgcd
    exact hp.ne_one hgcd.symm
  have h1_ne_3 : ∀ (k₁ : Fin ((p - 1) * (q - 1))) (l : Fin (p - 1)),
      (zmodCoprimeEquiv hp hq hpq k₁).1 ≠ zmodMulQElem p q l := by
    intro k₁ l heq
    have hcop := (Finset.mem_filter.mp (zmodCoprimeEquiv hp hq hpq k₁).2).2
    have hgcd := congrArg (fun x : ZMod (p * q) ↦ Nat.gcd x.val (p * q)) heq
    rw [hcop.gcd_eq_one, gcd_zmodMulQElem hp hq l] at hgcd
    exact hq.ne_one hgcd.symm
  have h2_ne_3 : ∀ (k : Fin (q - 1)) (l : Fin (p - 1)),
      zmodMulPElem p q k ≠ zmodMulQElem p q l := by
    intro k l heq
    have hgcd := congrArg (fun x : ZMod (p * q) ↦ Nat.gcd x.val (p * q)) heq
    rw [gcd_zmodMulPElem hp hq k, gcd_zmodMulQElem hp hq l] at hgcd
    exact hpq hgcd
  rintro ⟨⟨_ | _ | _ | _ | _ | i, hi⟩, a⟩ ⟨⟨_ | _ | _ | _ | _ | j, hj⟩, b⟩ heq
  all_goals try omega
  · fin_cases a; fin_cases b; rfl
  · exact absurd (DihedralGroup.r.inj heq).symm (h1_ne_0 b)
  · exact absurd (DihedralGroup.r.inj heq).symm (h2_ne_0 b)
  · exact absurd (DihedralGroup.r.inj heq).symm (h3_ne_0 b)
  · cases heq
  · exact absurd (DihedralGroup.r.inj heq) (h1_ne_0 a)
  · have hab : a = b :=
      (zmodCoprimeEquiv hp hq hpq).injective (Subtype.ext (DihedralGroup.r.inj heq))
    subst hab; rfl
  · exact absurd (DihedralGroup.r.inj heq) (h1_ne_2 a b)
  · exact absurd (DihedralGroup.r.inj heq) (h1_ne_3 a b)
  · cases heq
  · exact absurd (DihedralGroup.r.inj heq) (h2_ne_0 a)
  · exact absurd (DihedralGroup.r.inj heq).symm (h1_ne_2 b a)
  · have hv := congrArg ZMod.val (DihedralGroup.r.inj heq)
    rw [zmodMulPElem_val hp a, zmodMulPElem_val hp b] at hv
    have hab : a.1 = b.1 := by
      have := Nat.eq_of_mul_eq_mul_right hp.pos hv
      omega
    have hab' : a = b := Fin.ext hab
    subst hab'; rfl
  · exact absurd (DihedralGroup.r.inj heq) (h2_ne_3 a b)
  · cases heq
  · exact absurd (DihedralGroup.r.inj heq) (h3_ne_0 a)
  · exact absurd (DihedralGroup.r.inj heq).symm (h1_ne_3 b a)
  · exact absurd (DihedralGroup.r.inj heq).symm (h2_ne_3 b a)
  · have hv := congrArg ZMod.val (DihedralGroup.r.inj heq)
    rw [zmodMulQElem_val hq a, zmodMulQElem_val hq b] at hv
    have hab : a.1 = b.1 := by
      have := Nat.eq_of_mul_eq_mul_right hq.pos hv
      omega
    have hab' : a = b := Fin.ext hab
    subst hab'; rfl
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · have hv := congrArg ZMod.val (DihedralGroup.sr.inj heq)
    have ha : a.1 < p * q := a.2
    have hb : b.1 < p * q := b.2
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    have hab : a = b := Fin.ext hv
    subst hab; rfl

/-- Explicit five-part partition equivalence between
`Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)` and `DihedralGroup (p * q)` for distinct primes
`p` and `q`. -/
noncomputable def dihedralPQPartitionEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)) ≃ DihedralGroup (p * q) := by
  let : NeZero (p * q) := neZero_mul_of_prime hp hq
  refine Equiv.ofBijective (dihedralPQPartitionFun hp hq hpq)
    ((Fintype.bijective_iff_injective_and_card (dihedralPQPartitionFun hp hq hpq)).mpr
      ⟨dihedralPQPartitionFun_injective hp hq hpq, ?_⟩)
  have hs0 : Fintype.card (Fin (dihedralPQBlockSizes p q 0)) = 1 := by simp
  have hs1 : Fintype.card (Fin (dihedralPQBlockSizes p q 1)) = (p - 1) * (q - 1) := by simp
  have hs2 : Fintype.card (Fin (dihedralPQBlockSizes p q 2)) = q - 1 := by simp
  have hs3 : Fintype.card (Fin (dihedralPQBlockSizes p q 3)) = p - 1 := by simp
  have hs4 : Fintype.card (Fin (dihedralPQBlockSizes p q 4)) = p * q := by simp
  rw [Fintype.card_sigma, DihedralGroup.card, Fin.sum_univ_five]
  rw [hs0, hs1, hs2, hs3, hs4]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  zify [hp1, hq1]
  ring

private lemma dihedralPQPartitionEquiv_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)) :
    dihedralPQPartitionEquiv hp hq hpq x = dihedralPQPartitionFun hp hq hpq x := by
  unfold dihedralPQPartitionEquiv
  exact Equiv.ofBijective_apply _ _ x

end PartitionEquiv

/-! ### 4. Adjacency Rules and Simultaneous Equitable Matrix Reindexing -/

section EquitableReindex

private lemma zmod_ne_zero_of_gcd_lt {n : ℕ} {x : ZMod n}
    (h : Nat.gcd x.val n < n) : x ≠ 0 := by
  intro h0
  rw [h0, ZMod.val_zero, Nat.gcd_zero_left] at h
  omega

private lemma fin5_gcd_dvd_iff_adj {p q : ℕ} [NeZero (p * q)] (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {i j : Fin 5} (hi4 : i ≠ 4) (hj4 : j ≠ 4) (h00 : ¬(i = 0 ∧ j = 0))
    {xi xj : ZMod (p * q)}
    (hxi : Nat.gcd xi.val (p * q) = ![p * q, 1, p, q, 0] i)
    (hxj : Nat.gcd xj.val (p * q) = ![p * q, 1, p, q, 0] j) :
    (![p * q, 1, p, q, 0] j ∣ xi.val ∨ ![p * q, 1, p, q, 0] i ∣ xj.val) ↔
      (if i = j then dihedralPQAdjIntra i else dihedralPQAdjInter i j) = 1 := by
  have hp_not_dvd_q : ¬(p ∣ q) := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hq_not_dvd_p : ¬(q ∣ p) := fun h ↦ hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hval0_of_0 : ∀ {z : ZMod (p * q)}, Nat.gcd z.val (p * q) = p * q → z.val = 0 := by
    intro z hz
    have hdvd := Nat.gcd_dvd_left z.val (p * q)
    rw [hz] at hdvd
    have hlt := z.val_lt
    by_contra hne0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd
    omega
  have hp_of_2 : ∀ {z : ZMod (p * q)}, Nat.gcd z.val (p * q) = p → p ∣ z.val := by
    intro z hz; have h := Nat.gcd_dvd_left z.val (p * q); rwa [hz] at h
  have hq_of_3 : ∀ {z : ZMod (p * q)}, Nat.gcd z.val (p * q) = q → q ∣ z.val := by
    intro z hz; have h := Nat.gcd_dvd_left z.val (p * q); rwa [hz] at h
  have hnot_q_of_2 : ∀ {z : ZMod (p * q)}, Nat.gcd z.val (p * q) = p → ¬(q ∣ z.val) := by
    intro z hz hq_dvd
    have : q ∣ Nat.gcd z.val (p * q) := Nat.dvd_gcd hq_dvd (dvd_mul_left q p)
    rw [hz] at this
    exact hq_not_dvd_p this
  have hnot_p_of_3 : ∀ {z : ZMod (p * q)}, Nat.gcd z.val (p * q) = q → ¬(p ∣ z.val) := by
    intro z hz hp_dvd
    have : p ∣ Nat.gcd z.val (p * q) := Nat.dvd_gcd hp_dvd (dvd_mul_right p q)
    rw [hz] at this
    exact hp_not_dvd_q this
  fin_cases i <;> fin_cases j <;>
    simp_all [dihedralPQAdjIntra, dihedralPQAdjInter]

private lemma dihedralPQPartitionEquiv_adj_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (u v : Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i)) :
    (dihedralPowerGraph (p * q)).Adj
        (dihedralPQPartitionEquiv hp hq hpq u) (dihedralPQPartitionEquiv hp hq hpq v) ↔
      u ≠ v ∧
        (if u.1 = v.1 then dihedralPQAdjIntra u.1 else dihedralPQAdjInter u.1 v.1) = 1 := by
  let : NeZero (p * q) := neZero_mul_of_prime hp hq
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hne_iff :
      dihedralPQPartitionEquiv hp hq hpq u ≠ dihedralPQPartitionEquiv hp hq hpq v ↔ u ≠ v :=
    (dihedralPQPartitionEquiv hp hq hpq).injective.ne_iff
  have hgcd_eq : ∀ (i : Fin 5) (a : Fin (dihedralPQBlockSizes p q i)),
      (∃ x : ZMod (p * q), i ≠ 4 ∧
        dihedralPQPartitionEquiv hp hq hpq ⟨i, a⟩ = DihedralGroup.r x ∧
        Nat.gcd x.val (p * q) = ![p * q, 1, p, q, 0] i) ∨
      (∃ y : ZMod (p * q), i = 4 ∧
        dihedralPQPartitionEquiv hp hq hpq ⟨i, a⟩ = DihedralGroup.sr y) := by
    intro i a
    rw [dihedralPQPartitionEquiv_apply]
    fin_cases i
    · exact Or.inl ⟨0, by decide, rfl, by simp⟩
    · exact Or.inl ⟨(zmodCoprimeEquiv hp hq hpq a).1, by decide, rfl,
        (Finset.mem_filter.mp (zmodCoprimeEquiv hp hq hpq a).2).2.gcd_eq_one⟩
    · exact Or.inl ⟨zmodMulPElem p q a, by decide, rfl, gcd_zmodMulPElem hp hq a⟩
    · exact Or.inl ⟨zmodMulQElem p q a, by decide, rfl, gcd_zmodMulQElem hp hq a⟩
    · exact Or.inr ⟨((a.1 : ℕ) : ZMod (p * q)), rfl, rfl⟩
  rcases hgcd_eq u.1 u.2 with ⟨xu, hi4, hxu_eq, hxu_gcd⟩ | ⟨yu, hi4, hyu_eq⟩ <;>
    rcases hgcd_eq v.1 v.2 with ⟨xv, hj4, hxv_eq, hxv_gcd⟩ | ⟨yv, hj4, hyv_eq⟩
  · rw [hxu_eq, hxv_eq, dihedralPowerGraph_adj_r_iff, zmod_powerGraph_adj_iff_gcd_dvd,
      hxu_gcd, hxv_gcd]
    have hrx_ne : (DihedralGroup.r xu ≠ DihedralGroup.r xv) ↔ u ≠ v := by
      rw [← hxu_eq, ← hxv_eq]
      exact hne_iff
    rw [ne_eq, DihedralGroup.r.injEq, ← ne_eq] at hrx_ne
    rw [hrx_ne]
    refine and_congr_right fun hne ↦ ?_
    have h00 : ¬(u.1 = 0 ∧ v.1 = 0) := by
      rintro ⟨hi0, hj0⟩
      rcases u with ⟨i, a⟩
      rcases v with ⟨j, b⟩
      subst hi0 hj0
      have hab : a = b := Fin.ext (by have := a.2; have := b.2; simp at *; omega)
      subst hab
      exact absurd rfl hne
    exact fin5_gcd_dvd_iff_adj hp hq hpq hi4 hj4 h00 hxu_gcd hxv_gcd
  · rw [hxu_eq, hyv_eq, SimpleGraph.adj_comm, dihedralPowerGraph_adj_sr_r_iff]
    have hne : u ≠ v := by
      intro huv
      rw [huv, hyv_eq] at hxu_eq
      cases hxu_eq
    rcases u with ⟨i, _⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hxu_gcd
      have hxu0 : xu = 0 := by
        have hdvd := Nat.gcd_dvd_left xu.val (p * q)
        rw [hxu_gcd] at hdvd
        by_contra hne0
        have hpos : 0 < xu.val := Nat.pos_of_ne_zero fun hz ↦ hne0 ((ZMod.val_eq_zero xu).mp hz)
        have hle := Nat.le_of_dvd hpos hdvd
        have := xu.val_lt
        omega
      simpa [hxu0, hj4] using hne
    · rw [show ![p * q, 1, p, q, 0] _ = 1 from rfl] at hxu_gcd
      have hxu0 := zmod_ne_zero_of_gcd_lt (by rw [hxu_gcd]; nlinarith)
      simp [hxu0, hj4]
    · rw [show ![p * q, 1, p, q, 0] _ = p from rfl] at hxu_gcd
      have hxu0 := zmod_ne_zero_of_gcd_lt (by rw [hxu_gcd]; nlinarith)
      simp [hxu0, hj4]
    · rw [show ![p * q, 1, p, q, 0] _ = q from rfl] at hxu_gcd
      have hxu0 := zmod_ne_zero_of_gcd_lt (by rw [hxu_gcd]; nlinarith)
      simp [hxu0, hj4]
    · exact absurd rfl hi4
  · rw [hyu_eq, hxv_eq, dihedralPowerGraph_adj_sr_r_iff]
    have hne : u ≠ v := by
      intro huv
      rw [huv, hxv_eq] at hyu_eq
      cases hyu_eq
    rcases v with ⟨j, _⟩
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hxv_gcd
      have hxv0 : xv = 0 := by
        have hdvd := Nat.gcd_dvd_left xv.val (p * q)
        rw [hxv_gcd] at hdvd
        by_contra hne0
        have hpos : 0 < xv.val := Nat.pos_of_ne_zero fun hz ↦ hne0 ((ZMod.val_eq_zero xv).mp hz)
        have hle := Nat.le_of_dvd hpos hdvd
        have := xv.val_lt
        omega
      simpa [hxv0, hi4] using hne
    · rw [show ![p * q, 1, p, q, 0] _ = 1 from rfl] at hxv_gcd
      have hxv0 := zmod_ne_zero_of_gcd_lt (by rw [hxv_gcd]; nlinarith)
      simp [hxv0, hi4]
    · rw [show ![p * q, 1, p, q, 0] _ = p from rfl] at hxv_gcd
      have hxv0 := zmod_ne_zero_of_gcd_lt (by rw [hxv_gcd]; nlinarith)
      simp [hxv0, hi4]
    · rw [show ![p * q, 1, p, q, 0] _ = q from rfl] at hxv_gcd
      have hxv0 := zmod_ne_zero_of_gcd_lt (by rw [hxv_gcd]; nlinarith)
      simp [hxv0, hi4]
    · exact absurd rfl hj4
  · rw [hyu_eq, hyv_eq, hi4, hj4]
    simp only [dihedralPowerGraph_not_adj_sr_sr, false_iff, not_and]
    intro _
    simp

/-- Reindexing `dihedralPowerAdjMatrix (p * q) ℝ` along `dihedralPQPartitionEquiv` produces
`Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q) 0 dihedralPQAdjIntra`
`dihedralPQAdjInter`. -/
theorem reindex_dihedralPowerAdjMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let e := dihedralPQPartitionEquiv hp hq hpq
    Matrix.reindex e.symm e.symm (dihedralPowerAdjMatrix (p * q) ℝ) =
      Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q) 0
        dihedralPQAdjIntra dihedralPQAdjInter := by
  intro hn0 e
  classical
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    dihedralPowerAdjMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    rw [dihedralPQPartitionEquiv_adj_iff hp hq hpq u v]
    simp only [huv, ne_eq, not_false_eq_true, true_and]
    by_cases h1 : u.1 = v.1
    · simp only [h1, ↓reduceIte]
      rw [← h1]
      rcases u with ⟨i, _⟩
      fin_cases i <;> simp
    · simp only [h1, ↓reduceIte]
      rcases u with ⟨i, _⟩
      rcases v with ⟨j, _⟩
      fin_cases i <;> fin_cases j <;> simp

private lemma quotient_adj_row_sum_eq_lapDiag {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (i : Fin 5) :
    ∑ j : Fin 5,
      Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q) 0
        dihedralPQAdjIntra dihedralPQAdjInter i j =
      dihedralPQLapDiag p q i := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hq2 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hpq1 : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  rw [Fin.sum_univ_five]
  fin_cases i <;>
    simp [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hq1,
      Nat.cast_sub hp2, Nat.cast_sub hq2, Nat.cast_sub hpq1] <;>
    ring

private lemma reindex_dihedralPowerDegMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let e := dihedralPQPartitionEquiv hp hq hpq
    Matrix.reindex e.symm e.symm (dihedralPowerDegMatrix (p * q) ℝ) =
      Matrix.diagonal fun u : Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i) ↦
        dihedralPQLapDiag p q u.1 := by
  intro hn0 e
  classical
  have hA := reindex_dihedralPowerAdjMatrix_pq hp hq hpq
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    dihedralPowerDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    have hdeg : ((dihedralPowerGraph (p * q)).degree (e u) : ℝ) =
        ∑ w : DihedralGroup (p * q), dihedralPowerAdjMatrix (p * q) ℝ (e u) w := by
      simp only [dihedralPowerAdjMatrix_apply, Finset.sum_boole, Nat.cast_inj]
      exact congrArg Finset.card (Finset.ext fun w ↦ by simp)
    have hsum : ∑ w : DihedralGroup (p * q), dihedralPowerAdjMatrix (p * q) ℝ (e u) w =
        ∑ x : Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i),
          dihedralPowerAdjMatrix (p * q) ℝ (e u) (e x) :=
      (Equiv.sum_comp e fun w ↦ dihedralPowerAdjMatrix (p * q) ℝ (e u) w).symm
    rw [hdeg, hsum]
    have hcongr : ∑ x : Σ i : Fin 5, Fin (dihedralPQBlockSizes p q i),
        dihedralPowerAdjMatrix (p * q) ℝ (e u) (e x) =
        ∑ j : Fin 5,
          Matrix.shiftedBlockEquitableQuotient (dihedralPQBlockSizes p q) 0
            dihedralPQAdjIntra dihedralPQAdjInter u.1 j := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : ∀ a : Fin (dihedralPQBlockSizes p q j),
          dihedralPowerAdjMatrix (p * q) ℝ (e u) (e ⟨j, a⟩) =
            Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q) 0
              dihedralPQAdjIntra dihedralPQAdjInter u ⟨j, a⟩ := fun a ↦ by
        have h := congrFun (congrFun hA u) ⟨j, a⟩
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply] using h
      simp_rw [hentry]
      have hpart := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
        (dihedralPQBlockSizes p q) 0 dihedralPQAdjIntra dihedralPQAdjInter u j
      rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single j] at hpart
      · simpa using hpart
      · intro j' _ hj'; simp [hj']
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hcongr]
    exact quotient_adj_row_sum_eq_lapDiag hp hq u.1
  · have heuv : e u ≠ e v := e.injective.ne huv
    simp [huv, heuv]

/-- Reindexing `dihedralPowerLapMatrix (p * q) ℝ` along `dihedralPQPartitionEquiv` produces
`Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q) (dihedralPQLapDiag p q)
dihedralPQLapIntra dihedralPQLapInter`. -/
theorem reindex_dihedralPowerLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let e := dihedralPQPartitionEquiv hp hq hpq
    Matrix.reindex e.symm e.symm (dihedralPowerLapMatrix (p * q) ℝ) =
      Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q)
        (dihedralPQLapDiag p q) dihedralPQLapIntra dihedralPQLapInter := by
  intro hn0 e
  have hD := reindex_dihedralPowerDegMatrix_pq hp hq hpq
  have hA := reindex_dihedralPowerAdjMatrix_pq hp hq hpq
  rw [dihedralPowerLapMatrix_eq_sub]
  ext u v
  have hDu := congrFun (congrFun hD u) v
  have hAu := congrFun (congrFun hA u) v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.shiftedBlockEquitableMatrix_apply] at hDu hAu ⊢
  rw [hDu, hAu]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte, zero_sub]
    by_cases h1 : u.1 = v.1
    · simp only [h1, ↓reduceIte]
      rw [← h1]
      rcases u with ⟨i, _⟩
      fin_cases i <;> simp
    · simp only [h1, ↓reduceIte]
      rcases u with ⟨i, _⟩
      rcases v with ⟨j, _⟩
      fin_cases i <;> fin_cases j <;> simp

/-- Reindexing `dihedralPowerSignlessLapMatrix (p * q) ℝ` along `dihedralPQPartitionEquiv` produces
`Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q) (dihedralPQLapDiag p q)
dihedralPQAdjIntra dihedralPQAdjInter`. -/
theorem reindex_dihedralPowerSignlessLapMatrix_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let e := dihedralPQPartitionEquiv hp hq hpq
    Matrix.reindex e.symm e.symm (dihedralPowerSignlessLapMatrix (p * q) ℝ) =
      Matrix.shiftedBlockEquitableMatrix (dihedralPQBlockSizes p q)
        (dihedralPQLapDiag p q) dihedralPQAdjIntra dihedralPQAdjInter := by
  intro hn0 e
  have hD := reindex_dihedralPowerDegMatrix_pq hp hq hpq
  have hA := reindex_dihedralPowerAdjMatrix_pq hp hq hpq
  rw [dihedralPowerSignlessLapMatrix_eq_add]
  ext u v
  have hDu := congrFun (congrFun hD u) v
  have hAu := congrFun (congrFun hA u) v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.shiftedBlockEquitableMatrix_apply] at hDu hAu ⊢
  rw [hDu, hAu]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

end EquitableReindex

end Papers.arxiv_2502_19914
