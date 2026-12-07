module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca, Ken Ono, and Wei-Lun Tsai,
"Do perfect powers repel partition numbers?", arXiv:2501.03754v2,
https://arxiv.org/abs/2501.03754v2. Original paper copyright (c) 2025 Mircea Merca, Ken Ono,
and Wei-Lun Tsai, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.Diophantine.PrimePowerGap

/-!
# Partition Recurrence, Explicit Evaluations, and Disjointness from Prime-Power Gaps

This module develops the computational and enumerative partition-number foundations for the
formalization of Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect powers repel partition
numbers?* (`arXiv:2501.03754v2`), proved under standard Lean axioms:

1. **Euler's pentagonal recurrence in the $(3 k^2 + k) / 2$ convention**:
   `Papers.arxiv_2501_03754.secondPentagonal` defines the generalized pentagonal numbers
   $\omega(-k) = (3 k^2 + k) / 2$ for $k \in \mathbb{Z}$, and
   `Papers.arxiv_2501_03754.card_partition_eq_sum_secondPentagonal` establishes Euler's recurrence
   $p(n) = \sum_{k \ne 0} (-1)^{k + 1} p(n - (3 k^2 + k) / 2)$ for $n \ge 1$ by reindexing
   `Nat.Partition.card_partition_eq_sum_pentagonal` under $k \mapsto -k$.
2. **Kernel-verified table of partition numbers $p(0), \dots, p(192)$**:
   `Papers.arxiv_2501_03754.smallPartitionArray` and `Papers.arxiv_2501_03754.smallPartitionVal`
   store the exact values of $p(n)$ for $0 \le n \le 192$. Using the quadratic pentagonal bound
   `Papers.arxiv_2501_03754.mem_Icc_twelve_of_pentagonal_le` (restricting Euler's recurrence to the
   at most $24$ nonzero indices in $[-12, 12]$) and strong induction, we prove
   `Papers.arxiv_2501_03754.smallPartitionVal_eq_card_partition` and
   `Papers.arxiv_2501_03754.card_partition_eq_smallPartitionArray_getD`, together with explicit
   evaluations for $0 \le n \le 20$ and highlighted values up to $p(192) = 1987276856363$.
3. **Disjointness from the Bennett–Siksek perfect-power value set**:
   Combining monotonicity of $p(n)$ above $p(192) = 1987276856363 > 12545^3 = 1974294778625$ with
   the verified table for $n \le 192$, we prove
   `Papers.arxiv_2501_03754.lt_card_partition_of_mem_bennettSiksekPowerValues` and
   `Papers.arxiv_2501_03754.card_partition_notMem_bennettSiksekPowerValues`, confirming that no
   partition number $p(n)$ lies in `PaperLib.Nat.bennettSiksekPowerValues`.

## Main declarations

- `Papers.arxiv_2501_03754.secondPentagonal`, `Papers.arxiv_2501_03754.secondPentagonal_def`,
  `Papers.arxiv_2501_03754.secondPentagonal_zero`, `Papers.arxiv_2501_03754.secondPentagonal_neg`,
  `Papers.arxiv_2501_03754.two_mul_natCast_secondPentagonal`,
  `Papers.arxiv_2501_03754.natCast_secondPentagonal_eq_div`,
  `Papers.arxiv_2501_03754.card_partition_eq_sum_secondPentagonal`
- `Papers.arxiv_2501_03754.smallPartitionArray`, `Papers.arxiv_2501_03754.smallPartitionVal`,
  `Papers.arxiv_2501_03754.smallPartitionVal_def`,
  `Papers.arxiv_2501_03754.mem_Icc_twelve_of_pentagonal_le`,
  `Papers.arxiv_2501_03754.card_partition_eq_sum_pentagonal_Icc_twelve`,
  `Papers.arxiv_2501_03754.smallPartitionVal_eq_card_partition`,
  `Papers.arxiv_2501_03754.card_partition_eq_smallPartitionArray_getD`
- `Papers.arxiv_2501_03754.card_partition_small_table`,
  `Papers.arxiv_2501_03754.card_partition_zero`, `Papers.arxiv_2501_03754.card_partition_one`,
  `Papers.arxiv_2501_03754.card_partition_four`, `Papers.arxiv_2501_03754.card_partition_seven`,
  `Papers.arxiv_2501_03754.card_partition_ten`, `Papers.arxiv_2501_03754.card_partition_thirteen`,
  `Papers.arxiv_2501_03754.card_partition_fifteen`,
  `Papers.arxiv_2501_03754.card_partition_sixteen`,
  `Papers.arxiv_2501_03754.card_partition_nineteen`,
  `Papers.arxiv_2501_03754.card_partition_twenty`, `Papers.arxiv_2501_03754.card_partition_thirty`,
  `Papers.arxiv_2501_03754.card_partition_thirty_five`,
  `Papers.arxiv_2501_03754.card_partition_forty`, `Papers.arxiv_2501_03754.card_partition_fifty`,
  `Papers.arxiv_2501_03754.card_partition_192`
- `Papers.arxiv_2501_03754.lt_card_partition_of_mem_bennettSiksekPowerValues`,
  `Papers.arxiv_2501_03754.card_partition_notMem_bennettSiksekPowerValues`

## Source correspondence

Source file: `main.tex` (`arXiv:2501.03754v2`):
- Introduction, Euler's pentagonal recurrence (lines 269–272):
  `Papers.arxiv_2501_03754.secondPentagonal`,
  `Papers.arxiv_2501_03754.two_mul_natCast_secondPentagonal`,
  `Papers.arxiv_2501_03754.natCast_secondPentagonal_eq_div`,
  `Papers.arxiv_2501_03754.card_partition_eq_sum_secondPentagonal`.
- Proof of the prime-power gap exclusion for $p(n)$, finite verification that no element of
  `PaperLib.Nat.bennettSiksekPowerValues` is a partition number (line 329):
  `Papers.arxiv_2501_03754.smallPartitionArray`, `Papers.arxiv_2501_03754.smallPartitionVal`,
  `Papers.arxiv_2501_03754.smallPartitionVal_eq_card_partition`,
  `Papers.arxiv_2501_03754.card_partition_eq_smallPartitionArray_getD`,
  `Papers.arxiv_2501_03754.lt_card_partition_of_mem_bennettSiksekPowerValues`,
  `Papers.arxiv_2501_03754.card_partition_notMem_bennettSiksekPowerValues`.
- Worked examples, remarks, near-miss scan, and sample tables of $p(n)$ (lines 332–395):
  `Papers.arxiv_2501_03754.card_partition_small_table`,
  `Papers.arxiv_2501_03754.card_partition_ten`, `Papers.arxiv_2501_03754.card_partition_thirteen`,
  `Papers.arxiv_2501_03754.card_partition_fifteen`,
  `Papers.arxiv_2501_03754.card_partition_sixteen`,
  `Papers.arxiv_2501_03754.card_partition_nineteen`,
  `Papers.arxiv_2501_03754.card_partition_twenty`, `Papers.arxiv_2501_03754.card_partition_thirty`,
  `Papers.arxiv_2501_03754.card_partition_thirty_five`,
  `Papers.arxiv_2501_03754.card_partition_forty`, `Papers.arxiv_2501_03754.card_partition_fifty`,
  `Papers.arxiv_2501_03754.card_partition_192`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Nat.Partition

namespace Papers.arxiv_2501_03754

/-! ### 1. Euler's Recurrence in the $(3 k^2 + k) / 2$ Convention -/

/-- Generalized pentagonal number $\omega(-k) = (3 k^2 + k) / 2$ for $k \in \mathbb{Z}$, matching
the index sign convention $p(n) = \sum_{k \ne 0} (-1)^{k + 1} p(n - (3 k^2 + k) / 2)$. -/
@[expose]
def secondPentagonal (k : ℤ) : ℕ :=
  pentagonal (-k)

/-- Definitional unfolding of `Papers.arxiv_2501_03754.secondPentagonal`. -/
theorem secondPentagonal_def (k : ℤ) : secondPentagonal k = pentagonal (-k) :=
  rfl

@[simp, grind =]
theorem secondPentagonal_zero : secondPentagonal 0 = 0 := by
  rw [secondPentagonal_def, neg_zero, pentagonal_def]
  rfl

@[simp, grind =]
theorem secondPentagonal_neg (k : ℤ) : secondPentagonal (-k) = pentagonal k := by
  simp [secondPentagonal_def]

/-- Twice `secondPentagonal k` over $\mathbb{Z}$ equals $3 k^2 + k$. -/
theorem two_mul_natCast_secondPentagonal (k : ℤ) :
    2 * (secondPentagonal k : ℤ) = 3 * k ^ 2 + k := by
  rw [secondPentagonal_def, two_mul_natCast_pentagonal_neg]
  ring

/-- Over $\mathbb{Z}$, `secondPentagonal k` equals $(3 k^2 + k) / 2$. -/
theorem natCast_secondPentagonal_eq_div (k : ℤ) :
    (secondPentagonal k : ℤ) = (3 * k ^ 2 + k) / 2 := by
  have h := two_mul_natCast_secondPentagonal k
  omega

private lemma negOnePow_neg_sub_one_eq_add_one (k : ℤ) :
    Int.negOnePow (-k - 1) = Int.negOnePow (k + 1) := by
  have hprod : Int.negOnePow (-k - 1) * Int.negOnePow (k + 1) = 1 := by
    rw [← Int.negOnePow_add, show -k - 1 + (k + 1) = 0 by omega, Int.negOnePow_zero]
  calc
    Int.negOnePow (-k - 1)
        = Int.negOnePow (-k - 1) * (Int.negOnePow (k + 1) * Int.negOnePow (k + 1)) := by
          rw [Int.units_mul_self, mul_one]
    _ = (Int.negOnePow (-k - 1) * Int.negOnePow (k + 1)) * Int.negOnePow (k + 1) := by
          rw [mul_assoc]
    _ = Int.negOnePow (k + 1) := by
          rw [hprod, one_mul]

/-- **Euler's pentagonal recurrence in the $(3 k^2 + k) / 2$ convention**: for every positive
integer $n \ge 1$, the partition number $p(n)$ satisfies
$p(n) = \sum_{k \in [-n, n] \setminus \{0\},\, (3 k^2 + k)/2 \le n} (-1)^{k + 1}
p(n - (3 k^2 + k)/2)$. -/
theorem card_partition_eq_sum_secondPentagonal {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ secondPentagonal k ≤ n),
        Int.negOnePow (k + 1) * (Fintype.card (n - secondPentagonal k).Partition : ℤ) := by
  rw [card_partition_eq_sum_pentagonal hn]
  refine Finset.sum_nbij (fun k ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, by omega, by simpa using hk.2.2⟩
  · intro a _ b _ hab
    exact neg_inj.mp hab
  · intro k hk
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨-k, ⟨⟨by omega, by omega⟩, by omega, by simpa [secondPentagonal_def] using hk.2.2⟩,
      neg_neg k⟩
  · intro k _
    have hsign : Int.negOnePow (k - 1) = Int.negOnePow (-k + 1) := by
      have h := negOnePow_neg_sub_one_eq_add_one (-k)
      simpa [sub_eq_add_neg, add_comm] using h
    rw [hsign, secondPentagonal_neg]

/-! ### 2. Kernel-Verified Table of Partition Numbers $p(0), \dots, p(192)$ -/

private def partChunk0 : List ℕ :=
  [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
   1002, 1255, 1575]

private def partChunk1 : List ℕ :=
  [1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015,
   31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525]

private def partChunk2 : List ℕ :=
  [204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467,
   1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968,
   4697205, 5392783, 6185689, 7089500]

private def partChunk3 : List ℕ :=
  [8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469,
   26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807,
   82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875]

private def partChunk4 : List ℕ :=
  [190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389,
   483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451,
   1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912,
   2552338241, 2841940500]

private def partChunk5 : List ℕ :=
  [3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504,
   6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831,
   13610949895, 15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009,
   27517052599, 30388671978, 33549419497, 37027355200]

private def partChunk6 : List ℕ :=
  [40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097, 73232243759,
   80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637,
   142798995930, 156919475295, 172389800255, 189334822579, 207890420102, 228204732751,
   250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750]

private def partChunk7 : List ℕ :=
  [435157697830, 476715857290, 522115831195, 571701605655, 625846753120, 684957390936,
   749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373,
   1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652, 1987276856363]

/-- Exact table of the first $193$ partition numbers $p(0), p(1), \dots, p(192)$. -/
def smallPartitionArray : Array ℕ :=
  Array.mk
    (partChunk0 ++ (partChunk1 ++ (partChunk2 ++ (partChunk3 ++
      (partChunk4 ++ (partChunk5 ++ (partChunk6 ++ partChunk7)))))))

/-- Indexed lookup of $p(i)$ for $i \in \mathrm{Fin}\, 193$ from `smallPartitionArray`. -/
def smallPartitionVal (i : Fin 193) : ℕ :=
  smallPartitionArray.getD i.1 0

/-- Definitional unfolding of `Papers.arxiv_2501_03754.smallPartitionVal`. -/
theorem smallPartitionVal_def (i : Fin 193) :
    smallPartitionVal i = smallPartitionArray.getD i.1 0 := by
  rfl

private def fastPartLookup (n : ℕ) : ℕ :=
  if n < 25 then partChunk0.getD n 0
  else if n - 25 < 25 then partChunk1.getD (n - 25) 0
  else if n - 25 - 25 < 25 then partChunk2.getD (n - 25 - 25) 0
  else if n - 25 - 25 - 25 < 25 then partChunk3.getD (n - 25 - 25 - 25) 0
  else if n - 25 - 25 - 25 - 25 < 25 then partChunk4.getD (n - 25 - 25 - 25 - 25) 0
  else if n - 25 - 25 - 25 - 25 - 25 < 25 then partChunk5.getD (n - 25 - 25 - 25 - 25 - 25) 0
  else if n - 25 - 25 - 25 - 25 - 25 - 25 < 25 then
    partChunk6.getD (n - 25 - 25 - 25 - 25 - 25 - 25) 0
  else partChunk7.getD (n - 25 - 25 - 25 - 25 - 25 - 25 - 25) 0

private lemma getD_append_25 (a b : List ℕ) (ha : a.length = 25) (n : ℕ) :
    (a ++ b).getD n 0 = if n < 25 then a.getD n 0 else b.getD (n - 25) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, ha]
  split_ifs <;> rfl

private lemma array_mk_getD (l : List ℕ) (n : ℕ) :
    (Array.mk l).getD n 0 = l.getD n 0 := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getD_eq_getElem?_getD]

private lemma smallPartitionArray_getD_eq_fastPartLookup (n : ℕ) :
    smallPartitionArray.getD n 0 = fastPartLookup n := by
  rw [smallPartitionArray, array_mk_getD,
    getD_append_25 _ _ rfl, getD_append_25 _ _ rfl, getD_append_25 _ _ rfl,
    getD_append_25 _ _ rfl, getD_append_25 _ _ rfl, getD_append_25 _ _ rfl,
    getD_append_25 _ _ rfl]
  rfl

/-- If $n \le 192$ and `pentagonal k ≤ n`, then $k \in [-12, 12]$. -/
theorem mem_Icc_twelve_of_pentagonal_le {k : ℤ} {n : ℕ} (hn : n ≤ 192) (hk : pentagonal k ≤ n) :
    k ∈ Finset.Icc (-12 : ℤ) 12 := by
  have hle : pentagonal k ≤ 192 := hk.trans hn
  have h2 : k * (3 * k - 1) ≤ 384 := by
    rw [← two_mul_natCast_pentagonal]
    exact_mod_cast Nat.mul_le_mul_left 2 hle
  rw [Finset.mem_Icc]
  constructor
  · by_contra! hlt
    have hprod : 0 ≤ (k + 13) * (3 * k - 40) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hid : k * (3 * k - 1) = (k + 13) * (3 * k - 40) + 520 := by ring
    omega
  · by_contra! hgt
    have hprod : 0 ≤ (k - 13) * (3 * k + 38) :=
      mul_nonneg (by omega) (by omega)
    have hid : k * (3 * k - 1) = (k - 13) * (3 * k + 38) + 494 := by ring
    omega

/-- Truncated Euler pentagonal recurrence for $1 \le n \le 192$: only the at most $24$ nonzero
indices $k \in [-12, 12]$ can satisfy `pentagonal k ≤ n`. -/
theorem card_partition_eq_sum_pentagonal_Icc_twelve {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 192) :
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ (Finset.Icc (-12 : ℤ) 12).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n),
        Int.negOnePow (k - 1) * (Fintype.card (n - pentagonal k).Partition : ℤ) := by
  rw [card_partition_eq_sum_pentagonal hn1]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
  · exact Finset.mem_Icc.mp (mem_Icc_twelve_of_pentagonal_le hn h.2.2)
  · exact neg_le_and_le_of_pentagonal_le h.2.2

private def nonzeroIccTwelve : List ℤ :=
  [-12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

private lemma nodup_nonzeroIccTwelve : nonzeroIccTwelve.Nodup := by
  decide

private lemma filter_Icc_twelve_eq_toFinset (n : ℕ) :
    (Finset.Icc (-12 : ℤ) 12).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) =
      (nonzeroIccTwelve.filter (fun k ↦ decide (pentagonal k ≤ n))).toFinset := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  have hmem : (-12 ≤ k ∧ k ≤ 12) ∧ k ≠ 0 ↔ k ∈ nonzeroIccTwelve := by
    simp only [nonzeroIccTwelve, List.mem_cons, List.not_mem_nil, or_false]
    omega
  tauto

private lemma sum_filter_Icc_twelve_eq_list_sum (n : ℕ) (g : ℤ → ℤ) :
    ∑ k ∈ (Finset.Icc (-12 : ℤ) 12).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n), g k =
      ((nonzeroIccTwelve.filter (fun k ↦ decide (pentagonal k ≤ n))).map g).sum := by
  rw [filter_Icc_twelve_eq_toFinset,
    List.sum_toFinset _ (nodup_nonzeroIccTwelve.filter _)]

private lemma fastPartLookup_recurrence_grid :
    ∀ q : Fin 8, ∀ r : Fin 25,
      let m := 25 * q.1 + r.1
      m < 193 →
        if m = 0 then fastPartLookup m = 1
        else
          (fastPartLookup m : ℤ) =
            ((nonzeroIccTwelve.filter
                (fun k ↦ decide ((k * (3 * k - 1) / 2).toNat ≤ m))).map
              (fun k ↦ Int.negOnePow (k - 1) *
                (fastPartLookup (m - (k * (3 * k - 1) / 2).toNat) : ℤ))).sum := by
  decide

private lemma fastPartLookup_recurrence {m : ℕ} (hm : m < 193) :
    if m = 0 then fastPartLookup m = 1
    else
      (fastPartLookup m : ℤ) =
        ((nonzeroIccTwelve.filter (fun k ↦ decide (pentagonal k ≤ m))).map
          (fun k ↦ Int.negOnePow (k - 1) *
            (fastPartLookup (m - pentagonal k) : ℤ))).sum := by
  let q : Fin 8 := ⟨m / 25, by omega⟩
  let r : Fin 25 := ⟨m % 25, by omega⟩
  have hgrid := fastPartLookup_recurrence_grid q r
  have hqr : 25 * q.1 + r.1 = m := Nat.div_add_mod m 25
  dsimp only at hgrid
  rw [hqr] at hgrid
  simpa only [pentagonal_def] using hgrid hm

private lemma pentagonal_pos_of_ne_zero {k : ℤ} (hk : k ≠ 0) : 1 ≤ pentagonal k := by
  have h0 : pentagonal k ≠ 0 := by
    intro h
    have hp0 : pentagonal 0 = 0 := by
      rw [pentagonal_def]
      rfl
    exact hk (pentagonal_injective (h.trans hp0.symm))
  omega

/-- Every entry `smallPartitionVal i` ($0 \le i \le 192$) equals the partition number
`Fintype.card i.1.Partition`. -/
theorem smallPartitionVal_eq_card_partition (i : Fin 193) :
    smallPartitionVal i = Fintype.card i.1.Partition := by
  rw [smallPartitionVal_def, smallPartitionArray_getD_eq_fastPartLookup]
  suffices h : ∀ m : ℕ, m < 193 → fastPartLookup m = Fintype.card m.Partition from h i.1 i.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hrec := fastPartLookup_recurrence hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [↓reduceIte] at hrec
      rw [hrec, Fintype.card_unique]
    · have hm0 : m ≠ 0 := hm_pos.ne'
      simp only [hm0, ↓reduceIte] at hrec
      have hcard := card_partition_eq_sum_pentagonal_Icc_twelve hm_pos (by omega)
      rw [← sum_filter_Icc_twelve_eq_list_sum] at hrec
      have heq_int : (fastPartLookup m : ℤ) = (Fintype.card m.Partition : ℤ) := by
        rw [hrec, hcard]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter] at hk
        have hpos : 1 ≤ pentagonal k := pentagonal_pos_of_ne_zero hk.2.1
        have hsub_lt : m - pentagonal k < m := Nat.sub_lt hm_pos hpos
        have hih := ih (m - pentagonal k) hsub_lt (hsub_lt.trans hm)
        rw [hih]
      exact Int.ofNat_inj.mp heq_int

/-- For every $n \le 192$, `Fintype.card n.Partition` agrees with `smallPartitionArray.getD n 0`. -/
theorem card_partition_eq_smallPartitionArray_getD {n : ℕ} (hn : n ≤ 192) :
    Fintype.card n.Partition = smallPartitionArray.getD n 0 := by
  have h := smallPartitionVal_eq_card_partition ⟨n, by omega⟩
  rw [smallPartitionVal_def] at h
  exact h.symm

private lemma card_partition_eq_fastPartLookup {n : ℕ} (hn : n ≤ 192) :
    Fintype.card n.Partition = fastPartLookup n := by
  rw [card_partition_eq_smallPartitionArray_getD hn, smallPartitionArray_getD_eq_fastPartLookup]

/-- Explicit list of the first $21$ partition numbers $p(0), p(1), \dots, p(20)$. -/
theorem card_partition_small_table :
    (List.range 21).map (fun n ↦ Fintype.card n.Partition) =
      [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627] := by
  have hmap : (List.range 21).map (fun n ↦ Fintype.card n.Partition) =
      (List.range 21).map fastPartLookup := by
    refine List.map_congr_left fun n hn ↦ ?_
    rw [List.mem_range] at hn
    exact card_partition_eq_fastPartLookup (by omega)
  rw [hmap]
  decide

/-- Exact evaluation $p(0) = 1$. -/
theorem card_partition_zero : Fintype.card (0 : ℕ).Partition = 1 :=
  Fintype.card_unique

/-- Exact evaluation $p(1) = 1$. -/
theorem card_partition_one : Fintype.card (1 : ℕ).Partition = 1 :=
  Fintype.card_unique

/-- Exact evaluation $p(4) = 5$. -/
theorem card_partition_four : Fintype.card (4 : ℕ).Partition = 5 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(7) = 15$. -/
theorem card_partition_seven : Fintype.card (7 : ℕ).Partition = 15 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(10) = 42$. -/
theorem card_partition_ten : Fintype.card (10 : ℕ).Partition = 42 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(13) = 101$. -/
theorem card_partition_thirteen : Fintype.card (13 : ℕ).Partition = 101 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(15) = 176$. -/
theorem card_partition_fifteen : Fintype.card (15 : ℕ).Partition = 176 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(16) = 231$. -/
theorem card_partition_sixteen : Fintype.card (16 : ℕ).Partition = 231 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(19) = 490$. -/
theorem card_partition_nineteen : Fintype.card (19 : ℕ).Partition = 490 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(20) = 627$. -/
theorem card_partition_twenty : Fintype.card (20 : ℕ).Partition = 627 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(30) = 5604$. -/
theorem card_partition_thirty : Fintype.card (30 : ℕ).Partition = 5604 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(35) = 14883$. -/
theorem card_partition_thirty_five : Fintype.card (35 : ℕ).Partition = 14883 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(40) = 37338$. -/
theorem card_partition_forty : Fintype.card (40 : ℕ).Partition = 37338 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(50) = 204226$. -/
theorem card_partition_fifty : Fintype.card (50 : ℕ).Partition = 204226 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-- Exact evaluation $p(192) = 1987276856363$. -/
theorem card_partition_192 : Fintype.card (192 : ℕ).Partition = 1987276856363 := by
  rw [card_partition_eq_fastPartLookup (by decide)]
  decide

/-! ### 3. Disjointness from the Bennett–Siksek Power-Value Set -/

private lemma card_partition_mono_private {m n : ℕ} (h : m ≤ n) :
    Fintype.card m.Partition ≤ Fintype.card n.Partition := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have ha1 : 1 ≤ n - m := by omega
    have han : n - m ≤ n := Nat.sub_le n m
    have hsub : n - (n - m) = m := by omega
    calc
      Fintype.card m.Partition
          = Fintype.card (n - (n - m)).Partition := by rw [hsub]
      _ = Fintype.card {p : n.Partition // n - m ∈ p.parts} :=
          (Fintype.card_congr (partitionWithPartEquiv ha1 han)).symm
      _ ≤ Fintype.card n.Partition := Fintype.card_subtype_le _

private lemma le_of_mem_bennettSiksekPowerValues {m : ℕ}
    (hm : m ∈ PaperLib.Nat.bennettSiksekPowerValues) : m ≤ 1974294778625 := by
  rw [PaperLib.Nat.eq_explicit_bennettSiksekPowerValues] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- For every $n \ge 192$ and every $m \in$ `PaperLib.Nat.bennettSiksekPowerValues`, we have
$m < p(n)$. -/
theorem lt_card_partition_of_mem_bennettSiksekPowerValues {n m : ℕ}
    (hn : 192 ≤ n) (hm : m ∈ PaperLib.Nat.bennettSiksekPowerValues) :
    m < Fintype.card n.Partition := by
  have hm_le : m ≤ 1974294778625 := le_of_mem_bennettSiksekPowerValues hm
  have h192 : Fintype.card (192 : ℕ).Partition = 1987276856363 := card_partition_192
  have hmono : Fintype.card (192 : ℕ).Partition ≤ Fintype.card n.Partition :=
    card_partition_mono_private hn
  omega

private def bennettSiksekExplicitList : List ℕ :=
  [8, 16, 27, 32, 81, 125, 128, 216, 243, 256, 343, 512, 625, 729, 1296, 1728,
   2048, 2187, 2197, 2401, 3125, 3375, 4913, 8000, 12167, 19683, 24389, 32768,
   78125, 250047, 274625, 357911, 405224, 707281, 37015056, 86938307, 503284375,
   1974294778625]

private lemma fastPartLookup_notMem_grid :
    ∀ q : Fin 8, ∀ r : Fin 25,
      let m := 25 * q.1 + r.1
      m < 193 → fastPartLookup m ∉ bennettSiksekExplicitList := by
  decide

/-- No partition number $p(n)$ ($n \in \mathbb{N}$) belongs to the finite perfect-power value set
`PaperLib.Nat.bennettSiksekPowerValues`. -/
theorem card_partition_notMem_bennettSiksekPowerValues (n : ℕ) :
    Fintype.card n.Partition ∉ PaperLib.Nat.bennettSiksekPowerValues := by
  rcases lt_or_ge n 193 with hn | hn
  · intro hm
    rw [card_partition_eq_fastPartLookup (by omega),
      PaperLib.Nat.eq_explicit_bennettSiksekPowerValues] at hm
    let q : Fin 8 := ⟨n / 25, by omega⟩
    let r : Fin 25 := ⟨n % 25, by omega⟩
    have hnot := fastPartLookup_notMem_grid q r
    have hqr : 25 * q.1 + r.1 = n := Nat.div_add_mod n 25
    dsimp only at hnot
    rw [hqr] at hnot
    have hnot' := hnot hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [bennettSiksekExplicitList, List.mem_cons, List.not_mem_nil, or_false] at hnot'
    exact hnot' hm
  · intro hm
    exact (lt_card_partition_of_mem_bennettSiksekPowerValues (by omega) hm).ne rfl

end Papers.arxiv_2501_03754
