module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Papers.arxiv_2501_19261.HaarSchurWeyl
public import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Symmetric-Group Conjugacy Class Sizes and Exact 4-Copy Haar Twirl of $Q$

This module formalizes the conjugacy class sizes of $S_4$, $S_6$, and $S_8$ by cycle type, the
partition-based sum-decomposition lemmas for $\sum_{\pi \in S_k} f(\pi)$, the 4-copy basis
ket-bra and Pauli-$Q$ permutation traces, the exact sum
$\sum_{\sigma \in S_4} \mathrm{Tr}(T_\sigma Q)$, the exact 4-copy pure-state Haar average
$\mathbb{E}_U[\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})]$, and the exact 4-copy unitary Haar
twirl `Matrix.haarTensorTwirl 4 (pauliQ n)` for all $n \ge 0$.

## Main declarations

- `Papers.arxiv_2501_19261.card_filter_partition_parts_eq`,
  `Papers.arxiv_2501_19261.sum_perm_eq_sum_partition`,
  `Papers.arxiv_2501_19261.sum_perm_eq_sum_partition_nsmul`:
  general $S_k$ conjugacy class cardinalities via `TauCeti.card_partition_parts_div_zPart_fin`
  and partition-fiberwise sum splitting.
- `Papers.arxiv_2501_19261.s4ClassTable`, `Papers.arxiv_2501_19261.s6ClassTable`,
  `Papers.arxiv_2501_19261.s8ClassTable`, `Papers.arxiv_2501_19261.s4_class_sizes`,
  `Papers.arxiv_2501_19261.s6_class_sizes`, `Papers.arxiv_2501_19261.s8_class_sizes`:
  all 5, 11, and 22 conjugacy class sizes of $S_4$, $S_6$, and $S_8$ and exhaustive sum splits.
- `Papers.arxiv_2501_19261.trace_permOp_mul_piKronecker_single`,
  `Papers.arxiv_2501_19261.trace_permOp_mul_basisKetBra4`,
  `Papers.arxiv_2501_19261.table4_basisKetBra_traces`,
  `Papers.arxiv_2501_19261.trace_permOp_mul_pauliQ`,
  `Papers.arxiv_2501_19261.table4_pauliQ_traces`:
  4-copy basis ket-bra and $Q$ permutation traces for all $\sigma \in S_4$.
- `Papers.arxiv_2501_19261.sum_trace_permOp_mul_pauliQ`,
  `Papers.arxiv_2501_19261.haarIntegral_trace_pauliQ_mul_kroneckerPower`,
  `Papers.arxiv_2501_19261.pauliQTwirlCoeff`,
  `Papers.arxiv_2501_19261.haarTensorTwirl_pauliQ`:
  exact 4-copy trace sum, Haar pure-state average, and exact 4-copy Haar twirl of $Q$.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 2.3, Eq. (10): `haarIntegral_trace_pauliQ_mul_kroneckerPower`,
    `haarIntegral_stabilizerPurity_pureState`, `haarIntegral_linearStabilizerEntropy_pureState`.
  - Appendix B, Tables 1–3:
    `s4ClassTable`, `s6ClassTable`, `s8ClassTable`, `s4_class_sizes`, `s6_class_sizes`,
    `s8_class_sizes`.
  - Appendix H, Table 4: `trace_permOp_mul_basisKetBra4`,
    `table4_basisKetBra_traces`, `trace_permOp_mul_pauliQ`, `table4_pauliQ_traces`.

## Formalization Notes

- Appendix H, Table 4:
  - Row `(34)` prints $\delta_{im}\delta_{jn}\delta_{ko}\delta_{lp}$ instead of
    $\delta_{im}\delta_{jn}\delta_{kp}\delta_{lo}$.
  - Row `(1243)` prints $\mathrm{Tr}[T_{(1243)} Q] = 1$ instead of $d$.
  Both entries are formalized accurately (`table4_basisKetBra_traces`, `table4_pauliQ_traces`)
  and accompanied by explicit counterexample witnesses (`erratum_table4_discrepancies`).
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators Nat

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Symmetric-Group Conjugacy Class Sizes and Partition Sum Decomposition -/

/-- A permutation `σ : Equiv.Perm (Fin k)` has partition parts `μ.parts` if and only if its
cycle type equals the parts of `μ` that are at least `2`. -/
theorem partition_parts_eq_iff_cycleType_eq {k : ℕ} (σ : Equiv.Perm (Fin k)) (μ : k.Partition) :
    σ.partition.parts = μ.parts ↔ σ.cycleType = μ.parts.filter (2 ≤ ·) := by
  constructor
  · intro h; rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, h]
  · intro h
    let small : Multiset ℕ := μ.parts.filter (fun a ↦ ¬2 ≤ a)
    have hsplit : μ.parts.filter (2 ≤ ·) + small = μ.parts :=
      Multiset.filter_add_not (p := fun a : ℕ ↦ 2 ≤ a) μ.parts
    have hsmall : small = Multiset.replicate small.card 1 := by
      refine Multiset.eq_replicate_card.mpr fun a ha ↦ ?_
      have hpos : 0 < a := μ.parts_pos (Multiset.mem_filter.mp ha).1
      have ha2 : ¬2 ≤ a := (Multiset.mem_filter.mp ha).2
      omega
    have hsmallSum : small.sum = small.card := by
      conv_lhs => rw [hsmall]
      rw [Multiset.sum_replicate, smul_eq_mul, mul_one]
    have hsum : σ.cycleType.sum + small.card = k := by
      rw [h, ← hsmallSum, ← Multiset.sum_add, hsplit, μ.parts_sum]
    have hcard : k - σ.support.card = small.card := by
      rw [← Equiv.Perm.sum_cycleType]; omega
    rw [Equiv.Perm.parts_partition, Fintype.card_fin, h, hcard, ← hsmall, hsplit]

/-- The number of permutations in $S_k$ whose partition parts equal `μ.parts` is
$k! / z_\mu$. -/
theorem card_filter_partition_parts_eq (k : ℕ) (μ : k.Partition) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ.partition.parts = μ.parts).card =
      Nat.factorial k / TauCeti.zPart μ := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    TauCeti.card_partition_parts_div_zPart_fin]

/-- The number of permutations in $S_k$ whose cycle type equals `μ.parts.filter (2 ≤ ·)` is
$k! / z_\mu$. -/
theorem card_filter_cycleType_eq (k : ℕ) (μ : k.Partition) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
        σ.cycleType = μ.parts.filter (2 ≤ ·)).card =
      Nat.factorial k / TauCeti.zPart μ := by
  simp_rw [← partition_parts_eq_iff_cycleType_eq]
  exact card_filter_partition_parts_eq k μ

/-- Splitting a sum over $S_k$ into fibers indexed by partitions `μ : k.Partition`. -/
theorem sum_perm_eq_sum_partition {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Equiv.Perm (Fin k) → M) :
    ∑ σ : Equiv.Perm (Fin k), f σ =
      ∑ μ : k.Partition,
        ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = μ.parts),
          f σ := by
  let p : Equiv.Perm (Fin k) → k.Partition := fun σ ↦
    Equiv.cast (congrArg Nat.Partition (Fintype.card_fin k)) σ.partition
  have hp : ∀ τ μ, p τ = μ ↔ τ.partition.parts = μ.parts := fun τ μ ↦ by
    rw [Nat.Partition.ext_iff, TauCeti.parts_equivCast (Fintype.card_fin k)]
  rw [← Finset.sum_fiberwise Finset.univ p f]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr (by ext τ; simp [hp]) fun _ _ ↦ rfl

/-- When a summand on $S_k$ depends only on `σ.partition.parts`, the sum over $S_k$ reduces to
a sum over `k.Partition` weighted by class sizes $k! / z_\mu$. -/
theorem sum_perm_eq_sum_partition_nsmul {M : Type*} [AddCommMonoid M] (k : ℕ)
    (g : Multiset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin k), g σ.partition.parts =
      ∑ μ : k.Partition, (Nat.factorial k / TauCeti.zPart μ) • g μ.parts := by
  rw [sum_perm_eq_sum_partition]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcon :
      ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = μ.parts),
          g σ.partition.parts =
        ∑ _σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = μ.parts),
          g μ.parts :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hcon, Finset.sum_const, card_filter_partition_parts_eq]

/-- Permutations with the same partition parts yield equal traces against $A^{\otimes k}$. -/
theorem trace_permOp_mul_kroneckerPower_eq_of_partition_parts_eq {m : Type*} [Fintype m]
    [DecidableEq m] {k : ℕ} {σ τ : Equiv.Perm (Fin k)} (h : σ.partition.parts = τ.partition.parts)
    (A : Matrix m m ℂ) :
    (permOp m σ * A.kroneckerPower (Fin k)).trace =
      (permOp m τ * A.kroneckerPower (Fin k)).trace := by
  rw [trace_permOp_mul_kroneckerPower_eq_prod_partition,
    trace_permOp_mul_kroneckerPower_eq_prod_partition, h]

/-- If a tensor factor family $A : \mathrm{Fin}\,k \to \mathrm{Mat}_{m \times m}(\mathbb{C})$ is
invariant under $g \in S_k$, then $\mathrm{Tr}(T_{g \pi g^{-1}} \bigotimes_i A_i) =
\mathrm{Tr}(T_\pi \bigotimes_i A_i)$. -/
theorem trace_permOp_conj_mul_piKronecker_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} {g π : Equiv.Perm (Fin k)} {A : Fin k → Matrix m m ℂ} (hA : ∀ i, A (g i) = A i) :
    (permOp m (g * π * g⁻¹) * Matrix.piKronecker A).trace =
      (permOp m π * Matrix.piKronecker A).trace := by
  rw [trace_permOp_conj_mul_piKronecker]; simp_rw [hA]

/-- Construct a partition of `k` from a list of positive integers summing to `k`. -/
@[nolint defsWithUnderscore]
def partitionOfList (k : ℕ) (l : List ℕ) (hpos : ∀ i ∈ l, 0 < i) (hsum : l.sum = k) :
    k.Partition where
  parts := ↑l
  parts_pos hi := hpos _ (Multiset.mem_coe.mp hi)
  parts_sum := by simpa using hsum

/-- The multiset of parts of `partitionOfList` equals the underlying list. -/
@[simp]
lemma partitionOfList_parts (k : ℕ) (l : List ℕ) (hpos : ∀ i ∈ l, 0 < i) (hsum : l.sum = k) :
    (partitionOfList k l hpos hsum).parts = ↑l := by rfl

private def isDescList : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≥ b) && isDescList (b :: t)

private lemma pairwise_ge_of_isDescList :
    ∀ {l : List ℕ}, isDescList l = true → l.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isDescList, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_ge_of_isDescList h.2
    refine List.Pairwise.cons (fun c hc ↦ ?_) ih
    rcases List.mem_cons.mp hc with rfl | hct
    · exact h.1
    · exact le_trans (List.rel_of_pairwise_cons ih hct) h.1

private def descPartitionsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, m + 1 =>
    if m + 1 ≤ n + 1 then
      (descPartitionsAux fuel (n + 1 - (m + 1)) (m + 1)).map ((m + 1) :: ·) ++
        descPartitionsAux fuel (n + 1) m
    else descPartitionsAux fuel (n + 1) m

private lemma mem_descPartitionsAux :
    ∀ (fuel n m : ℕ), n + m < fuel →
      ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → (∀ a ∈ l, a ≤ m) →
        l.Pairwise (· ≥ ·) → l.sum = n → l ∈ descPartitionsAux fuel n m
  | 0, _, _, hf, _, _, _, _, _ => by omega
  | _ + 1, 0, _, _, l, hpos, _, _, hsum => by
    cases l with
    | nil => simp [descPartitionsAux]
    | cons a _ => have := hpos a (by simp); simp only [List.sum_cons] at hsum; omega
  | _ + 1, _ + 1, 0, _, l, hpos, hbound, _, hsum => by
    cases l with
    | nil => simp at hsum
    | cons a _ => have := hpos a (by simp); have := hbound a (by simp); omega
  | fuel + 1, n + 1, m + 1, hf, l, hpos, hbound, hsort, hsum => by
    cases l with
    | nil => simp at hsum
    | cons a t =>
      have ha_le : a ≤ m + 1 := hbound a (by simp)
      have hsum_eq : a + t.sum = n + 1 := by simpa [List.sum_cons] using hsum
      by_cases ham : a = m + 1
      · subst ham
        have hle : m + 1 ≤ n + 1 := by omega
        have ht_mem : t ∈ descPartitionsAux fuel (n + 1 - (m + 1)) (m + 1) :=
          mem_descPartitionsAux fuel (n + 1 - (m + 1)) (m + 1) (by omega) t
            (fun b hb ↦ hpos b (by simp [hb])) (fun b hb ↦ hbound b (by simp [hb]))
            (List.pairwise_cons.mp hsort).2 (by omega)
        simp only [descPartitionsAux, hle, ↓reduceIte, List.mem_append, List.mem_map]
        exact Or.inl ⟨t, ht_mem, rfl⟩
      · have ha_lt : a ≤ m := by omega
        have hall_le : ∀ b ∈ a :: t, b ≤ m := fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact ha_lt
          · exact le_trans ((List.pairwise_cons.mp hsort).1 b hbt) ha_lt
        have hl_mem := mem_descPartitionsAux fuel (n + 1) m (by omega) (a :: t) hpos hall_le hsort
          hsum
        dsimp only [descPartitionsAux]; split_ifs
        · exact List.mem_append.mpr (Or.inr hl_mem)
        · exact hl_mem

private lemma mem_descPartitions_of_partition {k : ℕ} (μ : k.Partition) :
    μ.parts.sort (· ≥ ·) ∈ descPartitionsAux (2 * k + 1) k k :=
  mem_descPartitionsAux (2 * k + 1) k k (by omega) (μ.parts.sort (· ≥ ·))
    (fun _ ha ↦ μ.parts_pos (by simpa using ha))
    (fun _ ha ↦ Nat.Partition.le_of_mem_parts (by simpa using ha))
    (Multiset.pairwise_sort _ _) (Nat.Partition.sum_sort_parts μ)

private def zPartListAux (orig : List ℕ) : List ℕ → ℕ
  | [] => 1
  | i :: t =>
    if i ∈ t then zPartListAux orig t
    else i ^ orig.count i * Nat.factorial (orig.count i) * zPartListAux orig t

private lemma prod_toFinset_eq_zPartListAux (orig : List ℕ) :
    ∀ t : List ℕ,
      (∏ i ∈ t.toFinset, i ^ orig.count i * Nat.factorial (orig.count i)) =
        zPartListAux orig t
  | [] => by simp [zPartListAux]
  | i :: t => by
    simp only [List.toFinset_cons, zPartListAux]
    by_cases hi : i ∈ t
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hi),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), prod_toFinset_eq_zPartListAux orig t]
    · have hif : i ∉ t.toFinset := fun h ↦ hi (List.mem_toFinset.mp h)
      rw [Finset.prod_insert hif, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        prod_toFinset_eq_zPartListAux orig t]

private lemma zPart_eq_zPartList {k : ℕ} {μ : k.Partition} {l : List ℕ} (hl : μ.parts = ↑l) :
    TauCeti.zPart μ = zPartListAux l l := by
  rw [TauCeti.zPart_def]
  simp only [TauCeti.partMultiplicity_eq_count, hl, Multiset.coe_count, List.toFinset_coe]
  exact prod_toFinset_eq_zPartListAux l l

private def validClassTable (k : ℕ) (t : List (List ℕ × ℕ)) : Bool :=
  (t.map Prod.fst).Nodup &&
  (descPartitionsAux (2 * k + 1) k k).all (fun l ↦ (t.map Prod.fst).contains l) &&
  t.all (fun e ↦
    e.1.all (fun i ↦ decide (0 < i)) && decide (e.1.sum = k) && isDescList e.1 &&
    decide (Nat.factorial k / zPartListAux e.1 e.1 = e.2))

private lemma validClassTable_props {k : ℕ} {t : List (List ℕ × ℕ)}
    (ht : validClassTable k t = true) :
    (t.map Prod.fst).Nodup ∧ (∀ l ∈ descPartitionsAux (2 * k + 1) k k, l ∈ t.map Prod.fst) ∧
    (∀ e ∈ t, (∀ i ∈ e.1, 0 < i) ∧ e.1.sum = k ∧ e.1.Pairwise (· ≥ ·) ∧
      Nat.factorial k / zPartListAux e.1 e.1 = e.2) := by
  simp only [validClassTable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at ht
  rcases ht with ⟨⟨hnodup, hcov⟩, hval⟩
  exact ⟨hnodup, hcov, fun e he ↦
    let ⟨⟨⟨hpos, hsum⟩, hdesc⟩, hsz⟩ := hval e he
    ⟨hpos, hsum, pairwise_ge_of_isDescList hdesc, hsz⟩⟩

private lemma card_filter_of_validClassTable {k : ℕ} {t : List (List ℕ × ℕ)}
    (ht : validClassTable k t = true) {l : List ℕ} {c : ℕ} (he : (l, c) ∈ t) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ.partition.parts = ↑l).card = c := by
  have hval := (validClassTable_props ht).2.2 (l, c) he
  let μ : k.Partition := partitionOfList k l hval.1 hval.2.1
  have hμ : μ.parts = ↑l := partitionOfList_parts k l hval.1 hval.2.1
  rw [← hμ, card_filter_partition_parts_eq, zPart_eq_zPartList hμ, hval.2.2.2]

private lemma nat_card_of_validClassTable {k : ℕ} {t : List (List ℕ × ℕ)}
    (ht : validClassTable k t = true) {l : List ℕ} {c : ℕ} (he : (l, c) ∈ t) :
    Nat.card {σ : Equiv.Perm (Fin k) // σ.partition.parts = ↑l} = c := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_of_validClassTable ht he

private lemma sum_partition_eq_sum_table {M : Type*} [AddCommMonoid M] {k : ℕ}
    {t : List (List ℕ × ℕ)} (ht : validClassTable k t = true) (f : Multiset ℕ → M) :
    ∑ μ : k.Partition, f μ.parts = (t.map fun e ↦ f ↑e.1).sum := by
  obtain ⟨hnodup, hcov, hval⟩ := validClassTable_props ht
  let toPart : List ℕ × ℕ → k.Partition := fun e ↦
    if h : (∀ i ∈ e.1, 0 < i) ∧ e.1.sum = k then partitionOfList k e.1 h.1 h.2
    else Nat.Partition.indiscrete k
  have htoPart_parts {e : List ℕ × ℕ} (he : e ∈ t) : (toPart e).parts = ↑e.1 := by
    have hv := hval e he
    dsimp only [toPart]
    split_ifs with h
    · exact partitionOfList_parts _ _ _ _
    · exact False.elim (h ⟨hv.1, hv.2.1⟩)
  have hsort_toPart {e : List ℕ × ℕ} (he : e ∈ t) : (toPart e).parts.sort (· ≥ ·) = e.1 :=
    (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, htoPart_parts he])).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (hval e he).2.2.1
  let ps : List k.Partition := t.map toPart
  have hps_map : ps.map (fun μ : k.Partition ↦ μ.parts.sort (· ≥ ·)) = t.map Prod.fst := by
    simp only [ps, List.map_map]; exact List.map_congr_left fun e he ↦ hsort_toPart he
  have hps_nodup : ps.Nodup :=
    List.Nodup.of_map (fun μ : k.Partition ↦ μ.parts.sort (· ≥ ·)) (hps_map ▸ hnodup)
  have hps_univ : ps.toFinset = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun μ ↦ List.mem_toFinset.mpr ?_
    obtain ⟨e, het, hel⟩ := List.mem_map.mp (hcov _ (mem_descPartitions_of_partition μ))
    rw [← Nat.Partition.sort_parts_injective ((hsort_toPart het).trans hel)]
    exact List.mem_map.mpr ⟨e, het, rfl⟩
  rw [← hps_univ, List.sum_toFinset _ hps_nodup]
  simp only [ps, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun e he ↦ by rw [htoPart_parts he])

private lemma sum_perm_eq_sum_table_of_valid {M : Type*} [AddCommMonoid M] {k : ℕ}
    {t : List (List ℕ × ℕ)} (ht : validClassTable k t = true) (f : Equiv.Perm (Fin k) → M) :
    ∑ σ : Equiv.Perm (Fin k), f σ =
      (t.map fun e ↦
        ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = ↑e.1),
          f σ).sum := by
  rw [sum_perm_eq_sum_partition]
  exact sum_partition_eq_sum_table ht
    (fun s ↦ ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = s), f σ)

private lemma sum_perm_nsmul_eq_sum_table_of_valid {M : Type*} [AddCommMonoid M] {k : ℕ}
    {t : List (List ℕ × ℕ)} (ht : validClassTable k t = true) (g : Multiset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin k), g σ.partition.parts = (t.map fun e ↦ e.2 • g ↑e.1).sum := by
  rw [sum_perm_eq_sum_table_of_valid ht]
  refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
  have hcon :
      ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = ↑e.1),
          g σ.partition.parts =
        ∑ _σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin k) ↦ τ.partition.parts = ↑e.1),
          g ↑e.1 := Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hcon, Finset.sum_const, card_filter_of_validClassTable ht he]

/-- The 5 conjugacy classes of $S_4$ from Appendix B Table 1, paired as
`(partition parts, class size)`. -/
@[nolint defsWithUnderscore]
def s4ClassTable : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1], 1), ([2, 1, 1], 6), ([2, 2], 3), ([3, 1], 8), ([4], 6)]

/-- Definitional unfolding of `s4ClassTable`. -/
lemma s4ClassTable_def :
    s4ClassTable =
      [([1, 1, 1, 1], 1), ([2, 1, 1], 6), ([2, 2], 3), ([3, 1], 8), ([4], 6)] := by rfl

private lemma s4ClassTable_valid : validClassTable 4 s4ClassTable = true := by decide

/-- Any entry `(l, c) ∈ s4ClassTable` gives the exact `Finset.filter` cardinality in $S_4$. -/
theorem card_filter_s4 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s4ClassTable) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ.partition.parts = ↑l).card = c :=
  card_filter_of_validClassTable s4ClassTable_valid h

/-- Any entry `(l, c) ∈ s4ClassTable` gives the exact `Nat.card` class size in $S_4$. -/
theorem nat_card_s4 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s4ClassTable) :
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑l} = c :=
  nat_card_of_validClassTable s4ClassTable_valid h

/-- All 5 conjugacy class sizes of $S_4$ (Appendix B Table 1), summing to $24$. -/
theorem s4_class_sizes :
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑[1, 1, 1, 1]} = 1 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑[2, 1, 1]} = 6 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑[2, 2]} = 3 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑[3, 1]} = 8 ∧
    Nat.card {σ : Equiv.Perm (Fin 4) // σ.partition.parts = ↑[4]} = 6 ∧
    (s4ClassTable.map Prod.snd).sum = 24 :=
  ⟨nat_card_s4 (by decide), nat_card_s4 (by decide), nat_card_s4 (by decide),
   nat_card_s4 (by decide), nat_card_s4 (by decide), by decide⟩

/-- Decomposition of any sum over $S_4$ into its 5 conjugacy classes. -/
theorem sum_perm_fin4_eq_table {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 4) → M) :
    ∑ σ : Equiv.Perm (Fin 4), f σ =
      (s4ClassTable.map fun e ↦
        ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 4) ↦ τ.partition.parts = ↑e.1),
          f σ).sum :=
  sum_perm_eq_sum_table_of_valid s4ClassTable_valid f

/-- Class-weighted decomposition of any partition-invariant sum over $S_4$. -/
theorem sum_perm_fin4_nsmul_eq_table {M : Type*} [AddCommMonoid M] (g : Multiset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin 4), g σ.partition.parts =
      (s4ClassTable.map fun e ↦ e.2 • g ↑e.1).sum :=
  sum_perm_nsmul_eq_sum_table_of_valid s4ClassTable_valid g

/-- The 11 conjugacy classes of $S_6$ from Appendix B Table 2, paired as
`(partition parts, class size)`. -/
@[nolint defsWithUnderscore]
def s6ClassTable : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], 15), ([3, 1, 1, 1], 40), ([4, 1, 1], 90),
   ([2, 2, 1, 1], 45), ([5, 1], 144), ([3, 2, 1], 120), ([2, 2, 2], 15), ([4, 2], 90),
   ([3, 3], 40), ([6], 120)]

/-- Definitional unfolding of `s6ClassTable`. -/
lemma s6ClassTable_def :
    s6ClassTable =
      [([1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1], 15), ([3, 1, 1, 1], 40), ([4, 1, 1], 90),
       ([2, 2, 1, 1], 45), ([5, 1], 144), ([3, 2, 1], 120), ([2, 2, 2], 15), ([4, 2], 90),
       ([3, 3], 40), ([6], 120)] := by rfl

private lemma s6ClassTable_valid : validClassTable 6 s6ClassTable = true := by decide

/-- Any entry `(l, c) ∈ s6ClassTable` gives the exact `Finset.filter` cardinality in $S_6$. -/
theorem card_filter_s6 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s6ClassTable) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 6) ↦ σ.partition.parts = ↑l).card = c :=
  card_filter_of_validClassTable s6ClassTable_valid h

/-- Any entry `(l, c) ∈ s6ClassTable` gives the exact `Nat.card` class size in $S_6$. -/
theorem nat_card_s6 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s6ClassTable) :
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑l} = c :=
  nat_card_of_validClassTable s6ClassTable_valid h

/-- All 11 conjugacy class sizes of $S_6$ (Appendix B Table 2), summing to
$720$. -/
theorem s6_class_sizes :
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[1, 1, 1, 1, 1, 1]} = 1 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[2, 1, 1, 1, 1]} = 15 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[3, 1, 1, 1]} = 40 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[4, 1, 1]} = 90 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[2, 2, 1, 1]} = 45 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[5, 1]} = 144 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[3, 2, 1]} = 120 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[2, 2, 2]} = 15 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[4, 2]} = 90 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[3, 3]} = 40 ∧
    Nat.card {σ : Equiv.Perm (Fin 6) // σ.partition.parts = ↑[6]} = 120 ∧
    (s6ClassTable.map Prod.snd).sum = 720 :=
  ⟨nat_card_s6 (by decide), nat_card_s6 (by decide), nat_card_s6 (by decide),
   nat_card_s6 (by decide), nat_card_s6 (by decide), nat_card_s6 (by decide),
   nat_card_s6 (by decide), nat_card_s6 (by decide), nat_card_s6 (by decide),
   nat_card_s6 (by decide), nat_card_s6 (by decide), by decide⟩

/-- Decomposition of any sum over $S_6$ into its 11 conjugacy classes. -/
theorem sum_perm_fin6_eq_table {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 6) → M) :
    ∑ σ : Equiv.Perm (Fin 6), f σ =
      (s6ClassTable.map fun e ↦
        ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 6) ↦ τ.partition.parts = ↑e.1),
          f σ).sum :=
  sum_perm_eq_sum_table_of_valid s6ClassTable_valid f

/-- Class-weighted decomposition of any partition-invariant sum over $S_6$. -/
theorem sum_perm_fin6_nsmul_eq_table {M : Type*} [AddCommMonoid M] (g : Multiset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin 6), g σ.partition.parts =
      (s6ClassTable.map fun e ↦ e.2 • g ↑e.1).sum :=
  sum_perm_nsmul_eq_sum_table_of_valid s6ClassTable_valid g

/-- The 22 conjugacy classes of $S_8$ from Appendix B Table 3, paired as
`(partition parts, class size)`. -/
@[nolint defsWithUnderscore]
def s8ClassTable : List (List ℕ × ℕ) :=
  [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 28), ([3, 1, 1, 1, 1, 1], 112),
   ([4, 1, 1, 1, 1], 420), ([2, 2, 1, 1, 1, 1], 210), ([5, 1, 1, 1], 1344),
   ([3, 2, 1, 1, 1], 1120), ([6, 1, 1], 3360), ([4, 2, 1, 1], 2520), ([2, 2, 2, 1, 1], 420),
   ([3, 3, 1, 1], 1120), ([7, 1], 5760), ([3, 2, 2, 1], 1680), ([4, 3, 1], 3360),
   ([5, 2, 1], 4032), ([2, 2, 2, 2], 105), ([4, 2, 2], 1260), ([3, 3, 2], 1120),
   ([6, 2], 3360), ([5, 3], 2688), ([4, 4], 1260), ([8], 5040)]

/-- Definitional unfolding of `s8ClassTable`. -/
lemma s8ClassTable_def :
    s8ClassTable =
      [([1, 1, 1, 1, 1, 1, 1, 1], 1), ([2, 1, 1, 1, 1, 1, 1], 28), ([3, 1, 1, 1, 1, 1], 112),
       ([4, 1, 1, 1, 1], 420), ([2, 2, 1, 1, 1, 1], 210), ([5, 1, 1, 1], 1344),
       ([3, 2, 1, 1, 1], 1120), ([6, 1, 1], 3360), ([4, 2, 1, 1], 2520),
       ([2, 2, 2, 1, 1], 420), ([3, 3, 1, 1], 1120), ([7, 1], 5760), ([3, 2, 2, 1], 1680),
       ([4, 3, 1], 3360), ([5, 2, 1], 4032), ([2, 2, 2, 2], 105), ([4, 2, 2], 1260),
       ([3, 3, 2], 1120), ([6, 2], 3360), ([5, 3], 2688), ([4, 4], 1260), ([8], 5040)] := by rfl

private lemma s8ClassTable_valid : validClassTable 8 s8ClassTable = true := by decide

/-- Any entry `(l, c) ∈ s8ClassTable` gives the exact `Finset.filter` cardinality in $S_8$. -/
theorem card_filter_s8 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s8ClassTable) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) ↦ σ.partition.parts = ↑l).card = c :=
  card_filter_of_validClassTable s8ClassTable_valid h

/-- Any entry `(l, c) ∈ s8ClassTable` gives the exact `Nat.card` class size in $S_8$. -/
theorem nat_card_s8 {l : List ℕ} {c : ℕ} (h : (l, c) ∈ s8ClassTable) :
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑l} = c :=
  nat_card_of_validClassTable s8ClassTable_valid h

/-- All 22 conjugacy class sizes of $S_8$ (Appendix B Table 3), summing to
$40320$. -/
theorem s8_class_sizes :
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[1, 1, 1, 1, 1, 1, 1, 1]} = 1 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[2, 1, 1, 1, 1, 1, 1]} = 28 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[3, 1, 1, 1, 1, 1]} = 112 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[4, 1, 1, 1, 1]} = 420 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[2, 2, 1, 1, 1, 1]} = 210 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[5, 1, 1, 1]} = 1344 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[3, 2, 1, 1, 1]} = 1120 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[6, 1, 1]} = 3360 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[4, 2, 1, 1]} = 2520 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[2, 2, 2, 1, 1]} = 420 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[3, 3, 1, 1]} = 1120 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[7, 1]} = 5760 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[3, 2, 2, 1]} = 1680 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[4, 3, 1]} = 3360 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[5, 2, 1]} = 4032 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[2, 2, 2, 2]} = 105 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[4, 2, 2]} = 1260 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[3, 3, 2]} = 1120 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[6, 2]} = 3360 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[5, 3]} = 2688 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[4, 4]} = 1260 ∧
    Nat.card {σ : Equiv.Perm (Fin 8) // σ.partition.parts = ↑[8]} = 5040 ∧
    (s8ClassTable.map Prod.snd).sum = 40320 :=
  ⟨nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), nat_card_s8 (by decide), nat_card_s8 (by decide),
   nat_card_s8 (by decide), by decide⟩

/-- Decomposition of any sum over $S_8$ into its 22 conjugacy classes. -/
theorem sum_perm_fin8_eq_table {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 8) → M) :
    ∑ σ : Equiv.Perm (Fin 8), f σ =
      (s8ClassTable.map fun e ↦
        ∑ σ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 8) ↦ τ.partition.parts = ↑e.1),
          f σ).sum :=
  sum_perm_eq_sum_table_of_valid s8ClassTable_valid f

/-- Class-weighted decomposition of any partition-invariant sum over $S_8$. -/
theorem sum_perm_fin8_nsmul_eq_table {M : Type*} [AddCommMonoid M] (g : Multiset ℕ → M) :
    ∑ σ : Equiv.Perm (Fin 8), g σ.partition.parts =
      (s8ClassTable.map fun e ↦ e.2 • g ↑e.1).sum :=
  sum_perm_nsmul_eq_sum_table_of_valid s8ClassTable_valid g

/-! ### Part 2: 4-Copy Basis Ket-Bra Traces, Table 4, and `pauliQ` Traces -/

/-- General $k$-copy basis ket-bra permutation trace:
$\mathrm{Tr}(T_\sigma \bigotimes_{r=0}^{k-1} |a_r\rangle\langle b_r|) =
\prod_{r=0}^{k-1} \delta_{a_r, b_{\sigma(r)}}$. -/
theorem trace_permOp_mul_piKronecker_single {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b : Fin k → m) :
    (permOp m σ * Matrix.piKronecker (fun r ↦ Matrix.single (a r) (b r) (1 : ℂ))).trace =
      if (fun r ↦ b (σ r)) = a then 1 else 0 := by
  rw [trace_permOp_mul_piKronecker]
  have hprod (v : Fin k → m) :
      ∏ r : Fin k, Matrix.single (a r) (b r) (1 : ℂ) (v (σ r)) (v r) =
        if ∀ r : Fin k, a r = v (σ r) ∧ b r = v r then (1 : ℂ) else 0 := by
    simp only [Matrix.single_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left]
  simp_rw [hprod]
  by_cases h : (fun r ↦ b (σ r)) = a
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h hne)]
    trans (if ∀ r : Fin k, a r = b (σ r) ∧ b r = b r then (1 : ℂ) else 0)
    · refine Finset.sum_eq_single b (fun v _ hvb ↦ ?_) (fun hb ↦ absurd (Finset.mem_univ b) hb)
      exact ite_eq_right_iff.mpr fun hv ↦ False.elim <| hvb (funext fun r ↦ (hv r).2.symm)
    · exact ite_eq_left_iff.mpr fun hne ↦ False.elim <| hne fun r ↦ ⟨(congrFun h r).symm, rfl⟩
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hv ↦ False.elim <| h ?_
    have hvb : v = b := funext fun r ↦ (hv r).2.symm
    subst hvb
    exact funext fun r ↦ (hv r).1.symm

/-- Specialized 4-copy basis ket-bra trace $\mathrm{Tr}(T_\sigma |ijkl\rangle\langle i'j'k'l'|)$
for any permutation $\sigma \in S_4$. -/
theorem trace_permOp_mul_basisKetBra4 {m : Type*} [Fintype m] [DecidableEq m]
    (σ : Equiv.Perm (Fin 4)) (i j k l i' j' k' l' : m) :
    (permOp m σ * Matrix.piKronecker
        (fun r : Fin 4 ↦
          Matrix.single (![i, j, k, l] r) (![i', j', k', l'] r) (1 : ℂ))).trace =
      if i = ![i', j', k', l'] (σ 0) ∧ j = ![i', j', k', l'] (σ 1) ∧
         k = ![i', j', k', l'] (σ 2) ∧ l = ![i', j', k', l'] (σ 3)
      then 1 else 0 := by
  rw [trace_permOp_mul_piKronecker_single]
  have hiff :
      ((fun r ↦ ![i', j', k', l'] (σ r)) = ![i, j, k, l]) ↔
        (i = ![i', j', k', l'] (σ 0) ∧ j = ![i', j', k', l'] (σ 1) ∧
         k = ![i', j', k', l'] (σ 2) ∧ l = ![i', j', k', l'] (σ 3)) := by
    constructor
    · intro h
      exact ⟨(congrFun h 0).symm, (congrFun h 1).symm, (congrFun h 2).symm, (congrFun h 3).symm⟩
    · rintro ⟨h0, h1, h2, h3⟩; funext r; fin_cases r <;> symm <;> assumption
  simp only [hiff]

private lemma pauliString_pow_trace (n : ℕ) (α : PauliLabel n) (r : ℕ) :
    (pauliString α ^ r).trace =
      if Even r then (2 : ℂ) ^ n else if α = 0 then (2 : ℂ) ^ n else 0 := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have hpow : pauliString α ^ (2 * k) = 1 := by
      rw [pow_mul, sq, pauliString_mul_self, one_pow]
    simp [hpow, Matrix.trace_one]
  · have hpow : pauliString α ^ (2 * k + 1) = pauliString α := by
      rw [pow_add, pow_mul, sq, pauliString_mul_self, one_pow, one_mul, pow_one]
    have hodd : ¬Even (2 * k + 1) := by rintro ⟨m, hm⟩; omega
    simp [hodd, hpow, pauliString_trace]

/-- Exact formula for $\mathrm{Tr}(T_\sigma Q)$ for all $n \ge 0$ and all $\sigma \in S_4$:
equals $d^{\#\text{cycles}(\sigma)}$ if every cycle length of $\sigma$ is even (types $(ab)(cd)$
and $(abcd)$), and $d^{\#\text{cycles}(\sigma) - 2}$ otherwise (types $1^4$, $(ab)$, and
$(abc)$), where $d = 2^n$. -/
theorem trace_permOp_mul_pauliQ (n : ℕ) (σ : Equiv.Perm (Fin 4)) :
    (permOp (QubitIdx n) σ * pauliQ n).trace =
      if ∀ r ∈ σ.partition.parts, Even r then
        ((2 : ℂ) ^ n) ^ σ.partition.parts.card
      else
        ((2 : ℂ) ^ n) ^ (σ.partition.parts.card - 2) := by
  rw [pauliQ_def, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum,
    smul_eq_mul]
  have h4eq : ((4 : ℂ) ^ n) = ((2 : ℂ) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hterm (α : PauliLabel n) :
      (permOp (QubitIdx n) σ * (pauliString α).kroneckerPower (Fin 4)).trace =
        (σ.partition.parts.map fun r ↦
          if Even r then (2 : ℂ) ^ n else if α = 0 then (2 : ℂ) ^ n else 0).prod := by
    rw [trace_permOp_mul_kroneckerPower_eq_prod_partition]
    simp_rw [pauliString_pow_trace]
  simp_rw [hterm]
  by_cases hev : ∀ r ∈ σ.partition.parts, Even r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
    have hα (α : PauliLabel n) :
        (σ.partition.parts.map fun r ↦
          if Even r then (2 : ℂ) ^ n else if α = 0 then (2 : ℂ) ^ n else 0).prod =
          ((2 : ℂ) ^ n) ^ σ.partition.parts.card := by
      have hmap :
          (σ.partition.parts.map fun r ↦
            if Even r then (2 : ℂ) ^ n else if α = 0 then (2 : ℂ) ^ n else 0) =
            Multiset.replicate σ.partition.parts.card ((2 : ℂ) ^ n) := by
        rw [Multiset.eq_replicate]
        exact ⟨by simp, fun z hz ↦ by
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩; simp [hev r hr]⟩
      rw [hmap, Multiset.prod_replicate]
    simp_rw [hα]
    rw [Finset.sum_const, Finset.card_univ, card_pauliLabel, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]
    have hnot : ∃ r₀ ∈ σ.partition.parts, ¬Even r₀ := by
      push Not at hev
      obtain ⟨r₀, hr₀, hodd⟩ := hev
      exact ⟨r₀, hr₀, Nat.not_even_iff_odd.mpr hodd⟩
    rcases hnot with ⟨r₀, hr₀, hr₀_odd⟩
    have hsum :
        (∑ α : PauliLabel n, (σ.partition.parts.map fun r ↦
            if Even r then (2 : ℂ) ^ n else if α = 0 then (2 : ℂ) ^ n else 0).prod) =
          ((2 : ℂ) ^ n) ^ σ.partition.parts.card := by
      trans (σ.partition.parts.map fun r ↦
          if Even r then (2 : ℂ) ^ n else if (0 : PauliLabel n) = 0 then (2 : ℂ) ^ n else 0).prod
      · refine Finset.sum_eq_single (0 : PauliLabel n) (fun α _ hα ↦ ?_)
          (fun h0 ↦ absurd (Finset.mem_univ 0) h0)
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨r₀, hr₀, by simp [hr₀_odd, hα]⟩)
      · have hmap :
            (σ.partition.parts.map fun r ↦
              if Even r then (2 : ℂ) ^ n else
                if (0 : PauliLabel n) = 0 then (2 : ℂ) ^ n else 0) =
              Multiset.replicate σ.partition.parts.card ((2 : ℂ) ^ n) := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp, fun z hz ↦ ?_⟩
          rcases Multiset.mem_map.mp hz with ⟨r, _, rfl⟩
          split_ifs with _ h0
          · rfl
          · rfl
          · exact absurd rfl h0
        rw [hmap, Multiset.prod_replicate]
    have hcard_ge : 2 ≤ σ.partition.parts.card := by
      by_contra hlt
      have hsum4 : σ.partition.parts.sum = 4 := by
        simpa [Fintype.card_fin] using σ.partition.parts_sum
      cases hcard : σ.partition.parts.card with
      | zero => rw [Multiset.card_eq_zero.mp hcard, Multiset.sum_zero] at hsum4; omega
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
        rw [ha, Multiset.sum_singleton] at hsum4
        rw [ha, Multiset.mem_singleton] at hr₀
        subst hr₀; rw [hsum4] at hr₀_odd; exact hr₀_odd (by decide)
    rw [hsum]
    conv_lhs => rw [show σ.partition.parts.card = 2 + (σ.partition.parts.card - 2) by omega]
    rw [pow_add, ← h4eq, ← mul_assoc, inv_mul_cancel₀ h4ne, one_mul]

/-- Commuted trace identity $\mathrm{Tr}(Q T_\sigma) = \mathrm{Tr}(T_\sigma Q)$. -/
theorem trace_pauliQ_mul_permOp (n : ℕ) (σ : Equiv.Perm (Fin 4)) :
    (pauliQ n * permOp (QubitIdx n) σ).trace = (permOp (QubitIdx n) σ * pauliQ n).trace :=
  Matrix.trace_mul_comm _ _

/-- $\mathrm{Tr}(T_\sigma Q)$ depends only on `σ.partition.parts`. -/
theorem trace_permOp_mul_pauliQ_eq_of_parts (n : ℕ) {σ : Equiv.Perm (Fin 4)} {l : List ℕ}
    (hl : σ.partition.parts = ↑l) :
    (permOp (QubitIdx n) σ * pauliQ n).trace =
      if ∀ r ∈ l, Even r then ((2 : ℂ) ^ n) ^ l.length else ((2 : ℂ) ^ n) ^ (l.length - 2) := by
  rw [trace_permOp_mul_pauliQ, hl]; simp

/-! ### Part 3: Explicit $S_4$ Table 4 Traces, Exact Sum, Haar Average, and 4-Copy Twirl -/

private abbrev Perm4T := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def tApp (p : Perm4T) (i : Fin 4) : Fin 4 :=
  match i.1 with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

private def tMul (p q : Perm4T) : Perm4T :=
  (tApp p (tApp q 0), tApp p (tApp q 1), tApp p (tApp q 2), tApp p (tApp q 3))

private def tFindPre (p : Perm4T) (y : Fin 4) : Fin 4 :=
  if p.1 = y then 0 else if p.2.1 = y then 1 else if p.2.2.1 = y then 2 else 3

private def tInv (p : Perm4T) : Perm4T :=
  (tFindPre p 0, tFindPre p 1, tFindPre p 2, tFindPre p 3)

private def isPerm4T (p : Perm4T) : Bool :=
  decide (tMul p (tInv p) = (0, 1, 2, 3) ∧ tMul (tInv p) p = (0, 1, 2, 3))

private lemma tApp_eq_of_tMul_id {p q : Perm4T} (h : tMul p q = (0, 1, 2, 3)) (x : Fin 4) :
    tApp p (tApp q x) = x := by
  fin_cases x
  · exact congrArg Prod.fst h
  · exact congrArg (fun r : Perm4T ↦ r.2.1) h
  · exact congrArg (fun r : Perm4T ↦ r.2.2.1) h
  · exact congrArg (fun r : Perm4T ↦ r.2.2.2) h

private def tToPerm (p : Perm4T) (hp : isPerm4T p = true) : Equiv.Perm (Fin 4) where
  toFun := tApp p
  invFun := tApp (tInv p)
  left_inv x := tApp_eq_of_tMul_id ((decide_eq_true_eq.mp hp).2) x
  right_inv x := tApp_eq_of_tMul_id ((decide_eq_true_eq.mp hp).1) x

private def s4PermOfT (p : Perm4T) : Equiv.Perm (Fin 4) :=
  if hp : isPerm4T p = true then tToPerm p hp else 1

private def permToT (π : Equiv.Perm (Fin 4)) : Perm4T := (π 0, π 1, π 2, π 3)

private lemma tApp_permToT (σ : Equiv.Perm (Fin 4)) (x : Fin 4) : tApp (permToT σ) x = σ x := by
  fin_cases x <;> rfl

private lemma permToT_mul (σ π : Equiv.Perm (Fin 4)) :
    permToT (σ * π) = tMul (permToT σ) (permToT π) := by
  conv_rhs => simp only [tMul, tApp_permToT]
  rfl

private lemma permToT_inj : Function.Injective permToT := fun σ τ h ↦
  Equiv.ext fun x ↦ by rw [← tApp_permToT σ x, ← tApp_permToT τ x, h]

private lemma permToT_s4PermOfT {p : Perm4T} (hp : isPerm4T p = true) :
    permToT (s4PermOfT p) = p := by
  simp only [s4PermOfT, hp, ↓reduceDIte]; rfl

private def tFix (p : Perm4T) : ℕ :=
  (if p.1 = 0 then 1 else 0) + (if p.2.1 = 1 then 1 else 0) +
  (if p.2.2.1 = 2 then 1 else 0) + (if p.2.2.2 = 3 then 1 else 0)

private def tTag (p : Perm4T) : Fin 5 :=
  match tFix p with | 4 => 0 | 2 => 1 | 1 => 3 | _ => if tMul p p = (0, 1, 2, 3) then 2 else 4

private def s4RepT : Fin 5 → Perm4T
  | 0 => (0,1,2,3) | 1 => (0,1,3,2) | 2 => (1,0,3,2) | 3 => (0,2,3,1) | 4 => (1,2,3,0)

private def s4Reps : Fin 5 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 3 => Equiv.swap 1 3 * Equiv.swap 1 2
  | 4 => List.formPerm [0, 1, 2, 3]

private def s4RepParts : Fin 5 → List ℕ
  | 0 => [1, 1, 1, 1] | 1 => [2, 1, 1] | 2 => [2, 2] | 3 => [3, 1] | 4 => [4]

private def s4RepSign : Fin 5 → ℤˣ
  | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1 | 4 => -1

private def s4RepOrder : Fin 5 → ℕ
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 4

private def s4RepPartsCard : Fin 5 → ℕ
  | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 1

private def s4RepQPow : Fin 5 → ℕ
  | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1

private def s4Tuples : List Perm4T :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

private lemma s4Tuples_ok :
    s4Tuples.Nodup ∧ s4Tuples.length = 24 ∧ s4Tuples.all isPerm4T = true ∧
    s4Tuples.all (fun p ↦
      s4Tuples.any (fun g ↦ decide (tMul g (s4RepT (tTag p)) = tMul p g))) = true := by
  decide

private lemma s4Perms_nodup : (s4Tuples.map s4PermOfT).Nodup := by
  refine List.Nodup.of_map permToT ?_
  have hmap : (s4Tuples.map s4PermOfT).map permToT = s4Tuples := by
    rw [List.map_map]
    exact List.map_congr_left (fun p hp ↦
      permToT_s4PermOfT (List.all_eq_true.mp s4Tuples_ok.2.2.1 p hp)) |>.trans (List.map_id _)
  rw [hmap]; exact s4Tuples_ok.1

private lemma s4Perms_univ : (s4Tuples.map s4PermOfT).toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup s4Perms_nodup, List.length_map, s4Tuples_ok.2.1,
    Fintype.card_perm, Fintype.card_fin]
  decide

private lemma s4Reps_permToT (t : Fin 5) : permToT (s4Reps t) = s4RepT t :=
  (by decide : ∀ u : Fin 5, permToT (s4Reps u) = s4RepT u) t

private lemma s4Reps_cycleType :
    ∀ t : Fin 5, (s4Reps t).cycleType = match t with
      | 0 => 0 | 1 => {2} | 2 => {2, 2} | 3 => {3} | 4 => {4}
  | ⟨0, _⟩ => by simp [s4Reps]
  | ⟨1, _⟩ => by
    change (Equiv.swap (2 : Fin 4) 3).cycleType = {2}
    exact Equiv.Perm.isSwap_iff_cycleType.mp (by rw [Equiv.Perm.swap_isSwap_iff]; decide)
  | ⟨2, _⟩ => Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
  | ⟨3, _⟩ =>
    (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).cycleType
  | ⟨4, _⟩ => by
    have hcyc : (List.formPerm [(0 : Fin 4), 1, 2, 3]).IsCycle :=
      List.isCycle_formPerm (by decide) (by decide)
    have hsupp : (List.formPerm [(0 : Fin 4), 1, 2, 3]).support = Finset.univ := by
      rw [List.support_formPerm_of_nodup _ (by decide) (by decide)]; decide
    change (List.formPerm [(0 : Fin 4), 1, 2, 3]).cycleType = {4}
    rw [hcyc.cycleType, hsupp]; decide

private lemma s4Reps_partition_parts (t : Fin 5) :
    (s4Reps t).partition.parts = ↑(s4RepParts t) := by
  rw [Equiv.Perm.parts_partition, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, s4Reps_cycleType]
  revert t; decide

private lemma s4Reps_sign (t : Fin 5) : Equiv.Perm.sign (s4Reps t) = s4RepSign t := by
  rw [Equiv.Perm.sign_of_cycleType, s4Reps_cycleType]
  revert t; decide

private lemma s4Reps_orderOf (t : Fin 5) : orderOf (s4Reps t) = s4RepOrder t := by
  rw [← Equiv.Perm.lcm_cycleType, s4Reps_cycleType]
  revert t; decide

private lemma isConj_s4Rep_tTag (π : Equiv.Perm (Fin 4)) :
    IsConj (s4Reps (tTag (permToT π))) π := by
  have hmem : π ∈ s4Tuples.map s4PermOfT :=
    List.mem_toFinset.mp (s4Perms_univ.symm ▸ Finset.mem_univ π)
  rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
  have hp_ok := List.all_eq_true.mp s4Tuples_ok.2.2.1 p hp
  have hpt : permToT (s4PermOfT p) = p := permToT_s4PermOfT hp_ok
  obtain ⟨g, hg, hconj⟩ := List.any_eq_true.mp (List.all_eq_true.mp s4Tuples_ok.2.2.2 p hp)
  have hg_ok := List.all_eq_true.mp s4Tuples_ok.2.2.1 g hg
  have hgt : permToT (s4PermOfT g) = g := permToT_s4PermOfT hg_ok
  rw [hpt]
  have hmul : s4PermOfT g * s4Reps (tTag p) = s4PermOfT p * s4PermOfT g := by
    apply permToT_inj
    rw [permToT_mul, permToT_mul, hgt, hpt, s4Reps_permToT]
    exact decide_eq_true_eq.mp hconj
  exact isConj_iff.mpr ⟨s4PermOfT g, mul_inv_eq_of_eq_mul hmul⟩

private lemma perm_partition_parts_eq_tag (π : Equiv.Perm (Fin 4)) :
    π.partition.parts = ↑(s4RepParts (tTag (permToT π))) := by
  have hpart := Equiv.Perm.partition_eq_of_isConj.mp (isConj_s4Rep_tTag π)
  rw [← congrArg Nat.Partition.parts hpart, s4Reps_partition_parts]

private lemma perm_sign_eq_tag (π : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign π = s4RepSign (tTag (permToT π)) := by
  rcases isConj_iff.mp (isConj_s4Rep_tTag π) with ⟨g, hg⟩
  conv_lhs => rw [← hg]
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    mul_right_comm, Int.units_mul_self, one_mul, s4Reps_sign]

private lemma perm_orderOf_eq_tag (π : Equiv.Perm (Fin 4)) :
    orderOf π = s4RepOrder (tTag (permToT π)) := by
  rcases isConj_iff.mp (isConj_s4Rep_tTag π) with ⟨g, hg⟩
  conv_lhs => rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq, s4Reps_orderOf]

private lemma trace_permOp_mul_pauliQ_tag (n : ℕ) (π : Equiv.Perm (Fin 4)) :
    (permOp (QubitIdx n) π * pauliQ n).trace =
      ((2 : ℂ) ^ n) ^ s4RepQPow (tTag (permToT π)) := by
  rw [trace_permOp_mul_pauliQ, perm_partition_parts_eq_tag]
  have hq : ∀ t : Fin 5,
      (if ∀ r ∈ s4RepParts t, Even r then (s4RepParts t).length
       else (s4RepParts t).length - 2) = s4RepQPow t := by
    intro t
    have hb : (if (s4RepParts t).all (fun r ↦ decide (Even r)) then (s4RepParts t).length
        else (s4RepParts t).length - 2) = s4RepQPow t :=
      (by decide : ∀ u : Fin 5,
        (if (s4RepParts u).all (fun r ↦ decide (Even r)) then (s4RepParts u).length
         else (s4RepParts u).length - 2) = s4RepQPow u) t
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  simp only [Multiset.mem_coe, Multiset.coe_card]
  rw [← apply_ite (((2 : ℂ) ^ n) ^ ·), hq]

private lemma cycle_form_eq_list {α : Type*} [DecidableEq α] (l : List α)
    (hl : (l : Cycle α).Nodup) : Cycle.formPerm (l : Cycle α) hl = l.formPerm := rfl

private lemma pauliQ_one (n : ℕ) :
    (permOp (QubitIdx n) (1 : Equiv.Perm (Fin 4)) * pauliQ n).trace = ((2 : ℂ) ^ n) ^ 2 := by
  rw [trace_permOp_mul_pauliQ_tag]
  exact congrArg (((2 : ℂ) ^ n) ^ ·) (by decide : s4RepQPow (tTag (permToT 1)) = 2)

private lemma pauliQ_cycle2 (n : ℕ) (a b : Fin 4)
    (h : (([a, b] : List (Fin 4)) : Cycle (Fin 4)).Nodup) :
    (permOp (QubitIdx n) (Cycle.formPerm (([a, b] : List (Fin 4)) : Cycle (Fin 4)) h) *
      pauliQ n).trace = (2 : ℂ) ^ n := by
  have hne : a ≠ b := by simpa [Cycle.nodup_coe_iff] using h
  have hq : ∀ x y : Fin 4, x ≠ y → s4RepQPow (tTag (permToT (Equiv.swap x y))) = 1 := by decide
  rw [cycle_form_eq_list, List.formPerm_pair, trace_permOp_mul_pauliQ_tag, hq a b hne, pow_one]

private lemma pauliQ_cycle3 (n : ℕ) (a b c : Fin 4)
    (h : (([a, b, c] : List (Fin 4)) : Cycle (Fin 4)).Nodup) :
    (permOp (QubitIdx n) (Cycle.formPerm (([a, b, c] : List (Fin 4)) : Cycle (Fin 4)) h) *
      pauliQ n).trace = 1 := by
  have hnd : [a, b, c].Nodup := Cycle.nodup_coe_iff.mp h
  have hq : ∀ x y z : Fin 4, [x, y, z].Nodup →
      s4RepQPow (tTag (permToT (Equiv.swap x y * Equiv.swap y z))) = 0 := by decide
  rw [cycle_form_eq_list, List.formPerm_cons_cons, List.formPerm_pair,
    trace_permOp_mul_pauliQ_tag, hq a b c hnd, pow_zero]

private lemma pauliQ_cycle4 (n : ℕ) (a b c d : Fin 4)
    (h : (([a, b, c, d] : List (Fin 4)) : Cycle (Fin 4)).Nodup) :
    (permOp (QubitIdx n) (Cycle.formPerm (([a, b, c, d] : List (Fin 4)) : Cycle (Fin 4)) h) *
      pauliQ n).trace = (2 : ℂ) ^ n := by
  have hnd : [a, b, c, d].Nodup := Cycle.nodup_coe_iff.mp h
  have hq : ∀ x y z w : Fin 4, [x, y, z, w].Nodup →
      s4RepQPow (tTag (permToT (Equiv.swap x y * (Equiv.swap y z * Equiv.swap z w)))) = 1 := by
    decide
  rw [cycle_form_eq_list, List.formPerm_cons_cons, List.formPerm_cons_cons, List.formPerm_pair,
    trace_permOp_mul_pauliQ_tag, hq a b c d hnd, pow_one]

private lemma pauliQ_cycle22 (n : ℕ) (a b c d : Fin 4)
    (h1 : (([a, b] : List (Fin 4)) : Cycle (Fin 4)).Nodup)
    (h2 : (([c, d] : List (Fin 4)) : Cycle (Fin 4)).Nodup)
    (hd : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    (permOp (QubitIdx n) (Cycle.formPerm (([a, b] : List (Fin 4)) : Cycle (Fin 4)) h1 *
      Cycle.formPerm (([c, d] : List (Fin 4)) : Cycle (Fin 4)) h2) *
      pauliQ n).trace = ((2 : ℂ) ^ n) ^ 2 := by
  have hab : a ≠ b := by simpa [Cycle.nodup_coe_iff] using h1
  have hcd : c ≠ d := by simpa [Cycle.nodup_coe_iff] using h2
  have hnd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hab, hd.1, hd.2.1⟩, ⟨hd.2.2.1, hd.2.2.2⟩, hcd⟩
  have hq : ∀ x y z w : Fin 4, [x, y, z, w].Nodup →
      s4RepQPow (tTag (permToT (Equiv.swap x y * Equiv.swap z w))) = 2 := by decide
  rw [cycle_form_eq_list, cycle_form_eq_list, List.formPerm_pair, List.formPerm_pair,
    trace_permOp_mul_pauliQ_tag, hq a b c d hnd]

/-- All 24 basis ket-bra trace evaluations $\mathrm{Tr}(T_\sigma |ijkl\rangle\langle i'j'k'l'|)$
for $\sigma \in S_4$, matching Appendix H Table 4 (with row `(34)` corrected
to $\delta_{ii'}\delta_{jj'}\delta_{kl'}\delta_{lk'}$). -/
theorem table4_basisKetBra_traces {m : Type*} [Fintype m] [DecidableEq m]
    (i j k l i' j' k' l' : m) :
    let E := Matrix.piKronecker
      (fun r : Fin 4 ↦ Matrix.single (![i, j, k, l] r) (![i', j', k', l'] r) (1 : ℂ))
    (permOp m (1 : Equiv.Perm (Fin 4)) * E).trace =
      (if i = i' ∧ j = j' ∧ k = k' ∧ l = l' then 1 else 0) ∧
    (permOp m c[2, 3] * E).trace = (if i = i' ∧ j = j' ∧ k = l' ∧ l = k' then 1 else 0) ∧
    (permOp m c[1, 2] * E).trace = (if i = i' ∧ j = k' ∧ k = j' ∧ l = l' then 1 else 0) ∧
    (permOp m c[1, 2, 3] * E).trace = (if i = i' ∧ j = k' ∧ k = l' ∧ l = j' then 1 else 0) ∧
    (permOp m c[1, 3, 2] * E).trace = (if i = i' ∧ j = l' ∧ k = j' ∧ l = k' then 1 else 0) ∧
    (permOp m c[1, 3] * E).trace = (if i = i' ∧ j = l' ∧ k = k' ∧ l = j' then 1 else 0) ∧
    (permOp m c[0, 1] * E).trace = (if i = j' ∧ j = i' ∧ k = k' ∧ l = l' then 1 else 0) ∧
    (permOp m (c[0, 1] * c[2, 3]) * E).trace =
      (if i = j' ∧ j = i' ∧ k = l' ∧ l = k' then 1 else 0) ∧
    (permOp m c[0, 1, 2] * E).trace = (if i = j' ∧ j = k' ∧ k = i' ∧ l = l' then 1 else 0) ∧
    (permOp m c[0, 1, 2, 3] * E).trace = (if i = j' ∧ j = k' ∧ k = l' ∧ l = i' then 1 else 0) ∧
    (permOp m c[0, 1, 3, 2] * E).trace = (if i = j' ∧ j = l' ∧ k = i' ∧ l = k' then 1 else 0) ∧
    (permOp m c[0, 1, 3] * E).trace = (if i = j' ∧ j = l' ∧ k = k' ∧ l = i' then 1 else 0) ∧
    (permOp m c[0, 2, 1] * E).trace = (if i = k' ∧ j = i' ∧ k = j' ∧ l = l' then 1 else 0) ∧
    (permOp m c[0, 2, 3, 1] * E).trace = (if i = k' ∧ j = i' ∧ k = l' ∧ l = j' then 1 else 0) ∧
    (permOp m c[0, 2] * E).trace = (if i = k' ∧ j = j' ∧ k = i' ∧ l = l' then 1 else 0) ∧
    (permOp m c[0, 2, 3] * E).trace = (if i = k' ∧ j = j' ∧ k = l' ∧ l = i' then 1 else 0) ∧
    (permOp m (c[0, 2] * c[1, 3]) * E).trace =
      (if i = k' ∧ j = l' ∧ k = i' ∧ l = j' then 1 else 0) ∧
    (permOp m c[0, 2, 1, 3] * E).trace = (if i = k' ∧ j = l' ∧ k = j' ∧ l = i' then 1 else 0) ∧
    (permOp m c[0, 3, 2, 1] * E).trace = (if i = l' ∧ j = i' ∧ k = j' ∧ l = k' then 1 else 0) ∧
    (permOp m c[0, 3, 1] * E).trace = (if i = l' ∧ j = i' ∧ k = k' ∧ l = j' then 1 else 0) ∧
    (permOp m c[0, 3, 2] * E).trace = (if i = l' ∧ j = j' ∧ k = i' ∧ l = k' then 1 else 0) ∧
    (permOp m c[0, 3] * E).trace = (if i = l' ∧ j = j' ∧ k = k' ∧ l = i' then 1 else 0) ∧
    (permOp m c[0, 3, 1, 2] * E).trace = (if i = l' ∧ j = k' ∧ k = i' ∧ l = j' then 1 else 0) ∧
    (permOp m (c[0, 3] * c[1, 2]) * E).trace =
      (if i = l' ∧ j = k' ∧ k = j' ∧ l = i' then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [trace_permOp_mul_basisKetBra4]; simp
    by_cases h : i = i' ∧ j = j' ∧ k = k' ∧ l = l' <;> simp [h]
  all_goals
    rw [trace_permOp_mul_basisKetBra4]
    repeat rw [cycle_form_eq_list]
    repeat rw [List.formPerm_cons_cons]
    simp [Equiv.swap_apply_def]

/-- All 24 Pauli-$Q$ permutation traces $\mathrm{Tr}(T_\sigma Q)$ for $\sigma \in S_4$, matching
Appendix H Table 4 (with row `(1243)` corrected to $2^n$). -/
theorem table4_pauliQ_traces (n : ℕ) :
    let d : ℂ := (2 : ℂ) ^ n
    (permOp (QubitIdx n) (1 : Equiv.Perm (Fin 4)) * pauliQ n).trace = d ^ 2 ∧
    (permOp (QubitIdx n) c[2, 3] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[1, 2] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[1, 2, 3] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[1, 3, 2] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[1, 3] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 1] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) (c[0, 1] * c[2, 3]) * pauliQ n).trace = d ^ 2 ∧
    (permOp (QubitIdx n) c[0, 1, 2] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[0, 1, 2, 3] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 1, 3, 2] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 1, 3] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[0, 2, 1] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[0, 2, 3, 1] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 2] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 2, 3] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) (c[0, 2] * c[1, 3]) * pauliQ n).trace = d ^ 2 ∧
    (permOp (QubitIdx n) c[0, 2, 1, 3] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 3, 2, 1] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 3, 1] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[0, 3, 2] * pauliQ n).trace = 1 ∧
    (permOp (QubitIdx n) c[0, 3] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) c[0, 3, 1, 2] * pauliQ n).trace = d ∧
    (permOp (QubitIdx n) (c[0, 3] * c[1, 2]) * pauliQ n).trace = d ^ 2 :=
  ⟨pauliQ_one n, pauliQ_cycle2 n 2 3 _, pauliQ_cycle2 n 1 2 _, pauliQ_cycle3 n 1 2 3 _,
   pauliQ_cycle3 n 1 3 2 _, pauliQ_cycle2 n 1 3 _, pauliQ_cycle2 n 0 1 _,
   pauliQ_cycle22 n 0 1 2 3 _ _ (by decide), pauliQ_cycle3 n 0 1 2 _, pauliQ_cycle4 n 0 1 2 3 _,
   pauliQ_cycle4 n 0 1 3 2 _, pauliQ_cycle3 n 0 1 3 _, pauliQ_cycle3 n 0 2 1 _,
   pauliQ_cycle4 n 0 2 3 1 _, pauliQ_cycle2 n 0 2 _, pauliQ_cycle3 n 0 2 3 _,
   pauliQ_cycle22 n 0 2 1 3 _ _ (by decide), pauliQ_cycle4 n 0 2 1 3 _,
   pauliQ_cycle4 n 0 3 2 1 _, pauliQ_cycle3 n 0 3 1 _, pauliQ_cycle3 n 0 3 2 _,
   pauliQ_cycle2 n 0 3 _, pauliQ_cycle4 n 0 3 1 2 _, pauliQ_cycle22 n 0 3 1 2 _ _ (by decide)⟩

/-- Explicit counterexample witnesses for the two typographical discrepancies in Appendix H
Table 4: row `(34)` evaluates to $1$ on $|0001\rangle\langle 0010|$, and
row `(1243)` gives $\mathrm{Tr}(T_{(1243)} Q) = 2 \ne 1$ for $n = 1$. -/
theorem erratum_table4_discrepancies :
    (permOp (Fin 2) c[2, 3] * Matrix.piKronecker
        (fun r : Fin 4 ↦ Matrix.single (![(0 : Fin 2), 0, 0, 1] r)
          (![(0 : Fin 2), 0, 1, 0] r) (1 : ℂ))).trace = 1 ∧
    (permOp (QubitIdx 1) c[0, 1, 3, 2] * pauliQ 1).trace = 2 := by
  refine ⟨?_, ?_⟩
  · simpa using (table4_basisKetBra_traces (0 : Fin 2) 0 0 1 0 0 1 0).2.1
  · simpa using (table4_pauliQ_traces 1).2.2.2.2.2.2.2.2.2.2.1

/-- Exact sum over $S_4$ of $\mathrm{Tr}(T_\sigma Q)$:
$\sum_{\sigma \in S_4} \mathrm{Tr}(T_\sigma Q) = 4(2^n + 1)(2^n + 2)$. -/
theorem sum_trace_permOp_mul_pauliQ (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), (permOp (QubitIdx n) σ * pauliQ n).trace =
      4 * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2) := by
  let g : Multiset ℕ → ℂ := fun s ↦
    if ∀ r ∈ s, Even r then ((2 : ℂ) ^ n) ^ s.card else ((2 : ℂ) ^ n) ^ (s.card - 2)
  have hcon :
      ∑ σ : Equiv.Perm (Fin 4), (permOp (QubitIdx n) σ * pauliQ n).trace =
        ∑ σ : Equiv.Perm (Fin 4), g σ.partition.parts :=
    Finset.sum_congr rfl fun σ _ ↦ trace_permOp_mul_pauliQ n σ
  rw [hcon, sum_perm_fin4_nsmul_eq_table, s4ClassTable_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul, g]
  have h1 : ¬∀ r ∈ (↑[1, 1, 1, 1] : Multiset ℕ), Even r := by decide
  have h2 : ¬∀ r ∈ (↑[2, 1, 1] : Multiset ℕ), Even r := by decide
  have h3 : ∀ r ∈ (↑[2, 2] : Multiset ℕ), Even r := by decide
  have h4 : ¬∀ r ∈ (↑[3, 1] : Multiset ℕ), Even r := by decide
  have h5 : ∀ r ∈ (↑[4] : Multiset ℕ), Even r := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
    ite_eq_left_iff.mpr fun h ↦ absurd h3 h, ite_eq_right_iff.mpr fun h ↦ absurd h h4,
    ite_eq_left_iff.mpr fun h ↦ absurd h5 h]
  simp only [Multiset.coe_card, List.length_cons, List.length_nil]
  norm_num; ring

/-- Commuted sum over $S_4$: $\sum_{\sigma \in S_4} \mathrm{Tr}(Q T_\sigma) =
4(2^n + 1)(2^n + 2)$. -/
theorem sum_trace_pauliQ_mul_permOp (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), (pauliQ n * permOp (QubitIdx n) σ).trace =
      4 * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2) := by
  simp_rw [trace_pauliQ_mul_permOp]; exact sum_trace_permOp_mul_pauliQ n

/-- Exact 4-copy Haar expectation of $\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})$ for any
$n$-qubit pure state $\rho$:
$\mathbb{E}_U[\mathrm{Tr}(Q (U \rho U^\dagger)^{\otimes 4})] = \frac{4}{2^n(2^n + 3)}$. -/
theorem haarIntegral_trace_pauliQ_mul_kroneckerPower (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      4 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 3)) := by
  rw [haarIntegral_trace_mul_kroneckerPower_pureState 4 (pauliQ n) hρ, sum_trace_pauliQ_mul_permOp,
    card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  have hd0 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hd1 : (2 : ℂ) ^ n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 ^ n)
  have hd2 : (2 : ℂ) ^ n + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 ^ n + 1)
  have hd3 : (2 : ℂ) ^ n + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 ^ n + 2)
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hd0, hd1, hd2, hd3]

private noncomputable def traceMulLeftCLM {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℂ) : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (X * M).trace
      map_add' := fun A B ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ((Fintype.card m : ℝ) * ‖X‖) fun M ↦ by
      change ‖(X * M).trace‖ ≤ ((Fintype.card m : ℝ) * ‖X‖) * ‖M‖
      calc
        ‖(X * M).trace‖ ≤ (Fintype.card m : ℝ) * ‖X * M‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm (X * M)
        _ ≤ (Fintype.card m : ℝ) * (‖X‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul X M) (Nat.cast_nonneg _)
        _ = ((Fintype.card m : ℝ) * ‖X‖) * ‖M‖ := by ring

private lemma integrable_trace_pauliQ_unitaryConj (n : ℕ)
    (ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
      (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace)
      (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) := by
  have hfun :
      (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
        (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace) =
      fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
        traceMulLeftCLM (pauliQ n)
          (Matrix.piKronecker (fun _ : Fin 4 ↦ U.1) * ρ.kroneckerPower (Fin 4) *
            (Matrix.piKronecker (fun _ : Fin 4 ↦ U.1))ᴴ) := by
    funext U; change (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace = _
    congr 2
    rw [unitaryConj_def, Matrix.kroneckerPower_mul, Matrix.kroneckerPower_mul,
      ← piKronecker_const_eq_kroneckerPower (A := U.1),
      ← piKronecker_const_eq_kroneckerPower (A := U.1ᴴ), ← Matrix.piKronecker_conjTranspose]
  rw [hfun]
  exact (traceMulLeftCLM (pauliQ n)).integrable_comp
    (Matrix.integrable_unitaryGroup_piKronecker_conj 4 _)

/-- Exact Haar expectation of stabilizer purity on pure states:
$\mathbb{E}_U[\mathrm{SP}(U \rho U^\dagger)] = \frac{4}{2^n + 3}$. -/
theorem haarIntegral_stabilizerPurity_pureState (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      stabilizerPurity (unitaryConj U ρ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      4 / ((2 : ℝ) ^ n + 3) := by
  simp_rw [stabilizerPurity_def]
  rw [MeasureTheory.integral_const_mul]
  have hre := Complex.reCLM.integral_comp_comm (integrable_trace_pauliQ_unitaryConj n ρ)
  have heq :
      (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        Complex.reCLM ((pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
        (pauliQ n * (unitaryConj U ρ).kroneckerPower (Fin 4)).trace.re
          ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) := rfl
  rw [← heq, hre, haarIntegral_trace_pauliQ_mul_kroneckerPower n hρ]
  have hcast :
      Complex.reCLM (4 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 3))) =
        4 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 3)) := by
    have hq : (4 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 3))) =
        (((4 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 3)) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hq, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hcast]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h3ne : (2 : ℝ) ^ n + 3 ≠ 0 := by positivity
  field_simp [h2ne, h3ne]

/-- Exact Haar expectation of linear stabilizer entropy on pure states (Section 2.3, Eq. 10):
$\mathbb{E}_U[M_{\mathrm{lin}}(U \rho U^\dagger)] = 1 - \frac{4}{2^n + 3}$. -/
theorem haarIntegral_linearStabilizerEntropy_pureState (n : ℕ)
    {ρ : Matrix (QubitIdx n) (QubitIdx n) ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup (QubitIdx n) ℂ,
      linearStabilizerEntropy (unitaryConj U ρ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) =
      1 - 4 / ((2 : ℝ) ^ n + 3) := by
  simp_rw [linearStabilizerEntropy_def]
  have hint :
      Integrable (fun U : Matrix.unitaryGroup (QubitIdx n) ℂ ↦
        stabilizerPurity (unitaryConj U ρ))
        (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)) := by
    simp_rw [stabilizerPurity_def]
    exact (Complex.reCLM.integrable_comp (integrable_trace_pauliQ_unitaryConj n ρ)).const_mul _
  rw [MeasureTheory.integral_sub (integrable_const _) hint,
    MeasureTheory.integral_const, smul_eq_mul,
    show (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx n) ℂ)).real Set.univ = 1 by
      rw [Measure.real_def, Matrix.haarProb_unitaryGroup_univ, ENNReal.toReal_one],
    one_mul, haarIntegral_stabilizerPurity_pureState n hρ]

/-- Exact $S_4$ permutation coefficients for the 4-copy unitary Haar twirl of $Q$ at dimension $d$:
$\frac{-d}{d^2(d^2 - 9)}$ on odd permutations, $\frac{3}{d^2(d^2 - 9)}$ on 3-cycles, and
$\frac{d^2 - 6}{d^2(d^2 - 9)}$ on $1$ and double transpositions. -/
@[nolint defsWithUnderscore]
noncomputable def pauliQTwirlCoeff (d : ℂ) (π : Equiv.Perm (Fin 4)) : ℂ :=
  if Equiv.Perm.sign π = -1 then -d / (d ^ 2 * (d ^ 2 - 9))
  else if orderOf π = 3 then 3 / (d ^ 2 * (d ^ 2 - 9))
  else (d ^ 2 - 6) / (d ^ 2 * (d ^ 2 - 9))

/-- Definitional unfolding of `pauliQTwirlCoeff`. -/
lemma pauliQTwirlCoeff_def (d : ℂ) (π : Equiv.Perm (Fin 4)) :
    pauliQTwirlCoeff d π =
      if Equiv.Perm.sign π = -1 then -d / (d ^ 2 * (d ^ 2 - 9))
      else if orderOf π = 3 then 3 / (d ^ 2 * (d ^ 2 - 9))
      else (d ^ 2 - 6) / (d ^ 2 * (d ^ 2 - 9)) := by rfl

private def s4TwirlNumDeg : Fin 5 → ℤ × ℤ × ℤ
  | 0 => (-6, 0, 1) | 1 => (0, -1, 0) | 2 => (-6, 0, 1) | 3 => (3, 0, 0) | 4 => (0, -1, 0)

private def s4TwirlRowCoeff (t₀ : Fin 5) (j : Fin 7) : ℤ :=
  (s4Tuples.map fun p ↦
    let c := s4TwirlNumDeg (tTag p)
    let q := s4RepPartsCard (tTag (tMul (s4RepT t₀) p))
    (if q = j.1 then c.1 else 0) + (if q + 1 = j.1 then c.2.1 else 0) +
    (if q + 2 = j.1 then c.2.2 else 0)).sum

private def s4TwirlRhsCoeff (t₀ : Fin 5) (j : Fin 7) : ℤ :=
  let q := s4RepQPow t₀
  (if q + 4 = j.1 then 1 else 0) - (if q + 2 = j.1 then 9 else 0)

private lemma s4TwirlRowCoeff_eq_rhs :
    ∀ t₀ : Fin 5, ∀ j : Fin 7, s4TwirlRowCoeff t₀ j = s4TwirlRhsCoeff t₀ j := by
  decide

private lemma pauliQTwirlCoeff_eq_num (d : ℂ) (π : Equiv.Perm (Fin 4)) :
    pauliQTwirlCoeff d π =
      (let c := s4TwirlNumDeg (tTag (permToT π))
       (c.1 : ℂ) + (c.2.1 : ℂ) * d + (c.2.2 : ℂ) * d ^ 2) / (d ^ 2 * (d ^ 2 - 9)) := by
  rw [pauliQTwirlCoeff_def, perm_sign_eq_tag, perm_orderOf_eq_tag]
  rcases h : tTag (permToT π) with ⟨k, hk⟩
  interval_cases k <;> simp [s4RepSign, s4RepOrder, s4TwirlNumDeg] <;> ring

private lemma two_pow_sq_sub_nine_ne_zero (n : ℕ) : ((2 : ℂ) ^ n) ^ 2 - 9 ≠ 0 := by
  have hnat : (2 ^ n) ^ 2 ≠ 9 := by
    cases n with
    | zero => decide
    | succ k =>
      have hev : Even ((2 ^ (k + 1)) ^ 2) := ⟨2 * (2 ^ k) ^ 2, by ring⟩
      intro h9; rw [h9] at hev; exact (by decide : ¬Even 9) hev
  intro h
  exact hnat (Nat.cast_injective (by simpa using sub_eq_zero.mp h : (((2 ^ n) ^ 2 : ℕ) : ℂ) = 9))

private lemma trace_pauliQTwirl_conj (n : ℕ) (d : ℂ) (g σ : Equiv.Perm (Fin 4)) :
    (permOp (QubitIdx n) (g * σ * g⁻¹) * ∑ π : Equiv.Perm (Fin 4),
        pauliQTwirlCoeff d π • permOp (QubitIdx n) π).trace =
      (permOp (QubitIdx n) σ * ∑ π : Equiv.Perm (Fin 4),
        pauliQTwirlCoeff d π • permOp (QubitIdx n) π).trace := by
  have hcoeff_conj (π : Equiv.Perm (Fin 4)) :
      pauliQTwirlCoeff d (g * π * g⁻¹) = pauliQTwirlCoeff d π := by
    rw [pauliQTwirlCoeff_def, pauliQTwirlCoeff_def, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul, ← MulAut.conj_apply,
      MulEquiv.orderOf_eq]
  rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
  refine Equiv.sum_comp (Equiv.mulRight g⁻¹ |>.trans (Equiv.mulLeft g)) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  change (permOp (QubitIdx n) (g * σ * g⁻¹) *
      (pauliQTwirlCoeff d (g * π * g⁻¹) • permOp (QubitIdx n) (g * π * g⁻¹))).trace =
    (permOp (QubitIdx n) σ * (pauliQTwirlCoeff d π • permOp (QubitIdx n) π)).trace
  rw [hcoeff_conj, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul,
    ← permOp_mul, ← permOp_mul, trace_permOp_eq_card_pow_parts_card,
    trace_permOp_eq_card_pow_parts_card]
  have hmul : g * σ * g⁻¹ * (g * π * g⁻¹) = g * (σ * π) * g⁻¹ := by group
  rw [hmul, Equiv.Perm.partition_eq_of_isConj.mp (isConj_iff.mpr ⟨g, rfl⟩).symm]

private lemma trace_pauliQTwirl_rep (n : ℕ) (t₀ : Fin 5) :
    (permOp (QubitIdx n) (s4Reps t₀) * ∑ π : Equiv.Perm (Fin 4),
        pauliQTwirlCoeff ((2 : ℂ) ^ n) π • permOp (QubitIdx n) π).trace =
      (permOp (QubitIdx n) (s4Reps t₀) * pauliQ n).trace := by
  set d : ℂ := (2 : ℂ) ^ n
  have hden : d ^ 2 * (d ^ 2 - 9) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero n (by norm_num))) (two_pow_sq_sub_nine_ne_zero n)
  have hLHS :
      (permOp (QubitIdx n) (s4Reps t₀) * ∑ π : Equiv.Perm (Fin 4),
          pauliQTwirlCoeff d π • permOp (QubitIdx n) π).trace =
        (∑ j : Fin 7, (s4TwirlRowCoeff t₀ j : ℂ) * d ^ (j : ℕ)) / (d ^ 2 * (d ^ 2 - 9)) := by
    rw [Matrix.mul_sum, Matrix.trace_sum, ← s4Perms_univ, List.sum_toFinset _ s4Perms_nodup,
      List.map_map, ← List.sum_toFinset _ s4Tuples_ok.1]
    simp only [Function.comp_def]
    have hterm (p : Perm4T) (hp : p ∈ s4Tuples) :
        (permOp (QubitIdx n) (s4Reps t₀) *
            (pauliQTwirlCoeff d (s4PermOfT p) • permOp (QubitIdx n) (s4PermOfT p))).trace =
          (∑ j : Fin 7,
            (((if s4RepPartsCard (tTag (tMul (s4RepT t₀) p)) = j.1 then
                (s4TwirlNumDeg (tTag p)).1 else 0) +
              (if s4RepPartsCard (tTag (tMul (s4RepT t₀) p)) + 1 = j.1 then
                (s4TwirlNumDeg (tTag p)).2.1 else 0) +
              (if s4RepPartsCard (tTag (tMul (s4RepT t₀) p)) + 2 = j.1 then
                (s4TwirlNumDeg (tTag p)).2.2 else 0) : ℤ) : ℂ) * d ^ (j : ℕ)) /
            (d ^ 2 * (d ^ 2 - 9)) := by
      have hp_ok := List.all_eq_true.mp s4Tuples_ok.2.2.1 p hp
      have hpt : permToT (s4PermOfT p) = p := permToT_s4PermOfT hp_ok
      rw [Matrix.mul_smul, Matrix.trace_smul, ← permOp_mul, trace_permOp_eq_card_pow_parts_card,
        card_qubitIdx, Nat.cast_pow, Nat.cast_ofNat, perm_partition_parts_eq_tag,
        pauliQTwirlCoeff_eq_num, hpt, smul_eq_mul, permToT_mul, s4Reps_permToT, hpt]
      have hlen : (s4RepParts (tTag (tMul (s4RepT t₀) p))).length =
          s4RepPartsCard (tTag (tMul (s4RepT t₀) p)) :=
        (by decide : ∀ u : Fin 5, (s4RepParts u).length = s4RepPartsCard u) _
      have hq_le : s4RepPartsCard (tTag (tMul (s4RepT t₀) p)) ≤ 4 :=
        (by decide : ∀ u : Fin 5, s4RepPartsCard u ≤ 4) _
      change ((s4TwirlNumDeg (tTag p)).1 + (s4TwirlNumDeg (tTag p)).2.1 * d +
          (s4TwirlNumDeg (tTag p)).2.2 * d ^ 2) / (d ^ 2 * (d ^ 2 - 9)) *
          d ^ (s4RepParts (tTag (tMul (s4RepT t₀) p))).length = _
      rw [hlen, div_mul_eq_mul_div]
      congr 1
      set q := s4RepPartsCard (tTag (tMul (s4RepT t₀) p))
      set c := s4TwirlNumDeg (tTag p)
      interval_cases q <;> simp [Fin.sum_univ_succ, pow_succ] <;> ring
    rw [Finset.sum_congr rfl fun p hp ↦ hterm p (List.mem_toFinset.mp hp), ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [s4TwirlRowCoeff, ← List.sum_toFinset _ s4Tuples_ok.1, Int.cast_sum, Int.cast_add,
      Int.cast_ite, Int.cast_zero]
  have hRHS :
      (permOp (QubitIdx n) (s4Reps t₀) * pauliQ n).trace =
        (∑ j : Fin 7, (s4TwirlRhsCoeff t₀ j : ℂ) * d ^ (j : ℕ)) / (d ^ 2 * (d ^ 2 - 9)) := by
    rw [trace_permOp_mul_pauliQ_tag, s4Reps_permToT]
    have htag : tTag (s4RepT t₀) = t₀ := (by decide : ∀ u : Fin 5, tTag (s4RepT u) = u) t₀
    rw [htag]
    have hpoly : (∑ j : Fin 7, (s4TwirlRhsCoeff t₀ j : ℂ) * d ^ (j : ℕ)) =
        d ^ 2 * (d ^ 2 - 9) * d ^ s4RepQPow t₀ := by
      rcases t₀ with ⟨k, hk⟩
      interval_cases k <;> simp [s4TwirlRhsCoeff, s4RepQPow, Fin.sum_univ_succ, pow_succ] <;> ring
    rw [hpoly, mul_div_cancel_left₀ _ hden]
  rw [hLHS, hRHS]
  exact congrArg (· / (d ^ 2 * (d ^ 2 - 9)))
    (Finset.sum_congr rfl fun j _ ↦ by rw [s4TwirlRowCoeff_eq_rhs])

/-- **Exact 4-copy unitary Haar twirl of `pauliQ n`** for every $n \ge 0$:
$$\mathbb{E}_{U \in \mathrm{U}(2^n)}\!\left[U^{\otimes 4} Q (U^\dagger)^{\otimes 4}\right] =
\sum_{\pi \in S_4} c_\pi(2^n)\, T_\pi,$$
where $c_\pi(d) = -\frac{d}{d^2(d^2-9)}$ for odd $\pi$, $\frac{3}{d^2(d^2-9)}$ for 3-cycles,
and $\frac{d^2-6}{d^2(d^2-9)}$ for $1$ and double transpositions. -/
theorem haarTensorTwirl_pauliQ (n : ℕ) :
    Matrix.haarTensorTwirl 4 (pauliQ n) =
      ∑ π : Equiv.Perm (Fin 4), pauliQTwirlCoeff ((2 : ℂ) ^ n) π • permOp (QubitIdx n) π := by
  refine haarTensorTwirl_eq_of_mem_permOp_span_of_trace_eq (pauliQ n)
    (pauliQTwirlCoeff ((2 : ℂ) ^ n)) fun σ ↦ ?_
  rcases isConj_iff.mp (isConj_s4Rep_tTag σ) with ⟨g, hg⟩
  conv_lhs =>
    rw [← hg, trace_pauliQTwirl_conj, trace_pauliQTwirl_rep, trace_permOp_mul_pauliQ_tag,
      s4Reps_permToT, (by decide : ∀ u : Fin 5, tTag (s4RepT u) = u) _]
  rw [trace_permOp_mul_pauliQ_tag]

end Papers.arxiv_2501_19261
