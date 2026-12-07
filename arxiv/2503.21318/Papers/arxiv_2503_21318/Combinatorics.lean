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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Analytic.Binomial

/-!
# Combinatorial and Power-Series Preliminaries for Koopman-Hill Error Bounds

Combinatorial and analytic preliminaries for Koopman-Hill truncation error bounds
(`arXiv:2503.21318v2`).

## Main declarations

* **Stars and bars (`\label{def:multiindex}`, `\label{def:intindex}`,
  `\label{lem:proof:starsbars}`)**:
  `natIndexFinset`, `natIndexFinset_def`, `mem_natIndexFinset`, `intIndexFinset`,
  `intIndexFinset_def`, `mem_intIndexFinset`, `card_natIndexFinset_eq_multichoose`,
  `card_natIndexFinset_eq_choose`, `natCard_natIndex_eq_choose`, `card_intIndexFinset_le`,
  `natCard_intIndex_le`, `natCard_intIndex_lt_iff`, `starsbars_intIndex_one_one_counterexample`.
* **Upper-entry Vandermonde (`\label{lem:proof:prelim:combin:2sum}`,
  `\label{cor:proof:prelim:vandermonde:multsums}`)**:
  `sum_choose_add_mul_choose_sub`, `natIndexLeFinset`, `natIndexLeFinset_def`,
  `mem_natIndexLeFinset`, `nestedVandermondeSum`, `nestedVandermondeSum_def`,
  `nestedVandermondeSum_zero`, `nestedVandermondeSum_succ`, `sum_natIndexLeFinset_choose`,
  `nestedVandermondeSum_eq_choose`.
* **Polynomial degree-$L$ shift (for `\label{lem:proof:xi_p:deriv}`)**:
  `sum_natIndexFinset_mul_add_pow`, `sum_natIndexFinset_mul_add_pow_div_factorial`.
* **Taylor series and remainder (`\label{lem:series_eval}`, Eq. L540--L555)**:
  `summable_choose_mul_rpow_mul_pow`, `hasSum_choose_mul_pow`, `hasSum_choose_mul_pow_one_div`,
  `hasSum_taylorRemainder_choose`, `tsum_taylorRemainder_choose_eq`, `taylorRemainder_choose_le`,
  `tendsto_taylorRemainder_choose`, `tsum_posNat_exp_taylorRemainder_le`.

## Source correspondence

* `\label{def:multiindex}` (L300--L309), `\label{def:intindex}` (L314--L324),
  `\label{lem:proof:starsbars}` (L1509--L1517): multi-indices, signed tuples, and stars-and-bars.
* `\label{lem:proof:prelim:combin:2sum}` (L1520--L1537),
  `\label{cor:proof:prelim:vandermonde:multsums}` (L1539--L1558): upper-entry Vandermonde sums.
* `\label{lem:series_eval}` (L1562--L1641) and L540--L555: negative-binomial series and tail bounds.

## Formalization notes

* **Lemma 13, item ii**: states strict $<$ for all $m, M \in \mathbb{N}$, whereas for $m = 1$ and
  $M \ge 1$ both sides equal $2$ (`natCard_intIndex_lt_iff`,
  `starsbars_intIndex_one_one_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Finset Topology

/-! ### Multi-indices, integer index tuples, and stars-and-bars -/

/-- The finite set of length-`m` nonnegative multi-indices with $\ell_1$-norm equal to `M`. -/
def natIndexFinset (m M : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)).filter fun α ↦ ∑ k, α k = M

/-- Definitional equation for `natIndexFinset`. -/
theorem natIndexFinset_def (m M : ℕ) :
    natIndexFinset m M =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)).filter fun α ↦ ∑ k, α k = M :=
  rfl

/-- A multi-index `α : Fin m → ℕ` belongs to `natIndexFinset m M` iff its entries sum to `M`. -/
@[simp, grind =]
theorem mem_natIndexFinset {m M : ℕ} {α : Fin m → ℕ} :
    α ∈ natIndexFinset m M ↔ ∑ k, α k = M := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun k ↦ Finset.mem_range.2 ?_
  have hle : α k ≤ ∑ j : Fin m, α j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ k)
  omega

/-- The finite set of length-`m` integer index tuples with $\ell_1$-norm equal to `M`. -/
def intIndexFinset (m M : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(M : ℤ)) M).filter
    fun p ↦ ∑ k, (p k).natAbs = M

/-- Definitional equation for `intIndexFinset`. -/
theorem intIndexFinset_def (m M : ℕ) :
    intIndexFinset m M =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(M : ℤ)) M).filter
        fun p ↦ ∑ k, (p k).natAbs = M :=
  rfl

/-- An integer tuple `p : Fin m → ℤ` belongs to `intIndexFinset m M` iff the sum of the
absolute values of its entries equals `M`. -/
@[simp, grind =]
theorem mem_intIndexFinset {m M : ℕ} {p : Fin m → ℤ} :
    p ∈ intIndexFinset m M ↔ ∑ k, (p k).natAbs = M := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun k ↦ Finset.mem_Icc.2 ?_
  have hle : (p k).natAbs ≤ ∑ j : Fin m, (p j).natAbs :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (p j).natAbs) (Finset.mem_univ k)
  omega

private lemma sum_count_multiset_fin {m : ℕ} (s : Multiset (Fin m)) :
    ∑ k : Fin m, s.count k = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih => simp [Multiset.count_cons, Finset.sum_add_distrib, ih]

private lemma count_sum_replicate_fin {m : ℕ} (α : Fin m → ℕ) (k : Fin m) :
    (∑ j : Fin m, Multiset.replicate (α j) j).count k = α k := by
  classical
  have hmap : (∑ j : Fin m, Multiset.replicate (α j) j).count k =
      ∑ j : Fin m, (Multiset.replicate (α j) j).count k := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj, ih]
  rw [hmap]; simp [Multiset.count_replicate, eq_comm]

private lemma card_sum_replicate_fin {m : ℕ} (α : Fin m → ℕ) :
    (∑ j : Fin m, Multiset.replicate (α j) j).card = ∑ j : Fin m, α j := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, ih]

private def natIndexEquivSym (m M : ℕ) :
    { α : Fin m → ℕ // ∑ k, α k = M } ≃ Sym (Fin m) M where
  toFun α := ⟨∑ j : Fin m, Multiset.replicate (α.1 j) j, by rw [card_sum_replicate_fin, α.2]⟩
  invFun s := ⟨fun k ↦ s.1.count k, by simpa only using (sum_count_multiset_fin s.1).trans s.2⟩
  left_inv α := Subtype.ext (funext fun k ↦ count_sum_replicate_fin α.1 k)
  right_inv s := by ext k; exact count_sum_replicate_fin (fun j ↦ s.1.count j) k

/-- The number of length-`m` nonnegative multi-indices of norm `M` equals `Nat.multichoose m M`. -/
theorem card_natIndexFinset_eq_multichoose (m M : ℕ) :
    #(natIndexFinset m M) = Nat.multichoose m M := by
  classical
  rw [← Fintype.card_coe]
  let e1 : ↥(natIndexFinset m M) ≃ { α : Fin m → ℕ // ∑ k, α k = M } :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_natIndexFinset)
  calc
    Fintype.card ↥(natIndexFinset m M) = Fintype.card (Sym (Fin m) M) :=
      Fintype.card_congr (e1.trans (natIndexEquivSym m M))
    _ = Nat.multichoose m M := by rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]

/-- Stars-and-bars formula for `1 ≤ m`: the number of length-`m` nonnegative multi-indices of
norm `M` equals `(M + m - 1).choose (m - 1)`. -/
theorem card_natIndexFinset_eq_choose {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    #(natIndexFinset m M) = (M + m - 1).choose (m - 1) := by
  rw [card_natIndexFinset_eq_multichoose, Nat.multichoose_eq, ← Nat.choose_symm (by omega)]
  congr 1 <;> omega

/-- Stars-and-bars cardinality for `{ α : Fin m → ℕ // ∑ k, α k = M }` when `1 ≤ m`. -/
theorem natCard_natIndex_eq_choose {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    Nat.card { α : Fin m → ℕ // ∑ k, α k = M } = (M + m - 1).choose (m - 1) := by
  let e : { α : Fin m → ℕ // ∑ k, α k = M } ≃ ↥(natIndexFinset m M) :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_natIndexFinset.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_natIndexFinset_eq_choose hm M]

private def intEmbed (m M : ℕ) (p : ↥(intIndexFinset m M)) :
    ↥(natIndexFinset m M) × (Fin m → Bool) :=
  (⟨fun k ↦ (p.1 k).natAbs, mem_natIndexFinset.2 (mem_intIndexFinset.1 p.2)⟩,
    fun k ↦ decide (p.1 k < 0))

private lemma intEmbed_injective (m M : ℕ) : Function.Injective (intEmbed m M) := by
  intro p q hpq
  have hp1 := (Prod.ext_iff.1 hpq).1
  have hp2 := (Prod.ext_iff.1 hpq).2
  ext k
  have h1 : (p.1 k).natAbs = (q.1 k).natAbs := congrFun (congrArg Subtype.val hp1) k
  have hlt : p.1 k < 0 ↔ q.1 k < 0 := by
    simpa [intEmbed] using congrArg (· = true) (congrFun hp2 k)
  omega

/-- The number of length-`m` integer index tuples of $\ell_1$-norm `M` is at most
`2 ^ m * Nat.multichoose m M`. -/
theorem card_intIndexFinset_le (m M : ℕ) :
    #(intIndexFinset m M) ≤ 2 ^ m * Nat.multichoose m M := by
  classical
  have hle := Fintype.card_le_of_injective (intEmbed m M) (intEmbed_injective m M)
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, card_natIndexFinset_eq_multichoose,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm] at hle
  exact hle

/-- Upper bound on the number of length-`m` integer index tuples of $\ell_1$-norm `M` for
`1 ≤ m`. -/
theorem natCard_intIndex_le {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    Nat.card { p : Fin m → ℤ // ∑ k, (p k).natAbs = M } ≤
      2 ^ m * (M + m - 1).choose (m - 1) := by
  let e : { p : Fin m → ℤ // ∑ k, (p k).natAbs = M } ≃ ↥(intIndexFinset m M) :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_intIndexFinset.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    ← card_natIndexFinset_eq_choose hm M, card_natIndexFinset_eq_multichoose]
  exact card_intIndexFinset_le m M

/-- Exact characterization of strict inequality in the signed stars-and-bars bound for
`1 ≤ m`: strict inequality holds iff `2 ≤ m ∨ M = 0`. -/
theorem natCard_intIndex_lt_iff {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    Nat.card { p : Fin m → ℤ // ∑ k, (p k).natAbs = M } <
      2 ^ m * (M + m - 1).choose (m - 1) ↔ 2 ≤ m ∨ M = 0 := by
  classical
  let e : { p : Fin m → ℤ // ∑ k, (p k).natAbs = M } ≃ ↥(intIndexFinset m M) :=
    Equiv.subtypeEquivRight (fun _ ↦ mem_intIndexFinset.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ← card_natIndexFinset_eq_choose hm M,
    ← Fintype.card_coe (natIndexFinset m M)]
  have hprod : Fintype.card (↥(natIndexFinset m M) × (Fin m → Bool)) =
      2 ^ m * Fintype.card ↥(natIndexFinset m M) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
  rw [← hprod]
  constructor
  · intro hlt; by_contra hnot
    have hm1 : m = 1 := by omega
    subst hm1
    have hsurj : Function.Surjective (intEmbed 1 M) := by
      rintro ⟨⟨α, hα⟩, s⟩
      have hα0 : α 0 = M := by simpa [mem_natIndexFinset] using hα
      let p : Fin 1 → ℤ := fun _ ↦ if s 0 then -(M : ℤ) else (M : ℤ)
      have hp : p ∈ intIndexFinset 1 M := by
        rw [mem_intIndexFinset]; cases hs : s 0 <;> simp [p, hs]
      refine ⟨⟨p, hp⟩, Prod.ext (Subtype.ext (funext fun k ↦ ?_)) (funext fun k ↦ ?_)⟩
      · fin_cases k; cases hs : s 0 <;> simp [intEmbed, p, hs, hα0]
      · fin_cases k; cases hs : s 0 <;> simp [intEmbed, p, hs]; omega
    exact hlt.ne (Fintype.card_of_bijective ⟨intEmbed_injective 1 M, hsurj⟩)
  · intro hcase
    let α : Fin m → ℕ := fun k ↦ if k.1 = 0 then M else 0
    have hα : α ∈ natIndexFinset m M := by
      rw [mem_natIndexFinset, ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ ⟨0, hm⟩)]
      have hzero : ∑ k ∈ Finset.univ.erase ⟨0, hm⟩, α k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h0)
        simp [α, hk0]
      simp [α, hzero]
    have hnotmem : (⟨α, hα⟩, fun _ : Fin m ↦ true) ∉ Set.range (intEmbed m M) := by
      rintro ⟨p, hp⟩
      have hval (k : Fin m) : (p.1 k).natAbs = α k :=
        congrFun (congrArg Subtype.val (Prod.ext_iff.1 hp).1) k
      have hsgn (k : Fin m) : decide (p.1 k < 0) = true := congrFun (Prod.ext_iff.1 hp).2 k
      rcases hcase with hm2 | rfl
      · have hp1 := hval ⟨1, hm2⟩; have hlt1 := of_decide_eq_true (hsgn ⟨1, hm2⟩)
        simp [α] at hp1; omega
      · have hp0 := hval ⟨0, hm⟩; have hlt0 := of_decide_eq_true (hsgn ⟨0, hm⟩)
        simp [α] at hp0; omega
    exact Fintype.card_lt_of_injective_of_notMem (intEmbed m M) (intEmbed_injective m M) hnotmem

/-- Counterexample at `m = 1, M = 1` showing that the signed stars-and-bars upper bound
`2 ^ m * (M + m - 1).choose (m - 1)` is achieved with equality (`2 = 2`) rather than strict `<`. -/
theorem starsbars_intIndex_one_one_counterexample :
    ¬ (Nat.card { p : Fin 1 → ℤ // ∑ k, (p k).natAbs = 1 } <
      2 ^ 1 * (1 + 1 - 1).choose (1 - 1)) := by
  rw [natCard_intIndex_lt_iff (le_refl 1) 1]
  decide

/-! ### Vandermonde upper-entry identities -/

private lemma sum_choose_sub_eq_choose (M P : ℕ) :
    ∑ α ∈ Finset.range (M + 1), (M + P - α).choose (M - α) = (M + P + 1).choose M := by
  have h1 : ∑ α ∈ Finset.range (M + 1), (M + P - α).choose (M - α) =
      ∑ α ∈ Finset.range (M + 1), (M + P - α).choose P :=
    Finset.sum_congr rfl fun α hα ↦
      Nat.choose_symm_of_eq_add (by have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα); omega)
  rw [h1, ← Finset.sum_range_reflect (fun β ↦ (M + P - β).choose P) (M + 1)]
  have h2 : ∑ β ∈ Finset.range (M + 1), (M + P - (M + 1 - 1 - β)).choose P =
      ∑ β ∈ Finset.range (M + 1), (β + P).choose P := Finset.sum_congr rfl fun β hβ ↦ by
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hβ)
    rw [show M + P - (M + 1 - 1 - β) = β + P by omega]
  rw [h2, Nat.sum_range_add_choose M P]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- Upper-entry Vandermonde identity: summing `(α + n).choose n * (M + P - α).choose (M - α)`
for `α ∈ {0, ..., M}` yields `(M + P + n + 1).choose M`. -/
theorem sum_choose_add_mul_choose_sub (n M P : ℕ) :
    ∑ α ∈ Finset.range (M + 1), (α + n).choose n * (M + P - α).choose (M - α) =
      (M + P + n + 1).choose M := by
  induction n generalizing M P with
  | zero => simpa using sum_choose_sub_eq_choose M P
  | succ n ih =>
    have hstep1 :
        ∑ α ∈ Finset.range (M + 1), (α + (n + 1)).choose (n + 1) * (M + P - α).choose (M - α) =
          ∑ α ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1),
            if i ≤ α then (i + n).choose n * (M + P - α).choose (M - α) else 0 := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαM : α ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα)
      rw [show α + (n + 1) = α + n + 1 by omega, ← Nat.sum_range_add_choose α n,
        Finset.sum_mul, ← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        ∑ i ∈ Finset.range (M + 1), ∑ α ∈ Finset.range (M + 1),
            (if i ≤ α then (i + n).choose n * (M + P - α).choose (M - α) else 0) =
          ∑ i ∈ Finset.range (M + 1), (i + n).choose n * (M + (P + 1) - i).choose (M - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [← Finset.sum_filter, show (Finset.range (M + 1)).filter (fun α ↦ i ≤ α) =
          Finset.Ico i (M + 1) by
        ext α; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
        ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, show M + 1 - i = M - i + 1 by omega]
      congr 1
      have hrew : ∑ k ∈ Finset.range (M - i + 1), (M + P - (i + k)).choose (M - (i + k)) =
          ∑ k ∈ Finset.range (M - i + 1), (M - i + P - k).choose (M - i - k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show M + P - (i + k) = M - i + P - k by omega, show M - (i + k) = M - i - k by omega]
      rw [hrew, sum_choose_sub_eq_choose (M - i) P]; congr 1; omega
    rw [hstep2, ih M (P + 1), show M + (P + 1) + n + 1 = M + P + (n + 1) + 1 by omega]

/-- The finite set of length-`m` nonnegative multi-indices with $\ell_1$-norm at most `M`. -/
def natIndexLeFinset (m M : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)).filter fun α ↦ ∑ k, α k ≤ M

/-- Definitional equation for `natIndexLeFinset`. -/
theorem natIndexLeFinset_def (m M : ℕ) :
    natIndexLeFinset m M =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)).filter fun α ↦ ∑ k, α k ≤ M :=
  rfl

/-- A multi-index `α : Fin m → ℕ` belongs to `natIndexLeFinset m M` iff its entries sum to at
most `M`. -/
@[simp, grind =]
theorem mem_natIndexLeFinset {m M : ℕ} {α : Fin m → ℕ} :
    α ∈ natIndexLeFinset m M ↔ ∑ k, α k ≤ M := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun k ↦ Finset.mem_range.2 ?_
  have hle : α k ≤ ∑ j : Fin m, α j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ k)
  omega

/-- Nested `m`-fold sum of binomial upper-entry products over the `M`-simplex. -/
def nestedVandermondeSum : ∀ (m : ℕ), ℕ → (Fin m → ℕ) → ℕ
  | 0, _, _ => 1
  | m + 1, M, n =>
    ∑ α ∈ Finset.range (M + 1),
      (α + n 0).choose (n 0) * nestedVandermondeSum m (M - α) (Fin.tail n)

/-- Definitional equation for `nestedVandermondeSum`. -/
theorem nestedVandermondeSum_def :
    nestedVandermondeSum = fun m ↦ match m with
      | 0 => fun _ _ ↦ 1
      | m' + 1 => fun M n ↦
        ∑ α ∈ Finset.range (M + 1),
          (α + n 0).choose (n 0) * nestedVandermondeSum m' (M - α) (Fin.tail n) := by
  funext m; cases m <;> rfl

/-- Base evaluation of `nestedVandermondeSum` at length `0`. -/
@[simp, grind =]
theorem nestedVandermondeSum_zero (M : ℕ) (n : Fin 0 → ℕ) :
    nestedVandermondeSum 0 M n = 1 :=
  rfl

/-- Recursive unfolding of `nestedVandermondeSum` at successor length `m + 1`. -/
@[simp, grind =]
theorem nestedVandermondeSum_succ (m M : ℕ) (n : Fin (m + 1) → ℕ) :
    nestedVandermondeSum (m + 1) M n =
      ∑ α ∈ Finset.range (M + 1),
        (α + n 0).choose (n 0) * nestedVandermondeSum m (M - α) (Fin.tail n) :=
  rfl

private lemma sum_natIndexLeFinset_eq_nestedVandermondeSum (m M : ℕ) (n : Fin m → ℕ) :
    ∑ α ∈ natIndexLeFinset m M, ∏ k, (α k + n k).choose (n k) =
      nestedVandermondeSum m M n := by
  induction m generalizing M with
  | zero =>
    have huniq : natIndexLeFinset 0 M = {Fin.elim0} := by
      ext α; simp [Subsingleton.elim α Fin.elim0]
    simp [huniq]
  | succ m ih =>
    rw [nestedVandermondeSum_succ]
    let S := (Finset.range (M + 1)).sigma fun α0 ↦ natIndexLeFinset m (M - α0)
    have hbij :
        ∑ α ∈ natIndexLeFinset (m + 1) M, ∏ k, (α k + n k).choose (n k) =
          ∑ p ∈ S, (p.1 + n 0).choose (n 0) *
            ∏ k : Fin m, (p.2 k + Fin.tail n k).choose (Fin.tail n k) := by
      refine Finset.sum_bij' (fun α _ ↦ ⟨α 0, Fin.tail α⟩) (fun p _ ↦ Fin.cons p.1 p.2)
        (fun α hα ↦ ?_) (fun p hp ↦ ?_) (fun α _ ↦ Fin.cons_self_tail α)
        (fun p _ ↦ by ext <;> simp) (fun α _ ↦ by rw [Fin.prod_univ_succ]; rfl)
      · rw [mem_natIndexLeFinset, Fin.sum_univ_succ] at hα
        refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
          mem_natIndexLeFinset.2 (by dsimp only [Fin.tail]; omega)⟩
      · rcases Finset.mem_sigma.1 hp with ⟨h0, htail⟩
        rw [Finset.mem_range] at h0; rw [mem_natIndexLeFinset] at htail
        rw [mem_natIndexLeFinset, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    rw [hbij, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun α0 _ ↦ by dsimp only; rw [← Finset.mul_sum, ih]

private lemma nestedVandermondeSum_eq_choose_all (m M : ℕ) (n : Fin m → ℕ) :
    nestedVandermondeSum m M n = (m + M + ∑ k, n k).choose M := by
  induction m generalizing M with
  | zero => simp
  | succ m ih =>
    rw [nestedVandermondeSum_succ, Fin.sum_univ_succ]
    have hstep :
        ∑ α ∈ Finset.range (M + 1),
            (α + n 0).choose (n 0) * nestedVandermondeSum m (M - α) (Fin.tail n) =
          ∑ α ∈ Finset.range (M + 1),
            (α + n 0).choose (n 0) * (M + (m + ∑ k : Fin m, n k.succ) - α).choose (M - α) :=
      Finset.sum_congr rfl fun α hα ↦ by
        have hαM : α ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hα)
        rw [ih (M - α) (Fin.tail n), show m + (M - α) + ∑ k : Fin m, Fin.tail n k =
          M + (m + ∑ k : Fin m, n k.succ) - α by simp only [Fin.tail]; omega]
    rw [hstep, sum_choose_add_mul_choose_sub (n 0) M (m + ∑ k : Fin m, n k.succ)]
    congr 1; omega

/-- Multi-index Vandermonde upper-entry identity over the `M`-simplex `natIndexLeFinset m M`. -/
theorem sum_natIndexLeFinset_choose (m M : ℕ) (n : Fin m → ℕ) :
    ∑ α ∈ natIndexLeFinset m M, ∏ k, (α k + n k).choose (n k) =
      (m + M + ∑ k, n k).choose M :=
  (sum_natIndexLeFinset_eq_nestedVandermondeSum m M n).trans
    (nestedVandermondeSum_eq_choose_all m M n)

/-- Multiple-sum Vandermonde upper-entry identity for `1 ≤ m`. -/
theorem nestedVandermondeSum_eq_choose {m : ℕ} (hm : 1 ≤ m) (M : ℕ) (n : Fin m → ℕ) :
    nestedVandermondeSum m M n = (m + M + ∑ k, n k).choose M := by
  cases m with
  | zero => exact absurd hm (by decide)
  | succ m' => exact nestedVandermondeSum_eq_choose_all (m' + 1) M n

/-! ### Polynomial degree-`L` shift identity -/

private lemma prod_sub_choose_eq_zero_of_exists_lt {m' : ℕ} (p0 : ℂ) (b : Fin m' → ℂ)
    (a β : Fin m' → ℕ) (hex : ∃ k : Fin m', a k < β k) :
    ∏ k : Fin m', b k ^ β k * p0 ^ (a k - β k) * ((a k).choose (β k) : ℂ) = 0 := by
  rcases hex with ⟨k0, hk0⟩
  exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [Nat.choose_eq_zero_of_lt hk0])

private lemma sum_sub_add_succ_eq {m' : ℕ} (α : Fin (m' + 1) → ℕ) (β : Fin m' → ℕ)
    (hle : ∀ k, β k ≤ α k.succ) :
    ∑ k : Fin m', (α k.succ - β k) + ∑ k : Fin m', β k = ∑ k : Fin m', α k.succ := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hle k)

private lemma natIndexFinset_shift_bij (m' L R : ℕ) (hRL : R ≤ L) (p0 : ℂ) (b : Fin m' → ℂ)
    {β : Fin m' → ℕ} (hβ : β ∈ natIndexFinset m' R) :
    ∑ α ∈ (natIndexFinset (m' + 1) L).filter (fun α ↦ ∀ k, β k ≤ α k.succ),
        p0 ^ α 0 * ∏ k : Fin m',
          b k ^ β k * p0 ^ (α k.succ - β k) * ((α k.succ).choose (β k) : ℂ) =
      ∑ γ ∈ natIndexLeFinset m' (L - R),
        p0 ^ (L - R) * (∏ k : Fin m', b k ^ β k) *
          (((∏ k : Fin m', (γ k + β k).choose (β k)) : ℕ) : ℂ) := by
  rw [mem_natIndexFinset] at hβ
  refine Finset.sum_bij' (fun α _ k ↦ α k.succ - β k)
    (fun γ _ ↦ Fin.cons (L - R - ∑ k, γ k) fun k ↦ γ k + β k) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rcases Finset.mem_filter.1 hα with ⟨hαL, hle⟩
    rw [mem_natIndexFinset, Fin.sum_univ_succ] at hαL; rw [mem_natIndexLeFinset]
    have hsum := sum_sub_add_succ_eq α β hle; omega
  · intro γ hγ
    rw [mem_natIndexLeFinset] at hγ
    refine Finset.mem_filter.2 ⟨mem_natIndexFinset.2 ?_, fun k ↦ Nat.le_add_left (β k) (γ k)⟩
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, hβ]
    omega
  · intro α hα
    rcases Finset.mem_filter.1 hα with ⟨hαL, hle⟩
    rw [mem_natIndexFinset, Fin.sum_univ_succ] at hαL
    have hsum := sum_sub_add_succ_eq α β hle
    ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp only [Fin.cons_zero]; omega
    · simp only [Fin.cons_succ]; exact Nat.sub_add_cancel (hle k)
  · intro γ _; ext k; simp only [Fin.cons_succ, Nat.add_sub_cancel]
  · intro α hα
    rcases Finset.mem_filter.1 hα with ⟨hαL, hle⟩
    rw [mem_natIndexFinset, Fin.sum_univ_succ] at hαL
    have hsum := sum_sub_add_succ_eq α β hle
    have hexp : α 0 + ∑ k : Fin m', (α k.succ - β k) = L - R := by omega
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hch (k : Fin m') : (α k.succ).choose (β k) = (α k.succ - β k + β k).choose (β k) := by
      rw [Nat.sub_add_cancel (hle k)]
    simp_rw [hch]
    have hp0 : p0 ^ α 0 * p0 ^ ∑ k : Fin m', (α k.succ - β k) = p0 ^ (L - R) := by
      rw [← pow_add, hexp]
    rw [Nat.cast_prod]
    calc
      p0 ^ α 0 * (((∏ k : Fin m', b k ^ β k) * p0 ^ ∑ k : Fin m', (α k.succ - β k)) *
          ∏ k : Fin m', ((α k.succ - β k + β k).choose (β k) : ℂ))
        = (p0 ^ α 0 * p0 ^ ∑ k : Fin m', (α k.succ - β k)) * (∏ k : Fin m', b k ^ β k) *
            ∏ k : Fin m', ((α k.succ - β k + β k).choose (β k) : ℂ) := by ring
      _ = p0 ^ (L - R) * (∏ k : Fin m', b k ^ β k) *
            ∏ k : Fin m', ((α k.succ - β k + β k).choose (β k) : ℂ) := by rw [hp0]

/-- Polynomial degree-`L` shift identity for complex monomial sums over `natIndexFinset`. -/
theorem sum_natIndexFinset_mul_add_pow (m' L : ℕ) (p0 : ℂ) (b : Fin m' → ℂ) :
    ∑ α ∈ natIndexFinset (m' + 1) L, p0 ^ α 0 * ∏ k : Fin m', (p0 + b k) ^ α k.succ =
      ∑ R ∈ Finset.range (L + 1), ((m' + L).choose (L - R) : ℂ) * p0 ^ (L - R) *
        ∑ β ∈ natIndexFinset m' R, ∏ k : Fin m', b k ^ β k := by
  let B : Finset (Fin m' → ℕ) := Fintype.piFinset fun _ : Fin m' ↦ Finset.range (L + 1)
  let term : (Fin (m' + 1) → ℕ) → (Fin m' → ℕ) → ℂ := fun α β ↦
    p0 ^ α 0 * ∏ k : Fin m', b k ^ β k * p0 ^ (α k.succ - β k) * ((α k.succ).choose (β k) : ℂ)
  have h1 :
      ∑ α ∈ natIndexFinset (m' + 1) L, p0 ^ α 0 * ∏ k : Fin m', (p0 + b k) ^ α k.succ =
        ∑ α ∈ natIndexFinset (m' + 1) L, ∑ β ∈ B, term α β := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαL : ∑ j, α j = L := mem_natIndexFinset.1 hα
    have hsub (k : Fin m') :
        (p0 + b k) ^ α k.succ = ∑ βk ∈ Finset.range (L + 1),
          b k ^ βk * p0 ^ (α k.succ - βk) * ((α k.succ).choose βk : ℂ) := by
      rw [add_comm, add_pow]
      have hle : α k.succ ≤ L :=
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ _)).trans_eq hαL
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun βk _ hnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hnot; simp [Nat.choose_eq_zero_of_lt hnot]
    simp_rw [hsub, Finset.prod_univ_sum, Finset.mul_sum]; rfl
  rw [h1, Finset.sum_comm]
  have hdrop :
      ∑ β ∈ B, ∑ α ∈ natIndexFinset (m' + 1) L, term α β =
        ∑ β ∈ natIndexLeFinset m' L, ∑ α ∈ natIndexFinset (m' + 1) L, term α β := by
    refine (Finset.sum_subset (fun β hβ ↦ ?_) fun β _ hnot ↦ ?_).symm
    · rw [mem_natIndexLeFinset] at hβ
      refine Fintype.mem_piFinset.2 fun k ↦ Finset.mem_range.2 ?_
      have hk := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (β j)) (Finset.mem_univ k); omega
    · rw [mem_natIndexLeFinset, not_le] at hnot
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hαL := mem_natIndexFinset.1 hα
      have hex : ∃ k : Fin m', α k.succ < β k := by
        by_contra hall; push Not at hall
        have hsum := (Finset.univ : Finset (Fin m')).sum_le_sum fun k _ ↦ hall k
        rw [Fin.sum_univ_succ] at hαL; omega
      simp [term, prod_sub_choose_eq_zero_of_exists_lt p0 b (fun k ↦ α k.succ) β hex]
  rw [hdrop, ← Finset.sum_fiberwise_of_maps_to
    (s := natIndexLeFinset m' L) (t := Finset.range (L + 1)) (g := fun β ↦ ∑ k, β k)
    (fun β hβ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (mem_natIndexLeFinset.1 hβ)))
    (fun β ↦ ∑ α ∈ natIndexFinset (m' + 1) L, term α β)]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRL : R ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hR)
  have hfilt_set : (natIndexLeFinset m' L).filter (fun β ↦ ∑ k, β k = R) = natIndexFinset m' R := by
    ext β; simp only [Finset.mem_filter, mem_natIndexLeFinset, mem_natIndexFinset]; omega
  rw [hfilt_set, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hfilt :
      ∑ α ∈ natIndexFinset (m' + 1) L, term α β =
        ∑ α ∈ (natIndexFinset (m' + 1) L).filter (fun α ↦ ∀ k, β k ≤ α k.succ), term α β := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun α hα hnot ↦ ?_).symm
    rw [Finset.mem_filter] at hnot; push Not at hnot
    simp [term, prod_sub_choose_eq_zero_of_exists_lt p0 b (fun k ↦ α k.succ) β (hnot hα)]
  rw [hfilt]; dsimp only [term]
  rw [natIndexFinset_shift_bij m' L R hRL p0 b hβ, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_natIndexLeFinset_choose, mem_natIndexFinset.1 hβ, show m' + (L - R) + R = m' + L by omega]
  ring

/-- Normalized factorial variant of `sum_natIndexFinset_mul_add_pow`. -/
theorem sum_natIndexFinset_mul_add_pow_div_factorial (m' L : ℕ) (p0 : ℂ) (b : Fin m' → ℂ) :
    (∑ α ∈ natIndexFinset (m' + 1) L, p0 ^ α 0 * ∏ k : Fin m', (p0 + b k) ^ α k.succ) /
        ((m' + L).factorial : ℂ) =
      ∑ R ∈ Finset.range (L + 1),
        (p0 ^ (L - R) / ((L - R).factorial : ℂ)) *
          ((∑ β ∈ natIndexFinset m' R, ∏ k : Fin m', b k ^ β k) / ((m' + R).factorial : ℂ)) := by
  rw [sum_natIndexFinset_mul_add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRL : R ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hR)
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show L - R ≤ m' + L by omega)
  rw [show m' + L - (L - R) = m' + R by omega] at hchoose
  have hchC :
      ((m' + L).choose (L - R) : ℂ) * ((L - R).factorial : ℂ) * ((m' + R).factorial : ℂ) =
        ((m' + L).factorial : ℂ) := by exact_mod_cast hchoose
  have hne1 : ((L - R).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne2 : ((m' + R).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hcz : ((m' + L).choose (L - R) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  rw [← hchC]; field_simp [hne1, hne2, hcz]

/-! ### Taylor series and remainder of $(1 - x)^{-(1 + k)}$ -/

/-- Absolute summability of `((M + k).choose k : ℝ) * (M : ℝ) ^ q * x ^ M` for `q ≥ 0` and
`|x| < 1`. -/
theorem summable_choose_mul_rpow_mul_pow (k : ℕ) {q : ℝ} (hq : 0 ≤ q) {x : ℝ} (hx : |x| < 1) :
    Summable fun M : ℕ ↦ ((M + k).choose k : ℝ) * (M : ℝ) ^ q * x ^ M := by
  let r : ℝ := (|x| + 1) / 2
  have hxr : |x| < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  let g : ℕ → ℝ := fun M ↦
    (((M + 1 + k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ q * |x|
  have hlim1 : Tendsto (fun M : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hrew : (fun M : ℕ ↦ ((M + 1 + k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =ᶠ[atTop]
        fun M ↦ 1 + (k : ℝ) / ((M : ℝ) + 1) := eventually_atTop.2 ⟨0, fun M _ ↦ by
      have hpos : (M : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hpos]⟩
    refine Tendsto.congr' hrew.symm ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (k : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim2 : Tendsto (fun M : ℕ ↦ (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ q) atTop (𝓝 1) := by
    have hrew : (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ)) =ᶠ[atTop]
        fun M ↦ 1 + 1 / (M : ℝ) := eventually_atTop.2 ⟨1, fun M hM ↦ by
      have hpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      push_cast; field_simp [hpos]⟩
    have hbase : Tendsto (fun M : ℕ ↦ ((M + 1 : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
      refine Tendsto.congr' hrew.symm ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    simpa using hbase.rpow_const (Or.inr hq)
  have hg_lim : Tendsto g atTop (𝓝 |x|) := by simpa [g] using (hlim1.mul hlim2).mul_const |x|
  refine summable_of_ratio_norm_eventually_le hr1 ?_
  filter_upwards [hg_lim.eventually_le_const hxr, eventually_ge_atTop 1] with M hMg hM1
  have hch : (M + k).choose k * (M + 1 + k) = (M + 1 + k).choose k * (M + 1) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.choose_mul_succ_eq (M + k) k
  have hchR : ((M + 1 + k).choose k : ℝ) =
      ((M + k).choose k : ℝ) * ((M + 1 + k : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    have hpos : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hpos]; exact_mod_cast hch.symm
  have hrpow : ((M + 1 : ℕ) : ℝ) ^ q = (((M + 1 : ℕ) : ℝ) / (M : ℝ)) ^ q * (M : ℝ) ^ q := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    rw [← Real.mul_rpow (by positivity) hMpos.le, div_mul_cancel₀ _ hMpos.ne']
  have hrp1 : |((M + 1 : ℕ) : ℝ) ^ q| = ((M + 1 : ℕ) : ℝ) ^ q :=
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)
  have hrp2 : |(M : ℝ) ^ q| = (M : ℝ) ^ q := abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)
  have hnorm : ‖((M + 1 + k).choose k : ℝ) * ((M + 1 : ℕ) : ℝ) ^ q * x ^ (M + 1)‖ =
      g M * ‖((M + k).choose k : ℝ) * (M : ℝ) ^ q * x ^ M‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, Nat.abs_cast,
      Nat.abs_cast, hrp1, hrp2, abs_pow, abs_pow, pow_succ', hchR, hrpow]
    dsimp [g]; ring
  rw [hnorm]; exact mul_le_mul_of_nonneg_right hMg (norm_nonneg _)

/-- Exact evaluation of `∑' M, ((M + k).choose k : ℝ) * x ^ M = 1 / (1 - x) ^ (k + 1)` for
`|x| < 1`. -/
theorem hasSum_choose_mul_pow_one_div (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun M : ℕ ↦ ((M + k).choose k : ℝ) * x ^ M) (1 / (1 - x) ^ (k + 1)) := by
  have hs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((k : ℝ) + 1)) hx
  have hcoeff (M : ℕ) : Ring.multichoose ((k : ℝ) + 1) M = ((M + k).choose k : ℝ) := by
    rw [Ring.multichoose_eq, show (k : ℝ) + 1 + M - 1 = ((M + k : ℕ) : ℝ) by
      push_cast; ring, Ring.choose_natCast, Nat.choose_symm_add]
  have hrpow : (1 - x) ^ ((k : ℝ) + 1) = (1 - x) ^ (k + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast (1 - x) (k + 1)
  simpa [hcoeff, hrpow, one_div] using hs

/-- Exact evaluation `∑' M, ((M + k).choose k : ℝ) * x ^ M = (1 - x) ^ (-(1 + k : ℤ))` for
`|x| < 1`. -/
theorem hasSum_choose_mul_pow (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun M : ℕ ↦ ((M + k).choose k : ℝ) * x ^ M) ((1 - x) ^ (-(1 + k : ℤ))) := by
  have h := hasSum_choose_mul_pow_one_div k hx
  rwa [one_div, ← zpow_natCast, ← zpow_neg,
    show -((k + 1 : ℕ) : ℤ) = -(1 + k : ℤ) by push_cast; ring] at h

private lemma one_sub_pow_mul_sum_choose_add_rem (k N : ℕ) (x : ℝ) :
    (1 - x) ^ (k + 1) * (∑ M ∈ Finset.range (N + 1), ((M + k).choose k : ℝ) * x ^ M) +
      x ^ (N + 1) * ∑ m ∈ Finset.range (k + 1),
        ((N + k + 1).choose (N + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m) = 1 := by
  induction N with
  | zero =>
    have hbin : (x + (1 - x)) ^ (k + 1) = 1 := by simp
    rw [add_pow, Finset.sum_range_succ'] at hbin
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, pow_one, Finset.mul_sum]
    have hsum : ∑ m ∈ Finset.range (k + 1),
          x * (((k + 1).choose (m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m)) =
        ∑ m ∈ Finset.range (k + 1),
          x ^ (m + 1) * (1 - x) ^ (k + 1 - (m + 1)) * ((k + 1).choose (m + 1) : ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [Nat.succ_sub_succ, pow_succ']; ring
    rw [hsum, add_comm]
    simpa [pow_zero, Nat.choose_zero_right, Nat.sub_zero] using hbin
  | succ N ih =>
    have hrem :
        ∑ m ∈ Finset.range (k + 1),
            ((N + 1 + k + 1).choose (N + 1 + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m) =
          (∑ m ∈ Finset.range (k + 1),
              ((N + k + 1).choose (N + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m)) +
            ∑ m ∈ Finset.range k,
              ((N + k + 1).choose (N + m + 2) : ℝ) * x ^ m * (1 - x) ^ (k - m) := by
      have hpasc (m : ℕ) : ((N + 1 + k + 1).choose (N + 1 + m + 1) : ℝ) =
          ((N + k + 1).choose (N + m + 1) : ℝ) + ((N + k + 1).choose (N + m + 2) : ℝ) := by
        rw [show N + 1 + k + 1 = N + k + 1 + 1 by omega,
          show N + 1 + m + 1 = N + m + 1 + 1 by omega]
        exact_mod_cast Nat.choose_succ_succ (N + k + 1) (N + m + 1)
      simp_rw [hpasc, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_range_succ]; simp
    let remN : ℝ := x ^ (N + 1) * ∑ m ∈ Finset.range (k + 1),
      ((N + k + 1).choose (N + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m)
    have hremN_split : remN = ((N + 1 + k).choose k : ℝ) * x ^ (N + 1) * (1 - x) ^ k +
        x ^ (N + 2) * ∑ m ∈ Finset.range k,
          ((N + k + 1).choose (N + m + 2) : ℝ) * x ^ m * (1 - x) ^ (k - (m + 1)) := by
      dsimp [remN]
      rw [Finset.sum_range_succ', mul_add, Nat.add_zero, Nat.sub_zero, pow_zero, mul_one,
        show (N + k + 1).choose (N + 1) = (N + 1 + k).choose k from by
          rw [show N + 1 + k = N + k + 1 by omega]; exact Nat.choose_symm_of_eq_add (by omega),
        add_comm]
      refine congrArg₂ (· + ·) (by ring) ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show N + (m + 1) + 1 = N + m + 2 by omega, pow_succ', pow_succ]; ring
    have h1x : (1 - x) * remN =
        ((N + 1 + k).choose k : ℝ) * x ^ (N + 1) * (1 - x) ^ (k + 1) +
          x ^ (N + 2) * ∑ m ∈ Finset.range k,
            ((N + k + 1).choose (N + m + 2) : ℝ) * x ^ m * (1 - x) ^ (k - m) := by
      rw [hremN_split, mul_add]
      refine congrArg₂ (· + ·) (by rw [pow_succ]; ring) ?_
      rw [← mul_assoc, mul_comm (1 - x) (x ^ (N + 2)), mul_assoc]; congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by
        have hm' := Finset.mem_range.1 hm
        rw [show k - m = (k - (m + 1)) + 1 by omega, pow_succ]; ring
    calc
      (1 - x) ^ (k + 1) * (∑ M ∈ Finset.range (N + 2), ((M + k).choose k : ℝ) * x ^ M) +
          x ^ (N + 2) * ∑ m ∈ Finset.range (k + 1),
            ((N + 1 + k + 1).choose (N + 1 + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m)
        = (1 - x) ^ (k + 1) * (∑ M ∈ Finset.range (N + 1), ((M + k).choose k : ℝ) * x ^ M) +
            ((1 - x) * remN + x * remN) := by
          rw [Finset.sum_range_succ, hrem, mul_add, mul_add, h1x]; dsimp [remN]
          rw [pow_succ' x (N + 1)]; ring
      _ = (1 - x) ^ (k + 1) * (∑ M ∈ Finset.range (N + 1), ((M + k).choose k : ℝ) * x ^ M) +
            remN := by rw [← add_mul, sub_add_cancel, one_mul]
      _ = 1 := ih

/-- Explicit closed-form `HasSum` for the degree-`N` Taylor remainder of
`(1 - x) ^ (-(1 + k : ℤ))`. -/
theorem hasSum_taylorRemainder_choose (k N : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun M : ℕ ↦ ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1))
      (x ^ N * ∑ m ∈ Finset.range (k + 1),
        ((N + k + 1).choose (N + m + 1) : ℝ) * (x / (1 - x)) ^ (m + 1)) := by
  have h1x : 0 < 1 - x := sub_pos.2 (abs_lt.1 hx).2
  have hpow_ne : (1 - x) ^ (k + 1) ≠ 0 := (pow_pos h1x (k + 1)).ne'
  have hsum_eq :
      1 / (1 - x) ^ (k + 1) - ∑ M ∈ Finset.range (N + 1), ((M + k).choose k : ℝ) * x ^ M =
        x ^ N * ∑ m ∈ Finset.range (k + 1),
          ((N + k + 1).choose (N + m + 1) : ℝ) * (x / (1 - x)) ^ (m + 1) := by
    have hdiv := congrArg (· / (1 - x) ^ (k + 1)) (one_sub_pow_mul_sum_choose_add_rem k N x)
    have hrem :
        (x ^ (N + 1) * ∑ m ∈ Finset.range (k + 1),
            ((N + k + 1).choose (N + m + 1) : ℝ) * x ^ m * (1 - x) ^ (k - m)) /
          (1 - x) ^ (k + 1) =
          x ^ N * ∑ m ∈ Finset.range (k + 1),
            ((N + k + 1).choose (N + m + 1) : ℝ) * (x / (1 - x)) ^ (m + 1) := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hp1 : (1 - x) ^ (k + 1) = (1 - x) ^ (k - m) * (1 - x) ^ (m + 1) := by
        rw [← pow_add, show k - m + (m + 1) = k + 1 by omega]
      rw [hp1, pow_succ x N, pow_succ (x / (1 - x)) m, div_pow]
      field_simp [(pow_pos h1x (k - m)).ne', (pow_pos h1x (m + 1)).ne']; ring
    rw [add_div, mul_div_cancel_left₀ _ hpow_ne, hrem] at hdiv; linarith
  rw [← hsum_eq]
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    (hasSum_nat_add_iff' (N + 1)).2 (hasSum_choose_mul_pow_one_div k hx)

/-- `tsum` form of `hasSum_taylorRemainder_choose`. -/
theorem tsum_taylorRemainder_choose_eq (k N : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1)) =
      x ^ N * ∑ m ∈ Finset.range (k + 1),
        ((N + k + 1).choose (N + m + 1) : ℝ) * (x / (1 - x)) ^ (m + 1) :=
  (hasSum_taylorRemainder_choose k N hx).tsum_eq

/-- Upper bound on the degree-`N` Taylor remainder of `(1 - x) ^ (-(1 + k : ℤ))` for `|x| < 1`. -/
theorem taylorRemainder_choose_le (k N : ℕ) {x : ℝ} (hx : |x| < 1) :
    |∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1)| ≤
      ((N + k + 1).choose (N + 1) : ℝ) * |x| ^ (N + 1) / (1 - |x|) ^ (k + 1) := by
  have hax : |(|x|)| < 1 := by simpa using hx
  have hs_abs : Summable fun M : ℕ ↦ ‖((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1)‖ :=
    (hasSum_taylorRemainder_choose k N hax).summable.congr fun M ↦ by
      rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
  have hnorm : |∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1)| ≤
      ∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * |x| ^ (M + N + 1) := by
    simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow] using
      norm_tsum_le_tsum_norm hs_abs
  rw [tsum_taylorRemainder_choose_eq k N hax] at hnorm
  have h1ax : 0 < 1 - |x| := sub_pos.2 hx
  have hsum_le :
      |x| ^ N * ∑ m ∈ Finset.range (k + 1),
          ((N + k + 1).choose (N + m + 1) : ℝ) * (|x| / (1 - |x|)) ^ (m + 1) ≤
        |x| ^ N * ∑ m ∈ Finset.range (k + 1),
          ((N + k + 1).choose (N + 1) : ℝ) * (k.choose m : ℝ) * (|x| / (1 - |x|)) ^ (m + 1) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦ ?_) (pow_nonneg (abs_nonneg x) N)
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg (abs_nonneg x) h1ax.le) _)
    have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hmul := Nat.choose_mul (show N + 1 ≤ N + m + 1 by omega) (n := N + k + 1)
    rw [show N + k + 1 - (N + 1) = k by omega, show N + m + 1 - (N + 1) = m by omega] at hmul
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))) hmul.le
  have hsum_bin : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (|x| / (1 - |x|)) ^ m =
      (1 / (1 - |x|)) ^ k := by
    have h1 : |x| / (1 - |x|) + 1 = 1 / (1 - |x|) := by field_simp [h1ax.ne']; ring
    rw [← h1, add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
  have hbin :
      |x| ^ N * ∑ m ∈ Finset.range (k + 1),
          ((N + k + 1).choose (N + 1) : ℝ) * (k.choose m : ℝ) * (|x| / (1 - |x|)) ^ (m + 1) =
        ((N + k + 1).choose (N + 1) : ℝ) * |x| ^ (N + 1) / (1 - |x|) ^ (k + 1) := by
    calc
      |x| ^ N * ∑ m ∈ Finset.range (k + 1),
          ((N + k + 1).choose (N + 1) : ℝ) * (k.choose m : ℝ) * (|x| / (1 - |x|)) ^ (m + 1)
        = ((N + k + 1).choose (N + 1) : ℝ) * |x| ^ (N + 1) / (1 - |x|) *
            ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (|x| / (1 - |x|)) ^ m := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [pow_succ' (|x| / (1 - |x|)) m, pow_succ |x| N]; ring
      _ = ((N + k + 1).choose (N + 1) : ℝ) * |x| ^ (N + 1) / (1 - |x|) ^ (k + 1) := by
          rw [hsum_bin, div_pow, one_pow, pow_succ (1 - |x|) k]; field_simp [h1ax.ne']
  exact hnorm.trans (hsum_le.trans_eq hbin)

/-- Convergence of the Taylor remainder to `0` as the truncation order `N → ∞` when `|x| < 1`. -/
theorem tendsto_taylorRemainder_choose (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun N : ℕ ↦ ∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1))
      atTop (𝓝 0) := by
  have h1ax : 0 < 1 - |x| := sub_pos.2 hx
  let C : ℝ := (k + 1 : ℝ) ^ k / (1 - |x|) ^ (k + 1)
  have hbound (N : ℕ) : ‖∑' M : ℕ, ((M + N + 1 + k).choose k : ℝ) * x ^ (M + N + 1)‖ ≤
      C * (((N + 1 : ℕ) : ℝ) ^ k * |x| ^ (N + 1)) := by
    rw [Real.norm_eq_abs]
    refine (taylorRemainder_choose_le k N hx).trans ?_
    have hch : (N + k + 1).choose (N + 1) ≤ (k + 1) ^ k * (N + 1) ^ k := by
      rw [Nat.choose_symm_of_eq_add (by omega : N + k + 1 = (N + 1) + k)]
      exact (Nat.choose_le_pow (N + k + 1) k).trans
        (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) k)
    have hchR : ((N + k + 1).choose (N + 1) : ℝ) ≤ (k + 1 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ k := by
      exact_mod_cast hch
    calc
      ((N + k + 1).choose (N + 1) : ℝ) * |x| ^ (N + 1) / (1 - |x|) ^ (k + 1)
        ≤ ((k + 1 : ℝ) ^ k * ((N + 1 : ℕ) : ℝ) ^ k) * |x| ^ (N + 1) / (1 - |x|) ^ (k + 1) := by
          gcongr
      _ = C * (((N + 1 : ℕ) : ℝ) ^ k * |x| ^ (N + 1)) := by dsimp [C]; ring
  have hbase : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k * |x| ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by simpa using hx)
  have hshift : Tendsto (fun N : ℕ ↦ C * (((N + 1 : ℕ) : ℝ) ^ k * |x| ^ (N + 1))) atTop (𝓝 0) := by
    simpa using (hbase.comp (tendsto_add_atTop_nat 1)).const_mul C
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hshift)

/-- Exponential tail bound over `ℕ+` used in the Koopman-Hill truncation error estimate
when `0 ≤ u` and `Real.log 2 < b`. -/
theorem tsum_posNat_exp_taylorRemainder_le {u b : ℝ} (hu : 0 ≤ u) (hb : Real.log 2 < b) (N : ℕ) :
    (∑' m : ℕ+, (u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
        ∑' M : ℕ, ((M + N + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
          (Real.exp (-b)) ^ (M + N + 1)) ≤
      (2 * Real.exp (-b)) ^ N * (Real.exp (2 * u) - 1) := by
  let x : ℝ := Real.exp (-b)
  have hxpos : 0 < x := Real.exp_pos (-b)
  have hxb : 2 < Real.exp b := by simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hb
  have hx_half : x < 1 / 2 := by
    dsimp [x]; rw [Real.exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt two_pos hxb
  have hx1 : |x| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h1x : 0 < 1 - x := by linarith
  have hrat_le : x / (1 - x) ≤ 1 := by rw [div_le_one h1x]; linarith
  let g : ℕ+ → ℝ := fun m ↦ (2 * x) ^ N * ((2 * u) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ))
  have hexp_nat : HasSum (fun n : ℕ ↦ (2 * u) ^ n / (n.factorial : ℝ)) (Real.exp (2 * u)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (2 * u)
  have hexp_pos :
      HasSum (fun n : ℕ ↦ (2 * u) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp (2 * u) - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hexp_nat
  have hg_sum : HasSum g ((2 * x) ^ N * (Real.exp (2 * u) - 1)) :=
    ((Equiv.pnatEquivNat.symm.hasSum_iff (f := fun m : ℕ+ ↦
      (2 * u) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ))).1
      (hexp_pos.congr_fun fun n ↦ by simp [Equiv.pnatEquivNat])).mul_left ((2 * x) ^ N)
  have hle_pt (m : ℕ+) :
      (u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
          ∑' M : ℕ, ((M + N + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) *
            x ^ (M + N + 1) ≤ g m := by
    have hm1 : 1 ≤ (m : ℕ) := m.2
    have hrem := tsum_taylorRemainder_choose_eq ((m : ℕ) - 1) N hx1
    rw [show ((m : ℕ) - 1) + 1 = (m : ℕ) by omega,
      show N + ((m : ℕ) - 1) + 1 = N + (m : ℕ) by omega] at hrem
    rw [hrem]
    have hsum_le : ∑ w ∈ Finset.range (m : ℕ),
          ((N + (m : ℕ)).choose (N + w + 1) : ℝ) * (x / (1 - x)) ^ (w + 1) ≤
        (2 : ℝ) ^ (N + (m : ℕ)) := by
      calc
        ∑ w ∈ Finset.range (m : ℕ),
            ((N + (m : ℕ)).choose (N + w + 1) : ℝ) * (x / (1 - x)) ^ (w + 1)
          ≤ ∑ w ∈ Finset.range (m : ℕ), ((N + (m : ℕ)).choose (N + w + 1) : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _)
              (pow_le_one₀ (div_nonneg hxpos.le h1x.le) hrat_le)
        _ ≤ ∑ j ∈ Finset.range (N + (m : ℕ) + 1), ((N + (m : ℕ)).choose j : ℝ) := by
            rw [← Finset.sum_image (f := fun j ↦ ((N + (m : ℕ)).choose j : ℝ))
              (fun a _ b _ h ↦ by omega)]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
            rcases Finset.mem_image.1 hj with ⟨w, hw, rfl⟩
            exact Finset.mem_range.2 (by have := Finset.mem_range.1 hw; omega)
        _ = (2 : ℝ) ^ (N + (m : ℕ)) := by exact_mod_cast Nat.sum_range_choose (N + (m : ℕ))
    have hinner := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hxpos.le N)
    refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq ?_
    dsimp [g]; rw [pow_add (2 : ℝ) N (m : ℕ), mul_pow (2 : ℝ) x N, mul_pow (2 : ℝ) u (m : ℕ)]; ring
  have hnn (m : ℕ+) : 0 ≤ (u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) *
      ∑' M : ℕ, ((M + N + 1 + ((m : ℕ) - 1)).choose ((m : ℕ) - 1) : ℝ) * x ^ (M + N + 1) :=
    mul_nonneg (by positivity) (tsum_nonneg fun M ↦ mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hxpos.le _))
  exact ((Summable.of_nonneg_of_le hnn hle_pt hg_sum.summable).tsum_le_tsum hle_pt
    hg_sum.summable).trans_eq hg_sum.tsum_eq

end Papers.arxiv_2503_21318
