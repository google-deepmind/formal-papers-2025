module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.GeneratingSeries
public import Papers.arxiv_2507_14734.CompleteBasis
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Staircase Bijections, Fixed-Signature Generating Series, and Vector Partitions

Formalizes the master staircase bijection for partitions with gap at least $d$ and prescribed
minimum part, the Rogers–Ramanujan and primary partition generating functions for fixed part count,
the $q$-binomial transformation isolating basis partitions of fixed signature $j$, and the
vector-partition theorem for $B(n; j)$.

## Main declarations

- `Papers.«arxiv-2507.14734».card_diffAtLeast_minPart_eq_coeff`,
  `Papers.«arxiv-2507.14734».eq_2_5_rr_series`,
  `Papers.«arxiv-2507.14734».eq_2_5_primary_series`: staircase generating series for gap-$d$
  partitions, Rogers–Ramanujan partitions, and primary partitions into $k$ parts.
- `Papers.«arxiv-2507.14734».eq_7_1_total_sig_coeff`,
  `Papers.«arxiv-2507.14734».eq_7_2_qbinom_expansion`,
  `Papers.«arxiv-2507.14734».eq_7_3_fixed_sig_series`: $q$-binomial decomposition and generating
  function for $B(n; j)$.
- `Papers.«arxiv-2507.14734».IsSigVectorPartition`,
  `Papers.«arxiv-2507.14734».theorem_6_antidiagonal`,
  `Papers.«arxiv-2507.14734».theorem_6`: vector-partition theorem for basis partitions with
  prescribed signature $j$.

## Source correspondence

Corresponds to Section 2 (`eq:2.5`) and Section 7 (`eq:7.1`, `eq:7.2`, `eq:7.3`, `thm:6`) of
K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset
open scoped PowerSeries

/-! ### Master Staircase Bijection for Gap-$d$ Partitions with Prescribed Minimum Part -/

private def staircaseBase (d k m : ℕ) (idx : Fin k) : ℕ :=
  d * (k - 1 - idx.1) + (m + 1)

private theorem sum_staircaseBase (d k m : ℕ) :
    ∑ idx : Fin k, staircaseBase d k m idx = d * (k * (k - 1) / 2) + k * (m + 1) := by
  have hrev : ∑ idx : Fin k, (k - 1 - idx.1) = k * (k - 1) / 2 := by
    have hr : ∑ idx : Fin k, (k - 1 - idx.1) = ∑ idx : Fin k, idx.1 := by
      refine Finset.sum_bij (fun idx _ ↦ ⟨k - 1 - idx.1, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ by
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨k - 1 - j.1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hr, Fin.sum_univ_eq_sum_range (fun x ↦ x) k]
    have h2 : ∀ n : ℕ, (∑ x ∈ Finset.range n, x) * 2 = n * (n - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        cases r with
        | zero => simp
        | succ s => simp only [Nat.add_sub_cancel]; ring
    have hk2 := h2 k
    omega
  have hsplit : ∀ idx : Fin k, staircaseBase d k m idx = d * (k - 1 - idx.1) + (m + 1) :=
    fun _ ↦ rfl
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrev, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Cardinality of partitions of `n` into `k` parts with consecutive differences at least `d`
and every part at least `m + 1` equals `[X^n] (X^{S_0} (X; X)_k^{-1})`, where
$S_0 = d \binom{k}{2} + k (m + 1)$. -/
theorem card_diffAtLeast_minPart_eq_coeff (d k m n : ℕ) :
    ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsDiffAtLeast d p ∧ p.parts.card = k ∧ ∀ x ∈ p.parts, m + 1 ≤ x).card : ℤ) =
      ((PowerSeries.X : ℤ⟦X⟧) ^ (d * (k * (k - 1) / 2) + k * (m + 1)) *
        qPochhammerInv ℤ k).coeff n := by
  set S₀ := d * (k * (k - 1) / 2) + k * (m + 1) with hS₀_def
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hSn : S₀ ≤ n
  · simp only [hSn, ↓reduceIte, coeff_qPochhammerInv]
    norm_cast
    by_cases hk0 : k = 0
    · subst hk0
      have hS0 : S₀ = 0 := by simp [hS₀_def]
      rw [hS0, Nat.sub_zero]
      by_cases hn0 : n = 0
      · subst hn0
        have hLHS : (Finset.univ.filter fun p : Nat.Partition 0 ↦
            IsDiffAtLeast d p ∧ p.parts.card = 0 ∧ ∀ x ∈ p.parts, m + 1 ≤ x) =
            {Nat.Partition.indiscrete 0} := by
          ext p
          have hp : p = Nat.Partition.indiscrete 0 := Subsingleton.elim p _
          subst hp
          have hparts : (Nat.Partition.indiscrete 0).parts = 0 := rfl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
          refine ⟨?_, by simp, by simp⟩
          rw [isDiffAtLeast_iff]
          intro i hi
          rw [rowLens_length_ofPartition, hparts] at hi
          simp at hi
        have hRHS : (Finset.univ.filter fun c : Fin 0 → Fin 1 ↦
            ∑ i : Fin 0, (i.1 + 1) * (c i).1 = 0).card = 1 := by
          simp
        rw [hLHS, Finset.card_singleton, hRHS]
      · have hLHS : (Finset.univ.filter fun p : Nat.Partition n ↦
            IsDiffAtLeast d p ∧ p.parts.card = 0 ∧ ∀ x ∈ p.parts, m + 1 ≤ x).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hp
          have hp0 := Multiset.card_eq_zero.mp hp.2.1
          have hs := p.parts_sum; rw [hp0] at hs; simp at hs; omega
        have hRHS : (Finset.univ.filter fun c : Fin 0 → Fin (n + 1) ↦
            ∑ i : Fin 0, (i.1 + 1) * (c i).1 = n).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ hc; simp at hc; omega
        rw [hLHS, hRHS]
    · let r := n - S₀
      have hlb : ∀ p : Nat.Partition n,
          IsDiffAtLeast d p ∧ p.parts.card = k ∧ (∀ x ∈ p.parts, m + 1 ≤ x) →
            ∀ idx : Fin k, staircaseBase d k m idx ≤
              (YoungDiagram.ofPartition p).rowLen idx.1 := by
        intro p hp idx
        have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
          rw [rowLens_length_ofPartition, hp.2.1]
        have hdiff := (isDiffAtLeast_iff d p).mp hp.1
        have hstep : ∀ s : ℕ, (hs : s < k) →
            d * s + (m + 1) ≤ (YoungDiagram.ofPartition p).rowLen (k - 1 - s) := by
          intro s
          induction s with
          | zero =>
            intro hs
            have hmem : (YoungDiagram.ofPartition p).rowLens[k - 1]'(by omega) ∈ p.parts := by
              rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
              exact List.getElem_mem _
            have hge := hp.2.2 _ hmem
            rw [YoungDiagram.get_rowLens] at hge
            simpa using hge
          | succ s ih =>
            intro hs
            have hprev := ih (by omega)
            have hd' := hdiff (k - 1 - (s + 1)) (by omega)
            rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd'
            have hsub : k - 1 - (s + 1) + 1 = k - 1 - s := by omega
            rw [hsub] at hd'
            have hmul : d * (s + 1) = d * s + d := Nat.mul_succ d s
            omega
        have h := hstep (k - 1 - idx.1) (by omega)
        have hsub : k - 1 - (k - 1 - idx.1) = idx.1 := by omega
        simpa [staircaseBase, hsub] using h
      let gapFun : Nat.Partition n → Fin k → ℕ := fun p l ↦
        if l.1 + 1 < k then
          (YoungDiagram.ofPartition p).rowLen l.1 -
            (YoungDiagram.ofPartition p).rowLen (l.1 + 1) - d
        else (YoungDiagram.ofPartition p).rowLen l.1 - (m + 1)
      have htel : ∀ p : Nat.Partition n,
          IsDiffAtLeast d p ∧ p.parts.card = k ∧ (∀ x ∈ p.parts, m + 1 ≤ x) →
            ∀ idx : Fin k,
              staircaseBase d k m idx +
                (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ idx.1 ≤ l.1), gapFun p l) =
                (YoungDiagram.ofPartition p).rowLen idx.1 := by
        intro p hp idx
        have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
          rw [rowLens_length_ofPartition, hp.2.1]
        have hdiff := (isDiffAtLeast_iff d p).mp hp.1
        suffices ∀ s : ℕ, (hs : s < k) →
            staircaseBase d k m ⟨k - 1 - s, by omega⟩ +
              (∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ k - 1 - s ≤ l.1), gapFun p l) =
              (YoungDiagram.ofPartition p).rowLen (k - 1 - s) by
          have h := this (k - 1 - idx.1) (by omega)
          have hsub : k - 1 - (k - 1 - idx.1) = idx.1 := by omega
          have hfin : (⟨k - 1 - (k - 1 - idx.1), by omega⟩ : Fin k) = idx := Fin.ext hsub
          simpa [hsub, hfin] using h
        intro s
        induction s with
        | zero =>
          intro hs
          have hfilt : (Finset.univ.filter fun l : Fin k ↦ k - 1 - 0 ≤ l.1) =
              {⟨k - 1, by omega⟩} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ Fin.ext (by dsimp only; omega), fun h ↦ by rw [h]; dsimp only; omega⟩
          rw [hfilt, Finset.sum_singleton]
          have hge := hlb p hp ⟨k - 1, by omega⟩
          have hnot : ¬ (k - 1 + 1 < k) := by omega
          simp only [staircaseBase, Nat.sub_zero, Nat.sub_self, Nat.mul_zero, zero_add,
            gapFun, hnot, ↓reduceIte] at hge ⊢
          omega
        | succ s ih =>
          intro hs
          have hprev := ih (by omega)
          have hfilt : (Finset.univ.filter fun l : Fin k ↦ k - 1 - (s + 1) ≤ l.1) =
              insert ⟨k - 1 - (s + 1), by omega⟩
                (Finset.univ.filter fun l : Fin k ↦ k - 1 - s ≤ l.1) := by
            ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h ↦ if he : l.1 = k - 1 - (s + 1) then Or.inl (Fin.ext he)
              else Or.inr (by omega),
              fun h ↦ h.elim (fun he ↦ by rw [he]) (fun hle ↦ by omega)⟩
          have hnotMem : (⟨k - 1 - (s + 1), by omega⟩ : Fin k) ∉
              Finset.univ.filter (fun l : Fin k ↦ k - 1 - s ≤ l.1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt, Finset.sum_insert hnotMem]
          have hd' := hdiff (k - 1 - (s + 1)) (by omega)
          rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd'
          have hsub1 : k - 1 - (s + 1) + 1 = k - 1 - s := by omega
          rw [hsub1] at hd'
          have hlt : k - 1 - (s + 1) + 1 < k := by omega
          have hgap : gapFun p ⟨k - 1 - (s + 1), by omega⟩ =
              (YoungDiagram.ofPartition p).rowLen (k - 1 - (s + 1)) -
                (YoungDiagram.ofPartition p).rowLen (k - 1 - s) - d := by
            dsimp only [gapFun]
            simp only [hlt, ↓reduceIte]
            rw [hsub1]
          have hbase : staircaseBase d k m ⟨k - 1 - (s + 1), by omega⟩ =
              staircaseBase d k m ⟨k - 1 - s, by omega⟩ + d := by
            simp only [staircaseBase]
            have he1 : k - 1 - (k - 1 - (s + 1)) = s + 1 := by omega
            have he2 : k - 1 - (k - 1 - s) = s := by omega
            rw [he1, he2, Nat.mul_succ]
            omega
          rw [hgap, hbase]
          omega
      have hdouble_sum : ∀ f : Fin k → ℕ,
          ∑ idx : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ idx.1 ≤ l.1), f l =
            ∑ l : Fin k, (l.1 + 1) * f l := by
        intro f
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun idx : Fin k ↦ idx.1 ≤ l.1).card =
            (Finset.range (l.1 + 1)).card := by
          refine Finset.card_bij (fun idx _ ↦ idx.1)
            (fun idx hidx ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter] at hidx; omega))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [Finset.mem_range] at hj; dsimp only; omega⟩,
              rfl⟩)
        rw [hcard, Finset.card_range]
      have hsum_gap : ∀ p : Nat.Partition n,
          IsDiffAtLeast d p ∧ p.parts.card = k ∧ (∀ x ∈ p.parts, m + 1 ≤ x) →
            ∑ l : Fin k, (l.1 + 1) * gapFun p l = r := by
        intro p hp
        have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
          rw [rowLens_length_ofPartition, hp.2.1]
        have hsum_rows : ∑ idx : Fin k, (YoungDiagram.ofPartition p).rowLen idx.1 = n := by
          have h1 : (YoungDiagram.ofPartition p).rowLens =
              List.ofFn fun idx : Fin k ↦ (YoungDiagram.ofPartition p).rowLen idx.1 := by
            apply List.ext_getElem
            · rw [hlen, List.length_ofFn]
            · intro i _ _; rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
          have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
          rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
          exact h2
        have h1 : ∑ idx : Fin k, (YoungDiagram.ofPartition p).rowLen idx.1 =
            S₀ + ∑ l : Fin k, (l.1 + 1) * gapFun p l := by
          simp_rw [← htel p hp]
          rw [Finset.sum_add_distrib, sum_staircaseBase, hdouble_sum]
        omega
      refine Finset.card_bij
        (fun (p : Nat.Partition n) hp (l : Fin k) ↦
          (⟨gapFun p l, by
            have hsg := hsum_gap p (Finset.mem_filter.mp hp).2
            have hle : (l.1 + 1) * gapFun p l ≤ r := by
              rw [← hsg]
              exact Finset.single_le_sum (f := fun i : Fin k ↦ (i.1 + 1) * gapFun p i)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
            have : gapFun p l ≤ (l.1 + 1) * gapFun p l :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega⟩ : Fin (r + 1))) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_gap p (Finset.mem_filter.mp hp).2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp1 := (Finset.mem_filter.mp hp₁).2
        have hp2 := (Finset.mem_filter.mp hp₂).2
        apply YoungDiagram.ofPartition_injective
        have hRL : (YoungDiagram.ofPartition p₁).rowLens =
            (YoungDiagram.ofPartition p₂).rowLens := by
          apply List.ext_getElem
          · rw [rowLens_length_ofPartition, rowLens_length_ofPartition, hp1.2.1, hp2.2.1]
          · intro i hi1 hi2
            rw [rowLens_length_ofPartition, hp1.2.1] at hi1
            rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens,
              ← htel p₁ hp1 ⟨i, hi1⟩, ← htel p₂ hp2 ⟨i, hi1⟩]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            exact congrArg Fin.val (congrFun heq l)
        rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := YoungDiagram.ofPartition p₁),
          ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := YoungDiagram.ofPartition p₂)]
        simp only [hRL]
      · intro c hc
        rw [Finset.mem_filter] at hc
        let rowF : Fin k → ℕ := fun idx ↦
          staircaseBase d k m idx +
            ∑ l ∈ Finset.univ.filter (fun l : Fin k ↦ idx.1 ≤ l.1), (c l).1
        let L := List.ofFn rowF
        have hstep_adj : ∀ (i : ℕ) (hi : i + 1 < k),
            rowF ⟨i, by omega⟩ = rowF ⟨i + 1, hi⟩ + d + (c ⟨i, by omega⟩).1 := by
          intro i hi
          dsimp only [rowF]
          have hfilt : (Finset.univ.filter fun l : Fin k ↦ i ≤ l.1) =
              insert ⟨i, by omega⟩ (Finset.univ.filter fun l : Fin k ↦ i + 1 ≤ l.1) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h ↦ if he : l.1 = i then Or.inl (Fin.ext he) else Or.inr (by omega),
              fun h ↦ h.elim (fun he ↦ by rw [he]) (fun hle ↦ by omega)⟩
          have hnot : (⟨i, by omega⟩ : Fin k) ∉
              Finset.univ.filter (fun l : Fin k ↦ i + 1 ≤ l.1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt, Finset.sum_insert hnot]
          have hbase : staircaseBase d k m ⟨i, by omega⟩ =
              staircaseBase d k m ⟨i + 1, hi⟩ + d := by
            simp only [staircaseBase]
            have he1 : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
            rw [he1, Nat.mul_succ]; omega
          omega
        have hsorted : L.SortedGE := by
          rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [L, List.length_ofFn] at hi hj
          simp only [L, List.getElem_ofFn]
          have hle : ∀ s : ℕ, (hs : i + s < k) → rowF ⟨i + s, hs⟩ ≤ rowF ⟨i, hi⟩ := by
            intro s
            induction s with
            | zero => intro _; exact le_refl _
            | succ s ih =>
              intro hs
              have h1 := ih (by omega)
              have h2 := hstep_adj (i + s) (by omega)
              have he : (⟨i + (s + 1), hs⟩ : Fin k) = ⟨i + s + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [he]
              omega
          have h := hle (j - i) (by omega)
          have he : (⟨i + (j - i), by omega⟩ : Fin k) = ⟨j, hj⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [he] at h
        have hpos : ∀ x ∈ L, 0 < x := by
          intro x hx
          simp only [L, List.mem_ofFn] at hx
          obtain ⟨idx, rfl⟩ := hx
          dsimp only [rowF, staircaseBase]
          omega
        let μ := YoungDiagram.ofRowLens L hsorted
        have hμRL : μ.rowLens = L := YoungDiagram.rowLens_ofRowLens_eq_self hpos
        have hcard : μ.card = n := by
          rw [← YoungDiagram.sum_rowLens_eq_card, hμRL]
          simp only [L, List.sum_ofFn, rowF]
          rw [Finset.sum_add_distrib, sum_staircaseBase, hdouble_sum (fun l ↦ (c l).1), hc.2]
          omega
        let p := μ.toPartition hcard
        have hpRL : (YoungDiagram.ofPartition p).rowLens = L := by
          rw [YoungDiagram.ofPartition_toPartition]; exact hμRL
        have hp_rowLen : ∀ idx : Fin k, (YoungDiagram.ofPartition p).rowLen idx.1 = rowF idx := by
          intro idx
          have h1 : (YoungDiagram.ofPartition p).rowLens[idx.1]'(by
              rw [hpRL, List.length_ofFn]; exact idx.2) =
              (YoungDiagram.ofPartition p).rowLen idx.1 := YoungDiagram.get_rowLens
          rw [← h1]; simp [hpRL, L]
        refine ⟨p, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rw [isDiffAtLeast_iff]
            intro i hi
            rw [hpRL, List.length_ofFn] at hi
            have hg0 : (YoungDiagram.ofPartition p).rowLens[i]'(by
                rw [hpRL, List.length_ofFn]; omega) = rowF ⟨i, by omega⟩ := by simp [hpRL, L]
            have hg1 : (YoungDiagram.ofPartition p).rowLens[i + 1]'(by
                rw [hpRL, List.length_ofFn]; exact hi) = rowF ⟨i + 1, hi⟩ := by simp [hpRL, L]
            rw [hg0, hg1, hstep_adj i hi]
            omega
          · rw [← rowLens_length_ofPartition, hpRL, List.length_ofFn]
          · intro x hx
            rw [← Multiset.mem_sort (· ≥ ·),
              ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, hpRL, List.mem_ofFn] at hx
            obtain ⟨idx, rfl⟩ := hx
            dsimp only [rowF, staircaseBase]
            omega
        · funext l
          apply Fin.ext
          dsimp only [gapFun]
          by_cases hlt : l.1 + 1 < k
          · simp only [hlt, ↓reduceIte, hp_rowLen l, hp_rowLen ⟨l.1 + 1, hlt⟩]
            have hs := hstep_adj l.1 hlt
            have hl_eq : (⟨l.1, by omega⟩ : Fin k) = l := Fin.ext rfl
            rw [hl_eq] at hs
            omega
          · simp only [hlt, ↓reduceIte, hp_rowLen l]
            have hl_last : l = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hl_last]
            have hfilt : (Finset.univ.filter fun i : Fin k ↦ k - 1 ≤ i.1) =
                {⟨k - 1, by omega⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h ↦ Fin.ext (by dsimp only; omega), fun h ↦ by rw [h]⟩
            dsimp only [rowF, staircaseBase]
            rw [hfilt, Finset.sum_singleton, Nat.sub_self, Nat.mul_zero, zero_add]
            omega
  · simp only [hSn, ↓reduceIte]
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    by_cases hk0 : k = 0
    · subst hk0; simp [hS₀_def] at hSn
    · have hlen : (YoungDiagram.ofPartition p).rowLens.length = k := by
        rw [rowLens_length_ofPartition, hp.2.1]
      have hdiff := (isDiffAtLeast_iff d p).mp hp.1
      have hlb : ∀ idx : Fin k,
          staircaseBase d k m idx ≤ (YoungDiagram.ofPartition p).rowLen idx.1 := by
        intro idx
        have hstep : ∀ s : ℕ, (hs : s < k) →
            d * s + (m + 1) ≤ (YoungDiagram.ofPartition p).rowLen (k - 1 - s) := by
          intro s
          induction s with
          | zero =>
            intro hs
            have hmem : (YoungDiagram.ofPartition p).rowLens[k - 1]'(by omega) ∈ p.parts := by
              rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
              exact List.getElem_mem _
            have hge := hp.2.2 _ hmem
            rw [YoungDiagram.get_rowLens] at hge
            simpa using hge
          | succ s ih =>
            intro hs
            have hprev := ih (by omega)
            have hd' := hdiff (k - 1 - (s + 1)) (by omega)
            rw [YoungDiagram.get_rowLens, YoungDiagram.get_rowLens] at hd'
            have hsub : k - 1 - (s + 1) + 1 = k - 1 - s := by omega
            rw [hsub] at hd'
            have hmul : d * (s + 1) = d * s + d := Nat.mul_succ d s
            omega
        have h := hstep (k - 1 - idx.1) (by omega)
        have hsub : k - 1 - (k - 1 - idx.1) = idx.1 := by omega
        simpa [staircaseBase, hsub] using h
      have hsum_rows : ∑ idx : Fin k, (YoungDiagram.ofPartition p).rowLen idx.1 = n := by
        have h1 : (YoungDiagram.ofPartition p).rowLens =
            List.ofFn fun idx : Fin k ↦ (YoungDiagram.ofPartition p).rowLen idx.1 := by
          apply List.ext_getElem
          · rw [hlen, List.length_ofFn]
          · intro i _ _; rw [YoungDiagram.get_rowLens, List.getElem_ofFn]
        have h2 := YoungDiagram.sum_rowLens_eq_card (YoungDiagram.ofPartition p)
        rw [h1, List.sum_ofFn, YoungDiagram.card_ofPartition] at h2
        exact h2
      have hle_sum : S₀ ≤ n := by
        rw [hS₀_def, ← hsum_rows, ← sum_staircaseBase]
        exact Finset.sum_le_sum fun idx _ ↦ hlb idx
      exact hSn hle_sum

/-- Generating function of Rogers–Ramanujan partitions into $k$ parts:
$\sum_{n \ge 0} |\{\pi \in R(n) : \nu(\pi) = k\}| X^n = X^{k^2} (X; X)_k^{-1}$. -/
theorem eq_2_5_rr_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦
      ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsRogersRamanujan p ∧ p.parts.card = k).card : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) * qPochhammerInv R k := by
  have hZ : ∀ n : ℕ,
      ((Finset.univ.filter fun p : Nat.Partition n ↦
          IsRogersRamanujan p ∧ p.parts.card = k).card : ℤ) =
        ((PowerSeries.X : ℤ⟦X⟧) ^ (k ^ 2) * qPochhammerInv ℤ k).coeff n := by
    intro n
    have hfilt : (Finset.univ.filter fun p : Nat.Partition n ↦
        IsRogersRamanujan p ∧ p.parts.card = k) =
        Finset.univ.filter fun p : Nat.Partition n ↦
          IsDiffAtLeast 2 p ∧ p.parts.card = k ∧ ∀ x ∈ p.parts, 0 + 1 ≤ x := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isRogersRamanujan_iff, zero_add]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun x hx ↦ p.parts_pos hx⟩,
        fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hexp : 2 * (k * (k - 1) / 2) + k * (0 + 1) = k ^ 2 := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have he : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
        rw [he, Nat.mul_div_cancel_left _ (by omega)]
        cases m with
        | zero => simp
        | succ s =>
          have hsub : s + 1 + (s + 1) - 1 = 2 * s + 1 := by omega
          rw [hsub]; ring
      · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub]
        have he : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
        rw [he, Nat.mul_div_cancel_left _ (by omega)]
        ring
    rw [hfilt, card_diffAtLeast_minPart_eq_coeff 2 k 0 n, hexp]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
  have h1 := hZ n
  rw [PowerSeries.coeff_X_pow_mul'] at h1
  by_cases hkn : k ^ 2 ≤ n
  · simp only [hkn, ↓reduceIte, coeff_qPochhammerInv] at h1 ⊢
    exact congrArg Nat.cast (Int.ofNat.inj h1)
  · simp only [hkn, ↓reduceIte] at h1 ⊢
    norm_cast at h1
    simp [h1]

/-- Generating function of primary partitions into $k$ parts:
$\sum_{n \ge 0} |\{\pi \in P(n) : \nu(\pi) = k\}| X^n = X^{k^2} (X; X)_k^{-1}$. -/
theorem eq_2_5_primary_series (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦
      ((Finset.univ.filter fun p : Nat.Partition n ↦
        IsPrimary p ∧ p.parts.card = k).card : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) * qPochhammerInv R k := by
  rw [← eq_2_5_rr_series R k]
  ext n
  simp only [PowerSeries.coeff_mk]
  congr 1
  have hcard := Fintype.card_congr (primaryEquivRogersRamanujan n k)
  simpa [Fintype.card_subtype] using hcard

/-! ### $q$-Binomial Expansion and Vector-Partition Theorem for Prescribed Signature $j$ -/

/-- Coefficientwise form of $\sum_{k \ge 0} X^{k^2} (-z X; X)_k (X; X)_k^{-1} =
\sum_{j, n} B(n; j) z^j X^n$. -/
theorem eq_7_1_total_sig_coeff {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    ∑ k ∈ Finset.range (n + 1),
        ((PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
          QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
          qPochhammerInv R k).coeff n =
      ∑ j ∈ Finset.range (n + 1), (basisTotalSigCount n j : R) * z ^ j := by
  have hterm : ∀ k : ℕ,
      ((PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
        qPochhammerInv R k).coeff n =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsBasisPartition p ∧ p.durfee = k),
        z ^ partSignature p := by
    intro k
    rw [← eq_5_2_basis_sig_series k z, PowerSeries.coeff_mk]
    rw [← Finset.sum_fiberwise_of_maps_to (g := partSignature) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [basisSigCount_def, Finset.filter_filter]
      simp only [and_assoc]
      have hc : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
          IsBasisPartition q ∧ q.durfee = k ∧ partSignature q = s), z ^ partSignature q =
          ∑ _q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
            IsBasisPartition q ∧ q.durfee = k ∧ partSignature q = s), z ^ s :=
        Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.2.2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_range]
      have hle : partSignature q ≤ k := by
        rw [partSignature_def, signature_def]
        calc (Finset.univ.filter fun i : Fin (YoungDiagram.ofPartition q).durfee ↦
                rankDiff (YoungDiagram.ofPartition q) i < 0).card
            ≤ (Finset.univ : Finset (Fin (YoungDiagram.ofPartition q).durfee)).card :=
              Finset.card_filter_le _ _
          _ = (YoungDiagram.ofPartition q).durfee := Finset.card_fin _
          _ = k := by rw [Nat.Partition.durfee_ofPartition, hq.2.2]
      omega
  simp_rw [hterm]
  have hLHS : ∑ k ∈ Finset.range (n + 1),
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsBasisPartition p ∧ p.durfee = k),
        z ^ partSignature p =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n ↦ IsBasisPartition p),
        z ^ partSignature p := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.Partition.durfee) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.filter_filter]
    · intro p _
      have h1 : p.durfee ≤ p.durfee ^ 2 := by nlinarith
      have h2 := Nat.Partition.durfee_sq_le p
      exact Finset.mem_range.mpr (by omega)
  rw [hLHS]
  rw [← Finset.sum_fiberwise_of_maps_to (g := partSignature) (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [basisTotalSigCount_def, Finset.filter_filter]
    have hc : ∑ q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
        IsBasisPartition q ∧ partSignature q = j), z ^ partSignature q =
        ∑ _q ∈ Finset.univ.filter (fun q : Nat.Partition n ↦
          IsBasisPartition q ∧ partSignature q = j), z ^ j :=
      Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2.2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  · intro p _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (partSignature_le_card p)

/-- Finite $q$-binomial decomposition of each Durfee summand
$X^{k^2} (-z X; X)_k (X; X)_k^{-1} =
\sum_{j=0}^k z^j X^{(3j^2 + j)/2} (X; X)_j^{-1} X^{(k-j)^2 + 2(k-j)j} (X; X)_{k-j}^{-1}$. -/
theorem eq_7_2_qbinom_expansion {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
        qPochhammerInv R k =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C (z ^ j) *
          ((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
          ((PowerSeries.X : R⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
            qPochhammerInv R (k - j)) := by
  have hpoch : QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) (PowerSeries.X : R⟦X⟧) k =
      ∏ m ∈ Finset.range k,
        (1 + (PowerSeries.C z * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ m) := by
    rw [QAnalogue.qPochhammer_def]
    refine Finset.prod_congr rfl fun m _ ↦ by ring
  rw [hpoch, QAnalogue.prod_one_add_mul_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjk : j ≤ k := by omega
  have hqbinom : QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) k j * qPochhammerInv R k =
      qPochhammerInv R j * qPochhammerInv R (k - j) := by
    have hrel := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer (PowerSeries.X : R⟦X⟧) hjk
    have hi_k := qPochhammer_mul_qPochhammerInv R k
    have hi_j := qPochhammer_mul_qPochhammerInv R j
    have hi_kj := qPochhammer_mul_qPochhammerInv R (k - j)
    calc QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) k j * qPochhammerInv R k
        = QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) k j *
            (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X j * qPochhammerInv R j) *
            (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k - j) *
              qPochhammerInv R (k - j)) *
            qPochhammerInv R k := by rw [hi_j, hi_kj, mul_one, mul_one]
      _ = (QAnalogue.qBinom (PowerSeries.X : R⟦X⟧) k j *
            QAnalogue.qPochhammer PowerSeries.X PowerSeries.X j *
            QAnalogue.qPochhammer PowerSeries.X PowerSeries.X (k - j)) *
            qPochhammerInv R k * (qPochhammerInv R j * qPochhammerInv R (k - j)) := by ring
      _ = 1 * (qPochhammerInv R j * qPochhammerInv R (k - j)) := by rw [hrel, hi_k]
      _ = qPochhammerInv R j * qPochhammerInv R (k - j) := one_mul _
  have hexp : k ^ 2 + (j * (j - 1) / 2 + j) =
      (3 * j ^ 2 + j) / 2 + ((k - j) ^ 2 + 2 * (k - j) * j) := by
    have htri : j * (j - 1) / 2 + j = j * (j + 1) / 2 := by
      cases j with
      | zero => rfl
      | succ s =>
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self s
        rw [Nat.add_sub_cancel, show (s + 1) * s = 2 * t by linarith,
          show (s + 1) * (s + 2) = 2 * (t + s + 1) by linarith]
        omega
    have hpent : j ^ 2 + j * (j + 1) / 2 = (3 * j ^ 2 + j) / 2 := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
      have h3 : 3 * j ^ 2 + j = 2 * (j ^ 2 + t) := by linarith [sq j]
      rw [show j * (j + 1) = 2 * t by linarith, h3,
        Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    have hsq : k ^ 2 = j ^ 2 + ((k - j) ^ 2 + 2 * (k - j) * j) := by
      have hk_eq : k = (k - j) + j := (Nat.sub_add_cancel hjk).symm
      conv_lhs => rw [hk_eq]
      ring
    rw [htri, hsq, add_right_comm (j ^ 2), hpent]
  calc (PowerSeries.X : R⟦X⟧) ^ (k ^ 2) *
        (QAnalogue.qBinom PowerSeries.X k j * PowerSeries.X ^ (j * (j - 1) / 2) *
          (PowerSeries.C z * PowerSeries.X) ^ j) *
        qPochhammerInv R k
      = PowerSeries.C (z ^ j) *
          ((PowerSeries.X : R⟦X⟧) ^ (k ^ 2 + (j * (j - 1) / 2 + j))) *
          (QAnalogue.qBinom PowerSeries.X k j * qPochhammerInv R k) := by
          rw [mul_pow, ← map_pow, pow_add, pow_add]; ring
    _ = _ := by
          rw [hqbinom, hexp, pow_add]
          ring

private theorem poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Generating function for basis partitions of prescribed signature $j$:
$\sum_{n \ge 0} B(n; j) X^n =
X^{(3j^2 + j)/2} (X; X)_j^{-1} \sum_{i \ge 0} X^{i^2 + 2ij} (X; X)_i^{-1}$
in $R\llbracket X \rrbracket$. -/
theorem eq_7_3_fixed_sig_series (R : Type*) [CommRing R] (j : ℕ) :
    PowerSeries.mk (fun n ↦ (basisTotalSigCount n j : R)) =
      ((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
        PowerSeries.mk (fun m ↦
          ∑ i ∈ Finset.range (m + 1),
            ((PowerSeries.X : R⟦X⟧) ^ (i ^ 2 + 2 * i * j) * qPochhammerInv R i).coeff m) := by
  ext n
  rw [PowerSeries.coeff_mk]
  have hpolyZ : ∀ n₀ : ℕ,
      (basisTotalSigCount n₀ j : ℤ) =
        ∑ k ∈ Finset.Icc j (n₀ + j),
          (((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv ℤ j) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
              qPochhammerInv ℤ (k - j))).coeff n₀ := by
    intro n₀
    let P : Polynomial ℤ :=
      ∑ r ∈ Finset.range (n₀ + j + 1),
        Polynomial.C (basisTotalSigCount n₀ r : ℤ) * (Polynomial.X : Polynomial ℤ) ^ r
    let Q : Polynomial ℤ :=
      ∑ k ∈ Finset.range (n₀ + j + 1),
        ∑ r ∈ Finset.range (k + 1),
          Polynomial.C ((((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * r ^ 2 + r) / 2) * qPochhammerInv ℤ r) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ ((k - r) ^ 2 + 2 * (k - r) * r) *
              qPochhammerInv ℤ (k - r))).coeff n₀) * (Polynomial.X : Polynomial ℤ) ^ r
    have hZ_eq : P = Q := by
      apply Polynomial.funext
      intro z
      simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h71 := eq_7_1_total_sig_coeff (R := ℤ) n₀ z
      have hRHS_ext : ∑ u ∈ Finset.range (n₀ + 1), (basisTotalSigCount n₀ u : ℤ) * z ^ u =
          ∑ u ∈ Finset.range (n₀ + j + 1), (basisTotalSigCount n₀ u : ℤ) * z ^ u := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot ↦ ?_
        rw [Finset.mem_range] at hnot
        have h0 : basisTotalSigCount n₀ u = 0 := by
          rw [basisTotalSigCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hp
          have hle := partSignature_le_card p
          omega
        simp [h0]
      have hLHS_ext :
          ∑ k ∈ Finset.range (n₀ + 1),
            ((PowerSeries.X : ℤ⟦X⟧) ^ (k ^ 2) *
              QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
              qPochhammerInv ℤ k).coeff n₀ =
          ∑ k ∈ Finset.range (n₀ + j + 1),
            ((PowerSeries.X : ℤ⟦X⟧) ^ (k ^ 2) *
              QAnalogue.qPochhammer (-PowerSeries.C z * PowerSeries.X) PowerSeries.X k *
              qPochhammerInv ℤ k).coeff n₀ := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
        rw [Finset.mem_range] at hnot
        have hgt : n₀ < k ^ 2 := by nlinarith
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
        have hnot_le : ¬ (k ^ 2 ≤ n₀) := by omega
        simp [hnot_le]
      rw [← hRHS_ext, ← h71, hLHS_ext]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [eq_7_2_qbinom_expansion k z, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul]
      ring
    have hcoeff_PQ := congrArg (fun p : Polynomial ℤ ↦ p.coeff j) hZ_eq
    have hP_j : P.coeff j = (basisTotalSigCount n₀ j : ℤ) := by
      simp only [P, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hne; simp [Ne.symm hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    have hQ_j : Q.coeff j =
        ∑ k ∈ Finset.Icc j (n₀ + j),
          (((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv ℤ j) *
            ((PowerSeries.X : ℤ⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
              qPochhammerInv ℤ (k - j))).coeff n₀ := by
      simp only [Q, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hinner : ∀ k ∈ Finset.range (n₀ + j + 1),
          (∑ r ∈ Finset.range (k + 1),
            (((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * r ^ 2 + r) / 2) * qPochhammerInv ℤ r) *
              ((PowerSeries.X : ℤ⟦X⟧) ^ ((k - r) ^ 2 + 2 * (k - r) * r) *
                qPochhammerInv ℤ (k - r))).coeff n₀ * (if j = r then 1 else 0)) =
          if j ≤ k then
            (((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv ℤ j) *
              ((PowerSeries.X : ℤ⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
                qPochhammerInv ℤ (k - j))).coeff n₀
          else 0 := by
        intro k _
        by_cases hjk : j ≤ k
        · simp only [hjk, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro r _ hne; simp [Ne.symm hne]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        · simp only [hjk, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro r hr; rw [Finset.mem_range] at hr
          have hne : j ≠ r := by omega
          simp [hne]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      congr 1
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rwa [hP_j, hQ_j] at hcoeff_PQ
  have hpoly :
      (basisTotalSigCount n j : R) =
        ∑ k ∈ Finset.Icc j (n + j),
          (((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
            ((PowerSeries.X : R⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
              qPochhammerInv R (k - j))).coeff n := by
    rw [← Int.cast_natCast (R := R), hpolyZ n, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Int.cast_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Int.cast_mul]
    congr 1
    · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp [coeff_qPochhammerInv]
    · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp [coeff_qPochhammerInv]
  rw [hpoly]
  have hshift :
      ∑ k ∈ Finset.Icc j (n + j),
        (((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
          ((PowerSeries.X : R⟦X⟧) ^ ((k - j) ^ 2 + 2 * (k - j) * j) *
            qPochhammerInv R (k - j))).coeff n =
      ∑ i ∈ Finset.range (n + 1),
        (((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
          ((PowerSeries.X : R⟦X⟧) ^ (i ^ 2 + 2 * i * j) *
            qPochhammerInv R i)).coeff n := by
    refine Finset.sum_bij (fun k _ ↦ k - j)
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun i hi ↦ ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
        by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  have hmul_outer : ∀ i : ℕ,
      (((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j) *
        ((PowerSeries.X : R⟦X⟧) ^ (i ^ 2 + 2 * i * j) * qPochhammerInv R i)).coeff n =
      ∑ ab ∈ Finset.antidiagonal n,
        ((PowerSeries.X : R⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv R j).coeff ab.1 *
          ((PowerSeries.X : R⟦X⟧) ^ (i ^ 2 + 2 * i * j) * qPochhammerInv R i).coeff ab.2 :=
    fun _ ↦ PowerSeries.coeff_mul n _ _
  simp_rw [hmul_outer]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : ab.2 + 1 ≤ n + 1)) fun i _ hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  have hgt : ab.2 < i ^ 2 + 2 * i * j := by nlinarith
  rw [PowerSeries.coeff_X_pow_mul' (n := i ^ 2 + 2 * i * j)]
  have hnot_le : ¬ (i ^ 2 + 2 * i * j ≤ ab.2) := by omega
  simp only [hnot_le, ↓reduceIte, mul_zero]

/-- Vector-partition predicate for fixed signature `j`: `p₃` has `j` parts with consecutive
differences at least `3` and all parts at least `2`, and `p₂` is a Rogers–Ramanujan partition
with all parts at least `2j + 1`. -/
def IsSigVectorPartition (j : ℕ) {a b : ℕ} (p₃ : Nat.Partition a) (p₂ : Nat.Partition b) : Prop :=
  IsDiffAtLeast 3 p₃ ∧ p₃.parts.card = j ∧ (∀ x ∈ p₃.parts, 2 ≤ x) ∧
    IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x

theorem isSigVectorPartition_iff (j : ℕ) {a b : ℕ}
    (p₃ : Nat.Partition a) (p₂ : Nat.Partition b) :
    IsSigVectorPartition j p₃ p₂ ↔
      IsDiffAtLeast 3 p₃ ∧ p₃.parts.card = j ∧ (∀ x ∈ p₃.parts, 2 ≤ x) ∧
        IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x := by
  rfl

instance instDecidableIsSigVectorPartition (j : ℕ) {a b : ℕ}
    (p₃ : Nat.Partition a) (p₂ : Nat.Partition b) :
    Decidable (IsSigVectorPartition j p₃ p₂) :=
  decidable_of_iff _ (isSigVectorPartition_iff j p₃ p₂).symm

/-- Antidiagonal convolution formula for `basisTotalSigCount n j` in terms of the two component
partition families of `IsSigVectorPartition`. -/
theorem theorem_6_antidiagonal (n j : ℕ) :
    basisTotalSigCount n j =
      ∑ ab ∈ Finset.antidiagonal n,
        (Finset.univ.filter fun p₃ : Nat.Partition ab.1 ↦
            IsDiffAtLeast 3 p₃ ∧ p₃.parts.card = j ∧ ∀ x ∈ p₃.parts, 2 ≤ x).card *
          (Finset.univ.filter fun p₂ : Nat.Partition ab.2 ↦
            IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x).card := by
  have h73 := congrArg (PowerSeries.coeff n) (eq_7_3_fixed_sig_series ℤ j)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at h73
  have hp3 : ∀ a : ℕ,
      ((PowerSeries.X : ℤ⟦X⟧) ^ ((3 * j ^ 2 + j) / 2) * qPochhammerInv ℤ j).coeff a =
        ((Finset.univ.filter fun p₃ : Nat.Partition a ↦
          IsDiffAtLeast 3 p₃ ∧ p₃.parts.card = j ∧ ∀ x ∈ p₃.parts, 2 ≤ x).card : ℤ) := by
    intro a
    have hexp : 3 * (j * (j - 1) / 2) + j * (1 + 1) = (3 * j ^ 2 + j) / 2 := by
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have he1 : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
        have he2 : 3 * (m + m) ^ 2 + (m + m) = 2 * (6 * m ^ 2 + m) := by ring
        rw [he1, he2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
        cases m with
        | zero => simp
        | succ s =>
          have hsub : s + 1 + (s + 1) - 1 = 2 * s + 1 := by omega
          rw [hsub]; ring
      · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        have he1 : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
        have he2 : 3 * (2 * m + 1) ^ 2 + (2 * m + 1) = 2 * (6 * m ^ 2 + 7 * m + 2) := by ring
        rw [hsub, he1, he2, Nat.mul_div_cancel_left _ (by omega),
          Nat.mul_div_cancel_left _ (by omega)]
        ring
    rw [← hexp, ← card_diffAtLeast_minPart_eq_coeff 3 j 1 a]
  have hp2 : ∀ b : ℕ,
      (PowerSeries.mk (fun m ↦
        ∑ i ∈ Finset.range (m + 1),
          ((PowerSeries.X : ℤ⟦X⟧) ^ (i ^ 2 + 2 * i * j) * qPochhammerInv ℤ i).coeff m)).coeff b =
        ((Finset.univ.filter fun p₂ : Nat.Partition b ↦
          IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x).card : ℤ) := by
    intro b
    rw [PowerSeries.coeff_mk]
    have hterm : ∀ i : ℕ,
        ((PowerSeries.X : ℤ⟦X⟧) ^ (i ^ 2 + 2 * i * j) * qPochhammerInv ℤ i).coeff b =
          ((Finset.univ.filter fun p₂ : Nat.Partition b ↦
            IsRogersRamanujan p₂ ∧ p₂.parts.card = i ∧
              ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x).card : ℤ) := by
      intro i
      have hexp : 2 * (i * (i - 1) / 2) + i * (2 * j + 1) = i ^ 2 + 2 * i * j := by
        rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have he : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
          rw [he, Nat.mul_div_cancel_left _ (by omega)]
          cases m with
          | zero => simp
          | succ s =>
            have hsub : s + 1 + (s + 1) - 1 = 2 * s + 1 := by omega
            rw [hsub]; ring
        · have hsub : 2 * m + 1 - 1 = 2 * m := by omega
          have he : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
          rw [hsub, he, Nat.mul_div_cancel_left _ (by omega)]
          ring
      rw [← hexp, ← card_diffAtLeast_minPart_eq_coeff 2 i (2 * j) b]
      congr 2
    simp_rw [hterm]
    norm_cast
    have hmaps : ∀ p₂ ∈ (↑(Finset.univ.filter fun p₂ : Nat.Partition b ↦
        IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x) : Set (Nat.Partition b)),
        p₂.parts.card ∈ (↑(Finset.range (b + 1)) : Set ℕ) := by
      intro p₂ _
      rw [Finset.mem_coe, Finset.mem_range]
      have hlen : (YoungDiagram.ofPartition p₂).rowLens.length = p₂.parts.card :=
        rowLens_length_ofPartition p₂
      have hsum : (YoungDiagram.ofPartition p₂).rowLens.sum = b := by
        rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
      have hle : (YoungDiagram.ofPartition p₂).rowLens.length ≤
          (YoungDiagram.ofPartition p₂).rowLens.sum := by
        have hall : ∀ x ∈ (YoungDiagram.ofPartition p₂).rowLens, 1 ≤ x :=
          fun x hx ↦ YoungDiagram.pos_of_mem_rowLens _ x hx
        calc (YoungDiagram.ofPartition p₂).rowLens.length
            = ((YoungDiagram.ofPartition p₂).rowLens.map fun _ ↦ 1).sum := by simp
          _ ≤ ((YoungDiagram.ofPartition p₂).rowLens.map id).sum := List.sum_le_sum hall
          _ = (YoungDiagram.ofPartition p₂).rowLens.sum := by simp
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext p₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp_rw [hp3, hp2] at h73
  exact_mod_cast h73

/-- The number of basis partitions $B(n; j)$ of $n$ equals the number of vector partitions
$(\pi_3, \pi_2)$ of $n$ satisfying `IsSigVectorPartition j`. -/
theorem theorem_6 (n j : ℕ) :
    basisTotalSigCount n j =
      Fintype.card
        {v : Σ ab : ↥(Finset.antidiagonal n),
            Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
          IsSigVectorPartition j v.2.1 v.2.2} := by
  classical
  rw [theorem_6_antidiagonal]
  have h1 :
      Fintype.card
        {v : Σ ab : ↥(Finset.antidiagonal n),
            Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
          IsSigVectorPartition j v.2.1 v.2.2} =
      ∑ ab : ↥(Finset.antidiagonal n),
        Fintype.card {pq : Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
          IsSigVectorPartition j pq.1 pq.2} := by
    have heqv :
        {v : Σ ab : ↥(Finset.antidiagonal n),
            Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
          IsSigVectorPartition j v.2.1 v.2.2} ≃
        Σ ab : ↥(Finset.antidiagonal n),
          {pq : Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
            IsSigVectorPartition j pq.1 pq.2} :=
      { toFun := fun ⟨⟨ab, pq⟩, h⟩ ↦ ⟨ab, ⟨pq, h⟩⟩
        invFun := fun ⟨ab, ⟨pq, h⟩⟩ ↦ ⟨⟨ab, pq⟩, h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr heqv, Fintype.card_sigma]
  rw [h1]
  have h2 : ∀ ab : ↥(Finset.antidiagonal n),
      Fintype.card {pq : Nat.Partition ab.1.1 × Nat.Partition ab.1.2 //
        IsSigVectorPartition j pq.1 pq.2} =
      (Finset.univ.filter fun p₃ : Nat.Partition ab.1.1 ↦
          IsDiffAtLeast 3 p₃ ∧ p₃.parts.card = j ∧ ∀ x ∈ p₃.parts, 2 ≤ x).card *
        (Finset.univ.filter fun p₂ : Nat.Partition ab.1.2 ↦
          IsRogersRamanujan p₂ ∧ ∀ x ∈ p₂.parts, 2 * j + 1 ≤ x).card := by
    intro ab
    rw [← Finset.card_product, Fintype.card_subtype]
    congr 1
    ext ⟨p₃, p₂⟩
    simp [isSigVectorPartition_iff, and_assoc]
  simp_rw [h2]
  exact (Finset.sum_coe_sort (Finset.antidiagonal n) _).symm

end Papers.arxiv_2507_14734
