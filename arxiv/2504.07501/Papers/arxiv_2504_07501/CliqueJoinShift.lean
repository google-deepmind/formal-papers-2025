module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import Papers.arxiv_2504_07501.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clique-Join Spectral Shifts and Equitable Quotient Polynomials for `arXiv:2504.07501`

Proves the strict monotonicity of the distance signless Laplacian spectral radius of
`SimpleGraph.joinCliqueUnion` under 1-step vertex shifts from smaller cliques to larger cliques,
deduces the extremal clique-join spectral lower bounds and equality characterizations, and
establishes the `3 × 3` and `2 × 2` equitable quotient matrices and explicit characteristic
polynomial formulas for `SimpleGraph.extremalJoinClique` under standard Lean axioms.

## Main declarations
- `distSignlessLapSpectralRadius_joinCliqueUnion_shift_lt`: shifting one vertex from a clique of
  size `≥ 2` into an equal-or-larger clique strictly decreases the distance signless Laplacian
  spectral radius.
- `distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion`,
  `distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff`: extremal clique-join
  minimization and isomorphism equality characterization for general minimum clique size `p ≥ 1`.
- `distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion`,
  `distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_one_iff`: specialization to
  minimum clique size `p = 1`.
- `extremalQuotientMatrix`, `isEquitablePartition_extremalJoinClique`,
  `eval_charpoly_extremalQuotientMatrix`: `3 × 3` equitable quotient matrix and characteristic
  polynomial of `extremalJoinClique s a b p`.
- `splitQuotientMatrix`, `isEquitablePartition_extremalJoinClique_one_one`,
  `eval_charpoly_splitQuotientMatrix`: `2 × 2` equitable quotient matrix and characteristic
  polynomial of `extremalJoinClique s 1 b 1`.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`, Lemma 2.4 lines 212–216,
  Lemma 2.5 lines 233–238, and equitable quotient matrices `B`, `B*`, `B_2`, `\widetilde{B}` at
  lines 275–280, 516–522, 729–734, and 914–919).

## Formalization Notes
- In Lemmas 2.4 and 2.5 (`lu.tex` lines 213 and 234), `q` is listed among the positive integer
  parameters without appearing anywhere in the statement or proof, and is omitted.
- Lemma 2.5 (`lu.tex` line 234) states the hypothesis `n_1 - n_2 ≥ 2p`, which is not satisfied
  when Lemma 2.5 is applied in Case 3 of Theorem 1.1; the inequality and its equality
  characterization hold unconditionally for all `n_1 ≥ n_2 ≥ ⋯ ≥ n_c ≥ p ≥ 1`, and we prove this
  generalized form directly.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph
open scoped Matrix

/-! ### 1. Strict Spectral Decrease Under a 1-Step Clique-Join Shift -/

section OneStepShift

private lemma sigma_fin_eq {α : Type*} {m : α → ℕ} {a b : Σ i : α, Fin (m i)}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨i, x, hx⟩
  rcases b with ⟨j, y, hy⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

private lemma sigma_fin_eq_iff {α : Type*} {m : α → ℕ} {a b : Σ i : α, Fin (m i)} :
    a = b ↔ a.1 = b.1 ∧ a.2.1 = b.2.1 :=
  ⟨fun h ↦ ⟨congrArg Sigma.fst h, by subst h; rfl⟩, fun ⟨h1, h2⟩ ↦ sigma_fin_eq h1 h2⟩

private lemma sum_diag_offdiag {α : Type*} [Fintype α] (u : α) (f : α → ℝ) (d c : ℝ)
    (hd : f u = d) (hc : ∀ v : α, v ≠ u → f v = c) :
    ∑ v : α, f v = d + ((Fintype.card α - 1 : ℕ) : ℝ) * c := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hd,
    Finset.sum_congr rfl fun v hv ↦ hc v (Finset.mem_erase.mp hv).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul]

private def shiftSizes {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) (i₀ j₀ : ι) : ι → ℕ :=
  fun k ↦ if k = i₀ then ns i₀ + 1 else if k = j₀ then ns j₀ - 1 else ns k

private lemma sum_shiftSizes {ι : Type*} [Fintype ι] [DecidableEq ι] (ns : ι → ℕ) {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) (hj : 1 ≤ ns j₀) :
    ∑ k : ι, shiftSizes ns i₀ j₀ k = ∑ k : ι, ns k := by
  have hi₀ : i₀ ∈ (Finset.univ : Finset ι) := Finset.mem_univ i₀
  have hj₀ : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
  rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hj₀]
  symm
  rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hj₀]
  have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, ns k =
      ∑ k ∈ (Finset.univ.erase i₀).erase j₀, shiftSizes ns i₀ j₀ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [shiftSizes, hki, hkj]
  rw [hrest]; simp only [shiftSizes, ↓reduceIte, hij.symm]; omega

private lemma perronVec_joinCliqueUnion_inr_eq {ι : Type*} [Fintype ι] {s : ℕ} (hs : 1 ≤ s)
    (ns : ι → ℕ) (k : ι) (y₁ y₂ : Fin (ns k)) :
    (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec (.inr ⟨k, y₁⟩) =
      (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec (.inr ⟨k, y₂⟩) := by
  classical
  let τ : (Σ i : ι, Fin (ns i)) ≃ (Σ i : ι, Fin (ns i)) := Equiv.swap ⟨k, y₁⟩ ⟨k, y₂⟩
  have hfst : ∀ w : Σ i : ι, Fin (ns i), (τ w).1 = w.1 := fun w ↦ by
    dsimp only [τ]; rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> rfl
  let φ : joinCliqueUnion s ns ≃g joinCliqueUnion s ns :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin s)) τ
      map_rel_iff' := by
        rintro (a₁ | w₁) (a₂ | w₂)
        · rfl
        · simp [joinCliqueUnion_adj_inl_inr]
        · simp [joinCliqueUnion_adj_inr_inl]
        · simp [joinCliqueUnion_adj_inr, τ.injective.eq_iff, hfst] }
  have h := (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec_comp_aut φ (.inr ⟨k, y₁⟩)
  have hφ : φ (.inr ⟨k, y₁⟩) = .inr ⟨k, y₂⟩ := by simp [φ, τ]
  rwa [hφ, eq_comm] at h

private lemma perronVec_joinCliqueUnion_inr_eq_of_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (hs : 1 ≤ s) (ns : ι → ℕ) (k₀ : ι) (y₀ : Fin (ns k₀)) :
    ((joinCliqueUnion s ns).distSignlessLapSpectralRadius -
        (2 * ((s + ∑ k : ι, ns k : ℕ) : ℝ) - (s : ℝ) - 2)) *
        (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec (.inr ⟨k₀, y₀⟩) =
      (∑ u : Fin s, (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec (.inl u)) +
        2 * ∑ k ∈ Finset.univ.erase k₀, ∑ y : Fin (ns k),
          (connected_joinCliqueUnion hs ns).distSignlessLapPerronVec (.inr ⟨k, y⟩) := by
  let hG := connected_joinCliqueUnion hs ns
  let x := hG.distSignlessLapPerronVec
  let v₀ : Fin s ⊕ Σ k : ι, Fin (ns k) := .inr ⟨k₀, y₀⟩
  have hk₀_pos : 1 ≤ ns k₀ := by have := y₀.isLt; omega
  have heig := hG.distSignlessLapSpectralRadius_mul_perronVec v₀
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at heig
  have hleft : ∑ u : Fin s, ((joinCliqueUnion s ns).dist (.inl u) v₀ : ℝ) * (x (.inl u) + x v₀) =
      (∑ u : Fin s, x (.inl u)) + (s : ℝ) * x v₀ := by
    have h1 : ∀ u : Fin s, ((joinCliqueUnion s ns).dist (.inl u) v₀ : ℝ) * (x (.inl u) + x v₀) =
        x (.inl u) + x v₀ := fun u ↦ by
      rw [dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inl_inr u ⟨k₀, y₀⟩), Nat.cast_one, one_mul]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsame : ∑ y : Fin (ns k₀),
      ((joinCliqueUnion s ns).dist (.inr ⟨k₀, y⟩) v₀ : ℝ) * (x (.inr ⟨k₀, y⟩) + x v₀) =
      ((ns k₀ : ℝ) - 1) * (2 * x v₀) := by
    rw [sum_diag_offdiag y₀ _ 0 (2 * x v₀) (by simp [v₀]) fun y hyne ↦ by
      have hadj : (joinCliqueUnion s ns).Adj (.inr ⟨k₀, y⟩) v₀ :=
        joinCliqueUnion_adj_inr.mpr ⟨fun h ↦ hyne (Fin.ext (sigma_fin_eq_iff.mp h).2), rfl⟩
      have hx : x (.inr ⟨k₀, y⟩) = x v₀ := perronVec_joinCliqueUnion_inr_eq hs ns k₀ y y₀
      rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, one_mul, hx, two_mul]]
    rw [zero_add, Fintype.card_fin, Nat.cast_sub hk₀_pos, Nat.cast_one]
  have hother : ∑ k ∈ Finset.univ.erase k₀, ∑ y : Fin (ns k),
      ((joinCliqueUnion s ns).dist (.inr ⟨k, y⟩) v₀ : ℝ) * (x (.inr ⟨k, y⟩) + x v₀) =
      (2 * ∑ k ∈ Finset.univ.erase k₀, ∑ y : Fin (ns k), x (.inr ⟨k, y⟩)) +
        2 * (∑ k ∈ Finset.univ.erase k₀, (ns k : ℝ)) * x v₀ := by
    have hinner : ∀ k ∈ Finset.univ.erase k₀,
        ∑ y : Fin (ns k),
          ((joinCliqueUnion s ns).dist (.inr ⟨k, y⟩) v₀ : ℝ) * (x (.inr ⟨k, y⟩) + x v₀) =
        2 * (∑ y : Fin (ns k), x (.inr ⟨k, y⟩)) + 2 * (ns k : ℝ) * x v₀ := by
      intro k hk
      have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hd2 : ∀ y : Fin (ns k),
          ((joinCliqueUnion s ns).dist (.inr ⟨k, y⟩) v₀ : ℝ) * (x (.inr ⟨k, y⟩) + x v₀) =
            2 * x (.inr ⟨k, y⟩) + 2 * x v₀ := fun y ↦ by
        have hne : (.inr ⟨k, y⟩ : Fin s ⊕ Σ i : ι, Fin (ns i)) ≠ v₀ :=
          fun h ↦ hkne (sigma_fin_eq_iff.mp (Sum.inr.inj h)).1
        have hnotadj : ¬ (joinCliqueUnion s ns).Adj (.inr ⟨k, y⟩) v₀ :=
          fun h ↦ hkne (joinCliqueUnion_adj_inr.mp h).2
        rw [dist_joinCliqueUnion hs ns hne, ite_eq_right_iff.mpr fun h ↦ (hnotadj h).elim,
          Nat.cast_ofNat]; ring
      simp_rw [hd2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  rw [hleft, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hsame, hother] at heig
  have hsum_cast : ((s + ∑ k : ι, ns k : ℕ) : ℝ) =
      (s : ℝ) + (ns k₀ : ℝ) + ∑ k ∈ Finset.univ.erase k₀, (ns k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), add_assoc]
  rw [hsum_cast]
  change (joinCliqueUnion s ns).distSignlessLapSpectralRadius * x v₀ = _ at heig
  change (_ : ℝ) * x v₀ = (∑ u : Fin s, x (.inl u)) +
    2 * ∑ k ∈ Finset.univ.erase k₀, ∑ y : Fin (ns k), x (.inr ⟨k, y⟩)
  linarith [heig]

private def movedSigma {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) (i₀ j₀ : ι) :
    Σ k : ι, Fin (shiftSizes ns i₀ j₀ k) :=
  ⟨i₀, ⟨ns i₀, by simp [shiftSizes]⟩⟩

private def shiftSigmaToFun {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) (hj : 1 ≤ ns j₀) :
    (Σ k : ι, Fin (shiftSizes ns i₀ j₀ k)) → (Σ k : ι, Fin (ns k))
  | ⟨k, x, hxlt⟩ =>
    if hk : k = i₀ then
      if hx : x < ns i₀ then ⟨i₀, ⟨x, hx⟩⟩
      else ⟨j₀, ⟨ns j₀ - 1, Nat.sub_lt hj zero_lt_one⟩⟩
    else if hkj : k = j₀ then
      ⟨j₀, ⟨x, by subst hkj; simp only [shiftSizes, hk, ↓reduceIte] at hxlt; omega⟩⟩
    else
      ⟨k, ⟨x, by simp only [shiftSizes, hk, hkj, ↓reduceIte] at hxlt; exact hxlt⟩⟩

private def shiftSigmaInvFun {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) :
    (Σ k : ι, Fin (ns k)) → (Σ k : ι, Fin (shiftSizes ns i₀ j₀ k))
  | ⟨k, y, hylt⟩ =>
    if hk : k = i₀ then
      ⟨i₀, ⟨y, by subst hk; simp only [shiftSizes, ↓reduceIte]; omega⟩⟩
    else if hkj : k = j₀ then
      if hy : y < ns j₀ - 1 then
        ⟨j₀, ⟨y, by simp only [shiftSizes, hij.symm, ↓reduceIte]; exact hy⟩⟩
      else movedSigma ns i₀ j₀
    else
      ⟨k, ⟨y, by simp only [shiftSizes, hk, hkj, ↓reduceIte]; exact hylt⟩⟩

private def shiftSigmaEquiv {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) (hj : 1 ≤ ns j₀) :
    (Σ k : ι, Fin (shiftSizes ns i₀ j₀ k)) ≃ (Σ k : ι, Fin (ns k)) where
  toFun := shiftSigmaToFun ns hij hj
  invFun := shiftSigmaInvFun ns hij
  left_inv := fun ⟨k, x, hxlt⟩ ↦ by
    by_cases hk : k = i₀
    · subst hk
      simp only [shiftSizes, ↓reduceIte] at hxlt
      by_cases hx : x < ns k
      · simp only [shiftSigmaToFun, hx, ↓reduceDIte]; simp [shiftSigmaInvFun]
      · have hxeq : x = ns k := by omega
        subst hxeq
        simp only [shiftSigmaToFun, lt_irrefl, ↓reduceDIte]
        simp [shiftSigmaInvFun, hij.symm, movedSigma]
    · by_cases hkj : k = j₀
      · subst hkj
        have hx : x < ns k - 1 := by simpa [shiftSizes, hk] using hxlt
        simp only [shiftSigmaToFun, hk, ↓reduceDIte]; simp [shiftSigmaInvFun, hk, hx]
      · simp only [shiftSigmaToFun, hk, hkj, ↓reduceDIte]; simp [shiftSigmaInvFun, hk, hkj]
  right_inv := fun ⟨k, y, hylt⟩ ↦ by
    by_cases hk : k = i₀
    · subst hk
      simp only [shiftSigmaInvFun, ↓reduceDIte]; simp [shiftSigmaToFun, hylt]
    · by_cases hkj : k = j₀
      · subst hkj
        by_cases hy : y < ns k - 1
        · simp only [shiftSigmaInvFun, hk, hy, ↓reduceDIte]; simp [shiftSigmaToFun, hk]
        · have hyeq : y = ns k - 1 := by omega
          subst hyeq
          simp only [shiftSigmaInvFun, hk, lt_irrefl, ↓reduceDIte, movedSigma]
          simp [shiftSigmaToFun]
      · simp only [shiftSigmaInvFun, hk, hkj, ↓reduceDIte]; simp [shiftSigmaToFun, hk, hkj]

private lemma fst_shiftSigmaEquiv {ι : Type*} [DecidableEq ι] (ns : ι → ℕ) {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) (hj : 1 ≤ ns j₀) (w : Σ k : ι, Fin (shiftSizes ns i₀ j₀ k)) :
    (shiftSigmaEquiv ns hij hj w).1 = if w = movedSigma ns i₀ j₀ then j₀ else w.1 := by
  rcases w with ⟨k, x, hxlt⟩
  by_cases hk : k = i₀
  · subst hk
    simp only [shiftSizes, ↓reduceIte] at hxlt
    by_cases hx : x < ns k
    · have hne : (⟨k, ⟨x, by simp [shiftSizes]; omega⟩⟩ : Σ i, Fin (shiftSizes ns k j₀ i)) ≠
          movedSigma ns k j₀ := fun h ↦ by
        have hv := (sigma_fin_eq_iff.mp h).2; dsimp [movedSigma] at hv; omega
      simp [shiftSigmaEquiv, shiftSigmaToFun, hx, hne]
    · have hxeq : x = ns k := by omega
      subst hxeq
      simp [shiftSigmaEquiv, shiftSigmaToFun, movedSigma]
  · have hne : (⟨k, ⟨x, hxlt⟩⟩ : Σ i, Fin (shiftSizes ns i₀ j₀ i)) ≠ movedSigma ns i₀ j₀ :=
      fun h ↦ hk (sigma_fin_eq_iff.mp h).1
    by_cases hkj : k = j₀
    · subst hkj; simp [shiftSigmaEquiv, shiftSigmaToFun, hk, hne]
    · simp [shiftSigmaEquiv, shiftSigmaToFun, hk, hkj, hne]

private lemma shift_algebraic_pos {a b α β E L : ℝ} (hb : 2 ≤ b) (hab : b ≤ a)
    (hα : 0 < α) (hβ : 0 < β) (hL : 0 < L)
    (hEα : E * α = L + 2 * (b - 1) * β) (hEβ : E * β = L + 2 * (a + 1) * α) :
    0 < 4 * a * α ^ 2 - (b - 1) * (α + β) ^ 2 := by
  have hEα_gt : 2 * (b - 1) * β < E * α := by linarith
  have hEβ_gt : 2 * (a + 1) * α < E * β := by linarith
  have hE_pos : 0 < E := by nlinarith
  have hE2_gt : 4 * (a + 1) * (b - 1) < E ^ 2 := by
    have hmul := mul_lt_mul'' hEα_gt hEβ_gt (by nlinarith) (by nlinarith)
    have hαβ_pos : 0 < α * β := mul_pos hα hβ
    nlinarith
  have hrel : (E + 2 * (b - 1)) * β = (E + 2 * (a + 1)) * α := by linarith [hEα, hEβ]
  have hsq : (E + 2 * (b - 1)) ^ 2 * (α + β) ^ 2 = 4 * (E + a + b) ^ 2 * α ^ 2 := by
    rw [show (E + 2 * (b - 1)) ^ 2 * (α + β) ^ 2 =
      ((E + 2 * (b - 1)) * α + (E + 2 * (b - 1)) * β) ^ 2 by ring, hrel]; ring
  have hscale : (E + 2 * (b - 1)) ^ 2 * (4 * a * α ^ 2 - (b - 1) * (α + β) ^ 2) =
      4 * α ^ 2 * ((E ^ 2 - 4 * (a + 1) * (b - 1)) * (a - b + 1) +
        2 * E * (b - 1) * (a - b) + (b - 1) * ((3 * a + b + 4) * (a - b) + 4)) := by
    rw [show (E + 2 * (b - 1)) ^ 2 * (4 * a * α ^ 2 - (b - 1) * (α + β) ^ 2) =
      4 * a * α ^ 2 * (E + 2 * (b - 1)) ^ 2 -
        (b - 1) * ((E + 2 * (b - 1)) ^ 2 * (α + β) ^ 2) by ring, hsq]; ring
  have h1 : 0 < (E ^ 2 - 4 * (a + 1) * (b - 1)) * (a - b + 1) := by nlinarith
  have h2 : 0 ≤ 2 * E * (b - 1) * (a - b) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hE_pos.le) (by linarith)) (by linarith)
  have h3 : 0 < (b - 1) * ((3 * a + b + 4) * (a - b) + 4) := by
    have : 0 ≤ (3 * a + b + 4) * (a - b) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hprod : 0 < (E + 2 * (b - 1)) ^ 2 * (4 * a * α ^ 2 - (b - 1) * (α + β) ^ 2) := by
    rw [hscale]; exact mul_pos (by positivity) (by linarith)
  exact pos_of_mul_pos_right hprod (sq_nonneg _)

/-- Shifting one vertex from a clique of size `ns j₀ ≥ 2` into an equal-or-larger clique of size
`ns i₀ ≥ ns j₀` strictly decreases the distance signless Laplacian spectral radius of
`joinCliqueUnion s ns` (`s ≥ 1`). -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_shift_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ} (hs : 1 ≤ s) {ns : ι → ℕ} {i₀ j₀ : ι}
    (hij : i₀ ≠ j₀) (hj2 : 2 ≤ ns j₀) (hle : ns j₀ ≤ ns i₀) :
    (joinCliqueUnion s
      (fun k ↦ if k = i₀ then ns i₀ + 1
        else if k = j₀ then ns j₀ - 1 else ns k)).distSignlessLapSpectralRadius <
      (joinCliqueUnion s ns).distSignlessLapSpectralRadius := by
  change (joinCliqueUnion s (shiftSizes ns i₀ j₀)).distSignlessLapSpectralRadius <
    (joinCliqueUnion s ns).distSignlessLapSpectralRadius
  let ns' := shiftSizes ns i₀ j₀
  have hj1 : 1 ≤ ns j₀ := by omega
  let ψ := shiftSigmaEquiv ns hij hj1
  let φ : (Fin s ⊕ Σ k : ι, Fin (ns' k)) ≃ (Fin s ⊕ Σ k : ι, Fin (ns k)) :=
    Equiv.sumCongr (Equiv.refl (Fin s)) ψ
  let H' : SimpleGraph (Fin s ⊕ Σ k : ι, Fin (ns' k)) := joinCliqueUnion s ns'
  let H : SimpleGraph (Fin s ⊕ Σ k : ι, Fin (ns' k)) := (joinCliqueUnion s ns).comap φ
  let eH : H ≃g joinCliqueUnion s ns := SimpleGraph.Iso.comap φ (joinCliqueUnion s ns)
  have heH : ∀ u, eH u = φ u := fun _ ↦ rfl
  rw [← eH.distSignlessLapSpectralRadius_eq]
  let hH' := connected_joinCliqueUnion hs ns'
  let x := hH'.distSignlessLapPerronVec
  let wStar : Σ k : ι, Fin (ns' k) := movedSigma ns i₀ j₀
  have hwStar : wStar = movedSigma ns i₀ j₀ := rfl
  let uStar : Fin s ⊕ Σ k : ι, Fin (ns' k) := .inr wStar
  have hdist_nonStar : ∀ u v : Fin s ⊕ Σ k : ι, Fin (ns' k),
      u ≠ uStar → v ≠ uStar → (H.dist u v : ℝ) - (H'.dist u v : ℝ) = 0 := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; simp
    · rw [← eH.dist_eq u v, heH, heH, dist_joinCliqueUnion hs ns (φ.injective.ne huv),
        dist_joinCliqueUnion hs ns' huv]
      rcases u with a₁ | w₁ <;> rcases v with a₂ | w₂
      · simp [φ, joinCliqueUnion_adj_inl, show a₁ ≠ a₂ from fun h ↦ huv (congrArg Sum.inl h)]
      · simp [φ, joinCliqueUnion_adj_inl_inr]
      · simp [φ, joinCliqueUnion_adj_inr_inl]
      · have hw1 : w₁ ≠ movedSigma ns i₀ j₀ := fun h ↦ hu (congrArg Sum.inr h)
        have hw2 : w₂ ≠ movedSigma ns i₀ j₀ := fun h ↦ hv (congrArg Sum.inr h)
        have hwne : w₁ ≠ w₂ := fun h ↦ huv (congrArg Sum.inr h)
        have hadj_iff : (joinCliqueUnion s ns).Adj (φ (.inr w₁)) (φ (.inr w₂)) ↔
            H'.Adj (.inr w₁) (.inr w₂) := by
          rw [show φ (.inr w₁) = .inr (ψ w₁) from rfl,
            show φ (.inr w₂) = .inr (ψ w₂) from rfl,
            joinCliqueUnion_adj_inr, joinCliqueUnion_adj_inr]
          refine and_congr ψ.injective.ne_iff ?_
          dsimp only [ψ]
          rw [fst_shiftSigmaEquiv, fst_shiftSigmaEquiv,
            ite_eq_right_iff.mpr fun h ↦ (hw1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hw2 h).elim]
        by_cases hadj : H'.Adj (.inr w₁) (.inr w₂)
        · rw [ite_eq_left_iff.mpr fun h ↦ (h (hadj_iff.mpr hadj)).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hadj).elim, sub_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hadj (hadj_iff.mp h)).elim,
            ite_eq_right_iff.mpr fun h ↦ (hadj h).elim, sub_self]
  let α : ℝ := x uStar
  have hα_def : x uStar = α := rfl
  have hα_pos : 0 < α := hH'.distSignlessLapPerronVec_pos uStar
  have hx_i₀ : ∀ y : Fin (ns' i₀), x (.inr ⟨i₀, y⟩) = α := fun y ↦
    perronVec_joinCliqueUnion_inr_eq hs ns' i₀ y ⟨ns i₀, by simp [ns', shiftSizes]⟩
  let z₀ : Fin (ns' j₀) := ⟨0, by simp [ns', shiftSizes, hij.symm]; omega⟩
  let β : ℝ := x (.inr ⟨j₀, z₀⟩)
  have hβ_pos : 0 < β := hH'.distSignlessLapPerronVec_pos (.inr ⟨j₀, z₀⟩)
  have hx_j₀ : ∀ z : Fin (ns' j₀), x (.inr ⟨j₀, z⟩) = β := fun z ↦
    perronVec_joinCliqueUnion_inr_eq hs ns' j₀ z z₀
  have hfst_wStar : (ψ wStar).1 = j₀ := by
    change (shiftSigmaEquiv ns hij hj1 (movedSigma ns i₀ j₀)).1 = j₀
    rw [fst_shiftSigmaEquiv]; simp
  have hsum_uStar : ∑ v : Fin s ⊕ Σ k : ι, Fin (ns' k),
      ((H.dist uStar v : ℝ) - (H'.dist uStar v : ℝ)) * (x uStar + x v) ^ 2 =
      4 * (ns i₀ : ℝ) * α ^ 2 - ((ns j₀ : ℝ) - 1) * (α + β) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have hinl : ∑ a : Fin s,
        ((H.dist uStar (.inl a) : ℝ) - (H'.dist uStar (.inl a) : ℝ)) *
          (x uStar + x (.inl a)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by
        rw [← eH.dist_eq uStar (.inl a), heH, heH,
          show φ uStar = .inr (ψ wStar) from rfl, show φ (.inl a) = .inl a from rfl,
          dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inr_inl (ψ wStar) a),
          dist_eq_one_iff_adj.mpr (joinCliqueUnion_adj_inr_inl wStar a), sub_self, zero_mul]
    rw [hinl, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
    let yStar : Fin (ns' i₀) := ⟨ns i₀, by simp [ns', shiftSizes]⟩
    have hfst_ne : ∀ w : Σ k : ι, Fin (ns' k), movedSigma ns i₀ j₀ ≠ w → (ψ w).1 = w.1 :=
      fun w hw ↦ by
        change (shiftSigmaEquiv ns hij hj1 w).1 = w.1
        rw [fst_shiftSigmaEquiv, ite_eq_right_iff.mpr fun h ↦ (hw h.symm).elim]
    have hi_sum : ∑ y : Fin (ns' i₀),
        ((H.dist uStar (.inr ⟨i₀, y⟩) : ℝ) - (H'.dist uStar (.inr ⟨i₀, y⟩) : ℝ)) *
          (x uStar + x (.inr ⟨i₀, y⟩)) ^ 2 = 4 * (ns i₀ : ℝ) * α ^ 2 := by
      rw [sum_diag_offdiag yStar _ 0 (4 * α ^ 2) (by simp [uStar, wStar, movedSigma, yStar])
        fun y hyne ↦ by
          have hwne : movedSigma ns i₀ j₀ ≠ ⟨i₀, y⟩ :=
            fun h ↦ hyne (Fin.ext (sigma_fin_eq_iff.mp h).2.symm)
          have hnotadjH : ¬ (joinCliqueUnion s ns).Adj (φ uStar) (φ (.inr ⟨i₀, y⟩)) :=
            fun hadj ↦ by
              have hfst := (joinCliqueUnion_adj_inr.mp hadj).2
              rw [hfst_wStar, hfst_ne ⟨i₀, y⟩ hwne] at hfst; exact hij.symm hfst
          rw [← eH.dist_eq uStar (.inr ⟨i₀, y⟩), heH, heH,
            dist_joinCliqueUnion hs ns (φ.injective.ne fun h ↦ hwne (Sum.inr.inj h)),
            ite_eq_right_iff.mpr fun h ↦ (hnotadjH h).elim,
            dist_eq_one_iff_adj.mpr (show H'.Adj uStar (.inr ⟨i₀, y⟩) from
              joinCliqueUnion_adj_inr.mpr ⟨hwStar ▸ hwne, rfl⟩),
            hα_def, hx_i₀ y]
          push_cast; ring]
      rw [zero_add, show Fintype.card (Fin (ns' i₀)) - 1 = ns i₀ by simp [ns', shiftSizes]]; ring
    have hj_sum : ∑ z : Fin (ns' j₀),
        ((H.dist uStar (.inr ⟨j₀, z⟩) : ℝ) - (H'.dist uStar (.inr ⟨j₀, z⟩) : ℝ)) *
          (x uStar + x (.inr ⟨j₀, z⟩)) ^ 2 = -((ns j₀ : ℝ) - 1) * (α + β) ^ 2 := by
      have hterm : ∀ z : Fin (ns' j₀),
          ((H.dist uStar (.inr ⟨j₀, z⟩) : ℝ) - (H'.dist uStar (.inr ⟨j₀, z⟩) : ℝ)) *
            (x uStar + x (.inr ⟨j₀, z⟩)) ^ 2 = -(α + β) ^ 2 := fun z ↦ by
        have hwne : movedSigma ns i₀ j₀ ≠ ⟨j₀, z⟩ := fun h ↦ hij (sigma_fin_eq_iff.mp h).1
        have hadjH : (joinCliqueUnion s ns).Adj (φ uStar) (φ (.inr ⟨j₀, z⟩)) := by
          refine joinCliqueUnion_adj_inr.mpr ⟨ψ.injective.ne (hwStar ▸ hwne), ?_⟩
          change (ψ wStar).1 = (ψ ⟨j₀, z⟩).1; rw [hfst_wStar, hfst_ne ⟨j₀, z⟩ hwne]
        rw [← eH.dist_eq uStar (.inr ⟨j₀, z⟩), heH, heH, dist_eq_one_iff_adj.mpr hadjH,
          dist_joinCliqueUnion hs ns' (fun h ↦ hwne (Sum.inr.inj h)),
          ite_eq_right_iff.mpr fun h ↦ (hij (joinCliqueUnion_adj_inr.mp h).2).elim,
          hα_def, hx_j₀ z]
        push_cast; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ns' j₀ = ns j₀ - 1 by simp [ns', shiftSizes, hij.symm], Nat.cast_sub hj1,
        Nat.cast_one]; ring
    have hrest_sum : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, ∑ y : Fin (ns' k),
        ((H.dist uStar (.inr ⟨k, y⟩) : ℝ) - (H'.dist uStar (.inr ⟨k, y⟩) : ℝ)) *
          (x uStar + x (.inr ⟨k, y⟩)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun y _ ↦ by
        have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hwne : movedSigma ns i₀ j₀ ≠ ⟨k, y⟩ := fun h ↦ hki (sigma_fin_eq_iff.mp h).1.symm
        have hnotadjH : ¬ (joinCliqueUnion s ns).Adj (φ uStar) (φ (.inr ⟨k, y⟩)) := fun hadj ↦ by
          have hfst := (joinCliqueUnion_adj_inr.mp hadj).2
          rw [hfst_wStar, hfst_ne ⟨k, y⟩ hwne] at hfst; exact hkj hfst.symm
        rw [← eH.dist_eq uStar (.inr ⟨k, y⟩), heH, heH,
          dist_joinCliqueUnion hs ns (φ.injective.ne fun h ↦ hwne (Sum.inr.inj h)),
          ite_eq_right_iff.mpr fun h ↦ (hnotadjH h).elim,
          dist_joinCliqueUnion hs ns' (fun h ↦ hwne (Sum.inr.inj h)),
          ite_eq_right_iff.mpr fun h ↦ (hki (joinCliqueUnion_adj_inr.mp h).2.symm).elim,
          sub_self, zero_mul]
    rw [hi_sum, hj_sum, hrest_sum]; ring
  have hquad : x ⬝ᵥ ((H.distSignlessLapMatrix ℝ - H'.distSignlessLapMatrix ℝ) *ᵥ x) =
      4 * (ns i₀ : ℝ) * α ^ 2 - ((ns j₀ : ℝ) - 1) * (α + β) ^ 2 := by
    rw [dotProduct_sub_distSignlessLapMatrix_mulVec,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ uStar)]
    have hother_u : ∑ u ∈ Finset.univ.erase uStar, ∑ v : Fin s ⊕ Σ k : ι, Fin (ns' k),
        ((H.dist u v : ℝ) - (H'.dist u v : ℝ)) * (x u + x v) ^ 2 =
        ∑ u ∈ Finset.univ.erase uStar,
          ((H.dist uStar u : ℝ) - (H'.dist uStar u : ℝ)) * (x uStar + x u) ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hune : u ≠ uStar := (Finset.mem_erase.mp hu).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uStar),
          Finset.sum_eq_zero fun v hv ↦ by
            rw [hdist_nonStar u v hune (Finset.mem_erase.mp hv).1, zero_mul],
          add_zero, H.dist_comm, H'.dist_comm, add_comm (x u) (x uStar)]
    have herase_eq : ∑ u ∈ Finset.univ.erase uStar,
        ((H.dist uStar u : ℝ) - (H'.dist uStar u : ℝ)) * (x uStar + x u) ^ 2 =
        ∑ v : Fin s ⊕ Σ k : ι, Fin (ns' k),
          ((H.dist uStar v : ℝ) - (H'.dist uStar v : ℝ)) * (x uStar + x v) ^ 2 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin s ⊕ Σ k : ι, Fin (ns' k)))
        (fun v ↦ ((H.dist uStar v : ℝ) - (H'.dist uStar v : ℝ)) * (x uStar + x v) ^ 2)
        (Finset.mem_univ uStar)
      have h0 : ((H.dist uStar uStar : ℝ) - (H'.dist uStar uStar : ℝ)) *
          (x uStar + x uStar) ^ 2 = 0 := by simp
      linarith [hsplit, h0]
    rw [hother_u, herase_eq, hsum_uStar]; ring
  let E : ℝ := H'.distSignlessLapSpectralRadius -
    (2 * ((s + ∑ k : ι, ns' k : ℕ) : ℝ) - (s : ℝ) - 2)
  let L : ℝ := (∑ u : Fin s, x (.inl u)) +
    2 * ∑ k ∈ (Finset.univ.erase i₀).erase j₀, ∑ y : Fin (ns' k), x (.inr ⟨k, y⟩)
  have hL_pos : 0 < L :=
    add_pos_of_pos_of_nonneg
      (Finset.sum_pos (fun u _ ↦ hH'.distSignlessLapPerronVec_pos (.inl u))
        ⟨⟨0, hs⟩, Finset.mem_univ _⟩)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        (hH'.distSignlessLapPerronVec_pos _).le))
  have hEα : E * α = L + 2 * ((ns j₀ : ℝ) - 1) * β := by
    have h := perronVec_joinCliqueUnion_inr_eq_of_erase hs ns' i₀
      ⟨ns i₀, by simp [ns', shiftSizes]⟩
    change E * α = _ at h
    rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
    have hj_part : ∑ z : Fin (ns' j₀), x (.inr ⟨j₀, z⟩) = ((ns j₀ : ℝ) - 1) * β := by
      simp_rw [hx_j₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hns'j : ns' j₀ = ns j₀ - 1 := by simp [ns', shiftSizes, hij.symm]
      rw [hns'j, Nat.cast_sub hj1, Nat.cast_one]
    rw [hj_part]; dsimp only [L]; ring
  have hEβ : E * β = L + 2 * ((ns i₀ : ℝ) + 1) * α := by
    have h := perronVec_joinCliqueUnion_inr_eq_of_erase hs ns' j₀ z₀
    change E * β = _ at h
    rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩)]
    have herase_comm : (Finset.univ.erase j₀).erase i₀ = (Finset.univ.erase i₀).erase j₀ := by
      ext k; simp [and_comm]
    have hi_part : ∑ y : Fin (ns' i₀), x (.inr ⟨i₀, y⟩) = ((ns i₀ : ℝ) + 1) * α := by
      simp_rw [hx_i₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hns'i : ns' i₀ = ns i₀ + 1 := by simp [ns', shiftSizes]
      rw [hns'i, Nat.cast_add, Nat.cast_one]
    rw [herase_comm, hi_part]; dsimp only [L]; ring
  have hquad_pos :
      0 < x ⬝ᵥ ((H.distSignlessLapMatrix ℝ - H'.distSignlessLapMatrix ℝ) *ᵥ x) := by
    rw [hquad]
    exact shift_algebraic_pos (by exact_mod_cast hj2) (by exact_mod_cast hle)
      hα_pos hβ_pos hL_pos hEα hEβ
  exact distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hH'.distSignlessLapPerronVec_dotProduct_self hH'.distSignlessLapMatrix_mulVec_perronVec
    hquad_pos

end OneStepShift

/-! ### 2. Extremal Clique-Join Spectral Bounds and Equality Characterizations -/

section ExtremalCliqueJoinBounds

/-- Reindexing the clique index type along an equivalence `e : α ≃ β` yields a graph isomorphism
of `joinCliqueUnion` graphs. -/
def joinCliqueUnionCongr {α β : Type*} (e : α ≃ β) (s : ℕ) (ns : β → ℕ) :
    joinCliqueUnion s (ns ∘ e) ≃g joinCliqueUnion s ns where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin s))
    { toFun := fun w ↦ ⟨e w.1, w.2⟩
      invFun := fun w ↦ ⟨e.symm w.1, Fin.cast (by simp) w.2⟩
      left_inv := fun ⟨i, _⟩ ↦ sigma_fin_eq (e.symm_apply_apply i) rfl
      right_inv := fun ⟨j, _⟩ ↦ sigma_fin_eq (e.apply_symm_apply j) rfl }
  map_rel_iff' := by
    rintro (a₁ | ⟨i₁, x₁⟩) (a₂ | ⟨i₂, x₂⟩)
    · rfl
    · simp [joinCliqueUnion_adj_inl_inr]
    · simp [joinCliqueUnion_adj_inr_inl]
    · simp [joinCliqueUnion_adj_inr, e.injective.eq_iff]

@[simp]
theorem joinCliqueUnionCongr_inl {α β : Type*} (e : α ≃ β) (s : ℕ) (ns : β → ℕ) (u : Fin s) :
    joinCliqueUnionCongr e s ns (.inl u) = .inl u := by rfl

@[simp]
theorem joinCliqueUnionCongr_inr {α β : Type*} (e : α ≃ β) (s : ℕ) (ns : β → ℕ)
    (w : Σ i : α, Fin ((ns ∘ e) i)) :
    joinCliqueUnionCongr e s ns (.inr w) = .inr ⟨e w.1, w.2⟩ := by rfl

private lemma iso_extremalJoinClique_of_rest_eq {c s n p : ℕ} (hc : 1 ≤ c) {ns : Fin c → ℕ}
    (hsum : s + ∑ i : Fin c, ns i = n) (hrest : ∀ i : Fin c, i ≠ ⟨0, hc⟩ → ns i = p) :
    ns ⟨0, hc⟩ = n - s - (c - 1) * p ∧
      Nonempty
        (joinCliqueUnion s ns ≃g extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p) := by
  let i₀ : Fin c := ⟨0, hc⟩
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, ns i = (c - 1) * p := by
    rw [Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hns0 : ns i₀ = n - s - (c - 1) * p := by
    have htot : ns i₀ + (c - 1) * p = ∑ i : Fin c, ns i := by
      rw [← hsum_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    omega
  let eFin : Fin ((c - 1) + 1) ≃ Fin c := finCongr (Nat.sub_add_cancel hc)
  have h0 : (ns ∘ eFin) 0 = n - s - (c - 1) * p := by
    rw [Function.comp_apply, show eFin 0 = i₀ from Fin.ext rfl, hns0]
  have hsucc : ∀ j : Fin (c - 1), (ns ∘ eFin) j.succ = p := fun j ↦
    hrest (eFin j.succ) fun h ↦ by have := congrArg Fin.val h; simp [eFin] at this
  exact ⟨hns0, ⟨(joinCliqueUnionCongr eFin s ns).symm.trans
    (joinCliqueUnionIsoExtremalJoinClique h0 hsucc)⟩⟩

private lemma extremalJoinClique_induction_aux {c s n p : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s)
    (hp : 1 ≤ p) :
    ∀ (M : ℕ) {ns : Fin c → ℕ},
      ∑ i ∈ Finset.univ.erase ⟨0, hc⟩, (ns i - p) = M →
      (∀ i : Fin c, ns i ≤ ns ⟨0, hc⟩) → (∀ i : Fin c, p ≤ ns i) →
      s + ∑ i : Fin c, ns i = n →
      (M = 0 → ns ⟨0, hc⟩ = n - s - (c - 1) * p ∧ (∀ i : Fin c, i ≠ ⟨0, hc⟩ → ns i = p) ∧
          Nonempty (joinCliqueUnion s ns ≃g
            extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p)) ∧
        (0 < M →
          (extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p).distSignlessLapSpectralRadius <
            (joinCliqueUnion s ns).distSignlessLapSpectralRadius) := by
  intro M
  induction M with
  | zero =>
    intro ns hM _hmax hge hsum
    refine ⟨fun _ ↦ ?_, fun hlt ↦ (Nat.lt_irrefl 0 hlt).elim⟩
    have hrest : ∀ i : Fin c, i ≠ ⟨0, hc⟩ → ns i = p := fun i hi ↦ by
      have h0 := Finset.sum_eq_zero_iff.mp hM i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have := hge i; omega
    obtain ⟨hns0, hiso⟩ := iso_extremalJoinClique_of_rest_eq hc hsum hrest
    exact ⟨hns0, hrest, hiso⟩
  | succ m ih =>
    intro ns hM hmax hge hsum
    refine ⟨fun h0 ↦ (Nat.succ_ne_zero m h0).elim, fun _ ↦ ?_⟩
    obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [hM]; exact Nat.succ_ne_zero m)
    have hij : (⟨0, hc⟩ : Fin c) ≠ j₀ := (Finset.mem_erase.mp hj₀_mem).1.symm
    let ns' := shiftSizes ns ⟨0, hc⟩ j₀
    have hlt_step := distSignlessLapSpectralRadius_joinCliqueUnion_shift_lt hs hij
      (by omega) (hmax j₀)
    have hM' : ∑ i ∈ Finset.univ.erase ⟨0, hc⟩, (ns' i - p) = m := by
      rw [← Finset.add_sum_erase _ _ hj₀_mem] at hM ⊢
      have hrest_eq : ∑ i ∈ (Finset.univ.erase ⟨0, hc⟩).erase j₀, (ns' i - p) =
          ∑ i ∈ (Finset.univ.erase ⟨0, hc⟩).erase j₀, (ns i - p) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hkj : k ≠ j₀ := (Finset.mem_erase.mp hk).1
          have hki : k ≠ ⟨0, hc⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [ns', shiftSizes, hki, hkj]
      have hj_eq : ns' j₀ - p = (ns j₀ - p) - 1 := by
        simp only [ns', shiftSizes, hij.symm, ↓reduceIte]; omega
      rw [hrest_eq, hj_eq]; omega
    have hmax' : ∀ i : Fin c, ns' i ≤ ns' ⟨0, hc⟩ := fun i ↦ by
      have hi0 : ns' ⟨0, hc⟩ = ns ⟨0, hc⟩ + 1 := by simp [ns', shiftSizes]
      rw [hi0]; dsimp only [ns', shiftSizes]
      split_ifs <;> [omega; (have := hmax j₀; omega); exact (hmax i).trans (Nat.le_succ _)]
    have hge' : ∀ i : Fin c, p ≤ ns' i := fun i ↦ by
      dsimp only [ns', shiftSizes]
      split_ifs <;> [exact (hge ⟨0, hc⟩).trans (Nat.le_succ _); omega; exact hge i]
    have hsum' : s + ∑ i : Fin c, ns' i = n := by rw [sum_shiftSizes ns hij (by omega), hsum]
    have hih := ih hM' hmax' hge' hsum'
    have hle_ih :
        (extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p).distSignlessLapSpectralRadius ≤
          (joinCliqueUnion s ns').distSignlessLapSpectralRadius := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨_, _, ⟨e⟩⟩ := hih.1 rfl; exact e.symm.distSignlessLapSpectralRadius_eq.le
      · exact (hih.2 hm_pos).le
    exact hle_ih.trans_lt hlt_step

/-- Among clique joins `joinCliqueUnion s ns` of order `n` with `c ≥ 1` cliques of sizes
`ns 0 ≥ ns 1 ≥ ⋯ ≥ ns (c - 1) ≥ p ≥ 1`, `extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p`
minimizes the distance signless Laplacian spectral radius. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion
    {c s n p : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (hp : 1 ≤ p) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, p ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p).distSignlessLapSpectralRadius ≤
      (joinCliqueUnion s ns).distSignlessLapSpectralRadius := by
  let M := ∑ i ∈ Finset.univ.erase ⟨0, hc⟩, (ns i - p)
  have h := extremalJoinClique_induction_aux hc hs hp M rfl
    (fun i ↦ hanti (Nat.zero_le i.1)) hge hsum
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · obtain ⟨_, _, ⟨e⟩⟩ := h.1 h0; exact e.symm.distSignlessLapSpectralRadius_eq.le
  · exact (h.2 hpos).le

/-- Tuple-equality characterization of equality in
`distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion`: equality holds if and only
if `ns ⟨0, hc⟩ = n - s - (c - 1) * p` and `ns i = p` for all `i ≠ ⟨0, hc⟩`. -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff_eq
    {c s n p : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (hp : 1 ≤ p) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, p ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (joinCliqueUnion s ns).distSignlessLapSpectralRadius =
        (extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p).distSignlessLapSpectralRadius ↔
      ns ⟨0, hc⟩ = n - s - (c - 1) * p ∧ ∀ i : Fin c, i ≠ ⟨0, hc⟩ → ns i = p := by
  let M := ∑ i ∈ Finset.univ.erase ⟨0, hc⟩, (ns i - p)
  have h := extremalJoinClique_induction_aux hc hs hp M rfl
    (fun i ↦ hanti (Nat.zero_le i.1)) hge hsum
  refine ⟨fun heq ↦ ?_, fun ⟨_, hrest⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos M with h0 | hpos
    · exact ⟨(h.1 h0).1, (h.1 h0).2.1⟩
    · linarith [h.2 hpos]
  · obtain ⟨_, ⟨e⟩⟩ := iso_extremalJoinClique_of_rest_eq hc hsum hrest
    exact e.distSignlessLapSpectralRadius_eq

/-- Graph-isomorphism characterization of equality in
`distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion`. -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff
    {c s n p : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (hp : 1 ≤ p) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, p ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (joinCliqueUnion s ns).distSignlessLapSpectralRadius =
        (extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p).distSignlessLapSpectralRadius ↔
      Nonempty
        (joinCliqueUnion s ns ≃g extremalJoinClique s (n - s - (c - 1) * p) (c - 1) p) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.distSignlessLapSpectralRadius_eq⟩
  have hrest := (distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff_eq
    hc hs hp hanti hge hsum).mp heq
  exact (iso_extremalJoinClique_of_rest_eq hc hsum hrest.2).2

/-- Among clique joins `joinCliqueUnion s ns` of order `n` with `c ≥ 1` nonempty cliques
(`ns 0 ≥ ns 1 ≥ ⋯ ≥ ns (c - 1) ≥ 1`), `extremalJoinClique s (n - s - (c - 1)) (c - 1) 1` minimizes
the distance signless Laplacian spectral radius. -/
theorem distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion
    {c s n : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, 1 ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (extremalJoinClique s (n - s - (c - 1)) (c - 1) 1).distSignlessLapSpectralRadius ≤
      (joinCliqueUnion s ns).distSignlessLapSpectralRadius := by
  rw [show n - s - (c - 1) = n - s - (c - 1) * 1 by rw [mul_one]]
  exact distSignlessLapSpectralRadius_extremalJoinClique_le_joinCliqueUnion
    hc hs (le_refl 1) hanti hge hsum

/-- Graph-isomorphism characterization of equality in
`distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion`. -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_one_iff
    {c s n : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, 1 ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (joinCliqueUnion s ns).distSignlessLapSpectralRadius =
        (extremalJoinClique s (n - s - (c - 1)) (c - 1) 1).distSignlessLapSpectralRadius ↔
      Nonempty (joinCliqueUnion s ns ≃g extremalJoinClique s (n - s - (c - 1)) (c - 1) 1) := by
  rw [show n - s - (c - 1) = n - s - (c - 1) * 1 by rw [mul_one]]
  exact distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff
    hc hs (le_refl 1) hanti hge hsum

/-- Tuple-equality characterization of equality in
`distSignlessLapSpectralRadius_extremalJoinClique_one_le_joinCliqueUnion`. -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_one_iff_eq
    {c s n : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) {ns : Fin c → ℕ}
    (hanti : Antitone ns) (hge : ∀ i : Fin c, 1 ≤ ns i) (hsum : s + ∑ i : Fin c, ns i = n) :
    (joinCliqueUnion s ns).distSignlessLapSpectralRadius =
        (extremalJoinClique s (n - s - (c - 1)) (c - 1) 1).distSignlessLapSpectralRadius ↔
      ns ⟨0, hc⟩ = n - s - (c - 1) ∧ ∀ i : Fin c, i ≠ ⟨0, hc⟩ → ns i = 1 := by
  rw [show n - s - (c - 1) = n - s - (c - 1) * 1 by rw [mul_one]]
  exact distSignlessLapSpectralRadius_joinCliqueUnion_eq_extremalJoinClique_iff_eq
    hc hs (le_refl 1) hanti hge hsum

end ExtremalCliqueJoinBounds

/-! ### 3. Equitable Quotient Matrices and Characteristic Polynomials -/

section EquitableQuotients

/-- The `3 × 3` equitable quotient matrix of the distance signless Laplacian of
`extremalJoinClique s a b p` with respect to the partition into `Fin s`, `Fin a`, and
`Σ _ : Fin b, Fin p`. -/
def extremalQuotientMatrix (s a b p : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let n : ℝ := (s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)
  Matrix.of
    ![![n + (s : ℝ) - 2, (a : ℝ), (b : ℝ) * (p : ℝ)],
      ![(s : ℝ), 2 * n - (s : ℝ) - 2, 2 * (b : ℝ) * (p : ℝ)],
      ![(s : ℝ), 2 * (a : ℝ), 2 * n - (s : ℝ) + 2 * ((b : ℝ) - 1) * (p : ℝ) - 2]]

theorem extremalQuotientMatrix_def (s a b p : ℕ) :
    extremalQuotientMatrix s a b p =
      let n : ℝ := (s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)
      Matrix.of
        ![![n + (s : ℝ) - 2, (a : ℝ), (b : ℝ) * (p : ℝ)],
          ![(s : ℝ), 2 * n - (s : ℝ) - 2, 2 * (b : ℝ) * (p : ℝ)],
          ![(s : ℝ), 2 * (a : ℝ), 2 * n - (s : ℝ) + 2 * ((b : ℝ) - 1) * (p : ℝ) - 2]] := by rfl

@[simp]
theorem extremalQuotientMatrix_apply (s a b p : ℕ) (i j : Fin 3) :
    extremalQuotientMatrix s a b p i j =
      let n : ℝ := (s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)
      ![![n + (s : ℝ) - 2, (a : ℝ), (b : ℝ) * (p : ℝ)],
        ![(s : ℝ), 2 * n - (s : ℝ) - 2, 2 * (b : ℝ) * (p : ℝ)],
        ![(s : ℝ), 2 * (a : ℝ), 2 * n - (s : ℝ) + 2 * ((b : ℝ) - 1) * (p : ℝ) - 2]] i j := by
  rfl

/-- Three-block partition map sending `Fin s` to `0`, `Fin a` to `1`, and `Σ _ : Fin b, Fin p` to
`2` in `extremalJoinClique s a b p`. -/
def extremalBlockMap {s a b p : ℕ} : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem extremalBlockMap_def {s a b p : ℕ} :
    extremalBlockMap (s := s) (a := a) (b := b) (p := p) = fun
      | .inl _ => 0
      | .inr (.inl _) => 1
      | .inr (.inr _) => 2 := by rfl

@[simp]
theorem extremalBlockMap_inl {s a b p : ℕ} (u : Fin s) :
    extremalBlockMap (a := a) (b := b) (p := p) (.inl u) = 0 := by rfl

@[simp]
theorem extremalBlockMap_inr_inl {s a b p : ℕ} (u : Fin a) :
    extremalBlockMap (s := s) (b := b) (p := p) (.inr (.inl u)) = 1 := by rfl

@[simp]
theorem extremalBlockMap_inr_inr {s a b p : ℕ} (u : Σ _ : Fin b, Fin p) :
    extremalBlockMap (s := s) (a := a) (.inr (.inr u)) = 2 := by rfl

/-- When `1 ≤ s`, `1 ≤ a`, `1 ≤ b`, and `1 ≤ p`, `extremalBlockMap` is surjective onto `Fin 3`. -/
theorem surjective_extremalBlockMap {s a b p : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 1 ≤ p) :
    Function.Surjective (extremalBlockMap (s := s) (a := a) (b := b) (p := p)) := by
  intro k; fin_cases k
  · exact ⟨.inl ⟨0, hs⟩, by simp⟩
  · exact ⟨.inr (.inl ⟨0, ha⟩), by simp⟩
  · exact ⟨.inr (.inr ⟨⟨0, hb⟩, ⟨0, hp⟩⟩), by simp⟩

private lemma sum_filter_eq_sum_map {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (emb : α ↪ β) (π : β → γ) (c : γ) (hiff : ∀ x, π x = c ↔ ∃ a, emb a = x) (f : β → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ π x = c), f x = ∑ a : α, f (emb a) := by
  have h : Finset.univ.filter (fun x ↦ π x = c) = Finset.univ.map emb := by ext x; simp [hiff]
  rw [h, Finset.sum_map]

private lemma sum_filter_extremalBlockMap_zero {s a b p : ℕ}
    (f : (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 0), f j = ∑ v : Fin s, f (.inl v) :=
  sum_filter_eq_sum_map ⟨Sum.inl, Sum.inl_injective⟩ _ 0
    (by rintro (v | (v | v)) <;> simp) f

private lemma sum_filter_extremalBlockMap_one {s a b p : ℕ}
    (f : (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 1), f j =
      ∑ v : Fin a, f (.inr (.inl v)) :=
  sum_filter_eq_sum_map ⟨fun v ↦ .inr (.inl v), Sum.inr_injective.comp Sum.inl_injective⟩ _ 1
    (by rintro (v | (v | v)) <;> simp) f

private lemma sum_filter_extremalBlockMap_two {s a b p : ℕ}
    (f : (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 2), f j =
      ∑ v : (Σ _ : Fin b, Fin p), f (.inr (.inr v)) :=
  sum_filter_eq_sum_map ⟨fun v ↦ .inr (.inr v), Sum.inr_injective.comp Sum.inr_injective⟩ _ 2
    (by rintro (v | (v | v)) <;> simp) f

private lemma diam_le_two_extremalJoinClique {s : ℕ} (hs : 1 ≤ s) (a b p : ℕ)
    (u v : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) :
    (extremalJoinClique s a b p).dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [dist_extremalJoinClique hs a b p huv]; split_ifs <;> omega

private lemma distSignlessLapMatrix_eq_one_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.distSignlessLapMatrix ℝ u v = 1 := by
  rw [distSignlessLapMatrix_apply_ne _ _ (G.ne_of_adj h), dist_eq_one_iff_adj.mpr h, Nat.cast_one]

private lemma distSignlessLapMatrix_extremalJoinClique_eq_two {s a b p : ℕ} (hs : 1 ≤ s)
    {u v : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)} (hne : u ≠ v)
    (hna : ¬ (extremalJoinClique s a b p).Adj u v) :
    (extremalJoinClique s a b p).distSignlessLapMatrix ℝ u v = 2 := by
  rw [distSignlessLapMatrix_apply_ne _ _ hne, dist_extremalJoinClique hs a b p hne,
    ite_eq_right_iff.mpr fun h ↦ (hna h).elim, Nat.cast_ofNat]

/-- For `1 ≤ s`, `extremalBlockMap` is an equitable partition of the distance signless Laplacian
matrix of `extremalJoinClique s a b p` with quotient matrix `extremalQuotientMatrix s a b p`. -/
theorem isEquitablePartition_extremalJoinClique {s a b p : ℕ} (hs : 1 ≤ s) :
    Matrix.IsEquitablePartition (extremalBlockMap (s := s) (a := a) (b := b) (p := p))
      (extremalQuotientMatrix s a b p)
      ((extremalJoinClique s a b p).distSignlessLapMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  let G := extremalJoinClique s a b p
  have hconn := connected_extremalJoinClique hs a b p
  have hdiam := diam_le_two_extremalJoinClique hs a b p
  intro i k
  rcases i with u | (u | ⟨idx, y⟩)
  · have htr : (G.transmission (.inl u) : ℝ) =
        ((s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)) - 1 := by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hconn hdiam,
        card_extremalJoinClique_verts, degree_extremalJoinClique_inl]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    fin_cases k
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 0), _ =
        extremalQuotientMatrix s a b p 0 0
      rw [sum_filter_extremalBlockMap_zero, sum_diag_offdiag u _ _ 1
        (by rw [distSignlessLapMatrix_apply_eq, htr])
        fun v hvne ↦
          distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inl.mpr hvne.symm)]
      rw [Fintype.card_fin, Nat.cast_sub hs, Nat.cast_one]; simp; ring
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 1), _ =
        extremalQuotientMatrix s a b p 0 1
      rw [sum_filter_extremalBlockMap_one, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inl_inr u (.inl v))]
      simp
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 2), _ =
        extremalQuotientMatrix s a b p 0 2
      rw [sum_filter_extremalBlockMap_two, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inl_inr u (.inr v))]
      simp [Fintype.card_sigma]
  · have ha : 1 ≤ a := by have := u.isLt; omega
    have htr : (G.transmission (.inr (.inl u)) : ℝ) =
        2 * ((s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)) - (s : ℝ) - (a : ℝ) - 1 := by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hconn hdiam,
        card_extremalJoinClique_verts, degree_extremalJoinClique_inr_inl]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    fin_cases k
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 0), _ =
        extremalQuotientMatrix s a b p 1 0
      rw [sum_filter_extremalBlockMap_zero, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inr_inl (.inl u) v)]
      simp
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 1), _ =
        extremalQuotientMatrix s a b p 1 1
      rw [sum_filter_extremalBlockMap_one, sum_diag_offdiag u _ _ 1
        (by rw [distSignlessLapMatrix_apply_eq, htr]) fun v hvne ↦
          distSignlessLapMatrix_eq_one_of_adj
            (extremalJoinClique_adj_inr_inl_inr_inl.mpr hvne.symm)]
      rw [Fintype.card_fin, Nat.cast_sub ha, Nat.cast_one]; simp; ring
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 2), _ =
        extremalQuotientMatrix s a b p 1 2
      rw [sum_filter_extremalBlockMap_two, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_extremalJoinClique_eq_two hs (by simp)
          (not_extremalJoinClique_adj_inr_inl_inr_inr u v)]
      simp [Fintype.card_sigma]; ring
  · have hb : 1 ≤ b := by have := idx.isLt; omega
    have hp : 1 ≤ p := by have := y.isLt; omega
    have hbp : p ≤ b * p := Nat.le_mul_of_pos_left p (by omega)
    have htr : (G.transmission (.inr (.inr ⟨idx, y⟩)) : ℝ) =
        2 * ((s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)) - (s : ℝ) - (p : ℝ) - 1 := by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hconn hdiam,
        card_extremalJoinClique_verts, degree_extremalJoinClique_inr_inr]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    fin_cases k
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 0), _ =
        extremalQuotientMatrix s a b p 2 0
      rw [sum_filter_extremalBlockMap_zero, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inr_inl (.inr ⟨idx, y⟩) v)]
      simp
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 1), _ =
        extremalQuotientMatrix s a b p 2 1
      rw [sum_filter_extremalBlockMap_one, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_extremalJoinClique_eq_two hs (by simp)
          (not_extremalJoinClique_adj_inr_inr_inr_inl ⟨idx, y⟩ v)]
      simp; ring
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ extremalBlockMap j = 2), _ =
        extremalQuotientMatrix s a b p 2 2
      rw [sum_filter_extremalBlockMap_two, Fintype.sum_sigma, sum_diag_offdiag idx _
        ((2 * ((s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)) - (s : ℝ) - (p : ℝ) - 1) + ((p : ℝ) - 1))
        ((p : ℝ) * 2)
        (by
          rw [sum_diag_offdiag y
            (fun z ↦ G.distSignlessLapMatrix ℝ (.inr (.inr ⟨idx, y⟩)) (.inr (.inr ⟨idx, z⟩)))
            _ 1 (by rw [distSignlessLapMatrix_apply_eq, htr]) fun z hzne ↦
              distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inr_inr_inr_inr.mpr
                ⟨fun h ↦ hzne (Fin.ext (sigma_fin_eq_iff.mp h).2.symm), rfl⟩)]
          rw [Fintype.card_fin, Nat.cast_sub hp, Nat.cast_one, mul_one])
        fun idx' hidx_ne ↦ by
          rw [Finset.sum_congr rfl fun z _ ↦ distSignlessLapMatrix_extremalJoinClique_eq_two hs
            (fun h ↦ hidx_ne (sigma_fin_eq_iff.mp (Sum.inr.inj (Sum.inr.inj h))).1.symm)
            (fun h ↦ hidx_ne (extremalJoinClique_adj_inr_inr_inr_inr.mp h).2.symm)]
          simp]
      rw [Fintype.card_fin, Nat.cast_sub hb, Nat.cast_one]; simp; ring

/-- For `1 ≤ s`, `1 ≤ a`, `1 ≤ b`, and `1 ≤ p`, the distance signless Laplacian spectral radius of
`extremalJoinClique s a b p` is the greatest real root of
`(extremalQuotientMatrix s a b p).charpoly`. -/
theorem isGreatest_isRoot_charpoly_extremalQuotientMatrix {s a b p : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    IsGreatest {μ : ℝ | (extremalQuotientMatrix s a b p).charpoly.IsRoot μ}
      (extremalJoinClique s a b p).distSignlessLapSpectralRadius := by
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) := ⟨.inl ⟨0, hs⟩⟩
  let G := extremalJoinClique s a b p
  rw [G.distSignlessLapSpectralRadius_eq_maxEigenvalue]
  exact (isEquitablePartition_extremalJoinClique hs).isGreatest_isRoot_charpoly_maxEigenvalue
    (surjective_extremalBlockMap hs ha hb hp) (G.isHermitian_distSignlessLapMatrix ℝ)
    G.distSignlessLapMatrix_nonneg

/-- For `1 ≤ s`, `1 ≤ a`, `1 ≤ b`, and `1 ≤ p`, the distance signless Laplacian spectral radius of
`extremalJoinClique s a b p` is a root of `(extremalQuotientMatrix s a b p).charpoly`. -/
theorem eval_charpoly_extremalQuotientMatrix_spectralRadius {s a b p : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 1 ≤ p) :
    ((extremalQuotientMatrix s a b p).charpoly).eval
        (extremalJoinClique s a b p).distSignlessLapSpectralRadius = 0 :=
  (isGreatest_isRoot_charpoly_extremalQuotientMatrix hs ha hb hp).1

/-- Explicit evaluation of `(extremalQuotientMatrix s a b p).charpoly` at `x : ℝ`. -/
theorem eval_charpoly_extremalQuotientMatrix (s a b p : ℕ) (x : ℝ) :
    ((extremalQuotientMatrix s a b p).charpoly).eval x =
      let n : ℝ := (s : ℝ) + (a : ℝ) + (b : ℝ) * (p : ℝ)
      (x - (n + (s : ℝ) - 2)) *
          ((x - (2 * n - (s : ℝ) - 2)) *
              (x - (2 * n - (s : ℝ) + 2 * ((b : ℝ) - 1) * (p : ℝ) - 2)) -
            4 * (a : ℝ) * (b : ℝ) * (p : ℝ)) -
        (a : ℝ) * ((s : ℝ) * (x - (2 * n - (s : ℝ) + 2 * ((b : ℝ) - 1) * (p : ℝ) - 2)) +
          2 * (b : ℝ) * (p : ℝ) * (s : ℝ)) -
        (b : ℝ) * (p : ℝ) *
          (2 * (a : ℝ) * (s : ℝ) + (s : ℝ) * (x - (2 * n - (s : ℝ) - 2))) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]; simp; ring

/-- The `2 × 2` equitable quotient matrix of the distance signless Laplacian of the complete split
graph `extremalJoinClique s 1 b 1` (`c = b + 1`) with respect to `{Fin s, complement}`. -/
def splitQuotientMatrix (s c : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(s : ℝ) + (c : ℝ) + (s : ℝ) - 2, (c : ℝ)],
      ![(s : ℝ), 2 * ((s : ℝ) + (c : ℝ)) - (s : ℝ) + 2 * (c : ℝ) - 4]]

theorem splitQuotientMatrix_def (s c : ℕ) :
    splitQuotientMatrix s c =
      Matrix.of
        ![![(s : ℝ) + (c : ℝ) + (s : ℝ) - 2, (c : ℝ)],
          ![(s : ℝ), 2 * ((s : ℝ) + (c : ℝ)) - (s : ℝ) + 2 * (c : ℝ) - 4]] := by rfl

@[simp]
theorem splitQuotientMatrix_apply (s c : ℕ) (i j : Fin 2) :
    splitQuotientMatrix s c i j =
      ![![(s : ℝ) + (c : ℝ) + (s : ℝ) - 2, (c : ℝ)],
        ![(s : ℝ), 2 * ((s : ℝ) + (c : ℝ)) - (s : ℝ) + 2 * (c : ℝ) - 4]] i j := by rfl

/-- Two-block partition map sending `Fin s` to `0` and `Fin a ⊕ Σ _ : Fin b, Fin p` to `1`. -/
def splitBlockMap {s a b p : ℕ} : Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p) → Fin 2
  | .inl _ => 0
  | .inr _ => 1

theorem splitBlockMap_def {s a b p : ℕ} :
    splitBlockMap (s := s) (a := a) (b := b) (p := p) = fun
      | .inl _ => 0
      | .inr _ => 1 := by rfl

@[simp]
theorem splitBlockMap_inl {s a b p : ℕ} (u : Fin s) :
    splitBlockMap (a := a) (b := b) (p := p) (.inl u) = 0 := by rfl

@[simp]
theorem splitBlockMap_inr {s a b p : ℕ} (w : Fin a ⊕ Σ _ : Fin b, Fin p) :
    splitBlockMap (s := s) (.inr w) = 1 := by rfl

/-- When `1 ≤ s` and `1 ≤ a`, `splitBlockMap` is surjective onto `Fin 2`. -/
theorem surjective_splitBlockMap {s a b p : ℕ} (hs : 1 ≤ s) (ha : 1 ≤ a) :
    Function.Surjective (splitBlockMap (s := s) (a := a) (b := b) (p := p)) := by
  intro k; fin_cases k
  · exact ⟨.inl ⟨0, hs⟩, by simp⟩
  · exact ⟨.inr (.inl ⟨0, ha⟩), by simp⟩

private lemma sum_filter_splitBlockMap_zero {s a b p : ℕ}
    (f : (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 0), f j = ∑ v : Fin s, f (.inl v) :=
  sum_filter_eq_sum_map ⟨Sum.inl, Sum.inl_injective⟩ _ 0 (by rintro (v | v) <;> simp) f

private lemma sum_filter_splitBlockMap_one {s a b p : ℕ}
    (f : (Fin s ⊕ (Fin a ⊕ Σ _ : Fin b, Fin p)) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 1), f j =
      ∑ w : (Fin a ⊕ Σ _ : Fin b, Fin p), f (.inr w) :=
  sum_filter_eq_sum_map ⟨Sum.inr, Sum.inr_injective⟩ _ 1 (by rintro (v | v) <;> simp) f

/-- For `1 ≤ s`, `splitBlockMap` is an equitable partition of the distance signless Laplacian
matrix of `extremalJoinClique s 1 b 1` with `2 × 2` quotient matrix
`splitQuotientMatrix s (b + 1)`. -/
theorem isEquitablePartition_extremalJoinClique_one_one {s b : ℕ} (hs : 1 ≤ s) :
    Matrix.IsEquitablePartition (splitBlockMap (s := s) (a := 1) (b := b) (p := 1))
      (splitQuotientMatrix s (b + 1))
      ((extremalJoinClique s 1 b 1).distSignlessLapMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  let G := extremalJoinClique s 1 b 1
  have hconn := connected_extremalJoinClique hs 1 b 1
  have hdiam := diam_le_two_extremalJoinClique hs 1 b 1
  have hcard_inr : Fintype.card (Fin 1 ⊕ Σ _ : Fin b, Fin 1) = b + 1 := by
    simp [Fintype.card_sum, Fintype.card_sigma, add_comm]
  intro i k
  rcases i with u | w
  · have htr : (G.transmission (.inl u) : ℝ) = (s : ℝ) + (b : ℝ) := by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hconn hdiam,
        card_extremalJoinClique_verts, degree_extremalJoinClique_inl]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    fin_cases k
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 0), _ =
        splitQuotientMatrix s (b + 1) 0 0
      rw [sum_filter_splitBlockMap_zero, sum_diag_offdiag u _ _ 1
        (by rw [distSignlessLapMatrix_apply_eq, htr])
        fun v hvne ↦
          distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inl.mpr hvne.symm)]
      rw [Fintype.card_fin, Nat.cast_sub hs, Nat.cast_one]; simp; ring
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 1), _ =
        splitQuotientMatrix s (b + 1) 0 1
      rw [sum_filter_splitBlockMap_one, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inl_inr u v)]
      simp [hcard_inr]
  · have hdeg : G.degree (.inr w) = s := by
      rcases w with x | x <;> [rw [degree_extremalJoinClique_inr_inl];
        rw [degree_extremalJoinClique_inr_inr]] <;> omega
    have htr : (G.transmission (.inr w) : ℝ) = (s : ℝ) + 2 * (b : ℝ) := by
      rw [transmission_eq_two_mul_sub_degree_of_dist_le_two hconn hdiam,
        card_extremalJoinClique_verts, hdeg]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    fin_cases k
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 0), _ =
        splitQuotientMatrix s (b + 1) 1 0
      rw [sum_filter_splitBlockMap_zero, Finset.sum_congr rfl fun v _ ↦
        distSignlessLapMatrix_eq_one_of_adj (extremalJoinClique_adj_inr_inl w v)]
      simp
    · change ∑ j ∈ Finset.univ.filter (fun j ↦ splitBlockMap j = 1), _ =
        splitQuotientMatrix s (b + 1) 1 1
      rw [sum_filter_splitBlockMap_one, sum_diag_offdiag w _ _ 2
        (by rw [distSignlessLapMatrix_apply_eq, htr]) fun w' hwne ↦ by
          refine distSignlessLapMatrix_extremalJoinClique_eq_two hs
            (fun h ↦ hwne (Sum.inr.inj h).symm) ?_
          rcases w with x | ⟨idx, y⟩ <;> rcases w' with x' | ⟨idx', y'⟩
          · exact False.elim (hwne (congrArg Sum.inl (Subsingleton.elim x' x)))
          · exact not_extremalJoinClique_adj_inr_inl_inr_inr x ⟨idx', y'⟩
          · exact not_extremalJoinClique_adj_inr_inr_inr_inl ⟨idx, y⟩ x'
          · rw [extremalJoinClique_adj_inr_inr_inr_inr]
            rintro ⟨_, hidx⟩; subst hidx
            exact hwne (congrArg Sum.inr (sigma_fin_eq rfl (congrArg Fin.val
              (Subsingleton.elim y' y))))]
      rw [hcard_inr, Nat.add_sub_cancel]; simp; ring

/-- For `1 ≤ s`, the distance signless Laplacian spectral radius of `extremalJoinClique s 1 b 1`
is the greatest real root of `(splitQuotientMatrix s (b + 1)).charpoly`. -/
theorem isGreatest_isRoot_charpoly_splitQuotientMatrix {s b : ℕ} (hs : 1 ≤ s) :
    IsGreatest {μ : ℝ | (splitQuotientMatrix s (b + 1)).charpoly.IsRoot μ}
      (extremalJoinClique s 1 b 1).distSignlessLapSpectralRadius := by
  have : Nonempty (Fin s ⊕ (Fin 1 ⊕ Σ _ : Fin b, Fin 1)) := ⟨.inl ⟨0, hs⟩⟩
  let G := extremalJoinClique s 1 b 1
  rw [G.distSignlessLapSpectralRadius_eq_maxEigenvalue]
  exact
    (isEquitablePartition_extremalJoinClique_one_one hs).isGreatest_isRoot_charpoly_maxEigenvalue
      (surjective_splitBlockMap hs (le_refl 1)) (G.isHermitian_distSignlessLapMatrix ℝ)
      G.distSignlessLapMatrix_nonneg

/-- For `1 ≤ s`, the distance signless Laplacian spectral radius of `extremalJoinClique s 1 b 1`
is a root of `(splitQuotientMatrix s (b + 1)).charpoly`. -/
theorem eval_charpoly_splitQuotientMatrix_spectralRadius {s b : ℕ} (hs : 1 ≤ s) :
    ((splitQuotientMatrix s (b + 1)).charpoly).eval
        (extremalJoinClique s 1 b 1).distSignlessLapSpectralRadius = 0 :=
  (isGreatest_isRoot_charpoly_splitQuotientMatrix hs).1

/-- Explicit evaluation of `(splitQuotientMatrix s c).charpoly` at `x : ℝ`. -/
theorem eval_charpoly_splitQuotientMatrix (s c : ℕ) (x : ℝ) :
    ((splitQuotientMatrix s c).charpoly).eval x =
      (x - (2 * (s : ℝ) + (c : ℝ) - 2)) * (x - ((s : ℝ) + 4 * (c : ℝ) - 4)) -
        (s : ℝ) * (c : ℝ) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two]; simp; ring

end EquitableQuotients

end Papers.arxiv_2504_07501
