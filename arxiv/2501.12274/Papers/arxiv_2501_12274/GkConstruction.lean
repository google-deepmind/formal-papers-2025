module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BoseChowlaExtra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2501_12274.RecoveryComplete

import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# General-`k` Recovery-Complete Construction and Binary-Field Existence

Formalizes Construction 1, Theorem 2, and the
repaired Lemma 4 over binary extension fields `GaloisField 2 (t * k)` from Section 4.1 of
Boruchovsky et al., "Making It to First: The Random Access Problem in DNA Storage"
(`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_12274.PairIdx`,
  `Papers.arxiv_2501_12274.gkColEquiv`,
  `Papers.arxiv_2501_12274.gkRepMatrix`,
  `Papers.arxiv_2501_12274.gkMatrix`: Construction 1 for `G_k(x)` and
  `G_k(x, y)`.
* `Papers.arxiv_2501_12274.rank_gkRepMatrix_of_pos`,
  `Papers.arxiv_2501_12274.isRecoveryComplete_gkRepMatrix`: full row rank for `y ≥ 1` and
  recovery completeness from signed-sum avoidance modulo `q - 1`.
* `Papers.arxiv_2501_12274.exists_boseChowla_two_pow`,
  `Papers.arxiv_2501_12274.exists_gkRepMatrix_isRecoveryComplete`,
  `Papers.arxiv_2501_12274.exists_gkRepMatrix_isRecoveryComplete_clog`: Theorem 2 and the
  repaired existence theorem (Lemma 4) over `GaloisField 2 (t * k)`.
-/

public section

namespace Papers.arxiv_2501_12274

open Finset

/-! ### Construction 1: General-`k` recovery-complete matrices `G_k(x)` and `G_k(x, y)` -/

/-- Ordered vertex-pair index `{p : Fin k × Fin k // p.1 < p.2}` labeling edge blocks `E_{i,j}`
of `G_k(x, y)`. -/
abbrev PairIdx (k : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2}

namespace PairIdx

/-- Constructs the ordered `PairIdx k` from any two distinct vertex indices `i ≠ j`. -/
def pair {k : ℕ} (i j : Fin k) (hij : i ≠ j) : PairIdx k :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

theorem pair_def {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    pair i j hij = if h : i < j then ⟨(i, j), h⟩
      else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩ := by rfl

theorem pair_of_lt {k : ℕ} {i j : Fin k} (hij : i < j) (hne : i ≠ j := hij.ne) :
    pair i j hne = ⟨(i, j), hij⟩ := by rw [pair_def, dite_eq_left hij]

theorem pair_of_gt {k : ℕ} {i j : Fin k} (hji : j < i) (hne : i ≠ j := hji.ne') :
    pair i j hne = ⟨(j, i), hji⟩ := by rw [pair_def, dite_eq_right (not_lt_of_gt hji)]

theorem pair_comm {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    pair i j hij = pair j i hij.symm := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [pair_of_lt h, pair_of_gt h]
  · rw [pair_of_gt h, pair_of_lt h]

@[simp]
theorem pair_fst_snd {k : ℕ} (p : PairIdx k) :
    pair p.1.1 p.1.2 p.2.ne = p := by rw [pair_of_lt p.2]

theorem pair_eq_iff {k : ℕ} {i j : Fin k} (hij : i ≠ j) (p : PairIdx k) :
    pair i j hij = p ↔ (p.1.1 = i ∧ p.1.2 = j) ∨ (p.1.1 = j ∧ p.1.2 = i) := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [pair_of_lt h, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.symm, h2.symm⟩
    · exfalso
      have hp : p.1.1 < p.1.2 := p.2
      rw [h1, h2] at hp
      exact lt_asymm h hp
  · rw [pair_of_gt h, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exfalso
      have hp : p.1.1 < p.1.2 := p.2
      rw [h1, h2] at hp
      exact lt_asymm h hp
    · exact ⟨h1.symm, h2.symm⟩

theorem pair_eq_pair_iff {k : ℕ} {i₁ j₁ i₂ j₂ : Fin k} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    pair i₁ j₁ h₁ = pair i₂ j₂ h₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  rw [pair_eq_iff h₁]
  rcases lt_or_gt_of_ne h₂ with h | h
  · rw [pair_of_lt h]
    tauto
  · rw [pair_of_gt h]
    tauto

theorem fst_mem_pair {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (pair i j hij).1.1 = i ∨ (pair i j hij).1.2 = i := by
  rcases lt_or_gt_of_ne hij with h | h
  · left; simp [pair_of_lt h]
  · right; simp [pair_of_gt h]

theorem snd_mem_pair {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    (pair i j hij).1.1 = j ∨ (pair i j hij).1.2 = j := by
  rw [pair_comm hij]
  exact fst_mem_pair hij.symm

end PairIdx

private def pairIdxSigmaEquiv (k : ℕ) : PairIdx k ≃ Σ j : Fin k, Fin j.1 where
  toFun p := ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩
  invFun s := ⟨(⟨s.2.1, lt_trans s.2.2 s.1.2⟩, s.1), s.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv s := by rcases s with ⟨j, ⟨i, hi⟩⟩; rfl

@[simp]
theorem card_pairIdx (k : ℕ) : Fintype.card (PairIdx k) = k.choose 2 := by
  rw [Fintype.card_congr (pairIdxSigmaEquiv k), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ j : Fin k, j.1 = ∑ j ∈ Finset.range k, j :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) k
  rw [hsum, Finset.sum_range_id, Nat.choose_two_right]

/-- Bijection between `PairIdx k` and `Fin (k.choose 2)`. -/
noncomputable def pairIdxEquivFin (k : ℕ) : PairIdx k ≃ Fin (k.choose 2) :=
  Fintype.equivFinOfCardEq (card_pairIdx k)

theorem pairIdxEquivFin_def (k : ℕ) :
    pairIdxEquivFin k = Fintype.equivFinOfCardEq (card_pairIdx k) := by rfl

/-- Canonical column equivalence
`(PairIdx k × Fin x) ⊕ (Fin k × Fin y) ≃ Fin (k * y + k.choose 2 * x)` assigning the first
`k * y` indices to `y` copies of `I_k` and the remaining `k.choose 2 * x` indices to `E_{i, j}`. -/
noncomputable def gkColEquiv (k x y : ℕ) :
    (PairIdx k × Fin x) ⊕ (Fin k × Fin y) ≃ Fin (k * y + k.choose 2 * x) :=
  (Equiv.sumComm _ _).trans
    (((finProdFinEquiv).sumCongr
      (((pairIdxEquivFin k).prodCongr (Equiv.refl (Fin x))).trans finProdFinEquiv)).trans
      finSumFinEquiv)

theorem gkColEquiv_def (k x y : ℕ) :
    gkColEquiv k x y =
      (Equiv.sumComm _ _).trans
        (((finProdFinEquiv).sumCongr
          (((pairIdxEquivFin k).prodCongr (Equiv.refl (Fin x))).trans finProdFinEquiv)).trans
          finSumFinEquiv) := by
  rfl

theorem gkColEquiv_injective (k x y : ℕ) : Function.Injective (gkColEquiv k x y) :=
  (gkColEquiv k x y).injective

theorem gkColEquiv_inj {k x y : ℕ} {a b : (PairIdx k × Fin x) ⊕ (Fin k × Fin y)} :
    gkColEquiv k x y a = gkColEquiv k x y b ↔ a = b :=
  (gkColEquiv k x y).injective.eq_iff

/-- Construction 1 with `y` copies of `I_k`: the generator matrix
`G_k(x, y) ∈ F^{k × (k * y + k.choose 2 * x)}`. -/
noncomputable def gkRepMatrix {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) :
    Matrix (Fin k) (Fin (k * y + k.choose 2 * x)) F :=
  Matrix.of fun r c ↦ match (gkColEquiv k x y).symm c with
    | Sum.inr (i, _) => if r = i then 1 else 0
    | Sum.inl (p, s) => if r = p.1.1 then 1 else if r = p.1.2 then β ^ exps (p, s) else 0

theorem gkRepMatrix_def {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) :
    gkRepMatrix β exps y =
      Matrix.of fun r c ↦ match (gkColEquiv k x y).symm c with
        | Sum.inr (i, _) => if r = i then 1 else 0
        | Sum.inl (p, s) =>
          if r = p.1.1 then 1 else if r = p.1.2 then β ^ exps (p, s) else 0 := by rfl

@[simp]
theorem gkRepMatrix_apply_inr {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) (r i : Fin k) (s : Fin y) :
    gkRepMatrix β exps y r (gkColEquiv k x y (Sum.inr (i, s))) = if r = i then 1 else 0 := by
  simp [gkRepMatrix_def]

@[simp]
theorem gkRepMatrix_apply_inl {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) (r : Fin k) (p : PairIdx k) (s : Fin x) :
    gkRepMatrix β exps y r (gkColEquiv k x y (Sum.inl (p, s))) =
      if r = p.1.1 then 1 else if r = p.1.2 then β ^ exps (p, s) else 0 := by
  simp [gkRepMatrix_def]

@[simp]
theorem gkRepMatrix_col_inr {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) (i : Fin k) (s : Fin y) :
    (gkRepMatrix β exps y).col (gkColEquiv k x y (Sum.inr (i, s))) = Pi.single i 1 := by
  ext r; simp [Matrix.col_apply, Pi.single_apply, eq_comm]

@[simp]
theorem gkRepMatrix_col_inl {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) (y : ℕ) (p : PairIdx k) (s : Fin x) :
    (gkRepMatrix β exps y).col (gkColEquiv k x y (Sum.inl (p, s))) =
      Pi.single p.1.1 (1 : F) + Pi.single p.1.2 (β ^ exps (p, s)) := by
  ext r
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  by_cases h1 : r = p.1.1
  · simp [Matrix.col_apply, h1, hne]
  · by_cases h2 : r = p.1.2
    · simp [Matrix.col_apply, h2, hne.symm]
    · simp [Matrix.col_apply, h1, h2]

/-- Single-identity-copy matrix `G_k(x) := G_k(x, 1)` from Construction 1. -/
noncomputable def gkMatrix {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) :
    Matrix (Fin k) (Fin (k * 1 + k.choose 2 * x)) F := gkRepMatrix β exps 1

theorem gkMatrix_def {F : Type*} [Field F] {k : ℕ} (β : F) {x : ℕ}
    (exps : PairIdx k × Fin x → ℕ) : gkMatrix β exps = gkRepMatrix β exps 1 := by rfl

theorem mem_weightTwoColSet_gkRepMatrix_iff {F : Type*} [Field F] {k : ℕ}
    {β : F} (hβ : β ≠ 0) {x : ℕ} (exps : PairIdx k × Fin x → ℕ) (y : ℕ)
    {i j : Fin k} (hij : i ≠ j) {c : Fin (k * y + k.choose 2 * x)} :
    c ∈ weightTwoColSet (gkRepMatrix β exps y) i j ↔
      ∃ s : Fin x, c = gkColEquiv k x y (Sum.inl (PairIdx.pair i j hij, s)) := by
  constructor
  · intro hc
    rw [mem_weightTwoColSet] at hc
    obtain ⟨a, rfl⟩ := (gkColEquiv k x y).surjective c
    cases a with
    | inr ir =>
      exfalso
      rcases ir with ⟨i₀, s⟩
      simp only [gkRepMatrix_apply_inr, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Decidable.not_not] at hc
      exact hij (hc.1.trans hc.2.1.symm)
    | inl ps =>
      rcases ps with ⟨p, s⟩
      refine ⟨s, congrArg (gkColEquiv k x y) (congrArg Sum.inl (Prod.ext ?_ rfl))⟩
      symm
      rw [PairIdx.pair_eq_iff hij]
      have h1 : i = p.1.1 ∨ i = p.1.2 := by
        by_contra hnot
        push Not at hnot
        exact hc.1 (by simp [hnot.1, hnot.2])
      have h2 : j = p.1.1 ∨ j = p.1.2 := by
        by_contra hnot
        push Not at hnot
        exact hc.2.1 (by simp [hnot.1, hnot.2])
      rcases h1 with rfl | rfl <;> rcases h2 with hji | hji
      · exact False.elim (hij hji.symm)
      · exact Or.inl ⟨rfl, hji.symm⟩
      · exact Or.inr ⟨hji.symm, rfl⟩
      · exact False.elim (hij hji.symm)
  · rintro ⟨s, rfl⟩
    rw [mem_weightTwoColSet]
    have hpow : β ^ exps (PairIdx.pair i j hij, s) ≠ 0 := pow_ne_zero _ hβ
    rcases (PairIdx.pair_eq_iff hij (PairIdx.pair i j hij)).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by simp [h1], by simp [h1, h2, hij.symm, hpow], fun r hri hrj ↦ by
        simp [h1, h2, hri, hrj]⟩
    · refine ⟨by simp [h1, h2, hij, hpow], by simp [h1], fun r hri hrj ↦ by
        simp [h1, h2, hri, hrj]⟩

private lemma nonempty_partition_of_cycle_order {m k : ℕ} (hm : 3 ≤ m)
    {v : Fin m → Fin k} (hv : Function.Injective v) :
    let next : Fin m → Fin m := fun s ↦ ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩
    (∃ s : Fin m, v (next s) < v s) ∧ (∃ s : Fin m, v s < v (next s)) := by
  intro next
  have hne : ∀ s : Fin m, v s ≠ v (next s) := fun s heq ↦ by
    have hs := Fin.ext_iff.mp (hv heq)
    dsimp [next] at hs
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt s.2) with htop | hlt'
    · have : 0 = s.1 := by simpa [show s.1 + 1 = m by omega] using hs.symm
      omega
    · rw [Nat.mod_eq_of_lt hlt'] at hs
      omega
  have hnext_last : next ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext
    dsimp [next]
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  constructor
  · by_contra hnot
    push Not at hnot
    have hlt : ∀ s : Fin m, v s < v (next s) := fun s ↦ lt_of_le_of_ne (hnot s) (hne s)
    have hinc : ∀ t : ℕ, 1 ≤ t → ∀ htm : t < m, v ⟨0, by omega⟩ < v ⟨t, htm⟩ := by
      intro t ht1 htm
      induction t with
      | zero => omega
      | succ t ih =>
        have hstep := hlt ⟨t, by omega⟩
        have hnext_eq : next ⟨t, by omega⟩ = ⟨t + 1, htm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt htm)
        rw [hnext_eq] at hstep
        rcases eq_or_lt_of_le ht1 with h1 | hgt1
        · obtain rfl : t = 0 := by omega
          exact hstep
        · exact lt_trans (ih (by omega) (by omega)) hstep
    have hwrap : v ⟨m - 1, by omega⟩ < v ⟨0, by omega⟩ := by
      simpa [hnext_last] using hlt ⟨m - 1, by omega⟩
    exact lt_asymm (hinc (m - 1) (by omega) (by omega)) hwrap
  · by_contra hnot
    push Not at hnot
    have hlt : ∀ s : Fin m, v (next s) < v s := fun s ↦ lt_of_le_of_ne (hnot s) (hne s).symm
    have hdec : ∀ t : ℕ, 1 ≤ t → ∀ htm : t < m, v ⟨t, htm⟩ < v ⟨0, by omega⟩ := by
      intro t ht1 htm
      induction t with
      | zero => omega
      | succ t ih =>
        have hstep := hlt ⟨t, by omega⟩
        have hnext_eq : next ⟨t, by omega⟩ = ⟨t + 1, htm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt htm)
        rw [hnext_eq] at hstep
        rcases eq_or_lt_of_le ht1 with h1 | hgt1
        · obtain rfl : t = 0 := by omega
          exact hstep
        · exact lt_trans hstep (ih (by omega) (by omega))
    have hwrap : v ⟨0, by omega⟩ < v ⟨m - 1, by omega⟩ := by
      simpa [hnext_last] using hlt ⟨m - 1, by omega⟩
    exact lt_asymm (hdec (m - 1) (by omega) (by omega)) hwrap

private def cycleNextEquiv {m : ℕ} (hm : 2 ≤ m) :
    { e : Equiv.Perm (Fin m) // ∀ s : Fin m, e s = ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩ } :=
  ⟨⟨fun s ↦ ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩,
    fun s ↦ ⟨(s.1 + m - 1) % m, Nat.mod_lt _ (Fin.pos s)⟩,
    fun s ↦ by
      ext
      dsimp
      have hs : s.1 < m := s.2
      by_cases hlt : s.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt, show s.1 + 1 + m - 1 = s.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs]
      · have htop : s.1 + 1 = m := by omega
        rw [htop, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
        omega,
    fun s ↦ by
      ext
      dsimp
      have hs : s.1 < m := s.2
      by_cases hs0 : s.1 = 0
      · rw [hs0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          show m - 1 + 1 = m by omega, Nat.mod_self]
      · have hge : m ≤ s.1 + m - 1 := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (show s.1 + m - 1 - m < m by omega),
          show s.1 + m - 1 - m + 1 = s.1 by omega, Nat.mod_eq_of_lt hs]⟩,
    fun _ ↦ rfl⟩

private lemma perm_eq_one_or_next_of_mem {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (hσ : ∀ s : Fin m, σ s = s ∨ σ s = (cycleNextEquiv hm).1 s) :
    σ = 1 ∨ σ = (cycleNextEquiv hm).1 := by
  let nextEquiv := (cycleNextEquiv hm).1
  let next : Fin m → Fin m := fun s ↦ nextEquiv s
  have hnext_def : ∀ s : Fin m, next s = ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩ :=
    (cycleNextEquiv hm).2
  have hnext_ne : ∀ s : Fin m, next s ≠ s := fun s heq ↦ by
    have hs := Fin.ext_iff.mp heq
    rw [hnext_def] at hs
    dsimp at hs
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt s.2) with htop | hlt
    · have : 0 = s.1 := by simpa [show s.1 + 1 = m by omega] using hs
      omega
    · rw [Nat.mod_eq_of_lt hlt] at hs
      omega
  by_cases hall_id : ∀ s : Fin m, σ s = s
  · exact Or.inl (Equiv.ext hall_id)
  · right
    push Not at hall_id
    obtain ⟨s₁, hs₁⟩ := hall_id
    have hs₁_next : σ s₁ = next s₁ := (hσ s₁).resolve_left hs₁
    have hstep : ∀ d : ℕ, σ (next^[d] s₁) = next^[d + 1] s₁ := by
      intro d
      induction d with
      | zero => simpa using hs₁_next
      | succ d ih =>
        rw [Function.iterate_succ_apply' next (d + 1) s₁]
        rcases hσ (next^[d + 1] s₁) with hfix | hnxt
        · exfalso
          apply hnext_ne (next^[d] s₁)
          have h1 : σ (next^[d + 1] s₁) = next^[d + 1] s₁ := hfix
          have h2 : σ (next^[d] s₁) = next^[d + 1] s₁ := ih
          have heq : next^[d + 1] s₁ = next^[d] s₁ := σ.injective (h1.trans h2.symm)
          rw [← Function.iterate_succ_apply' next d s₁]
          exact heq
        · exact hnxt
    refine Equiv.ext fun s ↦ ?_
    let d : ℕ := (s.1 + m - s₁.1) % m
    have hiter : ∀ k : ℕ, (next^[k] s₁).1 = (s₁.1 + k) % m := by
      intro k
      induction k with
      | zero => simp [Nat.mod_eq_of_lt s₁.2]
      | succ k ih =>
        rw [Function.iterate_succ_apply', hnext_def]
        dsimp only
        rw [ih, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.add_mod, Nat.add_assoc]
    have hd : next^[d] s₁ = s := by
      ext
      rw [hiter d]
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.add_mod]
      have hs1 : s₁.1 < m := s₁.2
      have hss : s.1 < m := s.2
      have hadd : s₁.1 + (s.1 + m - s₁.1) = s.1 + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hss]
    rw [← hd, hstep d, Function.iterate_succ_apply']

/-- For `1 ≤ y`, `gkRepMatrix β exps y` has full row rank `k` over any field `F`. -/
theorem rank_gkRepMatrix_of_pos {F : Type*} [Field F] {k x y : ℕ}
    (β : F) (exps : PairIdx k × Fin x → ℕ) (hy : 1 ≤ y) :
    (gkRepMatrix β exps y).rank = k := by
  have hspan : Submodule.span F (Set.range (gkRepMatrix β exps y).col) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hsingle : ∀ i : Fin k,
        (Pi.single i (1 : F) : Fin k → F) ∈
          Submodule.span F (Set.range (gkRepMatrix β exps y).col) := fun i ↦ by
      rw [← gkRepMatrix_col_inr β exps y i ⟨0, hy⟩]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hv : v = ∑ i : Fin k, v i • (Pi.single i (1 : F) : Fin k → F) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsingle i)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, Module.finrank_fin_fun]

/-- Construction 1: if `1 ≤ y`, `CharP F 2`, `β : Fˣ` is a primitive
element of `F`, `exps` injects into `ZMod (Fintype.card F - 1)`, and every nonempty signed `±1`
sum (with at least one `+1` and one `-1`) of at most `k` distinct elements of `Set.range exps` is
nonzero mod `Fintype.card F - 1`, then `gkRepMatrix (β : F) exps y` is recovery complete. -/
theorem isRecoveryComplete_gkRepMatrix {F : Type*} [Field F] [Fintype F]
    {k x y : ℕ} (hy : 1 ≤ y) (hchar : CharP F 2) (β : Fˣ)
    (hβ : orderOf β = Fintype.card F - 1) (exps : PairIdx k × Fin x → ℕ)
    (hexps_inj : Function.Injective fun a : PairIdx k × Fin x ↦
      (exps a : ZMod (Fintype.card F - 1)))
    (hsigned : ∀ I : Finset (ZMod (Fintype.card F - 1)),
      (I : Set (ZMod (Fintype.card F - 1))) ⊆
        Set.range (fun a ↦ (exps a : ZMod (Fintype.card F - 1))) →
      I.card ≤ k →
      ∀ ε : ZMod (Fintype.card F - 1) → ℤ,
        (∀ e ∈ I, ε e = 1 ∨ ε e = -1) →
        (∃ e ∈ I, ε e = 1) → (∃ e ∈ I, ε e = -1) →
        ∑ e ∈ I, ε e • e ≠ 0) :
    IsRecoveryComplete (gkRepMatrix (β : F) exps y) := by
  have : CharP F 2 := hchar
  let G := gkRepMatrix (β : F) exps y
  refine ⟨rank_gkRepMatrix_of_pos (β : F) exps hy, ?_, ?_⟩
  · intro i j hij c₁ c₂ hne hc₁ hc₂
    rw [mem_weightTwoColSet_gkRepMatrix_iff β.ne_zero exps y hij] at hc₁ hc₂
    rcases hc₁ with ⟨s₁, rfl⟩
    rcases hc₂ with ⟨s₂, rfl⟩
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (by simp [h])
    let p := PairIdx.pair i j hij
    have hexp_ne : (exps (p, s₁) : ZMod (Fintype.card F - 1)) ≠
        (exps (p, s₂) : ZMod (Fintype.card F - 1)) :=
      fun h ↦ hs_ne (Prod.mk.inj (hexps_inj h)).2
    have hpow_ne : (β : F) ^ exps (p, s₁) ≠ (β : F) ^ exps (p, s₂) :=
      units_pow_ne_pow_of_zmod_ne hβ hexp_ne
    have hdet : G i (gkColEquiv k x y (Sum.inl (p, s₁))) *
        G j (gkColEquiv k x y (Sum.inl (p, s₂))) -
        G i (gkColEquiv k x y (Sum.inl (p, s₂))) *
        G j (gkColEquiv k x y (Sum.inl (p, s₁))) ≠ 0 := by
      rcases (PairIdx.pair_eq_iff hij p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [G, h1, h2, hij.symm, sub_eq_zero, hpow_ne.symm]
      · simp [G, h1, h2, hij, sub_eq_zero, hpow_ne]
    refine single_pair_mem_span_of_det_ne_zero hij (fun r hri hrj ↦ ?_) (fun r hri hrj ↦ ?_) hdet
    · rcases (PairIdx.pair_eq_iff hij p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · rw [Matrix.col_apply, gkRepMatrix_apply_inl,
            show (PairIdx.pair i j hij).1.1 = _ from h1,
            show (PairIdx.pair i j hij).1.2 = _ from h2]
          simp [hri, hrj]
    · rcases (PairIdx.pair_eq_iff hij p).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · rw [Matrix.col_apply, gkRepMatrix_apply_inl,
            show (PairIdx.pair i j hij).1.1 = _ from h1,
            show (PairIdx.pair i j hij).1.2 = _ from h2]
          simp [hri, hrj]
  · intro m hm hmk v hv c hc t
    let next : Fin m → Fin m := fun s ↦ ⟨(s.1 + 1) % m, Nat.mod_lt _ (Fin.pos s)⟩
    have hnext_ne : ∀ s : Fin m, v s ≠ v (next s) := fun s heq ↦ by
      have hs := Fin.ext_iff.mp (hv heq)
      dsimp [next] at hs
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt s.2) with htop | hlt
      · have : 0 = s.1 := by simpa [show s.1 + 1 = m by omega] using hs.symm
        omega
      · rw [Nat.mod_eq_of_lt hlt] at hs
        omega
    choose s_idx hc_eq using fun s : Fin m ↦
      (mem_weightTwoColSet_gkRepMatrix_iff β.ne_zero exps y (hnext_ne s)).mp (hc s)
    let p : Fin m → PairIdx k := fun a ↦ PairIdx.pair (v a) (v (next a)) (hnext_ne a)
    have hp_inj : Function.Injective p := by
      intro a b hab
      rw [PairIdx.pair_eq_pair_iff (hnext_ne a) (hnext_ne b)] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hv h1
      · exfalso
        have hba : next a = b := hv h2
        have hab' : a = next b := hv h1
        have hmod : (a.1 + 2) % m = a.1 := by
          have hb1 : b.1 = (a.1 + 1) % m := congrArg Fin.val hba.symm
          have ha1 : a.1 = (b.1 + 1) % m := congrArg Fin.val hab'
          calc (a.1 + 2) % m
              = (a.1 + 1 + 1) % m := rfl
            _ = ((a.1 + 1) % m + 1) % m := (Nat.mod_add_mod (a.1 + 1) m 1).symm
            _ = (b.1 + 1) % m := by rw [← hb1]
            _ = a.1 := ha1.symm
        rcases lt_or_ge (a.1 + 2) m with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hmod
          omega
        · have ha2 : a.1 + 2 < 2 * m := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
    let M : Matrix (Fin m) (Fin m) F := Matrix.of fun r a ↦ G (v r) (c a)
    have hM_zero : ∀ r a : Fin m, r ≠ a → r ≠ next a → M r a = 0 := by
      intro r a hra hrnext
      have hvr1 : v r ≠ v a := fun h ↦ hra (hv h)
      have hvr2 : v r ≠ v (next a) := fun h ↦ hrnext (hv h)
      have hnot : v r ≠ (p a).1.1 ∧ v r ≠ (p a).1.2 := by
        rcases (PairIdx.pair_eq_iff (hnext_ne a) (p a)).mp rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1 ▸ hvr1, h2 ▸ hvr2⟩
        · exact ⟨h1 ▸ hvr2, h2 ▸ hvr1⟩
      dsimp only [M, G]
      rw [Matrix.of_apply, hc_eq a, gkRepMatrix_apply_inl]
      dsimp only [p] at hnot
      simp [hnot.1, hnot.2]
    have hM_det_sum : M.det = (∏ a : Fin m, M a a) + ∏ a : Fin m, M (next a) a := by
      rw [Matrix.det_apply]
      have hsign : ∀ (σ : Equiv.Perm (Fin m)) (z : F), Equiv.Perm.sign σ • z = z := by
        intro σ z
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
          simp [h1, CharTwo.neg_eq]
      simp_rw [hsign]
      let nextEquiv := (cycleNextEquiv (by omega : 2 ≤ m)).1
      have hnextEquiv : ∀ a, nextEquiv a = next a := (cycleNextEquiv (by omega : 2 ≤ m)).2
      have hne_1 : (1 : Equiv.Perm (Fin m)) ≠ nextEquiv := by
        intro heq
        have h0 := congrFun (congrArg DFunLike.coe heq) ⟨0, by omega⟩
        rw [Equiv.Perm.coe_one, id_eq, hnextEquiv] at h0
        have hval := congrArg Fin.val h0.symm
        dsimp [next] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
          σ ∉ ({1, nextEquiv} : Finset (Equiv.Perm (Fin m))) → ∏ a : Fin m, M (σ a) a = 0 := by
        intro σ _ hσ_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ_not
        have hnot_all : ¬ ∀ a : Fin m, σ a = a ∨ σ a = next a := fun hall ↦ by
          rcases perm_eq_one_or_next_of_mem (by omega) σ (fun s ↦ by
            rcases hall s with h | h
            · exact Or.inl h
            · exact Or.inr (h.trans (hnextEquiv s).symm)) with rfl | heq
          · exact hσ_not.1 rfl
          · exact hσ_not.2 heq
        push Not at hnot_all
        obtain ⟨a₀, ha₁, ha₂⟩ := hnot_all
        exact Finset.prod_eq_zero (Finset.mem_univ a₀) (hM_zero (σ a₀) a₀ ha₁ ha₂)
      rw [← Finset.sum_subset (Finset.subset_univ {1, nextEquiv}) hzero,
        Finset.sum_pair hne_1]
      simp [hnextEquiv]
    let A : Finset (Fin m) := Finset.univ.filter fun a ↦ v (next a) < v a
    let B : Finset (Fin m) := Finset.univ.filter fun a ↦ v a < v (next a)
    have hAB_disj : Disjoint A B :=
      Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ lt_asymm h1 h2
    have hAB_univ : A ∪ B = Finset.univ := by
      ext a
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ (lt_or_gt_of_ne (hnext_ne a)).symm⟩
    have hA_ne : A.Nonempty := by
      obtain ⟨a, ha⟩ := (nonempty_partition_of_cycle_order hm hv).1
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hB_ne : B.Nonempty := by
      obtain ⟨b, hb⟩ := (nonempty_partition_of_cycle_order hm hv).2
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    let e : Fin m → ℕ := fun a ↦ exps (p a, s_idx a)
    have hprod_diag : (∏ a : Fin m, M a a) = (β : F) ^ (∑ a ∈ A, e a) := by
      have hterm : ∀ a : Fin m, M a a = if a ∈ A then (β : F) ^ e a else 1 := fun a ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, M, G, Matrix.of_apply]
        split_ifs with hlt
        · have hp_eq : p a = ⟨(v (next a), v a), hlt⟩ := PairIdx.pair_of_gt hlt (hnext_ne a)
          rw [hc_eq a, gkRepMatrix_apply_inl]
          dsimp only [e]
          rw [hp_eq, show PairIdx.pair (v a) (v (next a)) (hnext_ne a) = _ from hp_eq]
          simp [hnext_ne a]
        · have hlt' : v a < v (next a) := lt_of_le_of_ne (not_lt.mp hlt) (hnext_ne a)
          have hp_eq : p a = ⟨(v a, v (next a)), hlt'⟩ := PairIdx.pair_of_lt hlt' (hnext_ne a)
          rw [hc_eq a, gkRepMatrix_apply_inl,
            show PairIdx.pair (v a) (v (next a)) (hnext_ne a) = _ from hp_eq]
          simp
      rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_pow_eq_pow_sum]
    have hprod_off : (∏ a : Fin m, M (next a) a) = (β : F) ^ (∑ a ∈ B, e a) := by
      have hterm : ∀ a : Fin m, M (next a) a = if a ∈ B then (β : F) ^ e a else 1 := fun a ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, M, G, Matrix.of_apply]
        split_ifs with hlt
        · have hp_eq : p a = ⟨(v a, v (next a)), hlt⟩ := PairIdx.pair_of_lt hlt (hnext_ne a)
          rw [hc_eq a, gkRepMatrix_apply_inl]
          dsimp only [e]
          rw [hp_eq, show PairIdx.pair (v a) (v (next a)) (hnext_ne a) = _ from hp_eq]
          simp [(hnext_ne a).symm]
        · have hlt' : v (next a) < v a := lt_of_le_of_ne (not_lt.mp hlt) (hnext_ne a).symm
          have hp_eq : p a = ⟨(v (next a), v a), hlt'⟩ := PairIdx.pair_of_gt hlt' (hnext_ne a)
          rw [hc_eq a, gkRepMatrix_apply_inl,
            show PairIdx.pair (v a) (v (next a)) (hnext_ne a) = _ from hp_eq]
          simp
      rw [Finset.prod_congr rfl fun a _ ↦ hterm a, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_pow_eq_pow_sum]
    have he_inj : Function.Injective (fun a : Fin m ↦ (e a : ZMod (Fintype.card F - 1))) :=
      fun _ _ hab ↦ hp_inj (Prod.mk.inj (hexps_inj hab)).1
    let N := Fintype.card F - 1
    let I : Finset (ZMod N) := Finset.univ.image (fun a : Fin m ↦ (e a : ZMod N))
    let IA : Finset (ZMod N) := A.image (fun a : Fin m ↦ (e a : ZMod N))
    let ε : ZMod N → ℤ := fun z ↦ if z ∈ IA then 1 else -1
    have hI_sub : (I : Set (ZMod N)) ⊆ Set.range (fun a ↦ (exps a : ZMod N)) := by
      rintro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨(p a, s_idx a), rfl⟩
    have hI_card : I.card ≤ k :=
      (Finset.card_image_le).trans ((Finset.card_fin m).symm ▸ hmk)
    have hI_pos : ∃ z ∈ I, ε z = 1 := by
      obtain ⟨a, ha⟩ := hA_ne
      have ha_mem : (e a : ZMod N) ∈ IA := Finset.mem_image_of_mem _ ha
      exact ⟨(e a : ZMod N), Finset.mem_image_of_mem _ (Finset.mem_univ a), by simp [ε, ha_mem]⟩
    have hI_neg : ∃ z ∈ I, ε z = -1 := by
      obtain ⟨b, hb⟩ := hB_ne
      refine ⟨(e b : ZMod N), Finset.mem_image_of_mem _ (Finset.mem_univ b), ?_⟩
      have hb_not : (e b : ZMod N) ∉ IA := by
        rw [Finset.mem_image]
        rintro ⟨a, ha, hab⟩
        obtain rfl : a = b := he_inj hab
        exact Finset.disjoint_left.mp hAB_disj ha hb
      simp [ε, hb_not]
    have hne_sum : ∑ z ∈ I, ε z • z ≠ 0 :=
      hsigned I hI_sub hI_card ε (fun _ _ ↦ by dsimp only [ε]; split_ifs <;> simp) hI_pos hI_neg
    let IB : Finset (ZMod N) := B.image (fun a : Fin m ↦ (e a : ZMod N))
    have hI_part : I = IA ∪ IB := by
      dsimp only [I, IA, IB]
      rw [← Finset.image_union, hAB_univ]
    have hIAB_disj : Disjoint IA IB := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz2
      obtain rfl : b = a := he_inj hab
      exact Finset.disjoint_left.mp hAB_disj ha hb
    have hsum_ne : (∑ a ∈ A, (e a : ZMod N)) ≠ ∑ a ∈ B, (e a : ZMod N) := fun heq ↦ by
      apply hne_sum
      have hA_img : ∑ z ∈ IA, ε z • z = ∑ a ∈ A, (e a : ZMod N) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ he_inj h)]
        exact Finset.sum_congr rfl fun a ha ↦ by
          have ha_mem : (e a : ZMod N) ∈ IA := Finset.mem_image_of_mem _ ha
          simp [ε, ha_mem]
      have hB_img : ∑ z ∈ IB, ε z • z = - ∑ a ∈ B, (e a : ZMod N) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ he_inj h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hnot : (e b : ZMod N) ∉ IA :=
          Finset.disjoint_right.mp hIAB_disj (Finset.mem_image_of_mem _ hb)
        simp [ε, hnot]
      rw [hI_part, Finset.sum_union hIAB_disj, hA_img, hB_img, heq, add_neg_cancel]
    have hnat_ne : ((∑ a ∈ A, e a : ℕ) : ZMod N) ≠ ((∑ a ∈ B, e a : ℕ) : ZMod N) := by
      simpa [Nat.cast_sum] using hsum_ne
    have hdet_ne : M.det ≠ 0 := by
      rw [hM_det_sum, hprod_diag, hprod_off, ne_eq, CharTwo.add_eq_zero]
      exact units_pow_ne_pow_of_zmod_ne hβ hnat_ne
    exact single_mem_span_of_matrix_det_ne_zero hv (fun s r hr ↦ by
      have hne1 : r ≠ (p s).1.1 := fun heq ↦ by
        rcases (PairIdx.pair_eq_iff (hnext_ne s) (p s)).mp rfl with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hr ⟨s, h1.symm.trans heq.symm⟩
        · exact hr ⟨next s, h1.symm.trans heq.symm⟩
      have hne2 : r ≠ (p s).1.2 := fun heq ↦ by
        rcases (PairIdx.pair_eq_iff (hnext_ne s) (p s)).mp rfl with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hr ⟨next s, h2.symm.trans heq.symm⟩
        · exact hr ⟨s, h2.symm.trans heq.symm⟩
      rw [Matrix.col_apply, hc_eq s, gkRepMatrix_apply_inl]
      dsimp only [p] at hne1 hne2
      simp [hne1, hne2]) hdet_ne t

/-! ### Theorem 2 and repaired Lemma 4: Existence over binary extension fields -/

/-- Theorem 2: specialization of `ZMod.exists_boseChowla_finset_two_pow` for
`q = 2 ^ (t * k)`. -/
theorem exists_boseChowla_two_pow {t k : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) :
    ∃ S : Finset (ZMod (2 ^ (t * k) - 1)),
      S.card = 2 ^ t + 1 ∧
      (0 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      (1 : ZMod (2 ^ (t * k) - 1)) ∈ S ∧
      Set.IsAddSidonOfOrder (S : Set (ZMod (2 ^ (t * k) - 1))) (k - 1) 1 :=
  ZMod.exists_boseChowla_finset_two_pow ht hk

private lemma addEquiv_cast_zmod_natCast {n₁ n₂ : ℕ} (h : n₁ = n₂) (m : ℕ) :
    AddEquiv.cast (M := ZMod) h (m : ZMod n₁) = (m : ZMod n₂) := by
  subst h
  rfl

/-- Repaired Lemma 4: for all `k ≥ 2`, `y ≥ 1`, and `t ≥ 1` satisfying
`x * k.choose 2 ≤ 2 ^ t + 1`, there exist a primitive element `β` of `GaloisField 2 (t * k)` and
exponents `exps` making `gkRepMatrix (β : GaloisField 2 (t * k)) exps y` recovery complete. -/
theorem exists_gkRepMatrix_isRecoveryComplete {k x y t : ℕ}
    (hk : 2 ≤ k) (hy : 1 ≤ y) (ht : 1 ≤ t) (hx : x * k.choose 2 ≤ 2 ^ t + 1) :
    ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t * k)) exps y) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (t * k)
  have : Fintype F := Fintype.ofFinite F
  have htk_ne : t * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hcard_F : Fintype.card F = 2 ^ (t * k) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (t * k) htk_ne
  obtain ⟨β, hβ_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord_β : orderOf β = Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hβ_gen
  obtain ⟨S, hS_card, h0S, _, hSidon⟩ := exists_boseChowla_two_pow ht hk
  have hcard_le : Fintype.card (PairIdx k × Fin x) ≤ S.card := by
    rw [Fintype.card_prod, card_pairIdx, Fintype.card_fin, hS_card, mul_comm]
    exact hx
  let eDom := Fintype.equivFin (PairIdx k × Fin x)
  let eS := S.equivFin
  let f : PairIdx k × Fin x → S := fun a ↦
    eS.symm ⟨(eDom a).1, lt_of_lt_of_le (eDom a).2 hcard_le⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have h1 := congrArg eS hab
    simp only [f, Equiv.apply_symm_apply] at h1
    exact eDom.injective (Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) h1))
  let exps : PairIdx k × Fin x → ℕ := fun a ↦ (f a).1.val
  have hcard_sub : Fintype.card F - 1 = 2 ^ (t * k) - 1 := by rw [hcard_F]
  have : NeZero (2 ^ (t * k) - 1) :=
    ⟨by have : 2 ≤ 2 ^ (t * k) := Nat.le_self_pow htk_ne 2; omega⟩
  let castZ : ZMod (Fintype.card F - 1) ≃+ ZMod (2 ^ (t * k) - 1) :=
    AddEquiv.cast (M := ZMod) hcard_sub
  have hexps_cast : ∀ a : PairIdx k × Fin x,
      castZ (exps a : ZMod (Fintype.card F - 1)) = (f a).1 := fun a ↦ by
    rw [addEquiv_cast_zmod_natCast hcard_sub (exps a)]
    exact ZMod.natCast_zmod_val (f a).1
  have hexps_inj : Function.Injective fun a : PairIdx k × Fin x ↦
      (exps a : ZMod (Fintype.card F - 1)) := fun a b hab ↦ by
    have h := congrArg castZ hab
    rw [hexps_cast a, hexps_cast b] at h
    exact hf_inj (Subtype.ext h)
  have hchar : CharP F 2 := inferInstance
  refine ⟨β, exps, isRecoveryComplete_gkRepMatrix hy hchar β hord_β exps hexps_inj ?_⟩
  intro I hI hIcard ε hε hpos hneg
  let I' : Finset (ZMod (2 ^ (t * k) - 1)) := I.image castZ
  have hI'_sub : (I' : Set (ZMod (2 ^ (t * k) - 1))) ⊆ (S : Set (ZMod (2 ^ (t * k) - 1))) := by
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨a, ha⟩ := hI hw
    have ha' := congrArg castZ ha
    dsimp only at ha'
    rw [← ha', hexps_cast]
    exact (f a).2
  have hI'_card : I'.card ≤ (k - 1) + 1 :=
    Finset.card_image_le.trans (hIcard.trans (Nat.sub_add_cancel (by omega)).symm.le)
  let ε' : ZMod (2 ^ (t * k) - 1) → ℤ := fun z ↦ ε (castZ.symm z)
  have hne' := hSidon.sum_signed_ne_zero h0S hI'_sub hI'_card ε'
    (fun z hz ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simpa [ε'] using hε w hw)
    (by
      obtain ⟨w, hw, hw1⟩ := hpos
      exact ⟨castZ w, Finset.mem_image_of_mem _ hw, by simpa [ε'] using hw1⟩)
    (by
      obtain ⟨w, hw, hw1⟩ := hneg
      exact ⟨castZ w, Finset.mem_image_of_mem _ hw, by simpa [ε'] using hw1⟩)
  intro hsum0
  apply hne'
  rw [Finset.sum_image (fun a _ b _ h ↦ castZ.injective h)]
  have hmap : ∑ x ∈ I, ε' (castZ x) • castZ x = castZ (∑ x ∈ I, ε x • x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [ε']
    rw [castZ.symm_apply_apply, map_zsmul]
  rw [hmap, hsum0, map_zero]

/-- Explicit `t = max 1 (Nat.clog 2 (x * k.choose 2 - 1))` instantiation of Lemma 4, guarded at
`k = 2, x = 2` where `Nat.clog 2 1 = 0`. -/
theorem exists_gkRepMatrix_isRecoveryComplete_clog {k x y : ℕ}
    (hk : 2 ≤ k) (hy : 1 ≤ y) :
    let t := max 1 (Nat.clog 2 (x * k.choose 2 - 1))
    ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t * k)) exps y) := by
  intro t
  have ht : 1 ≤ t := le_max_left 1 _
  have hx : x * k.choose 2 ≤ 2 ^ t + 1 := by
    have hlog : x * k.choose 2 - 1 ≤ 2 ^ Nat.clog 2 (x * k.choose 2 - 1) :=
      Nat.le_pow_clog (by omega) _
    have hpow : 2 ^ Nat.clog 2 (x * k.choose 2 - 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by omega) (le_max_right 1 _)
    omega
  exact exists_gkRepMatrix_isRecoveryComplete hk hy ht hx

/-- Single-identity-copy (`G_k(x) = G_k(x, 1)`) form of the repaired Lemma 4 (`main.tex:673`)
with `t = max 1 (Nat.clog 2 (x * k.choose 2 - 1))`. -/
theorem exists_gkMatrix_isRecoveryComplete_clog {k x : ℕ} (hk : 2 ≤ k) :
    let t := max 1 (Nat.clog 2 (x * k.choose 2 - 1))
    ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkMatrix (β : GaloisField 2 (t * k)) exps) :=
  exists_gkRepMatrix_isRecoveryComplete_clog hk (y := 1) le_rfl

/-- Unmodified literal-exponent Lemma 4 (`t = Nat.clog 2 (x * k.choose 2 - 1)`) in the
non-degenerate regime `3 ≤ x * k.choose 2` (i.e., `k ≥ 3` with `x ≥ 1`, or `k = 2` with
`x ≥ 3`), where `t ≥ 1` holds without `max 1`. -/
theorem exists_gkRepMatrix_isRecoveryComplete_literal {k x y : ℕ}
    (hk : 2 ≤ k) (hy : 1 ≤ y) (hx : 3 ≤ x * k.choose 2) :
    let t := Nat.clog 2 (x * k.choose 2 - 1)
    1 ≤ t ∧ ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkRepMatrix (β : GaloisField 2 (t * k)) exps y) := by
  intro t
  have hlog : x * k.choose 2 - 1 ≤ 2 ^ t := Nat.le_pow_clog (by omega) _
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, pow_zero] at hlog; omega
    · exact hpos
  have hx_cap : x * k.choose 2 ≤ 2 ^ t + 1 := by omega
  exact ⟨ht, exists_gkRepMatrix_isRecoveryComplete hk hy ht hx_cap⟩

/-- Single-identity-copy (`G_k(x)`) unmodified literal-exponent Lemma 4 (`main.tex:673`) for
`3 ≤ x * k.choose 2`. -/
theorem exists_gkMatrix_isRecoveryComplete_literal {k x : ℕ}
    (hk : 2 ≤ k) (hx : 3 ≤ x * k.choose 2) :
    let t := Nat.clog 2 (x * k.choose 2 - 1)
    1 ≤ t ∧ ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
      IsRecoveryComplete (gkMatrix (β : GaloisField 2 (t * k)) exps) :=
  exists_gkRepMatrix_isRecoveryComplete_literal hk (y := 1) le_rfl hx

/-- Combined Construction 1 (`main.tex:631-651`) and Lemma 4 (`main.tex:672-674`) witness: for
`2 ≤ k` and `t = max 1 (Nat.clog 2 (x * k.choose 2 - 1))`, there exists a subset `S` of
`ZMod (2 ^ (t * k) - 1)` of size at least `x * k.choose 2` satisfying signed-sum avoidance,
together with a primitive element `β` and exponents `exps` making `gkMatrix β exps` recovery
complete. -/
theorem exists_gkMatrix_construction1_clog {k x : ℕ} (hk : 2 ≤ k) :
    let t := max 1 (Nat.clog 2 (x * k.choose 2 - 1))
    ∃ (S : Finset (ZMod (2 ^ (t * k) - 1))),
      x * k.choose 2 ≤ S.card ∧
      (∀ I : Finset (ZMod (2 ^ (t * k) - 1)),
        (I : Set (ZMod (2 ^ (t * k) - 1))) ⊆ (S : Set (ZMod (2 ^ (t * k) - 1))) →
        I.card ≤ k →
        ∀ ε : ZMod (2 ^ (t * k) - 1) → ℤ,
          (∀ e ∈ I, ε e = 1 ∨ ε e = -1) →
          (∃ e ∈ I, ε e = 1) → (∃ e ∈ I, ε e = -1) →
          ∑ e ∈ I, ε e • e ≠ 0) ∧
      ∃ (β : (GaloisField 2 (t * k))ˣ) (exps : PairIdx k × Fin x → ℕ),
        IsRecoveryComplete (gkMatrix (β : GaloisField 2 (t * k)) exps) := by
  intro t
  have ht : 1 ≤ t := le_max_left 1 _
  have hx : x * k.choose 2 ≤ 2 ^ t + 1 := by
    have hlog := Nat.le_pow_clog (by omega : 1 < 2) (x * k.choose 2 - 1)
    have hpow : 2 ^ Nat.clog 2 (x * k.choose 2 - 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by omega : 1 ≤ 2) (le_max_right 1 _)
    omega
  obtain ⟨S, hS_card, h0S, _, hSidon⟩ := exists_boseChowla_two_pow ht hk
  refine ⟨S, hS_card.symm ▸ hx, fun I hI hIcard ε hε hpos hneg ↦ ?_,
    exists_gkMatrix_isRecoveryComplete_clog hk⟩
  exact hSidon.sum_signed_ne_zero h0S hI (hIcard.trans (Nat.sub_add_cancel (by omega)).symm.le)
    ε hε hpos hneg

end Papers.arxiv_2501_12274
