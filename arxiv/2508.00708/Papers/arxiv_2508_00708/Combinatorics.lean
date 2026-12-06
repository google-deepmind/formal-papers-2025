/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Index Combinatorics and Chu–Vandermonde Identities

This module formalizes the multi-index notation, simplex counting formulas, and
Chu–Vandermonde-type binomial identities used in Sections 2 and 3 of Arya Gayathri Memana,
*Szegő-Type Limit Theorem in the Drury-Arveson space* (`arXiv:2508.00708`).

## Main declarations

* `Papers.arxiv_2508_00708.MultiIndex`, `multiWeight`, `multiFactorial`, `multinomialCoeff`,
  `basisIndex`: multi-indices in $\mathbb{N}^d$, their weight $|\alpha|$, factorial $\alpha!$,
  multinomial coefficient $|\alpha|!/\alpha!$, and coordinate basis vectors.
* `Papers.arxiv_2508_00708.multiIndexWeightFinset`, `multiIndexLeFinset`,
  `card_multiIndexWeightFinset`, `sum_choose_weight_eq`, `card_multiIndexLeFinset`: finite sets
  of multi-indices of fixed or bounded weight and their exact binomial cardinalities.
* `Papers.arxiv_2508_00708.chuVandermonde_two`, `chuVandermonde_multi`: the two-variable and
  $d$-variable Chu–Vandermonde-type identities.
* `Papers.arxiv_2508_00708.folner_ratio_tendsto_zero`, `trace_shift_diag_exact`,
  `trace_shift_diag_ratio_tendsto`: exact finite-$N$ diagonal shift trace formulas and their
  asymptotic limits as $N \to \infty$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 2 (dimension of $H_N$): `card_multiIndexWeightFinset`, `sum_choose_weight_eq`,
    `card_multiIndexLeFinset`.
  * Proposition 3.1: `folner_ratio_tendsto_zero`.
  * Lemma 3.5: `chuVandermonde_two`.
  * Lemma 3.6: `chuVandermonde_multi`.
  * Proposition 3.7: `trace_shift_diag_exact`, `trace_shift_diag_ratio_tendsto`.
-/

public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2508_00708

/-! ### 1. Multi-Index Operations -/

/-- A multi-index $\alpha = (\alpha_1, \dots, \alpha_d) \in \mathbb{N}^d$. -/
@[nolint defsWithUnderscore]
abbrev MultiIndex (d : ℕ) := Fin d → ℕ

/-- The total degree (weight) $|\alpha| = \sum_{i=1}^d \alpha_i$ of a multi-index. -/
@[expose, nolint defsWithUnderscore] def multiWeight {d : ℕ} (w : MultiIndex d) : ℕ :=
  ∑ i : Fin d, w i

/-- The multi-index factorial $\alpha! = \prod_{i=1}^d \alpha_i!$. -/
@[expose, nolint defsWithUnderscore] def multiFactorial {d : ℕ} (w : MultiIndex d) : ℕ :=
  ∏ i : Fin d, Nat.factorial (w i)

/-- The multinomial coefficient $\binom{|\alpha|}{\alpha} = \frac{|\alpha|!}{\alpha!}$. -/
@[expose, nolint defsWithUnderscore] def multinomialCoeff {d : ℕ} (w : MultiIndex d) : ℕ :=
  Nat.factorial (multiWeight w) / multiFactorial w

/-- The $i$-th standard unit multi-index $\epsilon_i \in \mathbb{N}^d$. -/
@[nolint defsWithUnderscore]
def basisIndex {d : ℕ} (i : Fin d) : MultiIndex d :=
  Pi.single i 1

theorem multiWeight_def {d : ℕ} (w : MultiIndex d) :
    multiWeight w = ∑ i : Fin d, w i := by
  unfold multiWeight; rfl

theorem multiFactorial_def {d : ℕ} (w : MultiIndex d) :
    multiFactorial w = ∏ i : Fin d, Nat.factorial (w i) := by
  unfold multiFactorial; rfl

theorem multinomialCoeff_def {d : ℕ} (w : MultiIndex d) :
    multinomialCoeff w = Nat.factorial (multiWeight w) / multiFactorial w := by
  unfold multinomialCoeff; rfl

@[simp]
theorem basisIndex_self {d : ℕ} (i : Fin d) : basisIndex i i = 1 :=
  Pi.single_eq_same i 1

@[simp]
theorem basisIndex_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : basisIndex i j = 0 :=
  Pi.single_eq_of_ne h 1

@[simp]
theorem multiWeight_zero (d : ℕ) : multiWeight (0 : MultiIndex d) = 0 := by
  simp [multiWeight]

@[simp]
theorem multiWeight_add {d : ℕ} (u v : MultiIndex d) :
    multiWeight (u + v) = multiWeight u + multiWeight v := by
  simp [multiWeight, Finset.sum_add_distrib]

@[simp]
theorem multiWeight_basisIndex {d : ℕ} (i : Fin d) :
    multiWeight (basisIndex i) = 1 := by
  simp [multiWeight, basisIndex]

theorem multiWeight_add_basisIndex {d : ℕ} (w : MultiIndex d) (i : Fin d) :
    multiWeight (w + basisIndex i) = multiWeight w + 1 := by
  rw [multiWeight_add, multiWeight_basisIndex]

@[simp]
theorem multiWeight_eq_zero_iff {d : ℕ} {w : MultiIndex d} :
    multiWeight w = 0 ↔ w = 0 := by
  simp [multiWeight, funext_iff]

theorem multiWeight_le_of_le {d : ℕ} {u v : MultiIndex d} (h : u ≤ v) :
    multiWeight u ≤ multiWeight v :=
  Finset.sum_le_sum fun i _ => h i

theorem coord_le_multiWeight {d : ℕ} (w : MultiIndex d) (i : Fin d) :
    w i ≤ multiWeight w :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

@[simp]
theorem multiFactorial_zero (d : ℕ) : multiFactorial (0 : MultiIndex d) = 1 := by
  simp [multiFactorial]

theorem multiFactorial_pos {d : ℕ} (w : MultiIndex d) : 0 < multiFactorial w :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (w i)

@[simp]
theorem multiFactorial_basisIndex {d : ℕ} (i : Fin d) :
    multiFactorial (basisIndex i) = 1 := by
  unfold multiFactorial basisIndex
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem multiFactorial_add_basisIndex {d : ℕ} (w : MultiIndex d) (i : Fin d) :
    multiFactorial (w + basisIndex i) = (w i + 1) * multiFactorial w := by
  unfold multiFactorial basisIndex
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Pi.single_eq_of_ne hji]

theorem multiFactorial_dvd_multiWeight_factorial {d : ℕ} (w : MultiIndex d) :
    multiFactorial w ∣ Nat.factorial (multiWeight w) := by
  unfold multiFactorial multiWeight
  exact Nat.prod_factorial_dvd_factorial_sum Finset.univ w

theorem multinomialCoeff_mul_multiFactorial {d : ℕ} (w : MultiIndex d) :
    multinomialCoeff w * multiFactorial w = Nat.factorial (multiWeight w) :=
  Nat.div_mul_cancel (multiFactorial_dvd_multiWeight_factorial w)

theorem multinomialCoeff_pos {d : ℕ} (w : MultiIndex d) : 0 < multinomialCoeff w :=
  Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (multiFactorial_dvd_multiWeight_factorial w))
    (multiFactorial_pos w)

@[simp]
theorem multinomialCoeff_zero (d : ℕ) : multinomialCoeff (0 : MultiIndex d) = 1 := by
  simp [multinomialCoeff]

/-! ### 2. Finite Sets of Multi-Indices of Fixed or Bounded Weight -/

/-- The finite set of multi-indices $w \in \mathbb{N}^d$ of exact weight $|w| = j$. -/
@[nolint defsWithUnderscore]
def multiIndexWeightFinset (d j : ℕ) : Finset (MultiIndex d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (j + 1)).filter (fun w => multiWeight w = j)

/-- The finite set of multi-indices $w \in \mathbb{N}^d$ of weight $|w| \le N$. -/
@[nolint defsWithUnderscore]
def multiIndexLeFinset (d N : ℕ) : Finset (MultiIndex d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter (fun w => multiWeight w ≤ N)

@[simp]
theorem mem_multiIndexWeightFinset {d j : ℕ} {w : MultiIndex d} :
    w ∈ multiIndexWeightFinset d j ↔ multiWeight w = j := by
  simp only [multiIndexWeightFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hw i
  rw [← hw]
  exact Nat.lt_succ_of_le (coord_le_multiWeight w i)

@[simp]
theorem mem_multiIndexLeFinset {d N : ℕ} {w : MultiIndex d} :
    w ∈ multiIndexLeFinset d N ↔ multiWeight w ≤ N := by
  simp only [multiIndexLeFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hw i
  exact Nat.lt_succ_of_le ((coord_le_multiWeight w i).trans hw)

theorem multiIndexWeightFinset_subset_le {d j N : ℕ} (hj : j ≤ N) :
    multiIndexWeightFinset d j ⊆ multiIndexLeFinset d N := by
  intro w hw
  rw [mem_multiIndexLeFinset]
  rw [mem_multiIndexWeightFinset] at hw
  omega

theorem multiIndexLeFinset_eq_biUnion (d N : ℕ) :
    multiIndexLeFinset d N =
      (Finset.range (N + 1)).biUnion (fun j => multiIndexWeightFinset d j) := by
  ext w
  simp only [mem_multiIndexLeFinset, Finset.mem_biUnion, Finset.mem_range,
    mem_multiIndexWeightFinset]
  constructor
  · intro hw
    exact ⟨multiWeight w, Nat.lt_succ_of_le hw, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact Nat.le_of_lt_succ hj

theorem pairwiseDisjoint_multiIndexWeightFinset (d N : ℕ) :
    Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) (multiIndexWeightFinset d) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rw [mem_multiIndexWeightFinset] at hwi hwj
  exact hij (hwi.symm.trans hwj)

theorem multiWeight_snoc {m : ℕ} (w : MultiIndex m) (l : ℕ) :
    multiWeight (Fin.snoc w l : MultiIndex (m + 1)) = multiWeight w + l := by
  simp [multiWeight, Fin.sum_univ_castSucc]

/-! ### 3. Chu–Vandermonde Identities (Lemmas 3.5 and 3.6) -/

/-- Hockey-stick sum $\sum_{l=0}^j \binom{k + l}{l} = \binom{k + j + 1}{j}$. -/
private theorem sum_choose_add_eq (k j : ℕ) :
    ∑ l ∈ Finset.range (j + 1), Nat.choose (k + l) l = Nat.choose (k + j + 1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (j + 1) = k + j + 1 := by omega
    rw [h1, Nat.choose_succ_succ (k + j + 1) j]

/-- **Lemma 3.5** (Chu–Vandermonde-type identity):
$$\sum_{w_1 + w_2 = j} \binom{k_1 + w_1}{w_1} \binom{k_2 + w_2}{w_2} =
  \binom{k_1 + k_2 + j + 1}{j}.$$ -/
theorem chuVandermonde_two (k₁ k₂ j : ℕ) :
    ∑ l ∈ Finset.range (j + 1),
        Nat.choose (k₁ + l) l * Nat.choose (k₂ + (j - l)) (j - l) =
      Nat.choose (k₁ + k₂ + j + 1) j := by
  induction j generalizing k₁ with
  | zero => simp
  | succ j ih =>
    induction k₁ with
    | zero =>
      simp only [zero_add, Nat.choose_self, one_mul]
      have hsum :
          ∑ l ∈ Finset.range (j + 2), Nat.choose (k₂ + (j + 1 - l)) (j + 1 - l) =
            ∑ m ∈ Finset.range (j + 2), Nat.choose (k₂ + m) m := by
        refine Finset.sum_bij (fun l _ => j + 1 - l) ?_ ?_ ?_ ?_
        · intro l hl
          rw [Finset.mem_range] at hl ⊢
          omega
        · intro l₁ hl₁ l₂ hl₂ h
          rw [Finset.mem_range] at hl₁ hl₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨j + 1 - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro l _
          rfl
      rw [hsum]
      exact sum_choose_add_eq k₂ (j + 1)
    | succ k₁ ihk =>
      have hsplit :
          ∑ l ∈ Finset.range (j + 2),
              Nat.choose (k₁ + 1 + l) l * Nat.choose (k₂ + (j + 1 - l)) (j + 1 - l) =
            (∑ l ∈ Finset.range (j + 1),
                Nat.choose (k₁ + 1 + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l)) +
              Nat.choose (k₂ + (j + 1)) (j + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
          add_comm]
      have hterm :
          ∑ l ∈ Finset.range (j + 1),
              Nat.choose (k₁ + 1 + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l) =
            (∑ l ∈ Finset.range (j + 1),
                Nat.choose (k₁ + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l)) +
              ∑ l ∈ Finset.range (j + 1),
                Nat.choose (k₁ + 1 + l) l * Nat.choose (k₂ + (j - l)) (j - l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hchoose :
            Nat.choose (k₁ + 1 + (l + 1)) (l + 1) =
              Nat.choose (k₁ + (l + 1)) (l + 1) + Nat.choose (k₁ + 1 + l) l := by
          have h1 : k₁ + 1 + (l + 1) = (k₁ + 1 + l) + 1 := by omega
          have h2 : k₁ + (l + 1) = k₁ + 1 + l := by omega
          rw [h1, Nat.choose_succ_succ (k₁ + 1 + l) l, h2, add_comm]
        rw [hchoose, add_mul]
      have hfirst :
          (∑ l ∈ Finset.range (j + 1),
              Nat.choose (k₁ + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l)) +
            Nat.choose (k₂ + (j + 1)) (j + 1) =
          ∑ l ∈ Finset.range (j + 2),
            Nat.choose (k₁ + l) l * Nat.choose (k₂ + (j + 1 - l)) (j + 1 - l) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [add_zero, Nat.choose_zero_right, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
      rw [hsplit, hterm]
      have hassoc :
          ((∑ l ∈ Finset.range (j + 1),
              Nat.choose (k₁ + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l)) +
            ∑ l ∈ Finset.range (j + 1),
              Nat.choose (k₁ + 1 + l) l * Nat.choose (k₂ + (j - l)) (j - l)) +
            Nat.choose (k₂ + (j + 1)) (j + 1) =
          ((∑ l ∈ Finset.range (j + 1),
              Nat.choose (k₁ + (l + 1)) (l + 1) * Nat.choose (k₂ + (j - l)) (j - l)) +
            Nat.choose (k₂ + (j + 1)) (j + 1)) +
          ∑ l ∈ Finset.range (j + 1),
            Nat.choose (k₁ + 1 + l) l * Nat.choose (k₂ + (j - l)) (j - l) := by
        omega
      rw [hassoc, hfirst, ihk, ih (k₁ + 1)]
      have heq1 : k₁ + 1 + k₂ + (j + 1) + 1 = (k₁ + k₂ + (j + 1) + 1) + 1 := by omega
      have heq2 : k₁ + 1 + k₂ + j + 1 = k₁ + k₂ + (j + 1) + 1 := by omega
      rw [heq1, heq2, Nat.choose_succ_succ (k₁ + k₂ + (j + 1) + 1) j, add_comm]

/-- **Lemma 3.6** (Multi-index Chu–Vandermonde-type identity): for $d \ge 1$ and $\alpha \in
\mathbb{N}^d$,
$$\sum_{|w| = j} \prod_{i=1}^d \binom{w_i + \alpha_i}{w_i} = \binom{|\alpha| + j + (d - 1)}{j}.$$ -/
theorem chuVandermonde_multi {d : ℕ} [NeZero d] (α : MultiIndex d) (j : ℕ) :
    ∑ w ∈ multiIndexWeightFinset d j, ∏ i : Fin d, Nat.choose (w i + α i) (w i) =
      Nat.choose (multiWeight α + j + (d - 1)) j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  induction m generalizing j with
  | zero =>
    have hsingleton : multiIndexWeightFinset 1 j = {fun _ => j} := by
      ext w
      simp only [mem_multiIndexWeightFinset, multiWeight, Fin.sum_univ_one, Finset.mem_singleton]
      constructor
      · intro hw; ext i; fin_cases i; exact hw
      · intro hw; subst hw; rfl
    rw [hsingleton, Finset.sum_singleton]
    simp [multiWeight, add_comm]
  | succ m ihm =>
    let e : (MultiIndex (m + 1) × ℕ) ≃ MultiIndex (m + 2) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (Fin.init w, w (Fin.last (m + 1)))
        left_inv := fun p => by
          ext
          · simp [Fin.init_snoc]
          · simp
        right_inv := fun w => Fin.snoc_init_self w }
    let S :=
      (Finset.range (j + 1)).biUnion fun l =>
        (multiIndexWeightFinset (m + 1) l).image fun w' => (w', j - l)
    have hmap : S.map e.toEmbedding = multiIndexWeightFinset (m + 2) j := by
      ext w
      simp only [S, Finset.mem_map, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Equiv.coe_toEmbedding, mem_multiIndexWeightFinset]
      constructor
      · rintro ⟨⟨w', r⟩, ⟨l, hl, u, hu, hpair⟩, rfl⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        change multiWeight (Fin.snoc u (j - l)) = j
        rw [multiWeight_snoc, hu]
        omega
      · intro hw
        refine ⟨(Fin.init w, w (Fin.last (m + 1))), ?_, Fin.snoc_init_self w⟩
        have hw' : multiWeight (Fin.init w) + w (Fin.last (m + 1)) = j := by
          have hsnoc := multiWeight_snoc (Fin.init w) (w (Fin.last (m + 1)))
          rw [Fin.snoc_init_self] at hsnoc
          exact hsnoc.symm.trans hw
        refine ⟨multiWeight (Fin.init w), Nat.lt_succ_of_le (by omega), Fin.init w, rfl, ?_⟩
        ext
        · rfl
        · dsimp; omega
    rw [← hmap, Finset.sum_map]
    have hdisj :
        Set.PairwiseDisjoint (Finset.range (j + 1) : Set ℕ) fun l =>
          (multiIndexWeightFinset (m + 1) l).image fun w' => (w', j - l) := by
      intro l₁ _ l₂ _ hl
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨w', r⟩ h₁ h₂
      simp only [Finset.mem_image, mem_multiIndexWeightFinset, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨u₁, hu₁, rfl, _⟩
      rcases h₂ with ⟨u₂, hu₂, h21, _⟩
      subst h21
      exact hl (hu₁.symm.trans hu₂)
    rw [Finset.sum_biUnion hdisj]
    have hinner :
        ∀ l ∈ Finset.range (j + 1),
          ∑ p ∈ (multiIndexWeightFinset (m + 1) l).image (fun w' => (w', j - l)),
              ∏ i : Fin (m + 2), Nat.choose ((e.toEmbedding p) i + α i) ((e.toEmbedding p) i) =
            Nat.choose (multiWeight (Fin.init α) + l + m) l *
              Nat.choose (α (Fin.last (m + 1)) + (j - l)) (j - l) := by
      intro l _
      rw [Finset.sum_image (by
        intro u₁ _ u₂ _ h
        exact (Prod.mk.inj h).1)]
      have hprod :
          ∀ u : MultiIndex (m + 1),
            ∏ i : Fin (m + 2),
                Nat.choose ((e.toEmbedding (u, j - l)) i + α i) ((e.toEmbedding (u, j - l)) i) =
              (∏ i : Fin (m + 1), Nat.choose (u i + Fin.init α i) (u i)) *
                Nat.choose (α (Fin.last (m + 1)) + (j - l)) (j - l) := by
        intro u
        simp only [e, Equiv.coe_toEmbedding, Equiv.coe_fn_mk, Fin.prod_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def]
        congr 1
        rw [add_comm (j - l)]
      simp_rw [hprod, ← Finset.sum_mul]
      rw [ihm l (Fin.init α), Nat.succ_sub_one]
    refine (Finset.sum_congr rfl hinner).trans ?_
    have hinit : multiWeight (Fin.init α) + α (Fin.last (m + 1)) = multiWeight α := by
      have hsnoc := multiWeight_snoc (Fin.init α) (α (Fin.last (m + 1)))
      rw [Fin.snoc_init_self] at hsnoc
      exact hsnoc.symm
    have hcv := chuVandermonde_two (multiWeight (Fin.init α) + m) (α (Fin.last (m + 1))) j
    have harg : multiWeight (Fin.init α) + m + α (Fin.last (m + 1)) + j + 1 =
        multiWeight α + j + ((m + 1).succ - 1) := by omega
    rw [harg] at hcv
    simp_rw [Nat.add_right_comm (multiWeight (Fin.init α)) m _] at hcv
    exact hcv

/-! ### 4. Simplex Counting Formulas (Section 2) -/

/-- The number of multi-indices $w \in \mathbb{N}^d$ of weight $|w| = j$ is
$\binom{j + d - 1}{d - 1}$. -/
theorem card_multiIndexWeightFinset {d : ℕ} [NeZero d] (j : ℕ) :
    (multiIndexWeightFinset d j).card = Nat.choose (j + d - 1) (d - 1) := by
  have hcv := chuVandermonde_multi (0 : MultiIndex d) j
  simp only [Pi.zero_apply, add_zero, Nat.choose_self, Finset.prod_const_one,
    Finset.sum_const, smul_eq_mul, mul_one, multiWeight_zero, zero_add] at hcv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Nat.succ_sub_one] at hcv ⊢
  have hm1 : j + (m + 1) - 1 = j + m := by omega
  rw [hm1]
  rw [← Nat.choose_symm (Nat.le_add_right j m), Nat.add_sub_cancel_left] at hcv
  exact hcv

/-- Hockey-stick sum formula from Section 2:
$$\sum_{j=0}^N \binom{j + d - 1}{d - 1} = \binom{N + d}{d}.$$ -/
theorem sum_choose_weight_eq (d N : ℕ) [NeZero d] :
    ∑ j ∈ Finset.range (N + 1), Nat.choose (j + d - 1) (d - 1) = Nat.choose (N + d) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Nat.succ_sub_one]
  have hm1 : ∀ j : ℕ, j + (m + 1) - 1 = j + m := fun j => by omega
  simp_rw [hm1]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : N + 1 + (m + 1) = (N + (m + 1)) + 1 := by omega
    have h2 : N + 1 + m = N + (m + 1) := by omega
    rw [h1, h2, Nat.choose_succ_succ (N + (m + 1)) m]
    ring

/-- The number of multi-indices $w \in \mathbb{N}^d$ of weight $|w| \le N$ is
$\binom{N + d}{d}$ (the dimension of $H_N$ in Section 2). -/
theorem card_multiIndexLeFinset {d : ℕ} [NeZero d] (N : ℕ) :
    (multiIndexLeFinset d N).card = Nat.choose (N + d) d := by
  rw [multiIndexLeFinset_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_multiIndexWeightFinset d N)]
  simp_rw [card_multiIndexWeightFinset]
  exact sum_choose_weight_eq d N

/-! ### 5. Exact Diagonal Shift Trace and Asymptotic Ratios (Propositions 3.1 and 3.7) -/

/-- Exact ratio $\binom{N + d - 1}{d - 1} / \binom{N + d}{d} = \frac{d}{N + d}$ for $d \ge 1$. -/
theorem choose_weight_div_choose_le_eq {d : ℕ} [NeZero d] (N : ℕ) :
    (Nat.choose (N + d - 1) (d - 1) : ℝ) / (Nat.choose (N + d) d : ℝ) =
      (d : ℝ) / ((N + d : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Nat.succ_sub_one]
  have hm1 : N + (m + 1) - 1 = N + m := by omega
  rw [hm1]
  have hmul :
      (N + (m + 1)) * Nat.choose (N + m) m = (m + 1) * Nat.choose (N + (m + 1)) (m + 1) := by
    have h1 : N + (m + 1) = (N + m) + 1 := by omega
    rw [h1]
    exact (Nat.add_one_mul_choose_eq (N + m) m).trans (mul_comm _ _)
  have hpos : (0 : ℝ) < Nat.choose (N + (m + 1)) (m + 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left _ _))
  have hnd : ((N + (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcast :
      ((N + (m + 1) : ℕ) : ℝ) * (Nat.choose (N + m) m : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.choose (N + (m + 1)) (m + 1) : ℝ) := by
    exact_mod_cast hmul
  rw [div_eq_div_iff hpos.ne' hnd]
  linarith

/-- Følner ratio bound in Proposition 3.1:
$$\lim_{N \to \infty} \frac{\binom{N + d - 1}{d - 1}}{\binom{N + d}{d}} = 0.$$ -/
theorem folner_ratio_tendsto_zero {d : ℕ} [NeZero d] :
    Tendsto (fun N : ℕ => (Nat.choose (N + d - 1) (d - 1) : ℝ) / (Nat.choose (N + d) d : ℝ))
      atTop (𝓝 0) := by
  simp_rw [choose_weight_div_choose_le_eq]
  have h1 : Tendsto (fun N : ℕ => ((N + d : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat d)
  exact tendsto_const_nhds.div_atTop h1

/-- Auxiliary product-of-choose identity for a fixed multi-index pair $(w, \alpha)$:
$$\frac{|w|!}{w!} \cdot \frac{(w + \alpha)!}{(|w| + |\alpha|)!} =
  \frac{|w|!\,\alpha!}{(|w| + |\alpha|)!} \prod_{i=1}^d \binom{w_i + \alpha_i}{w_i}.$$ -/
private theorem weight_factorial_ratio_eq_prod_choose {d : ℕ} (w α : MultiIndex d) :
    (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
        ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) =
      (Nat.factorial (multiWeight w) : ℝ) * (multiFactorial α : ℝ) /
          (Nat.factorial (multiWeight α + multiWeight w) : ℝ) *
        ∏ i : Fin d, (Nat.choose (w i + α i) (w i) : ℝ) := by
  have hchoose :
      ∀ i : Fin d, (Nat.factorial (w i + α i) : ℝ) =
        Nat.factorial (w i) * Nat.factorial (α i) * (Nat.choose (w i + α i) (w i) : ℝ) := by
    intro i
    have hnat :
        Nat.factorial (w i + α i) =
          Nat.factorial (w i) * Nat.factorial (α i) * Nat.choose (w i + α i) (w i) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (w i) (α i))
      simp only [Nat.add_sub_cancel_left] at h
      linarith
    exact_mod_cast hnat
  have hfact :
      (multiFactorial (w + α) : ℝ) =
        (multiFactorial w : ℝ) * (multiFactorial α : ℝ) *
          ∏ i : Fin d, (Nat.choose (w i + α i) (w i) : ℝ) := by
    simp only [multiFactorial, Pi.add_apply, Nat.cast_prod, hchoose, Finset.prod_mul_distrib]
  have hw_pos : (multiFactorial w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_pos w).ne'
  have hwa : multiWeight (w + α) = multiWeight α + multiWeight w := by
    rw [multiWeight_add, add_comm]
  rw [hwa, hfact]
  field_simp

/-- Exact finite-$N$ trace formula in Proposition 3.7:
$$\sum_{|w| \le N} \|S^\alpha e_w\|^2 =
  \frac{\alpha!}{(|\alpha| + d - 1)!}
    \sum_{j=0}^N \frac{(|\alpha| + j + d - 1)!}{(|\alpha| + j)!}.$$ -/
theorem trace_shift_diag_exact {d : ℕ} [NeZero d] (α : MultiIndex d) (N : ℕ) :
    ∑ w ∈ multiIndexLeFinset d N,
        (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
          ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) =
      ((multiFactorial α : ℝ) / (Nat.factorial (multiWeight α + d - 1) : ℝ)) *
        ∑ j ∈ Finset.range (N + 1),
          ((Nat.factorial (multiWeight α + j + d - 1) : ℝ) /
            (Nat.factorial (multiWeight α + j) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hm1 : ∀ x : ℕ, x + (m + 1) - 1 = x + m := fun x => by omega
  simp_rw [hm1]
  rw [multiIndexLeFinset_eq_biUnion,
    Finset.sum_biUnion (pairwiseDisjoint_multiIndexWeightFinset (m + 1) N)]
  have hlayer :
      ∀ j ∈ Finset.range (N + 1),
        ∑ w ∈ multiIndexWeightFinset (m + 1) j,
            (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
              ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) =
          ((multiFactorial α : ℝ) / (Nat.factorial (multiWeight α + m) : ℝ)) *
            ((Nat.factorial (multiWeight α + j + m) : ℝ) /
              (Nat.factorial (multiWeight α + j) : ℝ)) := by
    intro j _
    have hterm :
        ∀ w ∈ multiIndexWeightFinset (m + 1) j,
          (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
              ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) =
            ((Nat.factorial j : ℝ) * (multiFactorial α : ℝ) /
                (Nat.factorial (multiWeight α + j) : ℝ)) *
              ∏ i : Fin (m + 1), (Nat.choose (w i + α i) (w i) : ℝ) := by
      intro w hw
      rw [mem_multiIndexWeightFinset] at hw
      rw [weight_factorial_ratio_eq_prod_choose, hw]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hcv :
        (∑ w ∈ multiIndexWeightFinset (m + 1) j,
            ∏ i : Fin (m + 1), (Nat.choose (w i + α i) (w i) : ℝ)) =
          (Nat.choose (multiWeight α + j + m) j : ℝ) := by
      exact_mod_cast chuVandermonde_multi α j
    rw [hcv]
    have hchoose :
        (Nat.choose (multiWeight α + j + m) j : ℝ) * (Nat.factorial j : ℝ) *
            (Nat.factorial (multiWeight α + m) : ℝ) =
          (Nat.factorial (multiWeight α + j + m) : ℝ) := by
      have hnat :
          Nat.choose (multiWeight α + j + m) j * Nat.factorial j *
              Nat.factorial (multiWeight α + m) =
            Nat.factorial (multiWeight α + j + m) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ multiWeight α + j + m)
        have hsub : multiWeight α + j + m - j = multiWeight α + m := by omega
        rwa [hsub] at h
      exact_mod_cast hnat
    have hden1 : (Nat.factorial (multiWeight α + j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden2 : (Nat.factorial (multiWeight α + m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc
      ((Nat.factorial j : ℝ) * (multiFactorial α : ℝ) /
            (Nat.factorial (multiWeight α + j) : ℝ)) *
          (Nat.choose (multiWeight α + j + m) j : ℝ)
        = (multiFactorial α : ℝ) / (Nat.factorial (multiWeight α + m) : ℝ) *
            ((Nat.choose (multiWeight α + j + m) j : ℝ) * (Nat.factorial j : ℝ) *
              (Nat.factorial (multiWeight α + m) : ℝ)) /
            (Nat.factorial (multiWeight α + j) : ℝ) := by
            field_simp
      _ = ((multiFactorial α : ℝ) / (Nat.factorial (multiWeight α + m) : ℝ)) *
            ((Nat.factorial (multiWeight α + j + m) : ℝ) /
              (Nat.factorial (multiWeight α + j) : ℝ)) := by
            rw [hchoose]
            ring
  rw [Finset.sum_congr rfl hlayer, ← Finset.mul_sum]

/-- Hockey-stick identity for shifted factorial ratios:
$$\sum_{j=0}^N \frac{(a + j + d - 1)!}{(a + j)!} =
  (d - 1)! \left(\binom{a + N + d}{d} - \binom{a + d - 1}{d}\right).$$ -/
private theorem sum_shifted_factorial_ratio (a d N : ℕ) [NeZero d] :
    ∑ j ∈ Finset.range (N + 1),
        ((Nat.factorial (a + j + d - 1) : ℝ) / (Nat.factorial (a + j) : ℝ)) =
      (Nat.factorial (d - 1) : ℝ) *
        ((Nat.choose (a + N + d) d : ℝ) - (Nat.choose (a + d - 1) d : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hm1 : ∀ x : ℕ, x + (m + 1) - 1 = x + m := fun x => by omega
  simp_rw [hm1]
  have hterm :
      ∀ j : ℕ, ((Nat.factorial (a + j + m) : ℝ) / (Nat.factorial (a + j) : ℝ)) =
        (Nat.factorial m : ℝ) * (Nat.choose (a + j + m) m : ℝ) := by
    intro j
    have hnat :
        Nat.choose (a + j + m) m * Nat.factorial m * Nat.factorial (a + j) =
          Nat.factorial (a + j + m) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ a + j + m)
      have hsub : a + j + m - m = a + j := by omega
      rwa [hsub] at h
    have hcast :
        (Nat.choose (a + j + m) m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial (a + j) : ℝ) =
          (Nat.factorial (a + j + m) : ℝ) := by
      exact_mod_cast hnat
    have hden : (Nat.factorial (a + j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff hden]
    linarith
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    have h1 : a + 0 + m = a + m := by omega
    have h2 : a + 0 + (m + 1) = (a + m) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (a + m) m]
    push_cast
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + (N + 1) + m = a + N + (m + 1) := by omega
    have h2 : a + (N + 1) + (m + 1) = (a + N + (m + 1)) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (a + N + (m + 1)) m]
    push_cast
    ring

private theorem choose_mul_factorial_eq_prod (x d : ℕ) :
    Nat.choose (x + d) d * Nat.factorial d = ∏ r ∈ Finset.range d, (x + r + 1) := by
  induction d with
  | zero => simp
  | succ m ihm =>
    rw [Finset.prod_range_succ, ← ihm]
    have h1 : x + (m + 1) = (x + m) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    have h2 := Nat.add_one_mul_choose_eq (x + m) m
    have h3 : (m + 1) * Nat.choose (x + m + 1) (m + 1) =
        (x + m + 1) * Nat.choose (x + m) m := by
      linarith
    calc
      Nat.choose (x + m + 1) (m + 1) * ((m + 1) * Nat.factorial m)
        = ((m + 1) * Nat.choose (x + m + 1) (m + 1)) * Nat.factorial m := by ring
      _ = ((x + m + 1) * Nat.choose (x + m) m) * Nat.factorial m := by rw [h3]
      _ = Nat.choose (x + m) m * Nat.factorial m * (x + m + 1) := by ring

/-- Polynomial ratio $\binom{a + N + d}{d} / \binom{N + d}{d} \to 1$ as $N \to \infty$. -/
private theorem choose_shift_div_choose_tendsto_one (a d : ℕ) :
    Tendsto (fun N : ℕ => (Nat.choose (a + N + d) d : ℝ) / (Nat.choose (N + d) d : ℝ))
      atTop (𝓝 1) := by
  have hfactor :
      ∀ r : ℕ,
        Tendsto (fun N : ℕ => ((a + N + r + 1 : ℕ) : ℝ) / ((N + r + 1 : ℕ) : ℝ))
          atTop (𝓝 1) := by
    intro r
    have hsplit :
        ∀ N : ℕ, ((a + N + r + 1 : ℕ) : ℝ) / ((N + r + 1 : ℕ) : ℝ) =
          1 + (a : ℝ) / ((N + r + 1 : ℕ) : ℝ) := by
      intro N
      have hden : ((N + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnum : ((a + N + r + 1 : ℕ) : ℝ) = (a : ℝ) + ((N + r + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hnum, div_eq_iff hden]
      field_simp
      ring
    simp_rw [hsplit]
    have hinf : Tendsto (fun N : ℕ => ((N + r + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (r + 1))
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hinf)
  have hprod_lim :
      ∀ m : ℕ,
        Tendsto (fun N : ℕ => ∏ r ∈ Finset.range m,
            (((a + N + r + 1 : ℕ) : ℝ) / ((N + r + 1 : ℕ) : ℝ)))
          atTop (𝓝 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.prod_range_succ]
      simpa using ihm.mul (hfactor m)
  have hprod :
      ∀ N : ℕ, (Nat.choose (a + N + d) d : ℝ) / (Nat.choose (N + d) d : ℝ) =
        ∏ r ∈ Finset.range d, (((a + N + r + 1 : ℕ) : ℝ) / ((N + r + 1 : ℕ) : ℝ)) := by
    intro N
    have hnum : (Nat.choose (a + N + d) d : ℝ) * (Nat.factorial d : ℝ) =
        ∏ r ∈ Finset.range d, ((a + N + r + 1 : ℕ) : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_prod (a + N) d
    have hden : (Nat.choose (N + d) d : ℝ) * (Nat.factorial d : ℝ) =
        ∏ r ∈ Finset.range d, ((N + r + 1 : ℕ) : ℝ) := by
      exact_mod_cast choose_mul_factorial_eq_prod N d
    have hdf : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hc : (Nat.choose (N + d) d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left d N)).ne'
    rw [Finset.prod_div_distrib, ← hnum, ← hden]
    field_simp
  simp_rw [hprod]
  exact hprod_lim d

/-- Lower bound $N + 1 \le \binom{N + d}{d}$ for $d \ge 1$. -/
theorem add_one_le_choose_add (d N : ℕ) [NeZero d] :
    N + 1 ≤ Nat.choose (N + d) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  induction m with
  | zero => simp
  | succ m ihm =>
    have hle : Nat.choose (N + (m + 1)) (m + 1) ≤ Nat.choose (N + (m + 2)) (m + 2) := by
      have h1 : N + (m + 2) = (N + (m + 1)) + 1 := by omega
      rw [h1, Nat.choose_succ_succ (N + (m + 1)) (m + 1)]
      exact Nat.le_add_right _ _
    exact ihm.trans hle

/-- Asymptotic diagonal shift trace limit in Proposition 3.7:
$$\lim_{N \to \infty} \frac{\sum_{|w| \le N} \|S^\alpha e_w\|^2}{\binom{N + d}{d}} =
  \frac{(d - 1)!\,\alpha!}{(d - 1 + |\alpha|)!}.$$ -/
theorem trace_shift_diag_ratio_tendsto {d : ℕ} [NeZero d] (α : MultiIndex d) :
    Tendsto
      (fun N : ℕ =>
        (∑ w ∈ multiIndexLeFinset d N,
            (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
              ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ))) /
          (Nat.choose (N + d) d : ℝ))
      atTop
      (𝓝 ((Nat.factorial (d - 1) : ℝ) * (multiFactorial α : ℝ) /
        (Nat.factorial (d - 1 + multiWeight α) : ℝ))) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hrew :
      ∀ N : ℕ,
        (∑ w ∈ multiIndexLeFinset d N,
            (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
              ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ))) /
          (Nat.choose (N + d) d : ℝ) =
          ((Nat.factorial (d - 1) : ℝ) * (multiFactorial α : ℝ) /
              (Nat.factorial (d - 1 + multiWeight α) : ℝ)) *
            ((Nat.choose (multiWeight α + N + d) d : ℝ) / (Nat.choose (N + d) d : ℝ) -
              (Nat.choose (multiWeight α + d - 1) d : ℝ) / (Nat.choose (N + d) d : ℝ)) := by
    intro N
    rw [trace_shift_diag_exact α N, sum_shifted_factorial_ratio (multiWeight α) d N]
    have hcomm : multiWeight α + d - 1 = d - 1 + multiWeight α := by omega
    rw [hcomm]
    ring
  simp_rw [hrew]
  have h1 := choose_shift_div_choose_tendsto_one (multiWeight α) d
  have hchoose_inf : Tendsto (fun N : ℕ => (Nat.choose (N + d) d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun N => add_one_le_choose_add d N) (tendsto_add_atTop_nat 1))
  have h2 :
      Tendsto
        (fun N : ℕ => (Nat.choose (multiWeight α + d - 1) d : ℝ) / (Nat.choose (N + d) d : ℝ))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hchoose_inf
  simpa using tendsto_const_nhds.mul (h1.sub h2)

end Papers.arxiv_2508_00708
