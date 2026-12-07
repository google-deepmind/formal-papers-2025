module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, "A Note on Exact State
   Visit Probabilities in Two-State Markov Chains", arXiv:2502.03073 (v2),
   https://arxiv.org/abs/2502.03073. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import TauCeti.Combinatorics.Enumerative.TransitionCount

/-!
# Exact Path Enumeration and Transition-Set Combinatorics for Binary Markov Trajectories

Lean formalization (under standard Lean axioms) of the combinatorial path-enumeration engine of
Mohammad Taha Shah, *A Note on Exact State Visit Probabilities in Two-State Markov Chains*
(`arXiv:2502.03073v2`, `ArticleTemplate.tex`), built over
`Combinatorics.weakCompositions` and `Combinatorics.posCompositionsOfLength` from
`PaperLib.Combinatorics.Enumerative.WeakComposition` together with `Function.occCount` and
`TauCeti.transitionCount` from `TauCeti.Combinatorics.Enumerative.TransitionCount`.

- **Stars-and-bars weak and positive composition cardinalities**: Exact binomial cardinalities
  `#(weakCompositions (n + 1) m) = (m + n).choose n`,
  `#(weakCompositions n m) = (m + n - 1).choose (n - 1)` (`1 ≤ n`), and
  `#(posCompositionsOfLength (j + 1) (m + 1)) = m.choose j`, together with the explicit evaluation
  `weakCompositions 2 2 = {[2, 0], [1, 1], [0, 2]}` of cardinality `3`.
- **Binary trajectories, transition sets, and conservation laws**: Trajectory sets
  `binaryTrajectories`, `binaryStatePaths`, and `binaryTransitionSetPaths` on
  `Fin (n + 1) → Fin 2`, occurrence-count conservation `occCount_zero_add_occCount_one`, and exact
  determination of all four transition counts `(0 → 0, 0 → 1, 1 → 0, 1 → 1)` and summation bounds
  for `1 ≤ k ≤ n` across all four endpoint pairs `(1, 0)`, `(1, 1)`, `(0, 1)`, `(0, 0)`.
- **Exact binomial-product cardinalities and weighted trajectory sums**: Closed-form product-of-
  binomials counts for `binaryTransitionSetPaths n a b k j` across all four endpoint pairs,
  boundary evaluations (`k = 0`, `k = n + 1`, `n + 1 < k`) on `binaryStatePaths`, endpoint-resolved
  weighted trajectory sums over any commutative semiring `R`, and the `N = 8, k = 4` (`n = 7`)
  worked-example path counts (`1, 9, 9, 1`, summing to `20`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2502_03073`:

- `card_weakCompositions_succ`, `card_weakCompositions`,
  `card_posCompositionsOfLength_succ`, `weakCompositions_two_two`,
  `card_weakCompositions_two_two`.
- `binaryTrajectories`, `binaryTrajectories_def`,
  `mem_binaryTrajectories_iff`, `binaryStatePaths`,
  `binaryStatePaths_def`, `mem_binaryStatePaths_iff`,
  `sum_binaryStatePaths_eq_add`, `binaryTransitionSetPaths`,
  `binaryTransitionSetPaths_def`, `mem_binaryTransitionSetPaths_iff`,
  `mem_binaryTransitionSetPaths_one_iff`,
  `mem_binaryTransitionSetPaths_zero_iff`.
- `occCount_zero_add_occCount_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_one_zero`,
  `transitionCount_of_mem_binaryTransitionSetPaths_one_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_zero_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_zero_zero`.
- `card_binaryTransitionSetPaths_one_zero`,
  `card_binaryTransitionSetPaths_one_one`,
  `card_binaryTransitionSetPaths_zero_one`,
  `card_binaryTransitionSetPaths_zero_zero`.
- `sum_prod_binaryStatePaths_one_zero_visits`,
  `sum_prod_binaryStatePaths_zero_zero_visits`,
  `sum_prod_binaryStatePaths_one_all_visits`,
  `sum_prod_binaryStatePaths_zero_all_visits`,
  `sum_prod_binaryStatePaths_of_gt`,
  `sum_prod_binaryTrajectories_one_zero`,
  `sum_prod_binaryTrajectories_one_one`,
  `sum_prod_binaryTrajectories_zero_one`,
  `sum_prod_binaryTrajectories_zero_zero`.
- `card_binaryTransitionSetPaths_fig2_j1`,
  `card_binaryTransitionSetPaths_fig2_j2`,
  `card_binaryTransitionSetPaths_fig2_j3`,
  `card_binaryTransitionSetPaths_fig2_j4`,
  `card_binaryTrajectories_seven_one_zero_four`,
  `sum_prod_binaryTrajectories_seven_one_zero_four`.

## Source correspondence

Source file: `ArticleTemplate.tex` (`arXiv:2502.03073v2`):

- Proof of Theorem 1 (line 157) and Section 3 (lines 224–228):
  `card_weakCompositions_succ`, `card_weakCompositions`, `card_posCompositionsOfLength_succ`,
  `weakCompositions_two_two`, `card_weakCompositions_two_two`.
- Proof of Theorem 1 (Equations (2)–(5), lines 138–162): `binaryTrajectories`, `binaryStatePaths`,
  `sum_binaryStatePaths_eq_add`, `binaryTransitionSetPaths`, `occCount_zero_add_occCount_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_one_zero`,
  `transitionCount_of_mem_binaryTransitionSetPaths_one_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_zero_one`,
  `transitionCount_of_mem_binaryTransitionSetPaths_zero_zero`,
  `card_binaryTransitionSetPaths_one_zero`, `card_binaryTransitionSetPaths_one_one`,
  `card_binaryTransitionSetPaths_zero_one`, `card_binaryTransitionSetPaths_zero_zero`,
  `sum_prod_binaryStatePaths_one_zero_visits`, `sum_prod_binaryStatePaths_zero_zero_visits`,
  `sum_prod_binaryStatePaths_one_all_visits`, `sum_prod_binaryStatePaths_zero_all_visits`,
  `sum_prod_binaryStatePaths_of_gt`, `sum_prod_binaryTrajectories_one_zero`,
  `sum_prod_binaryTrajectories_one_one`, `sum_prod_binaryTrajectories_zero_one`,
  `sum_prod_binaryTrajectories_zero_zero`.
- Section 3 (Equation (6)) and Figure 2 (`k = 4, N = 8`, i.e. `n = 7`):
  `card_binaryTransitionSetPaths_fig2_j1`, `card_binaryTransitionSetPaths_fig2_j2`,
  `card_binaryTransitionSetPaths_fig2_j3`, `card_binaryTransitionSetPaths_fig2_j4`,
  `card_binaryTrajectories_seven_one_zero_four`,
  `sum_prod_binaryTrajectories_seven_one_zero_four`.
-/

public section

open Combinatorics
open scoped Finset

namespace Papers.arxiv_2502_03073

/-! ### Stars-and-bars cardinalities for weak and positive compositions -/

private lemma sum_range_add_choose (m n : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (j + n).choose n = (m + (n + 1)).choose (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (n + 1) = m + n + 1 := by omega
    have h2 : m + 1 + n = m + n + 1 := by omega
    have h3 : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
    rw [h1, h2, h3, add_comm, ← Nat.choose_succ_succ]

/-- Stars-and-bars cardinality for `weakCompositions (n + 1) m`: there are `(m + n).choose n`
weak compositions of `m` into `n + 1` nonnegative parts. -/
theorem card_weakCompositions_succ (n m : ℕ) :
    #(weakCompositions (n + 1) m) = (m + n).choose n := by
  induction n generalizing m with
  | zero =>
    rw [zero_add, weakCompositions_one_left, Finset.card_singleton, add_zero,
      Nat.choose_zero_right]
  | succ n ih =>
    rw [weakCompositions_succ_left, Finset.card_biUnion]
    · have hcongr :
          ∑ k ∈ Finset.range (m + 1),
            #((weakCompositions (n + 1) (m - k)).image (List.cons k)) =
          ∑ k ∈ Finset.range (m + 1), (m - k + n).choose n := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih]
      have hrefl := (Finset.sum_range_reflect (fun j ↦ (j + n).choose n) (m + 1)).symm
      simp only [Nat.add_sub_cancel] at hrefl
      rw [hcongr, ← hrefl, sum_range_add_choose]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm

/-- Stars-and-bars cardinality for `weakCompositions n m` with `1 ≤ n`: there are
`(m + n - 1).choose (n - 1)` weak compositions of `m` into `n` nonnegative parts. -/
theorem card_weakCompositions {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    #(weakCompositions n m) = (m + n - 1).choose (n - 1) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  have hmn_eq : m + (n - 1) = m + n - 1 := by omega
  conv_lhs => rw [hn_eq]
  rw [card_weakCompositions_succ, hmn_eq]

private lemma list_sum_map_add_one (L : List ℕ) :
    (L.map (· + 1)).sum = L.sum + L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

private lemma list_map_sub_one_map_add_one {K : List ℕ} (hpos : ∀ k ∈ K, 1 ≤ k) :
    (K.map (· - 1)).map (· + 1) = K := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hsub : a - 1 + 1 = a := by omega
    simp only [List.map_cons, hsub, ih (fun k hk ↦ hpos k (List.mem_cons_of_mem a hk))]

/-- Stars-and-bars cardinality for positive compositions of fixed length: there are `m.choose j`
positive integer compositions of `m + 1` of exact length `j + 1`. -/
theorem card_posCompositionsOfLength_succ (j m : ℕ) :
    #(posCompositionsOfLength (j + 1) (m + 1)) = m.choose j := by
  by_cases hjm : j ≤ m
  · have himg :
        posCompositionsOfLength (j + 1) (m + 1) =
          (weakCompositions (j + 1) (m - j)).image (List.map (· + 1)) := by
      ext K
      simp only [mem_posCompositionsOfLength_iff, Finset.mem_image, mem_weakCompositions_iff]
      constructor
      · rintro ⟨hlen, hpos, hsum⟩
        refine ⟨K.map (· - 1), ⟨?_, ?_⟩, list_map_sub_one_map_add_one hpos⟩
        · rw [List.length_map, hlen]
        · have hmap := congrArg List.sum (list_map_sub_one_map_add_one hpos)
          rw [list_sum_map_add_one, List.length_map, hlen, hsum] at hmap
          omega
      · rintro ⟨L, ⟨hLlen, hLsum⟩, rfl⟩
        refine ⟨by rw [List.length_map, hLlen], ?_, ?_⟩
        · intro k hk
          rcases List.mem_map.mp hk with ⟨a, _, rfl⟩
          omega
        · rw [list_sum_map_add_one, hLsum, hLlen]
          omega
    have hinj : Function.Injective (List.map (· + 1 : ℕ → ℕ)) :=
      List.map_injective_iff.mpr fun _ _ h ↦ by omega
    have hsub : m - j + j = m := by omega
    rw [himg, Finset.card_image_of_injective _ hinj, card_weakCompositions_succ, hsub]
  · rw [posCompositionsOfLength_eq_empty_of_lt (by omega), Finset.card_empty,
      Nat.choose_eq_zero_of_lt (by omega)]

/-- The weak compositions of `2` into `2` nonnegative parts are `[2, 0]`, `[1, 1]`, and `[0, 2]`. -/
theorem weakCompositions_two_two : weakCompositions 2 2 = {[2, 0], [1, 1], [0, 2]} := by
  rw [weakCompositions_succ_left]
  have hrange : Finset.range 3 = {0, 1, 2} := by decide
  rw [hrange, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
  simp only [Nat.sub_zero, Nat.reduceSub, weakCompositions_one_left, Finset.image_singleton]
  ext K
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- There are exactly `3` weak compositions of `2` into `2` nonnegative parts. -/
theorem card_weakCompositions_two_two : #(weakCompositions 2 2) = 3 := by
  rw [card_weakCompositions_succ]
  decide

/-! ### Binary trajectory sets and transition-count conservation on `Fin (n + 1) → Fin 2` -/

/-- The finite set of binary trajectories `w : Fin (n + 1) → Fin 2` starting at `w 0 = a`,
ending at `w (Fin.last n) = b`, and visiting state `1` exactly `k` times. -/
noncomputable def binaryTrajectories (n : ℕ) (a b : Fin 2) (k : ℕ) :
    Finset (Fin (n + 1) → Fin 2) :=
  Finset.univ.filter fun w ↦ w 0 = a ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k

/-- Definitional unfolding of `Papers.arxiv_2502_03073.binaryTrajectories`. -/
theorem binaryTrajectories_def (n : ℕ) (a b : Fin 2) (k : ℕ) :
    binaryTrajectories n a b k =
      Finset.univ.filter fun w ↦ w 0 = a ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k := by
  rfl

@[simp, grind =]
theorem mem_binaryTrajectories_iff {n : ℕ} {a b : Fin 2} {k : ℕ} {w : Fin (n + 1) → Fin 2} :
    w ∈ binaryTrajectories n a b k ↔
      w 0 = a ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k := by
  simp [binaryTrajectories]

/-- The finite set of binary state paths `w : Fin (n + 1) → Fin 2` starting at `w 0 = a` and
visiting state `1` exactly `k` times. -/
noncomputable def binaryStatePaths (n : ℕ) (a : Fin 2) (k : ℕ) :
    Finset (Fin (n + 1) → Fin 2) :=
  Finset.univ.filter fun w ↦ w 0 = a ∧ Function.occCount w 1 = k

/-- Definitional unfolding of `Papers.arxiv_2502_03073.binaryStatePaths`. -/
theorem binaryStatePaths_def (n : ℕ) (a : Fin 2) (k : ℕ) :
    binaryStatePaths n a k =
      Finset.univ.filter fun w ↦ w 0 = a ∧ Function.occCount w 1 = k := by
  rfl

@[simp, grind =]
theorem mem_binaryStatePaths_iff {n : ℕ} {a : Fin 2} {k : ℕ} {w : Fin (n + 1) → Fin 2} :
    w ∈ binaryStatePaths n a k ↔ w 0 = a ∧ Function.occCount w 1 = k := by
  simp [binaryStatePaths]

private lemma eq_zero_or_one_fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma eq_or_eq_one_sub_fin2 (x a : Fin 2) : x = a ∨ x = 1 - a := by
  fin_cases x <;> fin_cases a <;> decide

/-- Splitting a sum over `binaryStatePaths n a k` according to whether the final state
`w (Fin.last n)` equals `0` or `1`. -/
theorem sum_binaryStatePaths_eq_add {M : Type*} [AddCommMonoid M] (n : ℕ) (a : Fin 2) (k : ℕ)
    (f : (Fin (n + 1) → Fin 2) → M) :
    ∑ w ∈ binaryStatePaths n a k, f w =
      (∑ w ∈ binaryTrajectories n a 0 k, f w) + ∑ w ∈ binaryTrajectories n a 1 k, f w := by
  have hunion :
      binaryStatePaths n a k = binaryTrajectories n a 0 k ∪ binaryTrajectories n a 1 k := by
    ext w
    simp only [mem_binaryStatePaths_iff, Finset.mem_union, mem_binaryTrajectories_iff]
    rcases eq_zero_or_one_fin2 (w (Fin.last n)) with hlast | hlast <;> simp [hlast]
  have hdisj : Disjoint (binaryTrajectories n a 0 k) (binaryTrajectories n a 1 k) := by
    refine Finset.disjoint_left.mpr fun w hw0 hw1 ↦ ?_
    rw [mem_binaryTrajectories_iff] at hw0 hw1
    have h01 : (0 : Fin 2) = 1 := hw0.2.1.symm.trans hw1.2.1
    exact absurd h01 (by decide)
  rw [hunion, Finset.sum_union hdisj]

/-- The finite set of binary trajectories in `binaryTrajectories n a b k` having exactly `j`
transitions out of the initial state `a` into the opposite state `1 - a`. -/
noncomputable def binaryTransitionSetPaths (n : ℕ) (a b : Fin 2) (k j : ℕ) :
    Finset (Fin (n + 1) → Fin 2) :=
  (binaryTrajectories n a b k).filter fun w ↦ TauCeti.transitionCount w a (1 - a) = j

/-- Definitional unfolding of `Papers.arxiv_2502_03073.binaryTransitionSetPaths`. -/
theorem binaryTransitionSetPaths_def (n : ℕ) (a b : Fin 2) (k j : ℕ) :
    binaryTransitionSetPaths n a b k j =
      (binaryTrajectories n a b k).filter fun w ↦ TauCeti.transitionCount w a (1 - a) = j := by
  rfl

@[simp, grind =]
theorem mem_binaryTransitionSetPaths_iff {n : ℕ} {a b : Fin 2} {k j : ℕ}
    {w : Fin (n + 1) → Fin 2} :
    w ∈ binaryTransitionSetPaths n a b k j ↔
      w ∈ binaryTrajectories n a b k ∧ TauCeti.transitionCount w a (1 - a) = j := by
  simp [binaryTransitionSetPaths]

/-- Membership characterization for `binaryTransitionSetPaths n 1 b k j`: initial state `1`,
final state `b`, `k` visits to `1`, and `j` transitions `1 → 0`. -/
theorem mem_binaryTransitionSetPaths_one_iff {n : ℕ} {b : Fin 2} {k j : ℕ}
    {w : Fin (n + 1) → Fin 2} :
    w ∈ binaryTransitionSetPaths n 1 b k j ↔
      w 0 = 1 ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k ∧
        TauCeti.transitionCount w 1 0 = j := by
  rw [mem_binaryTransitionSetPaths_iff, mem_binaryTrajectories_iff]
  change (w 0 = 1 ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k) ∧
      TauCeti.transitionCount w 1 0 = j ↔ _
  tauto

/-- Membership characterization for `binaryTransitionSetPaths n 0 b k j`: initial state `0`,
final state `b`, `k` visits to `1`, and `j` transitions `0 → 1`. -/
theorem mem_binaryTransitionSetPaths_zero_iff {n : ℕ} {b : Fin 2} {k j : ℕ}
    {w : Fin (n + 1) → Fin 2} :
    w ∈ binaryTransitionSetPaths n 0 b k j ↔
      w 0 = 0 ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k ∧
        TauCeti.transitionCount w 0 1 = j := by
  rw [mem_binaryTransitionSetPaths_iff, mem_binaryTrajectories_iff]
  change (w 0 = 0 ∧ w (Fin.last n) = b ∧ Function.occCount w 1 = k) ∧
      TauCeti.transitionCount w 0 1 = j ↔ _
  tauto

/-- Occurrence-count conservation on `Fin (n + 1) → Fin 2`: the number of visits to `0` plus the
number of visits to `1` equals `n + 1`. -/
theorem occCount_zero_add_occCount_one {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    Function.occCount w 0 + Function.occCount w 1 = n + 1 := by
  have hmem : ∀ i : Fin (n + 1), w i ∈ ({0, 1} : Finset (Fin 2)) := fun i ↦ by
    rcases eq_zero_or_one_fin2 (w i) with h | h <;> simp [h]
  have hsum := Function.sum_occCount_eq_card w hmem
  rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Nat.card_fin] at hsum
  exact hsum

private lemma transitionCount_out_eq {n : ℕ} (w : Fin (n + 1) → Fin 2) (a : Fin 2) :
    TauCeti.transitionCount w a 0 + TauCeti.transitionCount w a 1 +
      (if w (Fin.last n) = a then 1 else 0) = Function.occCount w a := by
  have hS : ∀ i : Fin n, w i.succ ∈ ({0, 1} : Finset (Fin 2)) := fun i ↦ by
    rcases eq_zero_or_one_fin2 (w i.succ) with h | h <;> simp [h]
  have hsum := TauCeti.sum_transitionCount_right w hS a
  rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hsum
  rw [hsum, Function.occCount_castSucc]

private lemma transitionCount_in_eq {n : ℕ} (w : Fin (n + 1) → Fin 2) (b : Fin 2) :
    TauCeti.transitionCount w 0 b + TauCeti.transitionCount w 1 b +
      (if w 0 = b then 1 else 0) = Function.occCount w b := by
  have hS : ∀ i : Fin n, w i.castSucc ∈ ({0, 1} : Finset (Fin 2)) := fun i ↦ by
    rcases eq_zero_or_one_fin2 (w i.castSucc) with h | h <;> simp [h]
  have hsum := TauCeti.sum_transitionCount_left w hS b
  rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hsum
  rw [hsum, Function.occCount_succ]

private lemma eq_const_of_transitionCount_eq_zero {n : ℕ} {w : Fin (n + 1) → Fin 2} {a : Fin 2}
    (h0 : w 0 = a) (ht : TauCeti.transitionCount w a (1 - a) = 0) :
    w = fun _ ↦ a := by
  rw [TauCeti.transitionCount_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at ht
  funext i
  induction i using Fin.induction with
  | zero => exact h0
  | succ m ih =>
    have hnot : ¬ (w m.castSucc = a ∧ w m.succ = 1 - a) := ht (Finset.mem_univ m)
    rcases eq_or_eq_one_sub_fin2 (w m.succ) a with h | h
    · exact h
    · exact False.elim (hnot ⟨ih, h⟩)

private lemma occCount_const_self (n : ℕ) (a : Fin 2) :
    Function.occCount (fun _ : Fin (n + 1) ↦ a) a = n + 1 := by
  rw [Function.occCount_eq_card_filter]; simp

private lemma occCount_const_ne (n : ℕ) {a b : Fin 2} (hab : a ≠ b) :
    Function.occCount (fun _ : Fin (n + 1) ↦ a) b = 0 := by
  rw [Function.occCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ↦ hab

private lemma one_le_of_mem_binaryTransitionSetPaths {n k j : ℕ} {a b : Fin 2}
    {w : Fin (n + 1) → Fin 2} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : w ∈ binaryTransitionSetPaths n a b k j) : 1 ≤ j := by
  rw [mem_binaryTransitionSetPaths_iff, mem_binaryTrajectories_iff] at hw
  rcases hw with ⟨⟨hw0, _, hocc⟩, htr⟩
  by_contra hj0
  have hj_eq : j = 0 := by omega
  rw [hj_eq] at htr
  rw [eq_const_of_transitionCount_eq_zero hw0 htr] at hocc
  rcases eq_zero_or_one_fin2 a with rfl | rfl
  · rw [occCount_const_ne n (by decide : (0 : Fin 2) ≠ 1)] at hocc; omega
  · rw [occCount_const_self n 1] at hocc; omega

/-- Exact bounds on `j` and exact values of all four transition counts for any trajectory
`w ∈ binaryTransitionSetPaths n 1 0 k j` when `1 ≤ k` and `k ≤ n`. -/
theorem transitionCount_of_mem_binaryTransitionSetPaths_one_zero {n k j : ℕ}
    {w : Fin (n + 1) → Fin 2} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : w ∈ binaryTransitionSetPaths n 1 0 k j) :
    1 ≤ j ∧ j ≤ min k (n + 1 - k) ∧
      TauCeti.transitionCount w 1 1 = k - j ∧ TauCeti.transitionCount w 1 0 = j ∧
      TauCeti.transitionCount w 0 1 = j - 1 ∧ TauCeti.transitionCount w 0 0 = n + 1 - k - j := by
  have hj1 : 1 ≤ j := one_le_of_mem_binaryTransitionSetPaths hk1 hkn hw
  rcases mem_binaryTransitionSetPaths_one_iff.mp hw with ⟨hw0, hlast, hocc1, ht10⟩
  have hocc0 := occCount_zero_add_occCount_one w
  have hout1 := transitionCount_out_eq w 1
  have hin1 := transitionCount_in_eq w 1
  have hin0 := transitionCount_in_eq w 0
  simp only [hw0, hlast, hocc1, ht10, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, ↓reduceIte] at hout1 hin1 hin0
  rw [hocc1] at hocc0; omega

/-- Exact bounds on `j` and exact values of all four transition counts for any trajectory
`w ∈ binaryTransitionSetPaths n 1 1 k j` when `1 ≤ k` and `k ≤ n`. -/
theorem transitionCount_of_mem_binaryTransitionSetPaths_one_one {n k j : ℕ}
    {w : Fin (n + 1) → Fin 2} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : w ∈ binaryTransitionSetPaths n 1 1 k j) :
    1 ≤ j ∧ j ≤ min (k - 1) (n + 1 - k) ∧
      TauCeti.transitionCount w 1 1 = k - j - 1 ∧ TauCeti.transitionCount w 1 0 = j ∧
      TauCeti.transitionCount w 0 1 = j ∧ TauCeti.transitionCount w 0 0 = n + 1 - k - j := by
  have hj1 : 1 ≤ j := one_le_of_mem_binaryTransitionSetPaths hk1 hkn hw
  rcases mem_binaryTransitionSetPaths_one_iff.mp hw with ⟨hw0, hlast, hocc1, ht10⟩
  have hocc0 := occCount_zero_add_occCount_one w
  have hout1 := transitionCount_out_eq w 1
  have hin1 := transitionCount_in_eq w 1
  have hout0 := transitionCount_out_eq w 0
  simp only [hw0, hlast, hocc1, ht10, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ↓reduceIte] at hout1 hin1 hout0
  rw [hocc1] at hocc0; omega

/-- Exact bounds on `j` and exact values of all four transition counts for any trajectory
`w ∈ binaryTransitionSetPaths n 0 1 k j` when `1 ≤ k` and `k ≤ n`. -/
theorem transitionCount_of_mem_binaryTransitionSetPaths_zero_one {n k j : ℕ}
    {w : Fin (n + 1) → Fin 2} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : w ∈ binaryTransitionSetPaths n 0 1 k j) :
    1 ≤ j ∧ j ≤ min k (n + 1 - k) ∧
      TauCeti.transitionCount w 1 1 = k - j ∧ TauCeti.transitionCount w 1 0 = j - 1 ∧
      TauCeti.transitionCount w 0 1 = j ∧ TauCeti.transitionCount w 0 0 = n + 1 - k - j := by
  have hj1 : 1 ≤ j := one_le_of_mem_binaryTransitionSetPaths hk1 hkn hw
  rcases mem_binaryTransitionSetPaths_zero_iff.mp hw with ⟨hw0, hlast, hocc1, ht01⟩
  have hocc0 := occCount_zero_add_occCount_one w
  have hout1 := transitionCount_out_eq w 1
  have hin1 := transitionCount_in_eq w 1
  have hout0 := transitionCount_out_eq w 0
  simp only [hw0, hlast, hocc1, ht01, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, ↓reduceIte] at hout1 hin1 hout0
  rw [hocc1] at hocc0; omega

/-- Exact bounds on `j` and exact values of all four transition counts for any trajectory
`w ∈ binaryTransitionSetPaths n 0 0 k j` when `1 ≤ k` and `k ≤ n`. -/
theorem transitionCount_of_mem_binaryTransitionSetPaths_zero_zero {n k j : ℕ}
    {w : Fin (n + 1) → Fin 2} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hw : w ∈ binaryTransitionSetPaths n 0 0 k j) :
    1 ≤ j ∧ j ≤ min k (n - k) ∧
      TauCeti.transitionCount w 1 1 = k - j ∧ TauCeti.transitionCount w 1 0 = j ∧
      TauCeti.transitionCount w 0 1 = j ∧ TauCeti.transitionCount w 0 0 = n - k - j := by
  have hj1 : 1 ≤ j := one_le_of_mem_binaryTransitionSetPaths hk1 hkn hw
  rcases mem_binaryTransitionSetPaths_zero_iff.mp hw with ⟨hw0, hlast, hocc1, ht01⟩
  have hocc0 := occCount_zero_add_occCount_one w
  have hout1 := transitionCount_out_eq w 1
  have hin1 := transitionCount_in_eq w 1
  have hout0 := transitionCount_out_eq w 0
  simp only [hw0, hlast, hocc1, ht01, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
    ↓reduceIte] at hout1 hin1 hout0
  rw [hocc1] at hocc0; omega

/-! ### Exact binomial-product cardinalities for transition-set trajectory classes -/

private def snocBit {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) : Fin (n + 2) → Fin 2 :=
  Fin.snoc (α := fun _ ↦ Fin 2) u x

private lemma snocBit_zero {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) :
    snocBit u x 0 = u 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin 2) x u (0 : Fin (n + 1))

private lemma snocBit_castSucc {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) (i : Fin (n + 1)) :
    snocBit u x i.castSucc = u i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin 2) x u i

private lemma snocBit_last {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) :
    snocBit u x (Fin.last (n + 1)) = x :=
  Fin.snoc_last (α := fun _ ↦ Fin 2) x u

private lemma snocBit_comp_castSucc {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) :
    snocBit u x ∘ Fin.castSucc = u :=
  funext fun i ↦ snocBit_castSucc u x i

private lemma snocBit_injective {n : ℕ} (x : Fin 2) :
    Function.Injective (fun u : Fin (n + 1) → Fin 2 ↦ snocBit u x) := by
  intro u v (h : snocBit u x = snocBit v x)
  rw [← snocBit_comp_castSucc u x, ← snocBit_comp_castSucc v x, h]

private lemma occCount_snocBit_one {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) :
    Function.occCount (snocBit u x) 1 = Function.occCount u 1 + if x = 1 then 1 else 0 := by
  have h := Function.occCount_castSucc (snocBit u x) 1
  rw [snocBit_comp_castSucc, snocBit_last] at h; exact h.symm

private lemma transitionCount_snocBit_one_zero {n : ℕ} (u : Fin (n + 1) → Fin 2) (x : Fin 2) :
    TauCeti.transitionCount (snocBit u x) 1 0 =
      TauCeti.transitionCount u 1 0 + if u (Fin.last n) = 1 ∧ x = 0 then 1 else 0 := by
  have h := TauCeti.transitionCount_comp_castSucc_add_last (snocBit u x) 1 0
  rw [snocBit_comp_castSucc, snocBit_castSucc, snocBit_last] at h; exact h.symm

private lemma card_binaryTransitionSetPaths_succ_one_zero (n k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    #(binaryTransitionSetPaths (n + 1) 1 0 k j) =
      #(binaryTransitionSetPaths n 1 0 k j) + #(binaryTransitionSetPaths n 1 1 k (j - 1)) := by
  have himg : binaryTransitionSetPaths (n + 1) 1 0 k j =
      (binaryTransitionSetPaths n 1 0 k j ∪ binaryTransitionSetPaths n 1 1 k (j - 1)).image
        (fun u ↦ snocBit u 0) := by
    ext w; simp only [Finset.mem_image, Finset.mem_union, mem_binaryTransitionSetPaths_one_iff]
    constructor
    · rintro ⟨hw0, hlast, hocc, htr⟩
      let u : Fin (n + 1) → Fin 2 := Fin.init w
      have hsnoc : snocBit u 0 = w := by unfold snocBit u; rw [← hlast]; exact Fin.snoc_init_self w
      refine ⟨u, ?_, hsnoc⟩
      rw [← hsnoc, snocBit_zero] at hw0
      rw [← hsnoc, occCount_snocBit_one] at hocc
      rw [← hsnoc, transitionCount_snocBit_one_zero] at htr
      rcases eq_zero_or_one_fin2 (u (Fin.last n)) with hu | hu
      · left
        simp only [hu, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, false_and, ↓reduceIte,
          add_zero] at hocc htr
        exact ⟨hw0, hu, hocc, htr⟩
      · right
        simp only [hu, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, and_self, ↓reduceIte,
          add_zero] at hocc htr
        exact ⟨hw0, hu, hocc, by omega⟩
    · rintro ⟨u, hu | hu, rfl⟩ <;> rcases hu with ⟨hu0, hulast, huocc, hutr⟩
      · simp [snocBit_zero, snocBit_last, occCount_snocBit_one,
          transitionCount_snocBit_one_zero, hu0, hulast, huocc, hutr]
      · simp only [snocBit_zero, snocBit_last, occCount_snocBit_one,
          Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, add_zero,
          transitionCount_snocBit_one_zero, hulast, and_self, hu0, huocc, hutr, true_and]
        omega
  have hdisj : Disjoint (binaryTransitionSetPaths n 1 0 k j)
      (binaryTransitionSetPaths n 1 1 k (j - 1)) :=
    Finset.disjoint_left.mpr fun u hu0 hu1 ↦ by
      rw [mem_binaryTransitionSetPaths_one_iff] at hu0 hu1
      exact absurd (hu0.2.1.symm.trans hu1.2.1) (by decide)
  rw [himg, Finset.card_image_of_injective _ (snocBit_injective 0),
    Finset.card_union_of_disjoint hdisj]

private lemma card_binaryTransitionSetPaths_succ_one_one (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (j : ℕ) :
    #(binaryTransitionSetPaths (n + 1) 1 1 k j) =
      #(binaryTransitionSetPaths n 1 0 (k - 1) j) +
        #(binaryTransitionSetPaths n 1 1 (k - 1) j) := by
  have himg : binaryTransitionSetPaths (n + 1) 1 1 k j =
      (binaryTransitionSetPaths n 1 0 (k - 1) j ∪
          binaryTransitionSetPaths n 1 1 (k - 1) j).image (fun u ↦ snocBit u 1) := by
    ext w; simp only [Finset.mem_image, Finset.mem_union, mem_binaryTransitionSetPaths_one_iff]
    constructor
    · rintro ⟨hw0, hlast, hocc, htr⟩
      let u : Fin (n + 1) → Fin 2 := Fin.init w
      have hsnoc : snocBit u 1 = w := by unfold snocBit u; rw [← hlast]; exact Fin.snoc_init_self w
      refine ⟨u, ?_, hsnoc⟩
      rw [← hsnoc, snocBit_zero] at hw0
      rw [← hsnoc, occCount_snocBit_one] at hocc
      rw [← hsnoc, transitionCount_snocBit_one_zero] at htr
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false,
        add_zero] at hocc htr
      rcases eq_zero_or_one_fin2 (u (Fin.last n)) with hu | hu
      · left; exact ⟨hw0, hu, by omega, htr⟩
      · right; exact ⟨hw0, hu, by omega, htr⟩
    · rintro ⟨u, hu | hu, rfl⟩ <;> rcases hu with ⟨hu0, _, huocc, hutr⟩ <;>
      · simp only [snocBit_zero, snocBit_last, occCount_snocBit_one, ↓reduceIte,
          transitionCount_snocBit_one_zero, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, and_false,
          add_zero, hu0, huocc, hutr, true_and, and_true]
        omega
  have hdisj : Disjoint (binaryTransitionSetPaths n 1 0 (k - 1) j)
      (binaryTransitionSetPaths n 1 1 (k - 1) j) :=
    Finset.disjoint_left.mpr fun u hu0 hu1 ↦ by
      rw [mem_binaryTransitionSetPaths_one_iff] at hu0 hu1
      exact absurd (hu0.2.1.symm.trans hu1.2.1) (by decide)
  rw [himg, Finset.card_image_of_injective _ (snocBit_injective 1),
    Finset.card_union_of_disjoint hdisj]

private lemma eq_const_one_of_occCount_eq_all {n : ℕ} {u : Fin (n + 1) → Fin 2}
    (hu : Function.occCount u 1 = n + 1) : u = fun _ ↦ 1 := by
  have hocc0 : Function.occCount u 0 = 0 := by have := occCount_zero_add_occCount_one u; omega
  funext i
  rcases eq_zero_or_one_fin2 (u i) with hi | hi
  · exfalso; have := (Function.occCount_pos u 0).mpr ⟨i, hi⟩; omega
  · exact hi

private lemma binaryTransitionSetPaths_one_zero_all_visits (n j : ℕ) :
    binaryTransitionSetPaths n 1 0 (n + 1) j = ∅ := by
  ext u; simp only [mem_binaryTransitionSetPaths_one_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, hulast, huocc, _⟩
  rw [eq_const_one_of_occCount_eq_all huocc] at hulast; simp at hulast

private lemma card_binaryTransitionSetPaths_one_one_all_visits (n m : ℕ) :
    #(binaryTransitionSetPaths n 1 1 (n + 1) m) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    have hset : binaryTransitionSetPaths n 1 1 (n + 1) 0 = {fun _ ↦ 1} := by
      ext u; simp only [mem_binaryTransitionSetPaths_one_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, _, huocc, _⟩ ↦ eq_const_one_of_occCount_eq_all huocc, ?_⟩
      rintro rfl; refine ⟨rfl, rfl, occCount_const_self n 1, ?_⟩
      rw [TauCeti.transitionCount_eq_card_filter]; simp
    rw [hset, Finset.card_singleton]
  · have hset : binaryTransitionSetPaths n 1 1 (n + 1) m = ∅ := by
      ext u; simp only [mem_binaryTransitionSetPaths_one_iff, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, huocc, hutr⟩
      rw [eq_const_one_of_occCount_eq_all huocc, TauCeti.transitionCount_eq_card_filter] at hutr
      simp at hutr; exact hm hutr.symm
    rw [hset, Finset.card_empty]

private lemma binaryTransitionSetPaths_eq_empty_of_zero_visits (n : ℕ) (b : Fin 2) (j : ℕ) :
    binaryTransitionSetPaths n 1 b 0 j = ∅ := by
  ext u; simp only [mem_binaryTransitionSetPaths_one_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hu0, _, huocc, _⟩
  have hpos : 0 < Function.occCount u 1 := (Function.occCount_pos u 1).mpr ⟨0, hu0⟩
  omega

private lemma card_binaryTransitionSetPaths_one_pair :
    ∀ {n k j : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ j →
      #(binaryTransitionSetPaths n 1 0 k j) =
          (k - 1).choose (j - 1) * (n - k).choose (j - 1) ∧
        #(binaryTransitionSetPaths n 1 1 k j) =
          (k - 1).choose j * (n - k).choose (j - 1)
  | 0, _, _, hk1, hkn, _ => by omega
  | n + 1, k, j, hk1, hkn, hj => by
    constructor
    · rw [card_binaryTransitionSetPaths_succ_one_zero n k hj]
      rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
      · rw [binaryTransitionSetPaths_one_zero_all_visits, Finset.card_empty, zero_add,
          card_binaryTransitionSetPaths_one_one_all_visits, Nat.add_sub_cancel, Nat.sub_self]
        rcases Nat.eq_or_lt_of_le hj with rfl | hj2
        · simp
        · have hch0 : Nat.choose 0 (j - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [ite_eq_right (by omega), hch0, mul_zero]
      · have hkn' : k ≤ n := by omega
        rcases Nat.eq_or_lt_of_le hj with rfl | hj2
        · have h0 : binaryTransitionSetPaths n 1 1 k 0 = ∅ := by
            ext u; simp only [Finset.notMem_empty, iff_false]
            exact fun hu ↦ by have := one_le_of_mem_binaryTransitionSetPaths hk1 hkn' hu; omega
          rw [(card_binaryTransitionSetPaths_one_pair hk1 hkn' le_rfl).1, Nat.sub_self, h0,
            Finset.card_empty, add_zero, Nat.choose_zero_right, Nat.choose_zero_right,
            Nat.choose_zero_right]
        · have hj' : 1 ≤ j - 1 := by omega
          rw [(card_binaryTransitionSetPaths_one_pair hk1 hkn' hj).1,
            (card_binaryTransitionSetPaths_one_pair hk1 hkn' hj').2, ← Nat.mul_add]
          congr 1
          have hsub_j : j - 1 = (j - 1 - 1) + 1 := by omega
          have hsub_n : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub_n]; conv_rhs => rw [hsub_j]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hsub_j, add_comm]
    · rw [card_binaryTransitionSetPaths_succ_one_one n hk1 j]
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
      · rw [Nat.sub_self, binaryTransitionSetPaths_eq_empty_of_zero_visits,
          binaryTransitionSetPaths_eq_empty_of_zero_visits, Finset.card_empty, add_zero,
          Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      · have hk1' : 1 ≤ k - 1 := by omega
        have hkn' : k - 1 ≤ n := by omega
        rw [(card_binaryTransitionSetPaths_one_pair hk1' hkn' hj).1,
          (card_binaryTransitionSetPaths_one_pair hk1' hkn' hj).2, ← Nat.add_mul]
        have hsub_n : n - (k - 1) = n + 1 - k := by omega
        rw [hsub_n]; congr 1
        have hsub_j : j = (j - 1) + 1 := by omega
        have hsub_k : k - 1 = (k - 1 - 1) + 1 := by omega
        conv_rhs => rw [hsub_k, hsub_j]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hsub_j]

/-- Exact binomial-product cardinality of `binaryTransitionSetPaths n 1 0 k j` for `1 ≤ k ≤ n` and
`1 ≤ j`: there are `(k - 1).choose (j - 1) * (n - k).choose (j - 1)` trajectories starting at `1`,
ending at `0`, visiting `1` exactly `k` times, and making `j` transitions `1 → 0`. -/
theorem card_binaryTransitionSetPaths_one_zero {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hj : 1 ≤ j) :
    #(binaryTransitionSetPaths n 1 0 k j) =
      (k - 1).choose (j - 1) * (n - k).choose (j - 1) :=
  (card_binaryTransitionSetPaths_one_pair hk1 hkn hj).1

/-- Exact binomial-product cardinality of `binaryTransitionSetPaths n 1 1 k j` for `1 ≤ k ≤ n` and
`1 ≤ j`: there are `(k - 1).choose j * (n - k).choose (j - 1)` trajectories starting at `1`,
ending at `1`, visiting `1` exactly `k` times, and making `j` transitions `1 → 0`. -/
theorem card_binaryTransitionSetPaths_one_one {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hj : 1 ≤ j) :
    #(binaryTransitionSetPaths n 1 1 k j) =
      (k - 1).choose j * (n - k).choose (j - 1) :=
  (card_binaryTransitionSetPaths_one_pair hk1 hkn hj).2

private def flipWord {n : ℕ} (w : Fin (n + 1) → Fin 2) : Fin (n + 1) → Fin 2 := fun i ↦ 1 - w i

private lemma flipWord_involutive (n : ℕ) : Function.Involutive (@flipWord n) := fun w ↦ by
  funext i; change 1 - (1 - w i) = w i; generalize w i = x; fin_cases x <;> rfl

private lemma occCount_flipWord_one {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    Function.occCount (flipWord w) 1 = Function.occCount w 0 := by
  rw [Function.occCount_eq_card_filter, Function.occCount_eq_card_filter]; congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  change 1 - w i = 1 ↔ w i = 0; generalize w i = x; fin_cases x <;> decide

private lemma transitionCount_flipWord_one_zero {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    TauCeti.transitionCount (flipWord w) 1 0 = TauCeti.transitionCount w 0 1 := by
  rw [TauCeti.transitionCount_eq_card_filter, TauCeti.transitionCount_eq_card_filter]; congr 1
  refine Finset.filter_congr fun i _ ↦ ?_
  change (1 - w i.castSucc = 1 ∧ 1 - w i.succ = 0) ↔ (w i.castSucc = 0 ∧ w i.succ = 1)
  generalize w i.castSucc = x; generalize w i.succ = y
  fin_cases x <;> fin_cases y <;> decide

private lemma card_binaryTransitionSetPaths_zero_eq_one {n k j : ℕ} (b : Fin 2) (hkn : k ≤ n) :
    #(binaryTransitionSetPaths n 0 b k j) =
      #(binaryTransitionSetPaths n 1 (1 - b) (n + 1 - k) j) := by
  have himg : binaryTransitionSetPaths n 1 (1 - b) (n + 1 - k) j =
      (binaryTransitionSetPaths n 0 b k j).image flipWord := by
    ext w
    simp only [Finset.mem_image, mem_binaryTransitionSetPaths_one_iff,
      mem_binaryTransitionSetPaths_zero_iff]
    constructor
    · rintro ⟨hw0, hlast, hocc, htr⟩
      refine ⟨flipWord w, ?_, flipWord_involutive n w⟩
      have hocc_sum := occCount_zero_add_occCount_one w
      have hflip_occ := occCount_flipWord_one w
      have hflip_tr := transitionCount_flipWord_one_zero (flipWord w)
      rw [flipWord_involutive n w] at hflip_tr
      refine ⟨by change 1 - w 0 = 0; rw [hw0]; rfl, ?_, by omega, hflip_tr.symm.trans htr⟩
      change 1 - w (Fin.last n) = b; rw [hlast]; fin_cases b <;> rfl
    · rintro ⟨u, ⟨hu0, hulast, huocc, hutr⟩, rfl⟩
      have hocc_sum := occCount_zero_add_occCount_one u
      rw [occCount_flipWord_one, transitionCount_flipWord_one_zero]
      refine ⟨by change 1 - u 0 = 1; rw [hu0]; rfl,
        by change 1 - u (Fin.last n) = 1 - b; rw [hulast], by omega, hutr⟩
  rw [himg, Finset.card_image_of_injective _ (flipWord_involutive n).injective]

/-- Exact binomial-product cardinality of `binaryTransitionSetPaths n 0 1 k j` for `1 ≤ k ≤ n` and
`1 ≤ j`: there are `(k - 1).choose (j - 1) * (n - k).choose (j - 1)` trajectories starting at `0`,
ending at `1`, visiting `1` exactly `k` times, and making `j` transitions `0 → 1`. -/
theorem card_binaryTransitionSetPaths_zero_one {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hj : 1 ≤ j) :
    #(binaryTransitionSetPaths n 0 1 k j) =
      (k - 1).choose (j - 1) * (n - k).choose (j - 1) := by
  rw [card_binaryTransitionSetPaths_zero_eq_one 1 hkn]
  change #(binaryTransitionSetPaths n 1 0 (n + 1 - k) j) = _
  rw [card_binaryTransitionSetPaths_one_zero (by omega) (by omega) hj]
  have h1 : n + 1 - k - 1 = n - k := by omega
  have h2 : n - (n + 1 - k) = k - 1 := by omega
  rw [h1, h2, Nat.mul_comm]

/-- Exact binomial-product cardinality of `binaryTransitionSetPaths n 0 0 k j` for `1 ≤ k ≤ n` and
`1 ≤ j`: there are `(k - 1).choose (j - 1) * (n - k).choose j` trajectories starting at `0`,
ending at `0`, visiting `1` exactly `k` times, and making `j` transitions `0 → 1`. -/
theorem card_binaryTransitionSetPaths_zero_zero {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hj : 1 ≤ j) :
    #(binaryTransitionSetPaths n 0 0 k j) =
      (k - 1).choose (j - 1) * (n - k).choose j := by
  rw [card_binaryTransitionSetPaths_zero_eq_one 0 hkn]
  change #(binaryTransitionSetPaths n 1 1 (n + 1 - k) j) = _
  rw [card_binaryTransitionSetPaths_one_one (by omega) (by omega) hj]
  have h1 : n + 1 - k - 1 = n - k := by omega
  have h2 : n - (n + 1 - k) = k - 1 := by omega
  rw [h1, h2, Nat.mul_comm]

/-! ### Weighted trajectory-product sums over commutative semirings -/

private lemma prod_transition_fin2 {R : Type*} [CommMonoid R] {n : ℕ}
    (w : Fin (n + 1) → Fin 2) (p : Fin 2 → Fin 2 → R) :
    ∏ i : Fin n, p (w i.castSucc) (w i.succ) =
      p 1 1 ^ TauCeti.transitionCount w 1 1 * p 1 0 ^ TauCeti.transitionCount w 1 0 *
        p 0 1 ^ TauCeti.transitionCount w 0 1 * p 0 0 ^ TauCeti.transitionCount w 0 0 := by
  have hS : ∀ i : Fin n,
      w i.castSucc ∈ ({0, 1} : Finset (Fin 2)) ∧ w i.succ ∈ ({0, 1} : Finset (Fin 2)) := fun i ↦
    ⟨by rcases eq_zero_or_one_fin2 (w i.castSucc) with h | h <;> simp [h],
      by rcases eq_zero_or_one_fin2 (w i.succ) with h | h <;> simp [h]⟩
  rw [TauCeti.prod_transitionCount w hS p, Finset.prod_product,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  ac_rfl

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- When the initial state is `1`, no trajectory in `binaryStatePaths n 1 0` has `0` visits to `1`,
so the weighted trajectory sum vanishes. -/
theorem sum_prod_binaryStatePaths_one_zero_visits (p : Fin 2 → Fin 2 → R) (n : ℕ) :
    ∑ w ∈ binaryStatePaths n 1 0, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) = 0 := by
  have hemp : binaryStatePaths n 1 0 = ∅ := by
    ext w; simp only [mem_binaryStatePaths_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hw0, hocc⟩
    have hpos : 0 < Function.occCount w 1 := (Function.occCount_pos w 1).mpr ⟨0, hw0⟩
    omega
  rw [hemp, Finset.sum_empty]

/-- When the initial state is `0` and state `1` is visited `0` times, the unique trajectory in
`binaryStatePaths n 0 0` is the constant `0` trajectory, giving weight `p 0 0 ^ n`. -/
theorem sum_prod_binaryStatePaths_zero_zero_visits (p : Fin 2 → Fin 2 → R) (n : ℕ) :
    ∑ w ∈ binaryStatePaths n 0 0, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) = p 0 0 ^ n := by
  have hset : binaryStatePaths n 0 0 = {fun _ ↦ 0} := by
    ext w; simp only [mem_binaryStatePaths_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hocc⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, occCount_const_ne n (by decide)⟩⟩
    funext i
    rcases eq_zero_or_one_fin2 (w i) with hi | hi
    · exact hi
    · exfalso; have := (Function.occCount_pos w 1).mpr ⟨i, hi⟩; omega
  rw [hset, Finset.sum_singleton]; simp

/-- When the initial state is `1` and state `1` is visited `n + 1` times, the unique trajectory in
`binaryStatePaths n 1 (n + 1)` is the constant `1` trajectory, giving weight `p 1 1 ^ n`. -/
theorem sum_prod_binaryStatePaths_one_all_visits (p : Fin 2 → Fin 2 → R) (n : ℕ) :
    ∑ w ∈ binaryStatePaths n 1 (n + 1), (∏ i : Fin n, p (w i.castSucc) (w i.succ)) = p 1 1 ^ n := by
  have hset : binaryStatePaths n 1 (n + 1) = {fun _ ↦ 1} := by
    ext w; simp only [mem_binaryStatePaths_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hocc⟩ ↦ eq_const_one_of_occCount_eq_all hocc,
      fun h ↦ h ▸ ⟨rfl, occCount_const_self n 1⟩⟩
  rw [hset, Finset.sum_singleton]; simp

/-- When the initial state is `0`, no trajectory of length `n + 1` can visit state `1` all `n + 1`
times, so the weighted trajectory sum over `binaryStatePaths n 0 (n + 1)` vanishes. -/
theorem sum_prod_binaryStatePaths_zero_all_visits (p : Fin 2 → Fin 2 → R) (n : ℕ) :
    ∑ w ∈ binaryStatePaths n 0 (n + 1), (∏ i : Fin n, p (w i.castSucc) (w i.succ)) = 0 := by
  have hemp : binaryStatePaths n 0 (n + 1) = ∅ := by
    ext w; simp only [mem_binaryStatePaths_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hw0, hocc⟩; rw [eq_const_one_of_occCount_eq_all hocc] at hw0; simp at hw0
  rw [hemp, Finset.sum_empty]

/-- For `n + 1 < k`, no trajectory on `Fin (n + 1)` can visit state `1` exactly `k` times, so the
weighted trajectory sum over `binaryStatePaths n a k` vanishes. -/
theorem sum_prod_binaryStatePaths_of_gt (p : Fin 2 → Fin 2 → R) {n : ℕ} {a : Fin 2} {k : ℕ}
    (hk : n + 1 < k) :
    ∑ w ∈ binaryStatePaths n a k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) = 0 := by
  have hemp : binaryStatePaths n a k = ∅ := by
    ext w; simp only [mem_binaryStatePaths_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, hocc⟩; have := occCount_zero_add_occCount_one w; omega
  rw [hemp, Finset.sum_empty]

private lemma sum_prod_binaryTrajectories_eq_sum_Icc (p : Fin 2 → Fin 2 → R) {n k M : ℕ}
    {a b : Fin 2} {e11 e10 e01 e00 : ℕ → ℕ}
    (hmem : ∀ w ∈ binaryTrajectories n a b k,
      TauCeti.transitionCount w a (1 - a) ∈ Finset.Icc 1 M)
    (hexp : ∀ j ∈ Finset.Icc 1 M, ∀ w ∈ binaryTransitionSetPaths n a b k j,
      TauCeti.transitionCount w 1 1 = e11 j ∧ TauCeti.transitionCount w 1 0 = e10 j ∧
        TauCeti.transitionCount w 0 1 = e01 j ∧ TauCeti.transitionCount w 0 0 = e00 j) :
    ∑ w ∈ binaryTrajectories n a b k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
      ∑ j ∈ Finset.Icc 1 M, (#(binaryTransitionSetPaths n a b k j) : R) *
        (p 1 1 ^ e11 j * p 1 0 ^ e10 j * p 0 1 ^ e01 j * p 0 0 ^ e00 j) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← binaryTransitionSetPaths_def]
  have hconst :
      ∑ w ∈ binaryTransitionSetPaths n a b k j, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
        ∑ _w ∈ binaryTransitionSetPaths n a b k j,
          (p 1 1 ^ e11 j * p 1 0 ^ e10 j * p 0 1 ^ e01 j * p 0 0 ^ e00 j) :=
    Finset.sum_congr rfl fun w hw ↦ by
      rcases hexp j hj w hw with ⟨h11, h10, h01, h00⟩
      rw [prod_transition_fin2, h11, h10, h01, h00]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- Exact weighted trajectory sum over `binaryTrajectories n 1 0 k` for `1 ≤ k ≤ n`: trajectories
starting at `1`, ending at `0`, and visiting `1` exactly `k` times stratify by `j ∈ [1,
min k (n + 1 - k)]` transitions `1 → 0`. -/
theorem sum_prod_binaryTrajectories_one_zero (p : Fin 2 → Fin 2 → R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ w ∈ binaryTrajectories n 1 0 k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
      ∑ j ∈ Finset.Icc 1 (min k (n + 1 - k)),
        ((k - 1).choose (j - 1) : R) * p 1 1 ^ (k - j) * p 1 0 ^ j *
          ((n - k).choose (j - 1) : R) * p 0 1 ^ (j - 1) * p 0 0 ^ (n + 1 - k - j) := by
  rw [sum_prod_binaryTrajectories_eq_sum_Icc p (M := min k (n + 1 - k))
    (e11 := fun j ↦ k - j) (e10 := fun j ↦ j) (e01 := fun j ↦ j - 1)
    (e00 := fun j ↦ n + 1 - k - j)
    (fun w hw ↦ by
      have h := transitionCount_of_mem_binaryTransitionSetPaths_one_zero hk1 hkn
        (mem_binaryTransitionSetPaths_iff.mpr ⟨hw, rfl⟩)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
    (fun j _ w hw ↦
      (transitionCount_of_mem_binaryTransitionSetPaths_one_zero hk1 hkn hw).2.2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [card_binaryTransitionSetPaths_one_zero hk1 hkn (Finset.mem_Icc.mp hj).1, Nat.cast_mul]; ring

/-- Exact weighted trajectory sum over `binaryTrajectories n 1 1 k` for `1 ≤ k ≤ n`: trajectories
starting at `1`, ending at `1`, and visiting `1` exactly `k` times stratify by `j ∈ [1,
min (k - 1) (n + 1 - k)]` transitions `1 → 0`. -/
theorem sum_prod_binaryTrajectories_one_one (p : Fin 2 → Fin 2 → R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ w ∈ binaryTrajectories n 1 1 k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
      ∑ j ∈ Finset.Icc 1 (min (k - 1) (n + 1 - k)),
        ((k - 1).choose j : R) * p 1 1 ^ (k - j - 1) * p 1 0 ^ j *
          ((n - k).choose (j - 1) : R) * p 0 1 ^ j * p 0 0 ^ (n + 1 - k - j) := by
  rw [sum_prod_binaryTrajectories_eq_sum_Icc p (M := min (k - 1) (n + 1 - k))
    (e11 := fun j ↦ k - j - 1) (e10 := fun j ↦ j) (e01 := fun j ↦ j)
    (e00 := fun j ↦ n + 1 - k - j)
    (fun w hw ↦ by
      have h := transitionCount_of_mem_binaryTransitionSetPaths_one_one hk1 hkn
        (mem_binaryTransitionSetPaths_iff.mpr ⟨hw, rfl⟩)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
    (fun j _ w hw ↦
      (transitionCount_of_mem_binaryTransitionSetPaths_one_one hk1 hkn hw).2.2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [card_binaryTransitionSetPaths_one_one hk1 hkn (Finset.mem_Icc.mp hj).1, Nat.cast_mul]; ring

/-- Exact weighted trajectory sum over `binaryTrajectories n 0 1 k` for `1 ≤ k ≤ n`: trajectories
starting at `0`, ending at `1`, and visiting `1` exactly `k` times stratify by `j ∈ [1,
min k (n + 1 - k)]` transitions `0 → 1`. -/
theorem sum_prod_binaryTrajectories_zero_one (p : Fin 2 → Fin 2 → R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ w ∈ binaryTrajectories n 0 1 k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
      ∑ j ∈ Finset.Icc 1 (min k (n + 1 - k)),
        ((k - 1).choose (j - 1) : R) * p 1 1 ^ (k - j) * p 1 0 ^ (j - 1) *
          ((n - k).choose (j - 1) : R) * p 0 1 ^ j * p 0 0 ^ (n + 1 - k - j) := by
  rw [sum_prod_binaryTrajectories_eq_sum_Icc p (M := min k (n + 1 - k))
    (e11 := fun j ↦ k - j) (e10 := fun j ↦ j - 1) (e01 := fun j ↦ j)
    (e00 := fun j ↦ n + 1 - k - j)
    (fun w hw ↦ by
      have h := transitionCount_of_mem_binaryTransitionSetPaths_zero_one hk1 hkn
        (mem_binaryTransitionSetPaths_iff.mpr ⟨hw, rfl⟩)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
    (fun j _ w hw ↦
      (transitionCount_of_mem_binaryTransitionSetPaths_zero_one hk1 hkn hw).2.2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [card_binaryTransitionSetPaths_zero_one hk1 hkn (Finset.mem_Icc.mp hj).1, Nat.cast_mul]; ring

/-- Exact weighted trajectory sum over `binaryTrajectories n 0 0 k` for `1 ≤ k ≤ n`: trajectories
starting at `0`, ending at `0`, and visiting `1` exactly `k` times stratify by `j ∈ [1,
min k (n - k)]` transitions `0 → 1`. -/
theorem sum_prod_binaryTrajectories_zero_zero (p : Fin 2 → Fin 2 → R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ w ∈ binaryTrajectories n 0 0 k, (∏ i : Fin n, p (w i.castSucc) (w i.succ)) =
      ∑ j ∈ Finset.Icc 1 (min k (n - k)),
        ((k - 1).choose (j - 1) : R) * p 1 1 ^ (k - j) * p 1 0 ^ j *
          ((n - k).choose j : R) * p 0 1 ^ j * p 0 0 ^ (n - k - j) := by
  rw [sum_prod_binaryTrajectories_eq_sum_Icc p (M := min k (n - k))
    (e11 := fun j ↦ k - j) (e10 := fun j ↦ j) (e01 := fun j ↦ j)
    (e00 := fun j ↦ n - k - j)
    (fun w hw ↦ by
      have h := transitionCount_of_mem_binaryTransitionSetPaths_zero_zero hk1 hkn
        (mem_binaryTransitionSetPaths_iff.mpr ⟨hw, rfl⟩)
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
    (fun j _ w hw ↦
      (transitionCount_of_mem_binaryTransitionSetPaths_zero_zero hk1 hkn hw).2.2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [card_binaryTransitionSetPaths_zero_zero hk1 hkn (Finset.mem_Icc.mp hj).1, Nat.cast_mul]; ring

end CommSemiring

/-! ### Worked enumeration on eight observations (`n = 7`, `k = 4`, initial `1`, final `0`) -/

/-- For `n = 7` (`8` state observations), initial state `1`, final state `0`, `k = 4` visits to
`1`, and `j = 1` transition `1 → 0`, there is `1` trajectory (`1, 1, 1, 1, 0, 0, 0, 0`). -/
theorem card_binaryTransitionSetPaths_fig2_j1 : #(binaryTransitionSetPaths 7 1 0 4 1) = 1 := by
  rw [card_binaryTransitionSetPaths_one_zero (by decide) (by decide) (by decide)]; decide

/-- For `n = 7` (`8` state observations), initial state `1`, final state `0`, `k = 4` visits to
`1`, and `j = 2` transitions `1 → 0`, there are `3 * 3 = 9` trajectories. -/
theorem card_binaryTransitionSetPaths_fig2_j2 : #(binaryTransitionSetPaths 7 1 0 4 2) = 9 := by
  rw [card_binaryTransitionSetPaths_one_zero (by decide) (by decide) (by decide)]; decide

/-- For `n = 7` (`8` state observations), initial state `1`, final state `0`, `k = 4` visits to
`1`, and `j = 3` transitions `1 → 0`, there are `3 * 3 = 9` trajectories. -/
theorem card_binaryTransitionSetPaths_fig2_j3 : #(binaryTransitionSetPaths 7 1 0 4 3) = 9 := by
  rw [card_binaryTransitionSetPaths_one_zero (by decide) (by decide) (by decide)]; decide

/-- For `n = 7` (`8` state observations), initial state `1`, final state `0`, `k = 4` visits to
`1`, and `j = 4` transitions `1 → 0`, there is `1` alternating trajectory
(`1, 0, 1, 0, 1, 0, 1, 0`). -/
theorem card_binaryTransitionSetPaths_fig2_j4 : #(binaryTransitionSetPaths 7 1 0 4 4) = 1 := by
  rw [card_binaryTransitionSetPaths_one_zero (by decide) (by decide) (by decide)]; decide

/-- Expanded weighted trajectory sum for `n = 7`, initial state `1`, final state `0`, and `k = 4`
visits to `1` across `j ∈ {1, 2, 3, 4}`. -/
theorem sum_prod_binaryTrajectories_seven_one_zero_four {R : Type*} [CommSemiring R]
    (p : Fin 2 → Fin 2 → R) :
    ∑ w ∈ binaryTrajectories 7 1 0 4, (∏ i : Fin 7, p (w i.castSucc) (w i.succ)) =
      p 1 1 ^ 3 * p 1 0 * p 0 0 ^ 3 +
        9 * p 1 1 ^ 2 * p 1 0 ^ 2 * p 0 1 * p 0 0 ^ 2 +
        9 * p 1 1 * p 1 0 ^ 3 * p 0 1 ^ 2 * p 0 0 +
        p 1 0 ^ 4 * p 0 1 ^ 3 := by
  rw [sum_prod_binaryTrajectories_one_zero p (by decide) (by decide)]
  have hIcc : Finset.Icc 1 (min 4 (7 + 1 - 4)) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  norm_num
  ring

/-- Total number of trajectories of `8` observations (`n = 7`) starting at `1`, ending at `0`, and
visiting `1` exactly `4` times: `1 + 9 + 9 + 1 = 20`. -/
theorem card_binaryTrajectories_seven_one_zero_four : #(binaryTrajectories 7 1 0 4) = 20 := by
  simpa using sum_prod_binaryTrajectories_seven_one_zero_four (fun _ _ ↦ (1 : ℕ))

end Papers.arxiv_2502_03073
