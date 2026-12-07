module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.FractionalKnapsack
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Knapsack Problem, Surrogate Relaxation, and Dantzig Rounding

Formalization of the multi-knapsack integer programming model, its linear and surrogate relaxations,
Dantzig's greedy fractional fill across multiple knapsacks, critical items, the
$(m + 1)$-approximate rounded integer solution, and the critical-item profit gap bound.

## Main declarations

- **Multi-knapsack problem**: `IsFracKnapsackSol`, `IsIntKnapsackSol`, `isIntKnapsackSol_iff_nat`,
  `knapsackProfit`, `knapsackOptProfit`, `knapsackProfit_le_knapsackOptProfit`.
- **Surrogate relaxation and LP equivalence**: `IsSurrogateSol`, `surrogateProfit`,
  `isSurrogateSol_iff_isFracKnapsackFeasible`, `surrogateSol_of_fracKnapsackSol`,
  `exists_fracKnapsackSol_of_surrogateSol`, `exists_fracKnapsackSol_profit_eq_surrogateProfit`.
- **Dantzig greedy fill and critical items**: `capPrefix`, `wtPrefix`, `dantzigGreedySol`,
  `isFracKnapsackSol_dantzigGreedySol`, `surrogateProfit_le_dantzigGreedySol`,
  `knapsackOptProfit_le_dantzigGreedySol`, `criticalItem?`, `criticalItemFinset`,
  `card_criticalItemFinset_le`, `bestCriticalItem?`.
- **Rounded integer solution and gap bounds**: `floorSol`, `singletonSol`,
  `dantzigRoundedSol`, `isIntKnapsackSol_dantzigRoundedSol`,
  `knapsackProfit_dantzigRoundedSol_eq_max`, `knapsackProfit_dantzigRoundedSol_ge`,
  `criticalItem_profit_ratio_ge`, `criticalItem_profit_ratio_ge_of_lt`,
  `knapsackProfit_floor_dantzigGreedySol_eq_doubleSum`, and
  `knapsackProfit_floor_ne_doubleSum_witness`.

## Source correspondence

Formalizes Section 2.1 of `knapsack.tex`:
- Multi-knapsack IP (`\eqref{knapsack_ip}`--`\eqref{nonneg_const}`): `IsIntKnapsackSol`,
  `isIntKnapsackSol_iff_nat`, `knapsackProfit`, `knapsackOptProfit`.
- Linear and surrogate relaxations (`\eqref{knapsack_surrogate}`): `IsFracKnapsackSol`,
  `IsSurrogateSol`, `surrogateSol_of_fracKnapsackSol`, `exists_fracKnapsackSol_of_surrogateSol`.
- Dantzig greedy solution and critical items: `dantzigGreedySol`, `criticalItem?`,
  `criticalItemFinset`, `bestCriticalItem?`, `surrogateProfit_le_dantzigGreedySol`.
- $(m + 1)$-approximation: `dantzigRoundedSol`,
  `isIntKnapsackSol_dantzigRoundedSol`, `knapsackProfit_dantzigRoundedSol_eq_max`,
  `knapsackProfit_dantzigRoundedSol_ge`.
- Critical-item gap lower bound:
  `criticalItem_profit_ratio_ge`, `criticalItem_profit_ratio_ge_of_lt`.

## Formalization Notes

In `knapsack.tex` (`arXiv:2504.15885v3`), the displayed equality for
$\bm{p} \cdot \bm{x}'$ writes the floor-solution profit $\bm{p} \cdot \lfloor \bm{x}^* \rfloor$ as
$\sum_{k=1}^m \sum_{j = s_{k-1}+1}^{s_k - 1} p_j$. This double-sum formula omits integrally
assigned items when no item overflows the last knapsack ($\sum_{j=1}^n w_j \le \sum_{i=1}^m C_i$)
or when an item boundary coincides with a cumulative knapsack capacity
($\sum_{l=1}^{s_k - 1} w_l = \sum_{i=1}^k C_i$, where $s_k$ is not split across knapsacks and may
be assigned integrally to knapsack $k + 1$). See `knapsackProfit_floor_ne_doubleSum_witness` for
an explicit counterexample with positive integer capacities, weights, and profits, and
`knapsackProfit_floor_dantzigGreedySol_eq_doubleSum` for the repaired identity under strict
fractional splitting. The $(m + 1)$-approximation inequality and the critical-item gap bound hold
unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2504_15885

open PaperLib

/-! ### Multi-knapsack integer and linear programs -/

section MultiKnapsack

/-- Fractional feasibility predicate for the multi-knapsack linear relaxation with `m` knapsacks
of capacities `C` and `n` items of weights `w`: each knapsack `i` has total assigned weight at most
`C i`, each item `j` has total assigned fraction at most `1`, and all variables are nonnegative. -/
def IsFracKnapsackSol {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
  (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
  (∀ j : Fin n, ∀ i : Fin m, 0 ≤ x j i)

/-- Definitional equality for `IsFracKnapsackSol`. -/
theorem isFracKnapsackSol_def {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    IsFracKnapsackSol C w x =
      ((∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
       (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
       (∀ j : Fin n, ∀ i : Fin m, 0 ≤ x j i)) := rfl

/-- Logical equivalence unfolding `IsFracKnapsackSol`. -/
@[simp, grind =]
theorem isFracKnapsackSol_iff {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    IsFracKnapsackSol C w x ↔
      (∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
      (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
      (∀ j : Fin n, ∀ i : Fin m, 0 ≤ x j i) := Iff.rfl

/-- Integer feasibility predicate for the `0`-`1` multi-knapsack problem with `m` knapsacks of
capacities `C` and `n` items of weights `w`. -/
def IsIntKnapsackSol {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) : Prop :=
  (∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
  (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
  (∀ j : Fin n, ∀ i : Fin m, x j i = 0 ∨ x j i = 1)

/-- Definitional equality for `IsIntKnapsackSol`. -/
theorem isIntKnapsackSol_def {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    IsIntKnapsackSol C w x =
      ((∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
       (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
       (∀ j : Fin n, ∀ i : Fin m, x j i = 0 ∨ x j i = 1)) := rfl

/-- Logical equivalence unfolding `IsIntKnapsackSol`. -/
@[simp, grind =]
theorem isIntKnapsackSol_iff {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    IsIntKnapsackSol C w x ↔
      (∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
      (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
      (∀ j : Fin n, ∀ i : Fin m, x j i = 0 ∨ x j i = 1) := Iff.rfl

/-- Every integer multi-knapsack solution is also fractionally feasible. -/
theorem IsIntKnapsackSol.toFrac {n m : ℕ} {C : Fin m → ℕ} {w : Fin n → ℕ}
    {x : Fin n → Fin m → ℝ} (hx : IsIntKnapsackSol C w x) : IsFracKnapsackSol C w x :=
  ⟨hx.1, hx.2.1, fun j i ↦
    (hx.2.2 j i).elim (fun h ↦ by rw [h]) (fun h ↦ by rw [h]; exact zero_le_one)⟩

/-- Equivalence between `{0, 1}`-valued and `ℕ`-valued integrality constraints in the
multi-knapsack formulation, since `∑ i, x j i ≤ 1` and `x j i ∈ ℕ` force `x j i ∈ {0, 1}`. -/
theorem isIntKnapsackSol_iff_nat {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    IsIntKnapsackSol C w x ↔
      (∀ i : Fin m, ∑ j : Fin n, (w j : ℝ) * x j i ≤ (C i : ℝ)) ∧
      (∀ j : Fin n, ∑ i : Fin m, x j i ≤ 1) ∧
      (∀ j : Fin n, ∀ i : Fin m, ∃ k : ℕ, x j i = k) := by
  refine ⟨fun hx ↦ ⟨hx.1, hx.2.1, fun j i ↦
      (hx.2.2 j i).elim (fun h ↦ ⟨0, by simp [h]⟩) (fun h ↦ ⟨1, by simp [h]⟩)⟩,
    fun ⟨hcap, hass, hnat⟩ ↦ ⟨hcap, hass, fun j i ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := hnat j i
  have hnn : ∀ i' : Fin m, 0 ≤ x j i' := fun i' ↦ by
    obtain ⟨k', hk'⟩ := hnat j i'; rw [hk']; exact Nat.cast_nonneg k'
  have hk_le : k ≤ 1 := Nat.cast_le.mp (hk.symm.trans_le
    ((Finset.single_le_sum (fun i' _ ↦ hnn i') (Finset.mem_univ i)).trans
      ((hass j).trans_eq Nat.cast_one.symm)))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa using hk)

/-- Total profit `∑ j, ∑ i, p j * x j i` of an assignment `x` under item profits `p`. -/
def knapsackProfit {n m : ℕ} (p : Fin n → ℕ) (x : Fin n → Fin m → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin m, (p j : ℝ) * x j i

/-- Definitional equality for `knapsackProfit`. -/
theorem knapsackProfit_def {n m : ℕ} (p : Fin n → ℕ) (x : Fin n → Fin m → ℝ) :
    knapsackProfit p x = ∑ j : Fin n, ∑ i : Fin m, (p j : ℝ) * x j i := rfl

/-- Nonnegativity of `knapsackProfit` when all entries of `x` are nonnegative. -/
theorem knapsackProfit_nonneg {n m : ℕ} (p : Fin n → ℕ) {x : Fin n → Fin m → ℝ}
    (hx : ∀ j : Fin n, ∀ i : Fin m, 0 ≤ x j i) :
    0 ≤ knapsackProfit p x :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg (p j)) (hx j i)

/-- Every fractionally feasible assignment has profit at most `∑ j, (p j : ℝ)`. -/
theorem knapsackProfit_le_sum_profits {n m : ℕ} {C : Fin m → ℕ} {w : Fin n → ℕ}
    (p : Fin n → ℕ) {x : Fin n → Fin m → ℝ} (hx : IsFracKnapsackSol C w x) :
    knapsackProfit p x ≤ ∑ j : Fin n, (p j : ℝ) := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (Nat.cast_nonneg (p j)) (hx.2.1 j)

/-- Optimal objective value of the `0`-`1` multi-knapsack problem `MK_m(C, w, p)`. -/
noncomputable def knapsackOptProfit {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) : ℝ :=
  sSup { v : ℝ | ∃ x : Fin n → Fin m → ℝ, IsIntKnapsackSol C w x ∧ knapsackProfit p x = v }

/-- Definitional equality for `knapsackOptProfit`. -/
theorem knapsackOptProfit_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    knapsackOptProfit C w p =
      sSup { v : ℝ | ∃ x : Fin n → Fin m → ℝ, IsIntKnapsackSol C w x ∧ knapsackProfit p x = v } :=
  rfl

/-- The all-zero assignment is integer feasible for any capacities and weights. -/
theorem isIntKnapsackSol_zero {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) :
    IsIntKnapsackSol C w (fun _ _ ↦ 0) :=
  ⟨fun i ↦ by simp, fun j ↦ by simp, fun _ _ ↦ Or.inl rfl⟩

/-- Every integer feasible solution has profit at most `knapsackOptProfit C w p`. -/
theorem knapsackProfit_le_knapsackOptProfit {n m : ℕ} {C : Fin m → ℕ} {w : Fin n → ℕ}
    (p : Fin n → ℕ) {x : Fin n → Fin m → ℝ} (hx : IsIntKnapsackSol C w x) :
    knapsackProfit p x ≤ knapsackOptProfit C w p := by
  refine le_csSup ⟨∑ j : Fin n, (p j : ℝ), ?_⟩ ⟨x, hx, rfl⟩
  rintro v ⟨y, hy, rfl⟩
  exact knapsackProfit_le_sum_profits p hy.toFrac

end MultiKnapsack

/-! ### Surrogate relaxation and Martello–Toth LP equivalence -/

section SurrogateRelaxation

/-- Surrogate linear relaxation feasibility predicate `S-MK_m(C, w, p) = MK_1(∑ i, C i, w, p)`:
each item `j` receives `0 ≤ y j ≤ 1` and total weight `∑ j, w j * y j` is at most `∑ i, C i`. -/
def IsSurrogateSol {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (y : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1) ∧
  ∑ j : Fin n, (w j : ℝ) * y j ≤ ∑ i : Fin m, (C i : ℝ)

/-- Definitional equality for `IsSurrogateSol`. -/
theorem isSurrogateSol_def {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (y : Fin n → ℝ) :
    IsSurrogateSol C w y =
      ((∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1) ∧
       ∑ j : Fin n, (w j : ℝ) * y j ≤ ∑ i : Fin m, (C i : ℝ)) := rfl

/-- Logical equivalence unfolding `IsSurrogateSol`. -/
@[simp, grind =]
theorem isSurrogateSol_iff {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (y : Fin n → ℝ) :
    IsSurrogateSol C w y ↔
      (∀ j : Fin n, 0 ≤ y j ∧ y j ≤ 1) ∧
      ∑ j : Fin n, (w j : ℝ) * y j ≤ ∑ i : Fin m, (C i : ℝ) := Iff.rfl

/-- Bridge between `IsSurrogateSol` and `Optimization.IsFracKnapsackFeasible`. -/
theorem isSurrogateSol_iff_isFracKnapsackFeasible {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (y : Fin n → ℝ) :
    IsSurrogateSol C w y ↔
      Optimization.IsFracKnapsackFeasible Finset.univ (fun j ↦ (w j : ℝ)) (fun _ ↦ 1)
        (∑ i : Fin m, (C i : ℝ)) y := by
  simp [IsSurrogateSol, Optimization.isFracKnapsackFeasible_iff]

/-- Objective profit `∑ j, p j * y j` of a surrogate allocation `y`. -/
def surrogateProfit {n : ℕ} (p : Fin n → ℕ) (y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (p j : ℝ) * y j

/-- Definitional equality for `surrogateProfit`. -/
theorem surrogateProfit_def {n : ℕ} (p : Fin n → ℕ) (y : Fin n → ℝ) :
    surrogateProfit p y = ∑ j : Fin n, (p j : ℝ) * y j := rfl

/-- Aggregating a fractionally feasible multi-knapsack solution across knapsacks yields a feasible
surrogate solution with identical profit. -/
theorem surrogateSol_of_fracKnapsackSol {n m : ℕ} {C : Fin m → ℕ} {w : Fin n → ℕ}
    {x : Fin n → Fin m → ℝ} (hx : IsFracKnapsackSol C w x) :
    IsSurrogateSol C w (fun j ↦ ∑ i : Fin m, x j i) := by
  refine ⟨fun j ↦ ⟨Finset.sum_nonneg fun i _ ↦ hx.2.2 j i, hx.2.1 j⟩, ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ ↦ hx.1 i

/-- Profit preservation under knapsack aggregation. -/
theorem surrogateProfit_sum_eq_knapsackProfit {n m : ℕ} (p : Fin n → ℕ)
    (x : Fin n → Fin m → ℝ) :
    surrogateProfit p (fun j ↦ ∑ i : Fin m, x j i) = knapsackProfit p x := by
  simp only [surrogateProfit, knapsackProfit]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _

private lemma clamped_diff_eq {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    max 0 (min b v - max a u) = max a (min b v) - max a (min b u) := by
  rcases le_total v a with hva | hav
  · rw [min_eq_right (hva.trans hab), min_eq_right ((huv.trans hva).trans hab),
      max_eq_left hva, max_eq_left (huv.trans hva), sub_self,
      max_eq_left (sub_nonpos.mpr hva)]
  · rcases le_total b u with hbu | hub
    · rw [min_eq_left (hbu.trans huv), min_eq_left hbu, max_eq_right hab, sub_self,
        max_eq_left (sub_nonpos.mpr (hbu.trans (le_max_right a u)))]
    · rw [max_eq_right (le_min hab hav), min_eq_right hub,
        max_eq_right (sub_nonneg.mpr (max_le (le_min hab hav) (le_min hub huv)))]

private lemma fin_sum_sub (g : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin k, (g ((i : ℕ) + 1) - g i) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

private lemma sum_clamped_diff {k : ℕ} (f : ℕ → ℝ) (hf : Monotone f) {a b : ℝ} (hab : a ≤ b) :
    ∑ i : Fin k, max 0 (min b (f ((i : ℕ) + 1)) - max a (f i)) =
      max a (min b (f k)) - max a (min b (f 0)) := by
  have hcongr :
      ∑ i : Fin k, max 0 (min b (f ((i : ℕ) + 1)) - max a (f i)) =
        ∑ i : Fin k, (max a (min b (f ((i : ℕ) + 1))) - max a (min b (f i))) :=
    Finset.sum_congr rfl fun i _ ↦ clamped_diff_eq hab (hf (Nat.le_succ i))
  rw [hcongr]
  exact fin_sum_sub (fun i : ℕ ↦ max a (min b (f i))) k

private lemma prefix_sum_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) (j : Fin n) :
    (∑ l : Fin n, if (l : ℕ) < (j : ℕ) + 1 then f l else 0) =
      (∑ l : Fin n, if (l : ℕ) < (j : ℕ) then f l else 0) + f j := by
  classical
  have hite : ∀ l : Fin n,
      (if (l : ℕ) < (j : ℕ) + 1 then f l else 0) =
        (if (l : ℕ) < (j : ℕ) then f l else 0) + (if l = j then f l else 0) := by
    intro l
    by_cases hlj : l = j
    · subst hlj; simp
    · have hne : (l : ℕ) ≠ (j : ℕ) := fun h ↦ hlj (Fin.ext h)
      have hiff : (l : ℕ) < (j : ℕ) + 1 ↔ (l : ℕ) < (j : ℕ) := by omega
      split_ifs with h1 h2 <;> simp_all
  simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma prefix_sum_mono {n : ℕ} {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (f : Fin n → M) (hf : ∀ j : Fin n, 0 ≤ f j) :
    Monotone (fun k ↦ ∑ j : Fin n, if (j : ℕ) < k then f j else 0) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact hf j
  · exact le_rfl

private lemma prefix_sum_end {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ j : Fin n, if (j : ℕ) < n then f j else 0) = ∑ j : Fin n, f j :=
  Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]

private noncomputable def realWtPrefix {n : ℕ} (w : Fin n → ℕ) (y : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) < k then (w j : ℝ) * y j else 0

private lemma realWtPrefix_zero {n : ℕ} (w : Fin n → ℕ) (y : Fin n → ℝ) :
    realWtPrefix w y 0 = 0 := by simp [realWtPrefix]

private lemma realWtPrefix_succ {n : ℕ} (w : Fin n → ℕ) (y : Fin n → ℝ) (j : Fin n) :
    realWtPrefix w y ((j : ℕ) + 1) = realWtPrefix w y j + (w j : ℝ) * y j :=
  prefix_sum_succ (fun l ↦ (w l : ℝ) * y l) j

private lemma realWtPrefix_mono {n : ℕ} (w : Fin n → ℕ) {y : Fin n → ℝ}
    (hy : ∀ j : Fin n, 0 ≤ y j) : Monotone (realWtPrefix w y) :=
  prefix_sum_mono (fun j ↦ (w j : ℝ) * y j) fun j ↦ mul_nonneg (Nat.cast_nonneg (w j)) (hy j)

private lemma realWtPrefix_end {n : ℕ} (w : Fin n → ℕ) (y : Fin n → ℝ) :
    realWtPrefix w y n = ∑ j : Fin n, (w j : ℝ) * y j :=
  prefix_sum_end (fun j ↦ (w j : ℝ) * y j)

/-- Cumulative capacity `∑ i < k, C i` of the first `k` knapsacks. -/
def capPrefix {m : ℕ} (C : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if (i : ℕ) < k then C i else 0

/-- Definitional equality for `capPrefix`. -/
theorem capPrefix_def {m : ℕ} (C : Fin m → ℕ) (k : ℕ) :
    capPrefix C k = ∑ i : Fin m, if (i : ℕ) < k then C i else 0 := rfl

/-- `capPrefix C 0 = 0`. -/
@[simp, grind =]
theorem capPrefix_zero {m : ℕ} (C : Fin m → ℕ) : capPrefix C 0 = 0 := by simp [capPrefix]

/-- Recurrence `capPrefix C ((i : ℕ) + 1) = capPrefix C i + C i` for `i : Fin m`. -/
theorem capPrefix_succ {m : ℕ} (C : Fin m → ℕ) (i : Fin m) :
    capPrefix C ((i : ℕ) + 1) = capPrefix C i + C i := prefix_sum_succ C i

/-- Monotonicity of `capPrefix C`. -/
theorem capPrefix_mono {m : ℕ} (C : Fin m → ℕ) : Monotone (capPrefix C) :=
  prefix_sum_mono C fun i ↦ Nat.zero_le (C i)

/-- Total capacity identity `capPrefix C m = ∑ i : Fin m, C i`. -/
theorem capPrefix_end {m : ℕ} (C : Fin m → ℕ) : capPrefix C m = ∑ i : Fin m, C i :=
  prefix_sum_end C

/-- Martello–Toth LP equivalence: when `0 < m`, any feasible surrogate solution `y` decomposes into
a fractionally feasible multi-knapsack assignment `x` preserving every item's total allocation
`∑ i, x j i = y j`. -/
theorem exists_fracKnapsackSol_of_surrogateSol {n m : ℕ} (hm : 0 < m)
    {C : Fin m → ℕ} {w : Fin n → ℕ} {y : Fin n → ℝ} (hy : IsSurrogateSol C w y) :
    ∃ x : Fin n → Fin m → ℝ,
      IsFracKnapsackSol C w x ∧ (∀ j : Fin n, ∑ i : Fin m, x j i = y j) := by
  let U : ℕ → ℝ := realWtPrefix w y
  let P : ℕ → ℝ := fun k ↦ (capPrefix C k : ℝ)
  have hU_mono : Monotone U := realWtPrefix_mono w fun j ↦ (hy.1 j).1
  have hP_mono : Monotone P := fun a b hab ↦ Nat.cast_le.mpr (capPrefix_mono C hab)
  have hU_nn : ∀ k : ℕ, 0 ≤ U k := fun k ↦ by
    simpa [U, realWtPrefix_zero] using hU_mono (Nat.zero_le k)
  have hP_nn : ∀ k : ℕ, 0 ≤ P k := fun k ↦ Nat.cast_nonneg (capPrefix C k)
  have hUP : U n ≤ P m := by
    have h1 : U n = ∑ j : Fin n, (w j : ℝ) * y j := realWtPrefix_end w y
    have h2 : P m = ∑ i : Fin m, (C i : ℝ) := by simp [P, capPrefix_end]
    linarith [hy.2]
  let x : Fin n → Fin m → ℝ := fun j i ↦
    if w j = 0 then (if (i : ℕ) = 0 then y j else 0)
    else max 0 (min (U ((j : ℕ) + 1)) (P ((i : ℕ) + 1)) - max (U j) (P i)) / (w j : ℝ)
  have hrow : ∀ j : Fin n, ∑ i : Fin m, x j i = y j := by
    intro j
    by_cases hwj : w j = 0
    · simp only [x, hwj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · simp
    · have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
      have hab : U j ≤ U ((j : ℕ) + 1) := hU_mono (Nat.le_succ j)
      have hsum : ∑ i : Fin m, x j i =
          (∑ i : Fin m, max 0 (min (U ((j : ℕ) + 1)) (P ((i : ℕ) + 1)) - max (U j) (P i))) /
            (w j : ℝ) := by
        simp only [x, hwj, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum, sum_clamped_diff P hP_mono hab, show P 0 = 0 by simp [P],
        min_eq_left (le_trans (hU_mono j.isLt) hUP), max_eq_right hab,
        min_eq_right (hU_nn _), max_eq_left (hU_nn _),
        show U ((j : ℕ) + 1) - U j = (w j : ℝ) * y j by dsimp [U]; rw [realWtPrefix_succ]; ring,
        mul_div_cancel_left₀ _ hwpos.ne']
  refine ⟨x, ⟨?_, fun j ↦ (hrow j).symm ▸ (hy.1 j).2, fun j i ↦ ?_⟩, hrow⟩
  · intro i
    have hcd : P i ≤ P ((i : ℕ) + 1) := hP_mono (Nat.le_succ i)
    have hterm : ∀ j : Fin n,
        (w j : ℝ) * x j i =
          max 0 (min (P ((i : ℕ) + 1)) (U ((j : ℕ) + 1)) - max (P i) (U j)) := by
      intro j
      by_cases hwj : w j = 0
      · have hUeq : U ((j : ℕ) + 1) = U j := by
          dsimp [U]; rw [realWtPrefix_succ, hwj, Nat.cast_zero, zero_mul, add_zero]
        simp only [x, hwj, ↓reduceIte, Nat.cast_zero, zero_mul]
        rw [hUeq, clamped_diff_eq hcd le_rfl, sub_self]
      · have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
        simp only [x, hwj, ↓reduceIte]
        rw [mul_div_cancel₀ _ hwpos.ne', min_comm (U ((j : ℕ) + 1)) (P ((i : ℕ) + 1)),
          max_comm (U j) (P i)]
    calc ∑ j : Fin n, (w j : ℝ) * x j i
        = ∑ j : Fin n, max 0 (min (P ((i : ℕ) + 1)) (U ((j : ℕ) + 1)) - max (P i) (U j)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = max (P i) (min (P ((i : ℕ) + 1)) (U n)) - max (P i) (min (P ((i : ℕ) + 1)) (U 0)) :=
          sum_clamped_diff U hU_mono hcd
      _ ≤ P ((i : ℕ) + 1) - P i := by
          have hU0 : U 0 = 0 := realWtPrefix_zero w y
          rw [hU0, min_eq_right (hP_nn _), max_eq_left (hP_nn _)]
          linarith [max_le hcd (min_le_left (P ((i : ℕ) + 1)) (U n))]
      _ = (C i : ℝ) := by dsimp [P]; rw [capPrefix_succ, Nat.cast_add]; ring
  · by_cases hwj : w j = 0
    · simp only [x, hwj, ↓reduceIte]
      split_ifs
      · exact (hy.1 j).1
      · exact le_rfl
    · simp only [x, hwj, ↓reduceIte]; exact div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

/-- Profit-preserving corollary of Martello–Toth LP equivalence: any surrogate solution `y`
lifts to a fractionally feasible multi-knapsack assignment with equal profit. -/
theorem exists_fracKnapsackSol_profit_eq_surrogateProfit {n m : ℕ} (hm : 0 < m)
    {C : Fin m → ℕ} {w : Fin n → ℕ} (p : Fin n → ℕ) {y : Fin n → ℝ}
    (hy : IsSurrogateSol C w y) :
    ∃ x : Fin n → Fin m → ℝ,
      IsFracKnapsackSol C w x ∧ knapsackProfit p x = surrogateProfit p y := by
  obtain ⟨x, hx, hrow⟩ := exists_fracKnapsackSol_of_surrogateSol hm hy
  refine ⟨x, hx, ?_⟩
  rw [← surrogateProfit_sum_eq_knapsackProfit]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hrow j)

end SurrogateRelaxation

/-! ### Dantzig greedy fill, critical items, and surrogate optimality -/

section DantzigGreedy

/-- Cumulative weight `∑ j < k, w j` of the first `k` items. -/
def wtPrefix {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin n, if (j : ℕ) < k then w j else 0

/-- Definitional equality for `wtPrefix`. -/
theorem wtPrefix_def {n : ℕ} (w : Fin n → ℕ) (k : ℕ) :
    wtPrefix w k = ∑ j : Fin n, if (j : ℕ) < k then w j else 0 := rfl

/-- `wtPrefix w 0 = 0`. -/
@[simp, grind =]
theorem wtPrefix_zero {n : ℕ} (w : Fin n → ℕ) : wtPrefix w 0 = 0 := by simp [wtPrefix]

/-- Recurrence `wtPrefix w ((j : ℕ) + 1) = wtPrefix w j + w j` for `j : Fin n`. -/
theorem wtPrefix_succ {n : ℕ} (w : Fin n → ℕ) (j : Fin n) :
    wtPrefix w ((j : ℕ) + 1) = wtPrefix w j + w j := prefix_sum_succ w j

/-- Monotonicity of `wtPrefix w`. -/
theorem wtPrefix_mono {n : ℕ} (w : Fin n → ℕ) : Monotone (wtPrefix w) :=
  prefix_sum_mono w fun j ↦ Nat.zero_le (w j)

/-- Total weight identity `wtPrefix w n = ∑ j : Fin n, w j`. -/
theorem wtPrefix_end {n : ℕ} (w : Fin n → ℕ) : wtPrefix w n = ∑ j : Fin n, w j :=
  prefix_sum_end w

/-- Dantzig's greedy fractional fill across the `m` knapsacks: items are scanned in index order
`0, ..., n - 1` and packed greedily across knapsacks `0, ..., m - 1`, splitting an item across
consecutive knapsacks whenever it exceeds the remaining capacity of the current knapsack. -/
noncomputable def dantzigGreedySol {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    Fin n → Fin m → ℝ :=
  fun j i ↦
    if w j = 0 then
      if (i : ℕ) = 0 ∧ 0 < p j then 1 else 0
    else
      max 0 (min (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ) -
        max (wtPrefix w j : ℝ) (capPrefix C i : ℝ)) / (w j : ℝ)

/-- Definitional equality for `dantzigGreedySol`. -/
theorem dantzigGreedySol_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (j : Fin n)
    (i : Fin m) :
    dantzigGreedySol C w p j i =
      if w j = 0 then
        if (i : ℕ) = 0 ∧ 0 < p j then 1 else 0
      else
        max 0 (min (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ) -
          max (wtPrefix w j : ℝ) (capPrefix C i : ℝ)) / (w j : ℝ) := rfl

private lemma clamped_unit_div {a b d : ℝ} (hd : 0 < d) :
    (max a (min (a + d) b) - a) / d = min 1 (max 0 ((b - a) / d)) := by
  rcases le_total b a with hba | hab
  · rw [min_eq_right (hba.trans (le_add_of_nonneg_right hd.le)), max_eq_left hba, sub_self,
      zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) hd.le),
      min_eq_right zero_le_one]
  · rw [max_eq_right (div_nonneg (sub_nonneg.mpr hab) hd.le)]
    rcases le_total (a + d) b with hdb | hbd
    · rw [min_eq_left hdb, max_eq_right (le_add_of_nonneg_right hd.le), add_sub_cancel_left,
        div_self hd.ne', min_eq_left ((one_le_div hd).mpr (by linarith))]
    · rw [min_eq_right hbd, max_eq_right hab, min_eq_right ((div_le_one hd).mpr (by linarith))]

/-- Total fraction `∑ i, dantzigGreedySol C w p j i` assigned to item `j` across all `m`
knapsacks when `0 < m`. -/
theorem dantzigGreedySol_row_sum {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (j : Fin n) :
    ∑ i : Fin m, dantzigGreedySol C w p j i =
      if w j = 0 then (if 0 < p j then 1 else 0)
      else min 1 (max 0 (((capPrefix C m : ℝ) - (wtPrefix w j : ℝ)) / (w j : ℝ))) := by
  let W : ℕ → ℝ := fun k ↦ (wtPrefix w k : ℝ)
  let P : ℕ → ℝ := fun k ↦ (capPrefix C k : ℝ)
  have hW_mono : Monotone W := fun a b hab ↦ Nat.cast_le.mpr (wtPrefix_mono w hab)
  have hP_mono : Monotone P := fun a b hab ↦ Nat.cast_le.mpr (capPrefix_mono C hab)
  have hW_nn : ∀ k : ℕ, 0 ≤ W k := fun k ↦ Nat.cast_nonneg _
  by_cases hwj : w j = 0
  · simp only [dantzigGreedySol, hwj, ↓reduceIte]
    by_cases hpj : 0 < p j
    · simp only [hpj, and_true, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp
      · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
      · simp
    · simp [hpj]
  · simp only [dantzigGreedySol, hwj, ↓reduceIte]
    have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
    have hab : W j ≤ W ((j : ℕ) + 1) := hW_mono (Nat.le_succ j)
    have hsum : (∑ i : Fin m,
        max 0 (min (W ((j : ℕ) + 1)) (P ((i : ℕ) + 1)) - max (W j) (P i)) / (w j : ℝ)) =
        (∑ i : Fin m,
          max 0 (min (W ((j : ℕ) + 1)) (P ((i : ℕ) + 1)) - max (W j) (P i))) / (w j : ℝ) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum, sum_clamped_diff P hP_mono hab]
    have hP0 : P 0 = 0 := by simp [P]
    rw [hP0, min_eq_right (hW_nn _), max_eq_left (hW_nn _),
      show W ((j : ℕ) + 1) = W j + (w j : ℝ) by dsimp [W]; rw [wtPrefix_succ, Nat.cast_add]]
    exact clamped_unit_div hwpos

private lemma dantzigGreedySol_row_sum_eq_one {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {j : Fin n} (hwj : w j ≠ 0)
    (hle : wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C m) :
    ∑ i : Fin m, dantzigGreedySol C w p j i = 1 := by
  rw [dantzigGreedySol_row_sum hm C w p j]
  simp only [hwj, ↓reduceIte]
  have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
  have hcast : (wtPrefix w j : ℝ) + (w j : ℝ) ≤ (capPrefix C m : ℝ) := by
    exact_mod_cast (by rw [← wtPrefix_succ]; exact hle)
  have h1 : 1 ≤ ((capPrefix C m : ℝ) - (wtPrefix w j : ℝ)) / (w j : ℝ) :=
    (one_le_div hwpos).mpr (le_sub_iff_add_le'.mpr hcast)
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma dantzigGreedySol_row_sum_eq_zero {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {j : Fin n} (hwj : w j ≠ 0) (hle : capPrefix C m ≤ wtPrefix w j) :
    ∑ i : Fin m, dantzigGreedySol C w p j i = 0 := by
  rw [dantzigGreedySol_row_sum hm C w p j]
  simp only [hwj, ↓reduceIte]
  have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
  have h0 : ((capPrefix C m : ℝ) - (wtPrefix w j : ℝ)) / (w j : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hle)) hwpos.le
  rw [max_eq_left h0, min_eq_right zero_le_one]

/-- Dantzig's greedy assignment is fractionally feasible for `MK_m(C, w, p)`. -/
theorem isFracKnapsackSol_dantzigGreedySol {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    IsFracKnapsackSol C w (dantzigGreedySol C w p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let W : ℕ → ℝ := fun k ↦ (wtPrefix w k : ℝ)
    let P : ℕ → ℝ := fun k ↦ (capPrefix C k : ℝ)
    have hW_mono : Monotone W := fun a b hab ↦ Nat.cast_le.mpr (wtPrefix_mono w hab)
    have hP_mono : Monotone P := fun a b hab ↦ Nat.cast_le.mpr (capPrefix_mono C hab)
    have hP_nn : ∀ k : ℕ, 0 ≤ P k := fun k ↦ Nat.cast_nonneg _
    have hcd : P i ≤ P ((i : ℕ) + 1) := hP_mono (Nat.le_succ i)
    have hterm : ∀ j : Fin n,
        (w j : ℝ) * dantzigGreedySol C w p j i =
          max 0 (min (P ((i : ℕ) + 1)) (W ((j : ℕ) + 1)) - max (P i) (W j)) := by
      intro j
      by_cases hwj : w j = 0
      · have hWeq : W ((j : ℕ) + 1) = W j := by dsimp [W]; rw [wtPrefix_succ, hwj, add_zero]
        simp only [dantzigGreedySol, hwj, ↓reduceIte, Nat.cast_zero, zero_mul]
        rw [hWeq, clamped_diff_eq hcd le_rfl, sub_self]
      · have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
        simp only [dantzigGreedySol, hwj, ↓reduceIte]
        rw [mul_div_cancel₀ _ hwpos.ne', min_comm (W ((j : ℕ) + 1)) (P ((i : ℕ) + 1)),
          max_comm (W j) (P i)]
    calc ∑ j : Fin n, (w j : ℝ) * dantzigGreedySol C w p j i
        = ∑ j : Fin n, max 0 (min (P ((i : ℕ) + 1)) (W ((j : ℕ) + 1)) - max (P i) (W j)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = max (P i) (min (P ((i : ℕ) + 1)) (W n)) - max (P i) (min (P ((i : ℕ) + 1)) (W 0)) :=
          sum_clamped_diff W hW_mono hcd
      _ ≤ P ((i : ℕ) + 1) - P i := by
          have hW0 : W 0 = 0 := by simp [W]
          rw [hW0, min_eq_right (hP_nn _), max_eq_left (hP_nn _)]
          linarith [max_le hcd (min_le_left (P ((i : ℕ) + 1)) (W n))]
      _ = (C i : ℝ) := by dsimp [P]; rw [capPrefix_succ, Nat.cast_add]; ring
  · intro j
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [dantzigGreedySol_row_sum hm C w p j]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact min_le_left _ _
  · intro j i
    by_cases hwj : w j = 0
    · simp only [dantzigGreedySol, hwj, ↓reduceIte]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    · simp only [dantzigGreedySol, hwj, ↓reduceIte]
      exact div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

private lemma pairwise_lt_find?_prev {α : Type*} [LinearOrder α] (L : List α)
    (hL : L.Pairwise (· < ·)) (f : α → Bool) (a : α) (h : L.find? f = some a) :
    ∀ j ∈ L, j < a → f j = false := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hL
    cases hfx : f x
    · rw [List.find?_cons_of_neg (by simp [hfx])] at h
      intro j hj hja
      rcases List.mem_cons.mp hj with rfl | hjxs
      · exact hfx
      · exact ih hxs h j hjxs hja
    · rw [List.find?_cons_of_pos hfx] at h
      injection h with hxa; subst hxa
      intro j hj hjx
      rcases List.mem_cons.mp hj with rfl | hjxs
      · exact absurd hjx (lt_irrefl _)
      · exact absurd hjx (lt_asymm (hx j hjxs))

private lemma finRange_find?_eq_some_iff {n : ℕ} (f : Fin n → Bool) (a : Fin n) :
    (List.finRange n).find? f = some a ↔ f a = true ∧ ∀ j : Fin n, j < a → f j = false := by
  have hpair : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simpa using hij
  refine ⟨fun h ↦ ⟨List.find?_some h,
      fun j hja ↦ pairwise_lt_find?_prev _ hpair f a h j (List.mem_finRange j) hja⟩, ?_⟩
  rintro ⟨hfa, hprev⟩
  cases h : (List.finRange n).find? f with
  | none => exact absurd hfa (List.find?_eq_none.mp h a (List.mem_finRange a))
  | some b =>
    have hfb : f b = true := List.find?_some h
    have hprev_b := fun j hjb ↦ pairwise_lt_find?_prev _ hpair f b h j (List.mem_finRange j) hjb
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd hfa (by simp [hprev_b a hab])
    · rfl
    · exact absurd hfb (by simp [hprev b hba])

private lemma pos_weight_of_first_exceeding {n : ℕ} (w : Fin n → ℕ) (B : ℕ) (s : Fin n)
    (hs : B < wtPrefix w ((s : ℕ) + 1))
    (hprev : ∀ j : Fin n, j < s → wtPrefix w ((j : ℕ) + 1) ≤ B) :
    0 < w s := by
  by_contra hws
  have hws0 : w s = 0 := Nat.eq_zero_of_not_pos hws
  have hsucc : wtPrefix w ((s : ℕ) + 1) = wtPrefix w s := by rw [wtPrefix_succ, hws0, add_zero]
  rcases Nat.eq_zero_or_pos (s : ℕ) with hs0 | hspos
  · have hW0 : wtPrefix w s = 0 := by
      rw [show s = ⟨0, Nat.zero_lt_of_lt s.isLt⟩ from Fin.ext hs0]; exact wtPrefix_zero w
    omega
  · let s' : Fin n := ⟨(s : ℕ) - 1, by omega⟩
    have hs'_succ : (s' : ℕ) + 1 = (s : ℕ) := Nat.sub_add_cancel hspos
    have hle := hprev s' (Fin.mk_lt_mk.mpr (by omega))
    rw [hs'_succ] at hle; omega

/-- Dantzig greedy optimality: when `0 < m` and items are ordered by nonincreasing unit profit
`(p j₂ : ℝ) * w j₁ ≤ (p j₁ : ℝ) * w j₂` for `j₁ ≤ j₂`, the Dantzig greedy fractional solution
maximizes profit over all feasible surrogate solutions `y`. -/
theorem surrogateProfit_le_dantzigGreedySol {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hsort : ∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → (p j₂ : ℝ) * w j₁ ≤ (p j₁ : ℝ) * w j₂)
    {y : Fin n → ℝ} (hy : IsSurrogateSol C w y) :
    surrogateProfit p y ≤ knapsackProfit p (dantzigGreedySol C w p) := by
  let yStar : Fin n → ℝ := fun j ↦ ∑ i : Fin m, dantzigGreedySol C w p j i
  rw [← surrogateProfit_sum_eq_knapsackProfit p (dantzigGreedySol C w p)]
  change surrogateProfit p y ≤ surrogateProfit p yStar
  let B : ℕ := capPrefix C m
  cases hfind :
      (List.finRange n).find? (fun j : Fin n ↦ decide (B < wtPrefix w ((j : ℕ) + 1))) with
  | none =>
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hleB : wtPrefix w ((j : ℕ) + 1) ≤ B := by
      have hnot := List.find?_eq_none.mp hfind j (List.mem_finRange j); simpa using hnot
    by_cases hwj : w j = 0
    · dsimp only [yStar]; rw [dantzigGreedySol_row_sum hm C w p j]; simp only [hwj, ↓reduceIte]
      by_cases hpj : 0 < p j
      · simp only [hpj, ↓reduceIte, mul_one]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hy.1 j).2
      · simp [Nat.eq_zero_of_not_pos hpj]
    · dsimp only [yStar]
      rw [dantzigGreedySol_row_sum_eq_one hm C w p hwj hleB, mul_one]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hy.1 j).2
  | some s =>
    have hspec := (finRange_find?_eq_some_iff
      (fun j : Fin n ↦ decide (B < wtPrefix w ((j : ℕ) + 1))) s).mp hfind
    have hs_gt : B < wtPrefix w ((s : ℕ) + 1) := by simpa using hspec.1
    have hprev : ∀ j : Fin n, j < s → wtPrefix w ((j : ℕ) + 1) ≤ B := fun j hj ↦ by
      have := hspec.2 j hj; simpa using this
    have hws_pos : 0 < w s := pos_weight_of_first_exceeding w B s hs_gt hprev
    have hws_real : (0 : ℝ) < (w s : ℝ) := Nat.cast_pos.mpr hws_pos
    have hWs_le : wtPrefix w s ≤ B := by
      rcases Nat.eq_zero_or_pos (s : ℕ) with hs0 | hspos
      · rw [show s = ⟨0, Nat.zero_lt_of_lt s.isLt⟩ from Fin.ext hs0, wtPrefix_zero]
        exact Nat.zero_le _
      · let s' : Fin n := ⟨(s : ℕ) - 1, by omega⟩
        have hle := hprev s' (Fin.mk_lt_mk.mpr (by omega))
        rwa [show (s' : ℕ) + 1 = (s : ℕ) from Nat.sub_add_cancel hspos] at hle
    let τ : ℝ := (p s : ℝ) / (w s : ℝ)
    have hτ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) hws_real.le
    have hwt_s : (w s : ℝ) * yStar s = (B : ℝ) - (wtPrefix w s : ℝ) := by
      dsimp only [yStar]; rw [dantzigGreedySol_row_sum hm C w p s]
      simp only [hws_pos.ne', ↓reduceIte]
      have hge0 : 0 ≤ ((B : ℝ) - (wtPrefix w s : ℝ)) / (w s : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hWs_le)) hws_real.le
      have hle1 : ((B : ℝ) - (wtPrefix w s : ℝ)) / (w s : ℝ) ≤ 1 := (div_le_one hws_real).mpr
        (sub_le_iff_le_add'.mpr (by exact_mod_cast (by rw [← wtPrefix_succ]; exact hs_gt.le)))
      change (w s : ℝ) * min 1 (max 0 (((B : ℝ) - (wtPrefix w s : ℝ)) / (w s : ℝ))) = _
      rw [max_eq_right hge0, min_eq_right hle1, mul_div_cancel₀ _ hws_real.ne']
    have hwt_sum : ∑ j : Fin n, (w j : ℝ) * yStar j = (B : ℝ) := by
      have hsplit : ∀ j : Fin n, (w j : ℝ) * yStar j =
          (if (j : ℕ) < (s : ℕ) then (w j : ℝ) else 0) +
            (if j = s then (B : ℝ) - (wtPrefix w s : ℝ) else 0) := fun j ↦ by
        rcases lt_trichotomy j s with hlt | rfl | hgt
        · by_cases hwj : w j = 0
          · simp [Fin.lt_def.mp hlt, ne_of_lt hlt, hwj]
          · dsimp only [yStar]; rw [dantzigGreedySol_row_sum_eq_one hm C w p hwj (hprev j hlt)]
            simp [Fin.lt_def.mp hlt, ne_of_lt hlt]
        · simp [hwt_s]
        · have hnlt : ¬ ((j : ℕ) < (s : ℕ)) := not_lt.mpr (Fin.lt_def.mp hgt).le
          by_cases hwj : w j = 0
          · simp [hnlt, ne_of_gt hgt, hwj]
          · dsimp only [yStar]
            rw [dantzigGreedySol_row_sum_eq_zero hm C w p hwj
              (le_trans hs_gt.le (wtPrefix_mono w hgt))]
            simp [hnlt, ne_of_gt hgt]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hpref : (∑ j : Fin n, if (j : ℕ) < (s : ℕ) then (w j : ℝ) else 0) =
          (wtPrefix w s : ℝ) := by
        simp only [wtPrefix, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      linarith
    have hterm : ∀ j : Fin n, 0 ≤ ((p j : ℝ) - τ * (w j : ℝ)) * (yStar j - y j) := fun j ↦ by
      rcases lt_trichotomy j s with hlt | rfl | hgt
      · have hpos : 0 ≤ (p j : ℝ) - τ * (w j : ℝ) := sub_nonneg.mpr (by
          dsimp [τ]; rw [div_mul_eq_mul_div, div_le_iff₀ hws_real]
          simpa [mul_comm] using hsort j s hlt.le)
        by_cases hwj : w j = 0
        · by_cases hpj : 0 < p j
          · have hy1 : yStar j = 1 := by
              dsimp only [yStar]; rw [dantzigGreedySol_row_sum hm C w p j]; simp [hwj, hpj]
            exact mul_nonneg hpos (sub_nonneg.mpr (hy1 ▸ (hy.1 j).2))
          · simp [hwj, Nat.eq_zero_of_not_pos hpj]
        · have hy1 : yStar j = 1 := dantzigGreedySol_row_sum_eq_one hm C w p hwj (hprev j hlt)
          exact mul_nonneg hpos (sub_nonneg.mpr (hy1 ▸ (hy.1 j).2))
      · rw [show (p j : ℝ) - τ * (w j : ℝ) = 0 by
          dsimp [τ]; rw [div_mul_cancel₀ _ hws_real.ne', sub_self], zero_mul]
      · have hle : (p j : ℝ) ≤ τ * (w j : ℝ) := by
          dsimp [τ]; rw [div_mul_eq_mul_div, le_div_iff₀ hws_real]; exact hsort s j hgt.le
        have hneg : (p j : ℝ) - τ * (w j : ℝ) ≤ 0 := sub_nonpos.mpr hle
        by_cases hwj : w j = 0
        · simp [hwj, Nat.cast_nonpos.mp (by simpa [hwj] using hle : (p j : ℝ) ≤ 0)]
        · have hy0 : yStar j = 0 :=
            dantzigGreedySol_row_sum_eq_zero hm C w p hwj (le_trans hs_gt.le (wtPrefix_mono w hgt))
          exact mul_nonneg_of_nonpos_of_nonpos hneg (by rw [hy0]; linarith [(hy.1 j).1])
    have hid :
        surrogateProfit p yStar - surrogateProfit p y =
          (∑ j : Fin n, ((p j : ℝ) - τ * (w j : ℝ)) * (yStar j - y j)) +
            (τ * ((B : ℝ) - ∑ j : Fin n, (w j : ℝ) * y j) -
              τ * ((B : ℝ) - ∑ j : Fin n, (w j : ℝ) * yStar j)) := by
      simp only [surrogateProfit, sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib,
        ← Finset.mul_sum]; ring
    have h1 : 0 ≤ ∑ j : Fin n, ((p j : ℝ) - τ * (w j : ℝ)) * (yStar j - y j) :=
      Finset.sum_nonneg fun j _ ↦ hterm j
    have h2 : 0 ≤ τ * ((B : ℝ) - ∑ j : Fin n, (w j : ℝ) * y j) :=
      mul_nonneg hτ0 (sub_nonneg.mpr (by simpa [B, capPrefix_end] using hy.2))
    have h3 : τ * ((B : ℝ) - ∑ j : Fin n, (w j : ℝ) * yStar j) = 0 := by
      rw [hwt_sum, sub_self, mul_zero]
    linarith

/-- Every integer multi-knapsack solution has profit at most
`knapsackProfit p (dantzigGreedySol C w p)` when `0 < m` and items are ordered by nonincreasing
unit profit. -/
theorem knapsackOptProfit_le_dantzigGreedySol {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hsort : ∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → (p j₂ : ℝ) * w j₁ ≤ (p j₁ : ℝ) * w j₂) :
    knapsackOptProfit C w p ≤ knapsackProfit p (dantzigGreedySol C w p) := by
  refine csSup_le ⟨0, fun _ _ ↦ 0, isIntKnapsackSol_zero C w, by simp [knapsackProfit]⟩ ?_
  rintro v ⟨x, hx, rfl⟩
  rw [← surrogateProfit_sum_eq_knapsackProfit]
  exact surrogateProfit_le_dantzigGreedySol hm C w p hsort
    (surrogateSol_of_fracKnapsackSol hx.toFrac)

/-- Critical item relative to knapsack `k : Fin m`, defined as the first item `j : Fin n`
whose cumulative weight `∑ l ≤ j, w l` strictly exceeds `∑ i ≤ k, C i`. -/
def criticalItem? {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m) : Option (Fin n) :=
  (List.finRange n).find?
    (fun j : Fin n ↦ decide (capPrefix C ((k : ℕ) + 1) < wtPrefix w ((j : ℕ) + 1)))

/-- Definitional equality for `criticalItem?`. -/
theorem criticalItem?_def {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m) :
    criticalItem? C w k =
      (List.finRange n).find?
        (fun j : Fin n ↦ decide (capPrefix C ((k : ℕ) + 1) < wtPrefix w ((j : ℕ) + 1))) := rfl

/-- Characterization of `criticalItem? C w k = some s`. -/
theorem criticalItem?_eq_some_iff {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m)
    (s : Fin n) :
    criticalItem? C w k = some s ↔
      capPrefix C ((k : ℕ) + 1) < wtPrefix w ((s : ℕ) + 1) ∧
      ∀ j : Fin n, j < s → wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C ((k : ℕ) + 1) := by
  rw [criticalItem?_def, finRange_find?_eq_some_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]

/-- Characterization of `criticalItem? C w k = none`. -/
theorem criticalItem?_eq_none_iff {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m) :
    criticalItem? C w k = none ↔
      ∀ j : Fin n, wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C ((k : ℕ) + 1) := by
  rw [criticalItem?_def, List.find?_eq_none]
  simp only [List.mem_finRange, decide_eq_true_eq, not_lt, forall_const]

/-- Every critical item has strictly positive weight. -/
theorem pos_weight_of_criticalItem? {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m)
    (s : Fin n) (hs : criticalItem? C w k = some s) : 0 < w s := by
  obtain ⟨hgt, hprev⟩ := (criticalItem?_eq_some_iff C w k s).mp hs
  exact pos_weight_of_first_exceeding w (capPrefix C ((k : ℕ) + 1)) s hgt hprev

/-- Finite set of all critical items `s_k` across knapsacks `k : Fin m`. -/
def criticalItemFinset {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin m)).biUnion fun k ↦
    match criticalItem? C w k with
    | none => ∅
    | some j => {j}

/-- Membership characterization for `criticalItemFinset`. -/
@[simp, grind =]
theorem mem_criticalItemFinset {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (j : Fin n) :
    j ∈ criticalItemFinset C w ↔ ∃ k : Fin m, criticalItem? C w k = some j := by
  simp only [criticalItemFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine exists_congr fun k ↦ ?_
  cases h : criticalItem? C w k <;> simp [eq_comm]

/-- There are at most `m` critical items. -/
theorem card_criticalItemFinset_le {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) :
    (criticalItemFinset C w).card ≤ m := by
  let f : Fin m → Finset (Fin n) := fun k ↦
    match criticalItem? C w k with
    | none => ∅
    | some j => {j}
  calc (criticalItemFinset C w).card
      ≤ ∑ k : Fin m, (f k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin m, 1 := Finset.sum_le_sum fun k _ ↦ by
        dsimp [f]; cases criticalItem? C w k <;> simp
    _ = m := by simp

private lemma dantzigGreedySol_eq_zero_of_disjoint {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {j : Fin n} (hwj : w j ≠ 0) {i : Fin m}
    (hdisj : capPrefix C ((i : ℕ) + 1) ≤ wtPrefix w j ∨
      wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C i) :
    dantzigGreedySol C w p j i = 0 := by
  simp only [dantzigGreedySol, hwj, ↓reduceIte]
  have hsub : min (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ) -
      max (wtPrefix w j : ℝ) (capPrefix C i : ℝ) ≤ 0 := by
    rcases hdisj with h1 | h2
    · linarith [min_le_right (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ),
        le_max_left (wtPrefix w j : ℝ) (capPrefix C i : ℝ), (Nat.cast_le (α := ℝ)).mpr h1]
    · linarith [min_le_left (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ),
        le_max_right (wtPrefix w j : ℝ) (capPrefix C i : ℝ), (Nat.cast_le (α := ℝ)).mpr h2]
  rw [max_eq_left hsub, zero_div]

private lemma dantzigGreedySol_eq_one_of_subset {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {j : Fin n} (hwj : w j ≠ 0) {i : Fin m}
    (hlo : capPrefix C i ≤ wtPrefix w j)
    (hhi : wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C ((i : ℕ) + 1)) :
    dantzigGreedySol C w p j i = 1 := by
  have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
  simp only [dantzigGreedySol, hwj, ↓reduceIte]
  rw [max_eq_left (Nat.cast_le.mpr hlo), min_eq_left (Nat.cast_le.mpr hhi),
    wtPrefix_succ, Nat.cast_add, add_sub_cancel_left, max_eq_right hwpos.le, div_self hwpos.ne']

/-- Every non-critical item receives `{0, 1}`-valued entries across all knapsacks in
`dantzigGreedySol C w p`. -/
theorem dantzigGreedySol_mem_zero_one_of_notMem {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {j : Fin n} (hj : j ∉ criticalItemFinset C w) (i : Fin m) :
    dantzigGreedySol C w p j i = 0 ∨ dantzigGreedySol C w p j i = 1 := by
  by_cases hwj : w j = 0
  · simp only [dantzigGreedySol, hwj, ↓reduceIte]; split_ifs <;> simp
  · have hnot_split : ∀ k : Fin m,
        ¬ (wtPrefix w j ≤ capPrefix C ((k : ℕ) + 1) ∧
          capPrefix C ((k : ℕ) + 1) < wtPrefix w ((j : ℕ) + 1)) := by
      rintro k ⟨h1, h2⟩
      exact hj ((mem_criticalItemFinset C w j).mpr ⟨k, (criticalItem?_eq_some_iff C w k j).mpr
        ⟨h2, fun l hlj ↦ le_trans (wtPrefix_mono w (hlj : (l : ℕ) + 1 ≤ (j : ℕ))) h1⟩⟩)
    rcases lt_or_ge (capPrefix C ((i : ℕ) + 1)) (wtPrefix w j) with hlt | hle
    · exact Or.inl (dantzigGreedySol_eq_zero_of_disjoint C w p hwj (Or.inl hlt.le))
    · have hsucc_le : wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C ((i : ℕ) + 1) := by
        by_contra hgt; exact hnot_split i ⟨hle, Nat.lt_of_not_le hgt⟩
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · have hP0 : capPrefix C i ≤ wtPrefix w j := by
          rw [show i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ from Fin.ext hi0, capPrefix_zero]
          exact Nat.zero_le _
        exact Or.inr (dantzigGreedySol_eq_one_of_subset C w p hwj hP0 hsucc_le)
      · let k : Fin m := ⟨(i : ℕ) - 1, by omega⟩
        have hk_succ : (k : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel hipos
        rcases lt_or_ge (capPrefix C ((k : ℕ) + 1)) (wtPrefix w j) with hk_lt | hk_le
        · rw [hk_succ] at hk_lt
          exact Or.inr (dantzigGreedySol_eq_one_of_subset C w p hwj hk_lt.le hsucc_le)
        · have hsucc_le_k : wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C ((k : ℕ) + 1) := by
            by_contra hgt; exact hnot_split k ⟨hk_le, Nat.lt_of_not_le hgt⟩
          rw [hk_succ] at hsucc_le_k
          exact Or.inl (dantzigGreedySol_eq_zero_of_disjoint C w p hwj (Or.inr hsucc_le_k))

/-- Critical item maximizing item profit `p`, if at least one critical item exists. -/
def bestCriticalItem? {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) : Option (Fin n) :=
  let maxP := (criticalItemFinset C w).sup p
  (List.finRange n).find? (fun j : Fin n ↦ decide (j ∈ criticalItemFinset C w ∧ p j = maxP))

/-- `bestCriticalItem? C w p = none` if and only if there are no critical items. -/
theorem bestCriticalItem?_eq_none_iff {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    bestCriticalItem? C w p = none ↔ criticalItemFinset C w = ∅ := by
  rw [bestCriticalItem?, List.find?_eq_none]
  simp only [List.mem_finRange, decide_eq_true_eq, not_and, forall_const]
  constructor
  · intro h; by_contra hne
    obtain ⟨j, hj, hsup⟩ :=
      Finset.exists_mem_eq_sup (criticalItemFinset C w) (Finset.nonempty_iff_ne_empty.mpr hne) p
    exact h j hj hsup.symm
  · intro hemp j hj; simp [hemp] at hj

/-- When `bestCriticalItem? C w p = some jStar`, `jStar` is a critical item maximizing `p`. -/
theorem bestCriticalItem?_eq_some {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (jStar : Fin n)
    (h : bestCriticalItem? C w p = some jStar) :
    jStar ∈ criticalItemFinset C w ∧ ∀ j ∈ criticalItemFinset C w, p j ≤ p jStar := by
  have hspec := List.find?_some h
  simp only [decide_eq_true_eq] at hspec
  exact ⟨hspec.1, fun j hj ↦ hspec.2 ▸ Finset.le_sup hj⟩

/-- Whenever `criticalItemFinset C w` is nonempty, `bestCriticalItem? C w p` returns
`some jStar`. -/
theorem exists_bestCriticalItem?_of_nonempty {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hne : (criticalItemFinset C w).Nonempty) :
    ∃ jStar : Fin n, bestCriticalItem? C w p = some jStar := by
  cases h : bestCriticalItem? C w p with
  | none => rw [bestCriticalItem?_eq_none_iff] at h; exact absurd hne (by simp [h])
  | some jStar => exact ⟨jStar, rfl⟩

/-- When `bestCriticalItem? C w p = some jStar`, `(criticalItemFinset C w).sup p = p jStar`. -/
theorem sup_criticalItemFinset_eq_of_bestCriticalItem? {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) (jStar : Fin n) (h : bestCriticalItem? C w p = some jStar) :
    (criticalItemFinset C w).sup p = p jStar := by
  obtain ⟨hmem, hmax⟩ := bestCriticalItem?_eq_some C w p jStar h
  exact le_antisymm (Finset.sup_le fun j hj ↦ hmax j hj) (Finset.le_sup hmem)

end DantzigGreedy

/-! ### Rounded integer solution, approximation guarantee, and critical-item gap bound -/

section RoundedSolution

/-- Entrywise floor `⌊x j i⌋` of a fractional multi-knapsack assignment `x`. -/
noncomputable def floorSol {n m : ℕ} (x : Fin n → Fin m → ℝ) : Fin n → Fin m → ℝ :=
  fun j i ↦ (⌊x j i⌋ : ℝ)

/-- Definitional equality for `floorSol`. -/
theorem floorSol_def {n m : ℕ} (x : Fin n → Fin m → ℝ) (j : Fin n) (i : Fin m) :
    floorSol x j i = (⌊x j i⌋ : ℝ) := rfl

/-- Entrywise floor preserves integer feasibility whenever `x` is fractionally feasible. -/
theorem isIntKnapsackSol_floorSol {n m : ℕ} {C : Fin m → ℕ} {w : Fin n → ℕ}
    {x : Fin n → Fin m → ℝ} (hx : IsFracKnapsackSol C w x) :
    IsIntKnapsackSol C w (floorSol x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    calc ∑ j : Fin n, (w j : ℝ) * floorSol x j i
        ≤ ∑ j : Fin n, (w j : ℝ) * x j i :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Int.floor_le (x j i)) (Nat.cast_nonneg _)
      _ ≤ (C i : ℝ) := hx.1 i
  · intro j
    calc ∑ i : Fin m, floorSol x j i
        ≤ ∑ i : Fin m, x j i := Finset.sum_le_sum fun i _ ↦ Int.floor_le (x j i)
      _ ≤ 1 := hx.2.1 j
  · intro j i
    have h0 : (0 : ℤ) ≤ ⌊x j i⌋ := Int.floor_nonneg.mpr (hx.2.2 j i)
    have h1 : ⌊x j i⌋ ≤ 1 := by
      by_contra hgt
      have h2 : (2 : ℝ) ≤ (⌊x j i⌋ : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ ⌊x j i⌋)
      have hxi : x j i ≤ 1 :=
        (Finset.single_le_sum (fun i' _ ↦ hx.2.2 j i') (Finset.mem_univ i)).trans (hx.2.1 j)
      linarith [Int.floor_le (x j i)]
    rcases (by omega : ⌊x j i⌋ = 0 ∨ ⌊x j i⌋ = 1) with h | h <;> simp [floorSol, h]

/-- First knapsack index `i : Fin m` into which item `j : Fin n` fits integrally (`w j ≤ C i`). -/
def fittingKnapsack? {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (j : Fin n) : Option (Fin m) :=
  (List.finRange m).find? (fun i : Fin m ↦ decide (w j ≤ C i))

private lemma fittingKnapsack?_eq_some {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (j : Fin n)
    (i : Fin m) (h : fittingKnapsack? C w j = some i) : w j ≤ C i := by
  simpa using List.find?_some h

private lemma exists_fittingKnapsack?_of_exists {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (j : Fin n) (hex : ∃ i : Fin m, w j ≤ C i) :
    ∃ i : Fin m, fittingKnapsack? C w j = some i := by
  obtain ⟨i, hi⟩ := hex
  cases h : fittingKnapsack? C w j with
  | none => exact absurd (by simpa using hi) (List.find?_eq_none.mp h i (List.mem_finRange i))
  | some i' => exact ⟨i', rfl⟩

/-- Singleton integer assignment placing item `j₀` into knapsack `i₀` and leaving all other
items unassigned. -/
def singletonSol {n m : ℕ} (j₀ : Fin n) (i₀ : Fin m) : Fin n → Fin m → ℝ :=
  fun j i ↦ if j = j₀ ∧ i = i₀ then 1 else 0

/-- Definitional equality for `singletonSol`. -/
theorem singletonSol_def {n m : ℕ} (j₀ : Fin n) (i₀ : Fin m) (j : Fin n) (i : Fin m) :
    singletonSol j₀ i₀ j i = if j = j₀ ∧ i = i₀ then 1 else 0 := rfl

/-- When `w j₀ ≤ C i₀`, `singletonSol j₀ i₀` is integer feasible. -/
theorem isIntKnapsackSol_singletonSol {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ)
    (j₀ : Fin n) (i₀ : Fin m) (hfit : w j₀ ≤ C i₀) :
    IsIntKnapsackSol C w (singletonSol j₀ i₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_eq_single j₀]
    · simp only [singletonSol]
      split_ifs with h
      · rw [h.2, mul_one]; exact (Nat.cast_le (α := ℝ)).mpr hfit
      · rw [mul_zero]; exact Nat.cast_nonneg (C i)
    · intro j _ hj; simp [singletonSol, hj]
    · simp
  · intro j
    by_cases hj : j = j₀
    · subst hj; rw [Finset.sum_eq_single i₀]
      · simp [singletonSol]
      · intro i _ hi; simp [singletonSol, hi]
      · simp
    · simp [singletonSol, hj]
  · intro j i; simp only [singletonSol]; split_ifs <;> simp

/-- Profit of the singleton assignment `singletonSol j₀ i₀` equals `(p j₀ : ℝ)`. -/
@[simp]
theorem knapsackProfit_singletonSol {n m : ℕ} (p : Fin n → ℕ) (j₀ : Fin n) (i₀ : Fin m) :
    knapsackProfit p (singletonSol j₀ i₀) = (p j₀ : ℝ) := by
  simp only [knapsackProfit, singletonSol]
  rw [Finset.sum_eq_single j₀, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [hi]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Dantzig-rounded integer solution: takes the more profitable of the entrywise floor
`floorSol (dantzigGreedySol C w p)` and the best critical-item singleton assignment. -/
noncomputable def dantzigRoundedSol {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    Fin n → Fin m → ℝ :=
  match bestCriticalItem? C w p with
  | none => floorSol (dantzigGreedySol C w p)
  | some jStar =>
      match fittingKnapsack? C w jStar with
      | none => floorSol (dantzigGreedySol C w p)
      | some iStar =>
          if knapsackProfit p (floorSol (dantzigGreedySol C w p)) < (p jStar : ℝ) then
            singletonSol jStar iStar
          else floorSol (dantzigGreedySol C w p)

/-- Definitional equality for `dantzigRoundedSol`. -/
theorem dantzigRoundedSol_def {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    dantzigRoundedSol C w p =
      match bestCriticalItem? C w p with
      | none => floorSol (dantzigGreedySol C w p)
      | some jStar =>
          match fittingKnapsack? C w jStar with
          | none => floorSol (dantzigGreedySol C w p)
          | some iStar =>
              if knapsackProfit p (floorSol (dantzigGreedySol C w p)) < (p jStar : ℝ) then
                singletonSol jStar iStar
              else floorSol (dantzigGreedySol C w p) := rfl

/-- `dantzigRoundedSol C w p` is an integer feasible multi-knapsack solution. -/
theorem isIntKnapsackSol_dantzigRoundedSol {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    IsIntKnapsackSol C w (dantzigRoundedSol C w p) := by
  have hfloor := isIntKnapsackSol_floorSol (isFracKnapsackSol_dantzigGreedySol C w p)
  dsimp only [dantzigRoundedSol]
  rcases hbest : bestCriticalItem? C w p with _ | jStar
  · dsimp only; exact hfloor
  · dsimp only; rcases hfit : fittingKnapsack? C w jStar with _ | iStar
    · dsimp only; exact hfloor
    · dsimp only; split_ifs
      · exact isIntKnapsackSol_singletonSol C w jStar iStar
          (fittingKnapsack?_eq_some C w jStar iStar hfit)
      · exact hfloor

/-- Exact maximum characterization of the profit of `dantzigRoundedSol C w p` when every item
fits in at least one knapsack. -/
theorem knapsackProfit_dantzigRoundedSol_eq_max {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) (hfit : ∀ j : Fin n, ∃ i : Fin m, w j ≤ C i) :
    knapsackProfit p (dantzigRoundedSol C w p) =
      max (((criticalItemFinset C w).sup p : ℕ) : ℝ)
        (knapsackProfit p (floorSol (dantzigGreedySol C w p))) := by
  have hfloor_nn : 0 ≤ knapsackProfit p (floorSol (dantzigGreedySol C w p)) :=
    knapsackProfit_nonneg p (isIntKnapsackSol_floorSol
      (isFracKnapsackSol_dantzigGreedySol C w p)).toFrac.2.2
  dsimp only [dantzigRoundedSol]
  rcases hbest : bestCriticalItem? C w p with _ | jStar
  · have hemp : criticalItemFinset C w = ∅ := (bestCriticalItem?_eq_none_iff C w p).mp hbest
    dsimp only; simp only [hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero,
      max_eq_right hfloor_nn]
  · obtain ⟨iStar, hiStar⟩ := exists_fittingKnapsack?_of_exists C w jStar (hfit jStar)
    have hsup : (criticalItemFinset C w).sup p = p jStar :=
      sup_criticalItemFinset_eq_of_bestCriticalItem? C w p jStar hbest
    dsimp only; simp only [hiStar, hsup]
    split_ifs with hlt
    · rw [knapsackProfit_singletonSol, max_eq_left hlt.le]
    · rw [max_eq_right (not_lt.mp hlt)]

/-- Key profit decomposition bound: the Dantzig greedy fractional profit is at most `m` times the
maximum critical-item profit plus the entrywise floor profit. -/
theorem knapsackProfit_dantzigGreedySol_le_mul_sup_add_floor {n m : ℕ}
    (C : Fin m → ℕ) (w p : Fin n → ℕ) :
    knapsackProfit p (dantzigGreedySol C w p) ≤
      (m : ℝ) * (((criticalItemFinset C w).sup p : ℕ) : ℝ) +
        knapsackProfit p (floorSol (dantzigGreedySol C w p)) := by
  set xStar := dantzigGreedySol C w p with hxStar
  let S := criticalItemFinset C w
  have hfrac : IsFracKnapsackSol C w xStar := isFracKnapsackSol_dantzigGreedySol C w p
  have hsplit : knapsackProfit p xStar =
      (∑ j ∈ S, ∑ i : Fin m, (p j : ℝ) * xStar j i) +
        (∑ j ∈ Finset.univ.filter (· ∉ S), ∑ i : Fin m, (p j : ℝ) * xStar j i) := by
    rw [knapsackProfit, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    congr 1; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hcrit_le : (∑ j ∈ S, ∑ i : Fin m, (p j : ℝ) * xStar j i) ≤
      (m : ℝ) * ((S.sup p : ℕ) : ℝ) := by
    calc (∑ j ∈ S, ∑ i : Fin m, (p j : ℝ) * xStar j i)
        = ∑ j ∈ S, (p j : ℝ) * (∑ i : Fin m, xStar j i) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _j ∈ S, ((S.sup p : ℕ) : ℝ) := Finset.sum_le_sum fun j hj ↦
          (mul_le_of_le_one_right (Nat.cast_nonneg _) (hfrac.2.1 j)).trans
            (Nat.cast_le.mpr (Finset.le_sup hj))
      _ = (S.card : ℝ) * ((S.sup p : ℕ) : ℝ) := by simp
      _ ≤ (m : ℝ) * ((S.sup p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_criticalItemFinset_le C w))
            (Nat.cast_nonneg _)
  have hnoncrit_le : (∑ j ∈ Finset.univ.filter (· ∉ S), ∑ i : Fin m, (p j : ℝ) * xStar j i) ≤
      knapsackProfit p (floorSol xStar) := by
    have hfloor_eq : ∑ j ∈ Finset.univ.filter (· ∉ S), ∑ i : Fin m, (p j : ℝ) * xStar j i =
        ∑ j ∈ Finset.univ.filter (· ∉ S), ∑ i : Fin m, (p j : ℝ) * floorSol xStar j i := by
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rcases dantzigGreedySol_mem_zero_one_of_notMem C w p (Finset.mem_filter.mp hj).2 i with
        h0 | h1
      · simp only [floorSol, hxStar, h0, Int.floor_zero, Int.cast_zero]
      · simp only [floorSol, hxStar, h1, Int.floor_one, Int.cast_one]
    rw [hfloor_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
      Finset.sum_nonneg fun i _ ↦ ?_
    have hfl : (0 : ℤ) ≤ ⌊xStar j i⌋ := Int.floor_nonneg.mpr (hfrac.2.2 j i)
    simp only [floorSol]; positivity
  linarith

/-- `(m + 1)`-approximation guarantee for `dantzigRoundedSol`: when every item fits in at least
one knapsack, `(m + 1) * knapsackProfit p (dantzigRoundedSol C w p)` is at least the Dantzig
greedy fractional profit. -/
theorem knapsackProfit_dantzigRoundedSol_ge {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) (hfit : ∀ j : Fin n, ∃ i : Fin m, w j ≤ C i) :
    (m + 1 : ℝ) * knapsackProfit p (dantzigRoundedSol C w p) ≥
      knapsackProfit p (dantzigGreedySol C w p) := by
  have hmax := knapsackProfit_dantzigRoundedSol_eq_max C w p hfit
  have hle := knapsackProfit_dantzigGreedySol_le_mul_sup_add_floor C w p
  have h1 : (((criticalItemFinset C w).sup p : ℕ) : ℝ) ≤
      knapsackProfit p (dantzigRoundedSol C w p) := hmax ▸ le_max_left _ _
  have h2 : knapsackProfit p (floorSol (dantzigGreedySol C w p)) ≤
      knapsackProfit p (dantzigRoundedSol C w p) := hmax ▸ le_max_right _ _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Critical-item profit ratio lower bound: when `0 < knapsackProfit p (dantzigGreedySol C w p)` and
`jStar` is a profit-maximizing critical item, `(p jStar : ℝ) / knapsackProfit p xStar` is at
least `min (1 / (m + 1)) ((1 / m) * (1 - knapsackProfit p x' / knapsackProfit p xStar))`. -/
theorem criticalItem_profit_ratio_ge {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hfit : ∀ j : Fin n, ∃ i : Fin m, w j ≤ C i)
    (hpos : 0 < knapsackProfit p (dantzigGreedySol C w p))
    {jStar : Fin n} (hbest : bestCriticalItem? C w p = some jStar) :
    (p jStar : ℝ) / knapsackProfit p (dantzigGreedySol C w p) ≥
      min (1 / (m + 1 : ℝ))
        ((1 / (m : ℝ)) *
          (1 - knapsackProfit p (dantzigRoundedSol C w p) /
            knapsackProfit p (dantzigGreedySol C w p))) := by
  obtain ⟨k, _⟩ :=
    (mem_criticalItemFinset C w jStar).mp (bestCriticalItem?_eq_some C w p jStar hbest).1
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hle := knapsackProfit_dantzigGreedySol_le_mul_sup_add_floor C w p
  rw [sup_criticalItemFinset_eq_of_bestCriticalItem? C w p jStar hbest] at hle
  have hfloor_le : knapsackProfit p (floorSol (dantzigGreedySol C w p)) ≤
      knapsackProfit p (dantzigRoundedSol C w p) :=
    (knapsackProfit_dantzigRoundedSol_eq_max C w p hfit) ▸ le_max_right _ _
  set XStar := knapsackProfit p (dantzigGreedySol C w p)
  set XRound := knapsackProfit p (dantzigRoundedSol C w p)
  have hdiv : (1 / (m : ℝ)) * (1 - XRound / XStar) ≤ (p jStar : ℝ) / XStar := by
    rw [show (1 / (m : ℝ)) * (1 - XRound / XStar) = (XStar - XRound) / ((m : ℝ) * XStar) by
      field_simp [hm_real.ne', hpos.ne'],
      show (p jStar : ℝ) / XStar = ((m : ℝ) * (p jStar : ℝ)) / ((m : ℝ) * XStar) by
      field_simp [hm_real.ne', hpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hm_real hpos).le
  exact le_trans (min_le_right _ _) hdiv

/-- Gap-triggered corollary of `criticalItem_profit_ratio_ge`: whenever the rounded profit is
strictly below the Dantzig greedy profit, a best critical item `jStar` exists and satisfies the
critical-item profit ratio lower bound. -/
theorem criticalItem_profit_ratio_ge_of_lt {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hfit : ∀ j : Fin n, ∃ i : Fin m, w j ≤ C i)
    (hlt : knapsackProfit p (dantzigRoundedSol C w p) <
      knapsackProfit p (dantzigGreedySol C w p)) :
    ∃ jStar : Fin n, bestCriticalItem? C w p = some jStar ∧
      (p jStar : ℝ) / knapsackProfit p (dantzigGreedySol C w p) ≥
        min (1 / (m + 1 : ℝ))
          ((1 / (m : ℝ)) *
            (1 - knapsackProfit p (dantzigRoundedSol C w p) /
              knapsackProfit p (dantzigGreedySol C w p))) := by
  have hpos : 0 < knapsackProfit p (dantzigGreedySol C w p) := lt_of_le_of_lt
    (knapsackProfit_nonneg p (isIntKnapsackSol_dantzigRoundedSol C w p).toFrac.2.2) hlt
  have hne : (criticalItemFinset C w).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle := knapsackProfit_dantzigGreedySol_le_mul_sup_add_floor C w p
    simp only [hemp, Finset.sup_empty, Nat.bot_eq_zero, Nat.cast_zero, mul_zero, zero_add] at hle
    have hfloor_le : knapsackProfit p (floorSol (dantzigGreedySol C w p)) ≤
        knapsackProfit p (dantzigRoundedSol C w p) :=
      (knapsackProfit_dantzigRoundedSol_eq_max C w p hfit) ▸ le_max_right _ _
    linarith
  obtain ⟨jStar, hjStar⟩ := exists_bestCriticalItem?_of_nonempty C w p hne
  exact ⟨jStar, hjStar, criticalItem_profit_ratio_ge C w p hfit hpos hjStar⟩

/-- Upper exclusive item-index bound `s_k` for knapsack `k` in the double-sum formulation. -/
def critUpperBound {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m) : ℤ :=
  match criticalItem? C w k with
  | none => (n : ℤ)
  | some s => (s : ℤ)

/-- Lower exclusive item-index bound `s_{k-1}` for knapsack `k` in the double-sum formulation. -/
def critLowerBound {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) (k : Fin m) : ℤ :=
  if hk : (k : ℕ) = 0 then -1
  else critUpperBound C w ⟨(k : ℕ) - 1, by omega⟩

/-- Double sum `∑ k, ∑ j ∈ (s_{k-1}, s_k), p j` appearing in the source presentation of
`dantzigRoundedSol`. -/
def dantzigDoubleSumProfit {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) : ℝ :=
  ∑ k : Fin m, ∑ j : Fin n,
    if critLowerBound C w k < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k then (p j : ℝ) else 0

private lemma critUpperBound_mono {n m : ℕ} (C : Fin m → ℕ) (w : Fin n → ℕ) :
    Monotone (critUpperBound C w) := by
  intro k₁ k₂ hk
  cases h2 : criticalItem? C w k₂ with
  | none =>
    simp only [critUpperBound, h2]
    cases h1 : criticalItem? C w k₁ with
    | none => exact le_rfl
    | some s₁ => exact (Int.ofNat_lt.mpr s₁.isLt).le
  | some s₂ =>
    have hgt₁ : capPrefix C ((k₁ : ℕ) + 1) < wtPrefix w ((s₂ : ℕ) + 1) := lt_of_le_of_lt
      (capPrefix_mono C (Nat.add_le_add_right hk 1)) ((criticalItem?_eq_some_iff C w k₂ s₂).mp h2).1
    cases h1 : criticalItem? C w k₁ with
    | none => exact absurd ((criticalItem?_eq_none_iff C w k₁).mp h1 s₂) (not_le.mpr hgt₁)
    | some s₁ =>
      simp only [critUpperBound, h1, h2]
      refine Int.ofNat_le.mpr ?_
      by_contra hlt
      exact absurd (((criticalItem?_eq_some_iff C w k₁ s₁).mp h1).2 s₂ (lt_of_not_ge hlt))
        (not_le.mpr hgt₁)

private lemma dantzigGreedySol_lt_one_of_interior {n m : ℕ} (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {j : Fin n} (hwj : w j ≠ 0) {k : Fin m}
    (hlo : wtPrefix w j < capPrefix C ((k : ℕ) + 1))
    (hhi : capPrefix C ((k : ℕ) + 1) < wtPrefix w ((j : ℕ) + 1)) (i : Fin m) :
    dantzigGreedySol C w p j i < 1 := by
  have hwpos : (0 : ℝ) < (w j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwj)
  simp only [dantzigGreedySol, hwj, ↓reduceIte]
  rw [div_lt_one hwpos, max_lt_iff]
  refine ⟨hwpos, ?_⟩
  have hsucc_r : (wtPrefix w ((j : ℕ) + 1) : ℝ) = (wtPrefix w j : ℝ) + (w j : ℝ) := by
    rw [wtPrefix_succ, Nat.cast_add]
  rcases le_or_gt i k with hik | hki
  · have hlt_r : (capPrefix C ((i : ℕ) + 1) : ℝ) < (wtPrefix w ((j : ℕ) + 1) : ℝ) :=
      Nat.cast_lt.mpr (lt_of_le_of_lt (capPrefix_mono C (Nat.succ_le_succ hik)) hhi)
    linarith [min_le_right (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ),
      le_max_left (wtPrefix w j : ℝ) (capPrefix C i : ℝ)]
  · have hlt_r : (wtPrefix w j : ℝ) < (capPrefix C i : ℝ) :=
      Nat.cast_lt.mpr (lt_of_lt_of_le hlo (capPrefix_mono C hki))
    linarith [min_le_left (wtPrefix w ((j : ℕ) + 1) : ℝ) (capPrefix C ((i : ℕ) + 1) : ℝ),
      le_max_right (wtPrefix w j : ℝ) (capPrefix C i : ℝ)]

/-- Repaired double-sum identity for `floorSol (dantzigGreedySol C w p)`: when `0 < m`, items are
sorted by unit profit, and every critical item `s_k` starts strictly before the cumulative capacity
`∑ i ≤ k, C i`, the entrywise floor profit equals `dantzigDoubleSumProfit C w p`. -/
theorem knapsackProfit_floor_dantzigGreedySol_eq_doubleSum {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (hsort : ∀ j₁ j₂ : Fin n, j₁ ≤ j₂ → (p j₂ : ℝ) * w j₁ ≤ (p j₁ : ℝ) * w j₂)
    (htie : ∀ k : Fin m, ∀ s : Fin n,
      criticalItem? C w k = some s → wtPrefix w s < capPrefix C ((k : ℕ) + 1)) :
    knapsackProfit p (floorSol (dantzigGreedySol C w p)) = dantzigDoubleSumProfit C w p := by
  let mLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hmLast_succ : (mLast : ℕ) + 1 = m := Nat.sub_add_cancel hm
  have hstep_le : ∀ k₁ k₂ : Fin m, k₁ < k₂ →
      critUpperBound C w k₁ ≤ critLowerBound C w k₂ := fun k₁ k₂ hlt ↦ by
    have hk₂_pos : (k₂ : ℕ) ≠ 0 := by omega
    rw [show critLowerBound C w k₂ = critUpperBound C w ⟨(k₂ : ℕ) - 1, by omega⟩ by
      simp [critLowerBound, hk₂_pos]]
    exact critUpperBound_mono C w (Fin.mk_le_mk.mpr (by omega))
  have hinterval_iff : ∀ j : Fin n,
      (∃ k : Fin m, critLowerBound C w k < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k) ↔
        ((j : ℤ) < critUpperBound C w mLast ∧ j ∉ criticalItemFinset C w) := fun j ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hlo, hhi⟩
      refine ⟨lt_of_lt_of_le hhi
        (critUpperBound_mono C w (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt k.isLt))), fun hj ↦ ?_⟩
      obtain ⟨k', hk'⟩ := (mem_criticalItemFinset C w j).mp hj
      have hup : critUpperBound C w k' = (j : ℤ) := by simp [critUpperBound, hk']
      rcases lt_or_ge k' k with hlt | hge
      · linarith [hstep_le k' k hlt]
      · linarith [critUpperBound_mono C w hge]
    · rintro ⟨hhi_last, hj⟩
      let K := Finset.univ.filter (fun k : Fin m ↦ (j : ℤ) < critUpperBound C w k)
      have hK : K.Nonempty := ⟨mLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi_last⟩⟩
      let k := K.min' hK
      refine ⟨k, ?_, (Finset.mem_filter.mp (K.min'_mem hK)).2⟩
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hkpos
      · rw [show critLowerBound C w k = -1 by simp [critLowerBound, hk0]]; omega
      · let k' : Fin m := ⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
        have hle : critUpperBound C w k' ≤ (j : ℤ) := by
          by_contra hgt
          exact not_lt_of_ge
            (K.min'_le k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩))
            (Fin.mk_lt_mk.mpr (Nat.sub_lt hkpos Nat.zero_lt_one))
        have hne : critUpperBound C w k' ≠ (j : ℤ) := by
          intro heq; cases hcrit : criticalItem? C w k' with
          | none => rw [show critUpperBound C w k' = n by
              simp [critUpperBound, hcrit]] at heq; omega
          | some s =>
            rw [show critUpperBound C w k' = s by simp [critUpperBound, hcrit]] at heq
            obtain rfl : s = j := Fin.ext (Int.ofNat.inj heq)
            exact hj ((mem_criticalItemFinset C w s).mpr ⟨k', hcrit⟩)
        rw [show critLowerBound C w k = critUpperBound C w k' by
          simp [critLowerBound, Nat.ne_of_gt hkpos, k']]
        exact lt_of_le_of_ne hle hne
  have huniq : ∀ j : Fin n, ∀ k₁ k₂ : Fin m,
      (critLowerBound C w k₁ < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k₁) →
      (critLowerBound C w k₂ < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k₂) →
      k₁ = k₂ := fun j k₁ k₂ ⟨hlo₁, hhi₁⟩ ⟨hlo₂, hhi₂⟩ ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hstep_le k₁ k₂ hlt]
    · linarith [hstep_le k₂ k₁ hgt]
  rw [dantzigDoubleSumProfit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ k : Fin m,
      if critLowerBound C w k < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k then (p j : ℝ)
      else 0) =
      if (j : ℤ) < critUpperBound C w mLast ∧ j ∉ criticalItemFinset C w then (p j : ℝ)
      else 0 by
    split_ifs with hcond
    · obtain ⟨k₀, hk₀⟩ := (hinterval_iff j).mpr hcond
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hk; simp [show ¬ (critLowerBound C w k < (j : ℤ) ∧
          (j : ℤ) < critUpperBound C w k) from fun h ↦ hk (huniq j k k₀ h hk₀)]
      · simp
    · exact Finset.sum_eq_zero fun k _ ↦ by
        simp [show ¬ (critLowerBound C w k < (j : ℤ) ∧ (j : ℤ) < critUpperBound C w k) from
          fun h ↦ hcond ((hinterval_iff j).mp ⟨k, h⟩)]]
  by_cases hj : j ∈ criticalItemFinset C w
  · simp only [show ¬ ((j : ℤ) < critUpperBound C w mLast ∧ j ∉ criticalItemFinset C w) from
      fun h ↦ h.2 hj, ↓reduceIte]
    obtain ⟨k, hk⟩ := (mem_criticalItemFinset C w j).mp hj
    obtain ⟨hgt, _⟩ := (criticalItem?_eq_some_iff C w k j).mp hk
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfl0 : ⌊dantzigGreedySol C w p j i⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨(isFracKnapsackSol_dantzigGreedySol C w p).2.2 j i,
        dantzigGreedySol_lt_one_of_interior C w p
          (pos_weight_of_criticalItem? C w k j hk).ne' (htie k j hk) hgt i⟩
    simp [floorSol, hfl0]
  · by_cases hlt_last : (j : ℤ) < critUpperBound C w mLast
    · simp only [hlt_last, hj, not_false_eq_true, and_self, ↓reduceIte]
      have hle_m : wtPrefix w ((j : ℕ) + 1) ≤ capPrefix C m := by
        rw [show capPrefix C m = capPrefix C ((mLast : ℕ) + 1) by rw [hmLast_succ]]
        cases hlast : criticalItem? C w mLast with
        | none => exact (criticalItem?_eq_none_iff C w mLast).mp hlast j
        | some sLast =>
          rw [show critUpperBound C w mLast = sLast by simp [critUpperBound, hlast]] at hlt_last
          exact ((criticalItem?_eq_some_iff C w mLast sLast).mp hlast).2 j
            (Int.ofNat_lt.mp hlt_last)
      by_cases hwj : w j = 0
      · by_cases hpj : 0 < p j
        · rw [Finset.sum_eq_single ⟨0, hm⟩]
          · simp [floorSol, dantzigGreedySol, hwj, hpj]
          · intro i _ hi
            simp [floorSol, dantzigGreedySol, hwj, show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
          · simp
        · simp [Nat.eq_zero_of_not_pos hpj]
      · have hfl_eq : ∀ i : Fin m,
            floorSol (dantzigGreedySol C w p) j i = dantzigGreedySol C w p j i := fun i ↦
          (dantzigGreedySol_mem_zero_one_of_notMem C w p hj i).elim
            (fun h ↦ by simp [floorSol, h]) (fun h ↦ by simp [floorSol, h])
        simp_rw [hfl_eq, ← Finset.mul_sum,
          dantzigGreedySol_row_sum_eq_one hm C w p hwj hle_m, mul_one]
    · simp only [show ¬ ((j : ℤ) < critUpperBound C w mLast ∧ j ∉ criticalItemFinset C w) from
        fun h ↦ hlt_last h.1, ↓reduceIte]
      have hge_last : critUpperBound C w mLast ≤ (j : ℤ) := not_lt.mp hlt_last
      cases hlast : criticalItem? C w mLast with
      | none => rw [show critUpperBound C w mLast = (n : ℤ) by
          simp [critUpperBound, hlast]] at hge_last; omega
      | some sLast =>
        rw [show critUpperBound C w mLast = (sLast : ℤ) by
          simp [critUpperBound, hlast]] at hge_last
        have hs_le : sLast ≤ j := Int.ofNat_le.mp hge_last
        have hs_lt : sLast < j := lt_of_le_of_ne hs_le
          (fun h ↦ hj (h ▸ (mem_criticalItemFinset C w sLast).mpr ⟨mLast, hlast⟩))
        obtain ⟨hgt_last, _⟩ := (criticalItem?_eq_some_iff C w mLast sLast).mp hlast
        rw [hmLast_succ] at hgt_last
        by_cases hwj : w j = 0
        · have hp_le : (p j : ℝ) * (w sLast : ℝ) ≤ 0 := by simpa [hwj] using hsort sLast j hs_le
          simp [Nat.cast_nonpos.mp (nonpos_of_mul_nonpos_left hp_le
            (Nat.cast_pos.mpr (pos_weight_of_criticalItem? C w mLast sLast hlast)))]
        · exact Finset.sum_eq_zero fun i _ ↦ by
            simp [floorSol, dantzigGreedySol_eq_zero_of_disjoint C w p hwj
              (Or.inl (lt_of_le_of_lt (capPrefix_mono C i.isLt)
                (lt_of_lt_of_le hgt_last (wtPrefix_mono w hs_lt))).le)]

/-- Explicit counterexample showing that when item weight boundaries coincide with cumulative
knapsack capacities (`m = 2`, `C = ![1, 1]`, `w = ![1, 1, 1]`, `p = ![1, 1, 1]`), the entrywise
floor profit `knapsackProfit p (floorSol (dantzigGreedySol C w p))` equals `2`, whereas the
unrepaired double sum `dantzigDoubleSumProfit C w p` equals `1`. -/
theorem knapsackProfit_floor_ne_doubleSum_witness :
    let C : Fin 2 → ℕ := fun _ ↦ 1
    let w : Fin 3 → ℕ := fun _ ↦ 1
    let p : Fin 3 → ℕ := fun _ ↦ 1
    (∀ j₁ j₂ : Fin 3, j₁ ≤ j₂ → (p j₂ : ℝ) * w j₁ ≤ (p j₁ : ℝ) * w j₂) ∧
    (∀ j : Fin 3, ∃ i : Fin 2, w j ≤ C i) ∧
    knapsackProfit p (floorSol (dantzigGreedySol C w p)) = 2 ∧
    dantzigDoubleSumProfit C w p = 1 := by
  intro C w p
  have hcap1 : capPrefix C 1 = 1 := by simpa [C] using capPrefix_succ C ⟨0, by omega⟩
  have hcap2 : capPrefix C 2 = 2 := by simpa [C, hcap1] using capPrefix_succ C ⟨1, by omega⟩
  have hwt1 : wtPrefix w 1 = 1 := by simpa [w] using wtPrefix_succ w ⟨0, by omega⟩
  have hwt2 : wtPrefix w 2 = 2 := by simpa [w, hwt1] using wtPrefix_succ w ⟨1, by omega⟩
  have hwt3 : wtPrefix w 3 = 3 := by simpa [w, hwt2] using wtPrefix_succ w ⟨2, by omega⟩
  have hw_ne : ∀ j : Fin 3, w j ≠ 0 := fun _ ↦ by simp [w]
  have hp_eq : ∀ j : Fin 3, (p j : ℝ) = 1 := fun _ ↦ by simp [p]
  refine ⟨fun j₁ j₂ _ ↦ by simp [p, w], fun _ ↦ ⟨0, le_rfl⟩, ?_, ?_⟩
  · simp only [knapsackProfit, floorSol, dantzigGreedySol, Fin.sum_univ_three,
      Fin.sum_univ_two, hw_ne, ↓reduceIte, hp_eq, one_mul, Fin.val_zero, Fin.val_one,
      Fin.val_two, capPrefix_zero, wtPrefix_zero, hcap1, hcap2, hwt1, hwt2, hwt3]
    norm_num
  · have hup0 : critUpperBound C w 0 = 1 := by
      have hc : criticalItem? C w 0 = some 1 := by
        rw [criticalItem?_eq_some_iff]; simp only [Fin.val_zero, Fin.val_one, hcap1, hwt2]
        refine ⟨by decide, fun j hj ↦ ?_⟩
        obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj); rw [Fin.val_zero, hwt1]
      simp [critUpperBound, hc]
    have hup1 : critUpperBound C w 1 = 2 := by
      have hc : criticalItem? C w 1 = some 2 := by
        rw [criticalItem?_eq_some_iff]; simp only [Fin.val_one, Fin.val_two, hcap2, hwt3]
        refine ⟨by decide, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h0 | h1
        · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp h0); rw [Fin.val_zero, hwt1]; decide
        · obtain rfl : j = 1 := Fin.ext h1; rw [Fin.val_one, hwt2]
      simp [critUpperBound, hc]
    simp only [dantzigDoubleSumProfit, hp_eq, show critLowerBound C w 0 = -1 by
        simp [critLowerBound], show critLowerBound C w 1 = 1 by simp [critLowerBound, hup0],
      hup0, hup1, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num

end RoundedSolution

end Papers.arxiv_2504_15885
