module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2502_03154.Defs
import Papers.arxiv_2502_03154.DoubleLogAux

/-!
# Double-Series Convergence and Phase Conditions for Theorem 2 (`lem:Re>`)

This module formalizes the standing double-product notation, absolute double-series convergence,
antidiagonal tail rearrangement, and Lemma 17 (`lem:Re>`) from Section 4 of *Infinite products with
algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`),
verified under standard Lean axioms.

1. **Notation (`rowSum`, `rowPartialSum`, `doubleProd`, `diagPartialProd`)**: Defines the row
   series $\sum_{n=1}^\infty b_{n,m}/\alpha_{n,m}$, row partial sums, infinite product
   $x = \prod_{m=1}^\infty (1 + \sum_{n=1}^\infty b_{n,m}/\alpha_{n,m})$, and antidiagonal partial
   products $x_N = \prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m}/\alpha_{n,m})$.
2. **Double-series convergence (`summable_diag_norm_div`, `summable_prod_norm_div`,
   `summable_row_norm_div`, `summable_norm_rowSum`, `multipliable_one_add_rowSum`,
   `tsum_tail_row_norm_div_eq_tsum_diag`, `tendsto_diagPartialProd`)**: Derives summability of the
   antidiagonal sums, full two-dimensional absolute summability, row-tail rearrangement, infinite
   product convergence, and $x_N \to x$.
3. **Phase conditions (`PhaseCondition`, `lemma_Re_gt`)**: Formalizes the four phase conditions of
   Lemma 17 (Items I–III and the sharp Item IV condition $X\sqrt{1 + R^2} < 1$), proving uniform
   lower bounds on $|1 + \sum b_{n,m}/\alpha_{n,m}|$, finiteness of every fiber $\{N \ge 1 :
   x_N = z\}$, and eventual separation $x_N \ne x$.

## Main declarations

- `Papers.arxiv_2502_03154.rowSum`, `Papers.arxiv_2502_03154.rowPartialSum`,
  `Papers.arxiv_2502_03154.doubleProd`, `Papers.arxiv_2502_03154.diagPartialProd`,
  `Papers.arxiv_2502_03154.PhaseCondition`
- `Papers.arxiv_2502_03154.summable_diag_norm_div`,
  `Papers.arxiv_2502_03154.summable_prod_norm_div`,
  `Papers.arxiv_2502_03154.summable_row_norm_div`,
  `Papers.arxiv_2502_03154.summable_norm_rowSum`,
  `Papers.arxiv_2502_03154.multipliable_one_add_rowSum`,
  `Papers.arxiv_2502_03154.tsum_tail_row_norm_div_eq_tsum_diag`,
  `Papers.arxiv_2502_03154.tendsto_diagPartialProd`
- `Papers.arxiv_2502_03154.exists_lower_bound_one_add_row_of_phase`,
  `Papers.arxiv_2502_03154.lemma_Re_gt`

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Standing notation (lines 857–862): `rowSum`, `rowPartialSum`, `doubleProd`, `diagPartialProd`.
  - Lemma 17 (`lem:Re>`, lines 864–989): `PhaseCondition`,
    `exists_lower_bound_one_add_row_of_phase`, `lemma_Re_gt`.

## Formalization notes

- In Lemma 17 (`lem:Re>`) Item IV (`main.tex:871, 977–984`), the Cauchy–Schwarz condition
  $X \sqrt{1 + R^2} < 1$ is used so that $\Re(\xi_{N+1,m}) < -1/2$ holds; see
  `Papers.arxiv_2502_03154.not_xi_re_lt_neg_half_of_mul_lt_one`,
  `Papers.arxiv_2502_03154.counterexample_lemma_Re_gt_itemIV_xi`, and
  `Papers.arxiv_2502_03154.counterexample_lemma_Re_gt_itemIV_xi_full` (including `hprod_house` and
  `hlimsup`) in `Counterexamples.lean`, `Papers.arxiv_2502_03154.not_lemma_Re_gt_of_mul_lt_one`
  (refuting the `hprod_house`/`hlimsup`-free `lemma_Re_gt` under `X * R < 1`, omitting and
  violating `hprod_house` and `hlimsup`) in `CounterexamplesItemIV.lean`,
  `Papers.arxiv_2502_03154.not_lemma_Re_gt_full_of_mul_lt_one` and
  `Papers.arxiv_2502_03154.not_thm_main2_remark_bullet3_of_mul_lt_one` (refuting Lemma 17 Item IV
  and Remark Bullet 3 under `X * R < 1` with **all** standing hypotheses including `hprod_house`
  and `∀ D ≥ 1, hlimsup = ⊤`) in `CounterexamplesItemIVFull.lean`, and
  `Papers/arxiv_2502_03154/README.md`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

/-! ### Standing notation for Theorem 2 -/

/-- The `m`-th row series $\sum_{n=1}^\infty b_{n,m} / \alpha_{n,m}$. -/
noncomputable def rowSum (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (m : ℕ) : ℂ :=
  ∑' k : ℕ, (b (k + 1) m : ℂ) / α (k + 1) m

/-- The partial sum $\sum_{n=1}^K b_{n,m} / \alpha_{n,m}$ of the `m`-th row. -/
noncomputable def rowPartialSum (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (m K : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, (b n m : ℂ) / α n m

/-- The infinite product $x = \prod_{m=1}^\infty (1 + \sum_{n=1}^\infty b_{n,m} / \alpha_{n,m})$.
-/
noncomputable def doubleProd (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) : ℂ :=
  ∏' k : ℕ, (1 + rowSum α b (k + 1))

/-- The antidiagonal partial product
$x_N = \prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m} / \alpha_{n,m})$. -/
noncomputable def diagPartialProd (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (N : ℕ) : ℂ :=
  ∏ m ∈ Finset.Icc 1 N, (1 + rowPartialSum α b m (N - m + 1))

lemma rowSum_def (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (m : ℕ) :
    rowSum α b m = ∑' k : ℕ, (b (k + 1) m : ℂ) / α (k + 1) m := by rfl

lemma rowPartialSum_def (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (m K : ℕ) :
    rowPartialSum α b m K = ∑ n ∈ Finset.Icc 1 K, (b n m : ℂ) / α n m := by rfl

lemma doubleProd_def (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) :
    doubleProd α b = ∏' k : ℕ, (1 + rowSum α b (k + 1)) := by rfl

lemma diagPartialProd_def (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (N : ℕ) :
    diagPartialProd α b N = ∏ m ∈ Finset.Icc 1 N, (1 + rowPartialSum α b m (N - m + 1)) := by rfl

@[simp]
lemma rowPartialSum_zero (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (m : ℕ) :
    rowPartialSum α b m 0 = 0 := by
  rw [rowPartialSum_def]; simp

@[simp]
lemma diagPartialProd_zero (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) :
    diagPartialProd α b 0 = 1 := by
  rw [diagPartialProd_def]; simp

/-- The four phase conditions of Lemma 17 (`lem:Re>`) and the remark following Theorem 2, with the
sharp Cauchy–Schwarz repair $X\sqrt{1 + R^2} < 1$ in Item IV. -/
def PhaseCondition (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) : Prop :=
  (∃ e : ℝ, (e = -1 ∨ e = 1) ∧
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re ∧ 0 ≤ e * (α n m).im) ∨
  (∃ e : ℝ, (e = -1 ∨ e = 1) ∧
    (∃ M₀ : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → M₀ ≤ n + m →
      -(1 / 2 : ℝ) ≤ (α n m / (b n m : ℂ)).re) ∧
    (∀ M : ℕ, ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ M ≤ n + m ∧
      -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).re| ≤ e * (α n m).im)) ∨
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).im| ≤ (α n m).re) ∨
  (∃ X R : ℝ, 0 ≤ X ∧ X < 1 ∧ 0 ≤ R ∧ X * Real.sqrt (1 + R ^ 2) < 1 ∧
    (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|))

lemma PhaseCondition_def (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) :
    PhaseCondition α b ↔
      (∃ e : ℝ, (e = -1 ∨ e = 1) ∧
        ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re ∧ 0 ≤ e * (α n m).im) ∨
      (∃ e : ℝ, (e = -1 ∨ e = 1) ∧
        (∃ M₀ : ℕ, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → M₀ ≤ n + m →
          -(1 / 2 : ℝ) ≤ (α n m / (b n m : ℂ)).re) ∧
        (∀ M : ℕ, ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ M ≤ n + m ∧
          -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re) ∧
        (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).re| ≤ e * (α n m).im)) ∨
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).im| ≤ (α n m).re) ∨
      (∃ X R : ℝ, 0 ≤ X ∧ X < 1 ∧ 0 ≤ R ∧ X * Real.sqrt (1 + R ^ 2) < 1 ∧
        (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
        (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|)) := by
  rfl

/-! ### Double-series convergence and antidiagonal rearrangement -/

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ n ∈ Finset.Icc 1 K, f n = ∑ k ∈ Finset.range K, f (k + 1) := by
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro _ _; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∏ n ∈ Finset.Icc 1 K, f n = ∏ k ∈ Finset.range K, f (k + 1) := by
  refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; omega
  · intro _ _; omega
  · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega

/-- Summability of the antidiagonal sums
`d n = ∑_{j=1}^n ‖b_{n - j + 1, j} / α_{n - j + 1, j}‖` under the growth hypotheses of Theorem 2.
-/
theorem summable_diag_norm_div {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    Summable (fun k : ℕ ↦
      ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖) := by
  obtain ⟨N₁, _, hN₁⟩ := tsum_rpow_lt_of_rpow_le hε hmono hgrow
  obtain ⟨n₀, _, hn₀⟩ := hsum_diag
  set M : ℕ := max N₁ n₀
  have hsum_rpow := (hN₁ M (le_max_left _ _)).1
  have hsum_shift : Summable (fun k : ℕ ↦
      ∑ j ∈ Finset.Icc 1 (M + k), ‖(b (M + k - j + 1) j : ℂ) / α (M + k - j + 1) j‖) :=
    hsum_rpow.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun k ↦ hn₀ (M + k) ((le_max_right N₁ n₀).trans (Nat.le_add_right M k)))
  have hsum_all : Summable (fun n : ℕ ↦
      ∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) :=
    (summable_nat_add_iff M).mp (by simpa [Nat.add_comm] using hsum_shift)
  exact (summable_nat_add_iff 1).mpr hsum_all

private lemma sum_antidiag_filter_eq {f : ℕ → ℕ → ℝ} (K : ℕ) :
    ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K),
        f p.1 p.2 =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.2 + 1⟩)
    (fun q ↦ (q.1 + 1 - q.2, q.2 - 1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    exact ⟨hp.2, by omega, by omega⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Prod.ext (by dsimp; omega) (by dsimp)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
  · intro p _; dsimp; congr 1; omega

private lemma summable_prod_swap {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    Summable (fun p : ℕ × ℕ ↦ f p.2 p.1) :=
  hf.comp_injective Prod.swap_injective

/-- Full two-dimensional absolute summability of
`(p.1, p.2) ↦ ‖b_{p.1+1, p.2+1} / α_{p.1+1, p.2+1}‖` from antidiagonal summability. -/
theorem summable_prod_norm_div {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    Summable (fun p : ℕ × ℕ ↦ ‖(b (p.1 + 1) (p.2 + 1) : ℂ) / α (p.1 + 1) (p.2 + 1)‖) := by
  have hdiag := summable_diag_norm_div hε hmono hgrow hsum_diag
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ∑' k : ℕ,
    ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖) fun s ↦ ?_
  let K : ℕ := s.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
  have hsub : s ⊆ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K) := by
    intro p hp
    have hle : p.1 + p.2 ≤ s.sup (fun q : ℕ × ℕ ↦ q.1 + q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + q.2) hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hfilt : ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K),
        ‖(b (p.1 + 1) (p.2 + 1) : ℂ) / α (p.1 + 1) (p.2 + 1)‖ =
      ∑ k ∈ Finset.range K,
        ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖ := by
    rw [sum_antidiag_filter_eq (f := fun i j ↦ ‖(b (i + 1) (j + 1) : ℂ) / α (i + 1) (j + 1)‖) K]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
  calc ∑ p ∈ s, ‖(b (p.1 + 1) (p.2 + 1) : ℂ) / α (p.1 + 1) (p.2 + 1)‖
      ≤ ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K),
          ‖(b (p.1 + 1) (p.2 + 1) : ℂ) / α (p.1 + 1) (p.2 + 1)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    _ = ∑ k ∈ Finset.range K,
          ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖ := hfilt
    _ ≤ ∑' k : ℕ,
          ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖ :=
        hdiag.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Absolute summability of every row `k ↦ ‖b_{k + 1, m} / α_{k + 1, m}‖` (`m ≥ 1`). -/
theorem summable_row_norm_div {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) := by
  have hprod := summable_prod_norm_div hε hmono hgrow hsum_diag
  have hinj : Function.Injective (fun k : ℕ ↦ (k, m - 1)) := fun _ _ h ↦ (Prod.mk.inj h).1
  exact (hprod.comp_injective hinj).congr fun k ↦ by dsimp; rw [Nat.sub_add_cancel hm]

/-- Summability of the norms `‖rowSum α b (k + 1)‖` of the row sums. -/
theorem summable_norm_rowSum {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    Summable (fun k : ℕ ↦ ‖rowSum α b (k + 1)‖) := by
  have hswap : Summable (fun p : ℕ × ℕ ↦
      ‖(b (p.2 + 1) (p.1 + 1) : ℂ) / α (p.2 + 1) (p.1 + 1)‖) :=
    summable_prod_swap (f := fun i j ↦ ‖(b (i + 1) (j + 1) : ℂ) / α (i + 1) (j + 1)‖)
      (summable_prod_norm_div hε hmono hgrow hsum_diag)
  refine hswap.prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [rowSum_def]
  exact norm_tsum_le_tsum_norm (summable_row_norm_div hε hmono hgrow hsum_diag (Nat.succ_pos j))

/-- Convergence of the infinite product `∏' k, (1 + rowSum α b (k + 1))`. -/
theorem multipliable_one_add_rowSum {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    Multipliable (fun k : ℕ ↦ 1 + rowSum α b (k + 1)) :=
  Complex.multipliable_one_add_of_summable
    (summable_norm_rowSum hε hmono hgrow hsum_diag).of_norm

private lemma tsum_prod_eq_tsum_antidiag {f : ℕ → ℕ → ℝ} (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    (∑' p : ℕ × ℕ, f p.1 p.2) =
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) := by
  have hfin (s : Finset ℕ) :
      ∑ k ∈ s, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) ≤ ∑' p : ℕ × ℕ, f p.1 p.2 := by
    let K : ℕ := s.sup id + 1
    have hs : s ⊆ Finset.range K := fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    calc ∑ k ∈ s, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1)
        ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ hf_nn _ _
      _ = ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K),
            f p.1 p.2 := (sum_antidiag_filter_eq K).symm
      _ ≤ ∑' p : ℕ × ℕ, f p.1 p.2 := hf.sum_le_tsum _ fun _ _ ↦ hf_nn _ _
  have hdiag_sum : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1)) :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _) hfin
  refine le_antisymm (hf.tsum_le_of_sum_le fun s ↦ ?_) (hdiag_sum.tsum_le_of_sum_le hfin)
  let K : ℕ := s.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
  have hsub : s ⊆ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K) := by
    intro p hp
    have hle : p.1 + p.2 ≤ s.sup (fun q : ℕ × ℕ ↦ q.1 + q.2) :=
      Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + q.2) hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  calc ∑ p ∈ s, f p.1 p.2
      ≤ ∑ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p : ℕ × ℕ ↦ p.1 + p.2 < K),
          f p.1 p.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _ _
    _ = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) :=
        sum_antidiag_filter_eq K
    _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (k + 1), f (k + 1 - j) (j - 1) :=
        hdiag_sum.sum_le_tsum _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _ _

/-- Antidiagonal rearrangement of the row-tail norm sum at level `N`:
`∑_{m=1}^N ∑_{n ≥ N-m+2} ‖b_{n,m}/α_{n,m}‖ + ∑_{m > N} ∑_{n ≥ 1} ‖b_{n,m}/α_{n,m}‖ =
 ∑_{n ≥ N+1} ∑_{j=1}^n ‖b_{n-j+1,j}/α_{n-j+1,j}‖`. -/
theorem tsum_tail_row_norm_div_eq_tsum_diag {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ∑' k : ℕ, ‖(b (N - m + 2 + k) m : ℂ) / α (N - m + 2 + k) m‖) +
      (∑' j : ℕ, ∑' k : ℕ, ‖(b (k + 1) (N + j + 1) : ℂ) / α (k + 1) (N + j + 1)‖) =
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
  let f : ℕ → ℕ → ℝ := fun i j ↦ ‖(b (i + 1) (j + 1) : ℂ) / α (i + 1) (j + 1)‖
  let g : ℕ → ℕ → ℝ := fun i j ↦ if N ≤ i + j then f i j else 0
  have hf_sum : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) :=
    summable_prod_norm_div hε hmono hgrow hsum_diag
  have hg_nn : ∀ i j, 0 ≤ g i j := fun i j ↦ by
    dsimp [g]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hg_sum : Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) :=
    hf_sum.of_nonneg_of_le (fun p ↦ hg_nn p.1 p.2) fun p ↦ by
      dsimp [g]
      split_ifs
      · exact le_rfl
      · exact norm_nonneg _
  have hg_swap : Summable (fun p : ℕ × ℕ ↦ g p.2 p.1) :=
    hg_sum.comp_injective Prod.swap_injective
  have hrow_eval : (∑' p : ℕ × ℕ, g p.1 p.2) =
      (∑ m ∈ Finset.Icc 1 N, ∑' k : ℕ, ‖(b (N - m + 2 + k) m : ℂ) / α (N - m + 2 + k) m‖) +
      (∑' j : ℕ, ∑' k : ℕ, ‖(b (k + 1) (N + j + 1) : ℂ) / α (k + 1) (N + j + 1)‖) := by
    have h1 : (∑' p : ℕ × ℕ, g p.1 p.2) = ∑' j : ℕ, ∑' i : ℕ, g i j := by
      rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) (fun p : ℕ × ℕ ↦ g p.1 p.2)]
      exact hg_swap.tsum_prod' hg_swap.prod_factor
    rw [h1, ← hg_swap.prod.sum_add_tsum_nat_add N]
    congr 1
    · rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j < N := Finset.mem_range.mp hj
      rw [← (hg_swap.prod_factor j).sum_add_tsum_nat_add (N - j)]
      have hzero : ∑ i ∈ Finset.range (N - j), g i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : i < N - j := Finset.mem_range.mp hi
          dsimp [g]
          split_ifs
          · omega
          · rfl
      rw [hzero, zero_add]
      refine tsum_congr fun k ↦ ?_
      dsimp [g, f]
      split_ifs with hcond
      · rw [show k + (N - j) + 1 = N - (j + 1) + 2 + k by omega]
      · omega
    · refine tsum_congr fun j ↦ tsum_congr fun k ↦ ?_
      dsimp [g, f]
      split_ifs with hcond
      · rw [show j + N + 1 = N + j + 1 by omega]
      · omega
  have hdiag_eval : (∑' p : ℕ × ℕ, g p.1 p.2) =
      ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
    rw [tsum_prod_eq_tsum_antidiag hg_nn hg_sum]
    have hdg : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (k + 1), g (k + 1 - j) (j - 1)) := by
      refine (summable_diag_norm_div hε hmono hgrow hsum_diag).of_nonneg_of_le
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hg_nn _ _) fun k ↦ Finset.sum_le_sum fun j hj ↦ ?_
      dsimp [g, f]; split_ifs
      · rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
      · exact norm_nonneg _
    rw [← hdg.sum_add_tsum_nat_add N]
    have hzero : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Icc 1 (k + 1), g (k + 1 - j) (j - 1) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hkN : k < N := Finset.mem_range.mp hk
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        dsimp [g]
        split_ifs
        · omega
        · rfl
    rw [hzero, zero_add]
    refine tsum_congr fun k ↦ ?_
    rw [show k + N + 1 = N + k + 1 by omega]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    dsimp [g, f]; split_ifs with hcond
    · rw [Nat.sub_add_cancel hj1]
    · omega
  exact hrow_eval.symm.trans hdiag_eval

private lemma norm_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι) {u v : ι → ℂ} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1 + c i) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1 + c i) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ (∏ i ∈ s, (1 + c i)) * ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a t)
    have hct : ∀ i ∈ t, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hut : ∀ i ∈ t, ‖u i‖ ≤ 1 + c i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hvt : ∀ i ∈ t, ‖v i‖ ≤ 1 + c i := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hprod_u : ‖∏ i ∈ t, u i‖ ≤ ∏ i ∈ t, (1 + c i) := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hut
    have hprod_c_nn : 0 ≤ ∏ i ∈ t, (1 + c i) :=
      Finset.prod_nonneg fun i hi ↦ by linarith [hct i hi]
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.prod_insert hat,
      Finset.sum_insert hat,
      show u a * ∏ i ∈ t, u i - v a * ∏ i ∈ t, v i =
        (u a - v a) * ∏ i ∈ t, u i + v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i) by ring]
    have h1 : ‖(u a - v a) * ∏ i ∈ t, u i‖ ≤
        (1 + c a) * (∏ i ∈ t, (1 + c i)) * ‖u a - v a‖ := by
      rw [norm_mul]
      have hmul : ‖u a - v a‖ * ‖∏ i ∈ t, u i‖ ≤ ‖u a - v a‖ * ∏ i ∈ t, (1 + c i) :=
        mul_le_mul_of_nonneg_left hprod_u (norm_nonneg _)
      have hnonneg : 0 ≤ c a * ((∏ i ∈ t, (1 + c i)) * ‖u a - v a‖) :=
        mul_nonneg hca (mul_nonneg hprod_c_nn (norm_nonneg _))
      linarith
    have h2 : ‖v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i)‖ ≤
        (1 + c a) * ((∏ i ∈ t, (1 + c i)) * ∑ i ∈ t, ‖u i - v i‖) := by
      rw [norm_mul]
      exact mul_le_mul (hv a (Finset.mem_insert_self a t)) (ih hct hut hvt)
        (norm_nonneg _) (by linarith)
    calc ‖(u a - v a) * ∏ i ∈ t, u i + v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i)‖
        ≤ ‖(u a - v a) * ∏ i ∈ t, u i‖ + ‖v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i)‖ := norm_add_le _ _
      _ ≤ (1 + c a) * (∏ i ∈ t, (1 + c i)) * ‖u a - v a‖ +
            (1 + c a) * ((∏ i ∈ t, (1 + c i)) * ∑ i ∈ t, ‖u i - v i‖) := add_le_add h1 h2
      _ = (1 + c a) * (∏ i ∈ t, (1 + c i)) * (‖u a - v a‖ + ∑ i ∈ t, ‖u i - v i‖) := by ring

private lemma tendsto_tsum_nat_add_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f (N + k)) atTop (𝓝 0) := by
  have hsub : ∀ N : ℕ, (∑' k : ℕ, f (N + k)) = (∑' n : ℕ, f n) - ∑ k ∈ Finset.range N, f k := by
    intro N
    have := hf.sum_add_tsum_nat_add N
    have hcomm : (∑' k : ℕ, f (N + k)) = ∑' k : ℕ, f (k + N) :=
      tsum_congr fun k ↦ by rw [Nat.add_comm]
    linarith
  simp_rw [hsub]
  simpa [sub_self] using
    (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hf.hasSum.tendsto_sum_nat

/-- Convergence of the antidiagonal partial products `diagPartialProd α b N` to `doubleProd α b`.
-/
theorem tendsto_diagPartialProd {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    Tendsto (diagPartialProd α b) atTop (𝓝 (doubleProd α b)) := by
  have hmult := multipliable_one_add_rowSum hε hmono hgrow hsum_diag
  have hdiag := summable_diag_norm_div hε hmono hgrow hsum_diag
  have hswap : Summable (fun p : ℕ × ℕ ↦
      ‖(b (p.2 + 1) (p.1 + 1) : ℂ) / α (p.2 + 1) (p.1 + 1)‖) :=
    summable_prod_swap (f := fun i j ↦ ‖(b (i + 1) (j + 1) : ℂ) / α (i + 1) (j + 1)‖)
      (summable_prod_norm_div hε hmono hgrow hsum_diag)
  let c : ℕ → ℝ := fun m ↦ ∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖
  set E : ℝ := Real.exp (∑' j : ℕ, c (j + 1))
  let P : ℕ → ℂ := fun N ↦ ∏ m ∈ Finset.Icc 1 N, (1 + rowSum α b m)
  have hP_tend : Tendsto P atTop (𝓝 (doubleProd α b)) := by
    simpa [P, doubleProd_def, prod_Icc_one_eq_prod_range] using hmult.hasProd.tendsto_prod_nat
  have hdiff_bound (N : ℕ) :
      ‖P N - diagPartialProd α b N‖ ≤
        E * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
          ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
    have hc_nn : ∀ m ∈ Finset.Icc 1 N, 0 ≤ c m := fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
    have hu : ∀ m ∈ Finset.Icc 1 N, ‖1 + rowSum α b m‖ ≤ 1 + c m := fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      calc ‖1 + rowSum α b m‖ ≤ ‖(1 : ℂ)‖ + ‖rowSum α b m‖ := norm_add_le _ _
        _ ≤ 1 + c m := by
            rw [norm_one, rowSum_def]; gcongr
            exact norm_tsum_le_tsum_norm (summable_row_norm_div hε hmono hgrow hsum_diag hm1)
    have hv : ∀ m ∈ Finset.Icc 1 N, ‖1 + rowPartialSum α b m (N - m + 1)‖ ≤ 1 + c m :=
      fun m hm ↦ by
        have hrm := summable_row_norm_div hε hmono hgrow hsum_diag (Finset.mem_Icc.mp hm).1
        calc ‖1 + rowPartialSum α b m (N - m + 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖rowPartialSum α b m (N - m + 1)‖ := norm_add_le _ _
          _ ≤ 1 + c m := by
              rw [norm_one, rowPartialSum_def, sum_Icc_one_eq_sum_range]; gcongr
              exact (norm_sum_le _ _).trans (hrm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
    have hprod_le : ∏ m ∈ Finset.Icc 1 N, (1 + c m) ≤ E := by
      rw [prod_Icc_one_eq_prod_range (fun m ↦ 1 + c m)]
      calc ∏ j ∈ Finset.range N, (1 + c (j + 1))
          ≤ Real.exp (∑ j ∈ Finset.range N, c (j + 1)) :=
            Real.prod_one_add_le_exp_sum _ fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
        _ ≤ E := Real.exp_le_exp.mpr
            (hswap.prod.sum_le_tsum _ fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    have hsum_diff : ∑ m ∈ Finset.Icc 1 N,
        ‖(1 + rowSum α b m) - (1 + rowPartialSum α b m (N - m + 1))‖ ≤
        ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
          ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
      rw [← tsum_tail_row_norm_div_eq_tsum_diag hε hmono hgrow hsum_diag N]
      refine le_trans (Finset.sum_le_sum fun m hm ↦ ?_)
        (le_add_of_nonneg_right (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _))
      have hrm := summable_row_norm_div hε hmono hgrow hsum_diag (Finset.mem_Icc.mp hm).1
      have hsplit := hrm.of_norm.sum_add_tsum_nat_add (N - m + 1)
      have hsub : (1 + rowSum α b m) - (1 + rowPartialSum α b m (N - m + 1)) =
          ∑' k : ℕ, (b (N - m + 2 + k) m : ℂ) / α (N - m + 2 + k) m := by
        rw [add_sub_add_left_eq_sub, rowSum_def, rowPartialSum_def, sum_Icc_one_eq_sum_range,
          ← hsplit, add_sub_cancel_left]
        exact tsum_congr fun k ↦ by rw [show k + (N - m + 1) + 1 = N - m + 2 + k by omega]
      rw [hsub]
      refine norm_tsum_le_tsum_norm (((summable_nat_add_iff (N - m + 1)).mpr hrm).congr fun k ↦ ?_)
      rw [show k + (N - m + 1) + 1 = N - m + 2 + k by omega]
    calc ‖P N - diagPartialProd α b N‖
        ≤ (∏ m ∈ Finset.Icc 1 N, (1 + c m)) * ∑ m ∈ Finset.Icc 1 N,
            ‖(1 + rowSum α b m) - (1 + rowPartialSum α b m (N - m + 1))‖ :=
          norm_finset_prod_sub_prod_le (Finset.Icc 1 N) hc_nn hu hv
      _ ≤ E * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
            ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ :=
          mul_le_mul hprod_le hsum_diff (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Real.exp_pos _).le
  have htail_zero : Tendsto (fun N : ℕ ↦
      E * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_tsum_nat_add_zero hdiag).const_mul E
  have hsub_zero : Tendsto (fun N : ℕ ↦ diagPartialProd α b N - P N) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by rw [norm_sub_rev]; exact hdiff_bound N) htail_zero
  simpa using hsub_zero.add hP_tend

/-! ### Phase lower bounds and Lemma 17 (`lem:Re>`) -/

private lemma re_div_natCast_eq (z : ℂ) (n : ℕ) :
    ((n : ℂ) / z).re = (n : ℝ) * z.re / Complex.normSq z := by
  rw [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]

private lemma im_div_natCast_eq (z : ℂ) (n : ℕ) :
    ((n : ℂ) / z).im = -((n : ℝ) * z.im / Complex.normSq z) := by
  rw [Complex.div_im, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, zero_sub]

private lemma abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable (fun k ↦ |f k|)) :
    |∑' k, f k| ≤ ∑' k, |f k| := by
  have hnorm : Summable (fun k ↦ ‖f k‖) := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm

private lemma div_natCast_re (z : ℂ) (n : ℕ) : (z / (n : ℂ)).re = z.re / (n : ℝ) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_re]

private lemma div_natCast_im (z : ℂ) (n : ℕ) : (z / (n : ℂ)).im = z.im / (n : ℝ) := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]

private lemma one_add_norm_ge_half_of_abs_re_le_im {S : ℂ} (h : |S.re| ≤ |S.im|) :
    (1 / 2 : ℝ) ≤ ‖1 + S‖ := by
  have h1 : |1 + S.re| ≤ ‖1 + S‖ := by simpa using Complex.abs_re_le_norm (1 + S)
  have h2 : |S.im| ≤ ‖1 + S‖ := by simpa using Complex.abs_im_le_norm (1 + S)
  have h3 : 1 - |S.re| ≤ |1 + S.re| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (1 : ℝ) (-S.re)
  linarith

private lemma lower_bound_of_re_nonneg {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hre_nn : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ < 1 ∧
      (∀ m : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowSum α b m‖) ∧
      (∀ m K : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowPartialSum α b m K‖) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun m hm ↦ ?_, fun m K hm ↦ ?_⟩
  · have hrm := (summable_row_norm_div hε hmono hgrow hsum_diag hm).of_norm
    have hre : 0 ≤ (rowSum α b m).re := by
      rw [rowSum_def, Complex.re_tsum hrm]
      refine tsum_nonneg fun k ↦ ?_
      rw [re_div_natCast_eq]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hre_nn (k + 1) m (Nat.succ_pos k) hm))
        (Complex.normSq_nonneg _)
    exact (show (1 / 2 : ℝ) ≤ (1 + rowSum α b m).re by simp; linarith).trans (Complex.re_le_norm _)
  · have hre : 0 ≤ (rowPartialSum α b m K).re := by
      rw [rowPartialSum_def, Complex.re_sum]
      refine Finset.sum_nonneg fun n hn ↦ ?_
      rw [re_div_natCast_eq]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hre_nn n m (Finset.mem_Icc.mp hn).1 hm)) (Complex.normSq_nonneg _)
    exact (show (1 / 2 : ℝ) ≤ (1 + rowPartialSum α b m K).re by simp; linarith).trans
      (Complex.re_le_norm _)

/-- Uniform positive lower bound `C₀ ∈ (0, 1)` on both `‖1 + rowSum α b m‖` and every partial sum
`‖1 + rowPartialSum α b m K‖` under any of the four phase conditions of Lemma 17. -/
theorem exists_lower_bound_one_add_row_of_phase {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ}
    {α : ℕ → ℕ → ℂ} (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ < 1 ∧
      (∀ m : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowSum α b m‖) ∧
      (∀ m K : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowPartialSum α b m K‖) := by
  rcases hphase with ⟨e, -, hI⟩ | ⟨e, he, -, -, hII⟩ | hIII | ⟨X, R, hX0, hX1, -, -, hXsum, -⟩
  · exact lower_bound_of_re_nonneg hε hmono hgrow hsum_diag fun n m hn hm ↦ (hI n m hn hm).1
  · have habs_e : |e| = 1 := by
      rcases he with rfl | rfl
      · norm_num
      · norm_num
    have hterm_le (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
        |((b n m : ℂ) / α n m).re| ≤ (-e) * ((b n m : ℂ) / α n m).im := by
      rw [re_div_natCast_eq, im_div_natCast_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Complex.normSq_nonneg _),
        show (-e) * -((b n m : ℝ) * (α n m).im / Complex.normSq (α n m)) =
          (b n m : ℝ) * (e * (α n m).im) / Complex.normSq (α n m) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hII n m hn hm) (Nat.cast_nonneg _)) (Complex.normSq_nonneg _)
    refine ⟨1 / 2, by norm_num, by norm_num, fun m hm ↦ ?_, fun m K hm ↦ ?_⟩
    · have hrm := summable_row_norm_div hε hmono hgrow hsum_diag hm
      have him_sum : Summable (fun k : ℕ ↦ ((b (k + 1) m : ℂ) / α (k + 1) m).im) :=
        (Complex.hasSum_im hrm.of_norm.hasSum).summable
      have habs_re_sum : Summable (fun k : ℕ ↦ |((b (k + 1) m : ℂ) / α (k + 1) m).re|) :=
        hrm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ Complex.abs_re_le_norm _
      refine one_add_norm_ge_half_of_abs_re_le_im ?_
      rw [rowSum_def, Complex.re_tsum hrm.of_norm, Complex.im_tsum hrm.of_norm]
      calc |∑' k : ℕ, ((b (k + 1) m : ℂ) / α (k + 1) m).re|
          ≤ ∑' k : ℕ, |((b (k + 1) m : ℂ) / α (k + 1) m).re| :=
            abs_tsum_le_tsum_abs habs_re_sum
        _ ≤ ∑' k : ℕ, (-e) * ((b (k + 1) m : ℂ) / α (k + 1) m).im :=
            habs_re_sum.tsum_le_tsum (fun k ↦ hterm_le (k + 1) m (Nat.succ_pos k) hm)
              (him_sum.mul_left (-e))
        _ = (-e) * ∑' k : ℕ, ((b (k + 1) m : ℂ) / α (k + 1) m).im := tsum_mul_left
        _ ≤ |(-e) * ∑' k : ℕ, ((b (k + 1) m : ℂ) / α (k + 1) m).im| := le_abs_self _
        _ = |∑' k : ℕ, ((b (k + 1) m : ℂ) / α (k + 1) m).im| := by
            rw [abs_mul, abs_neg, habs_e, one_mul]
    · refine one_add_norm_ge_half_of_abs_re_le_im ?_
      rw [rowPartialSum_def, Complex.re_sum, Complex.im_sum]
      calc |∑ n ∈ Finset.Icc 1 K, ((b n m : ℂ) / α n m).re|
          ≤ ∑ n ∈ Finset.Icc 1 K, |((b n m : ℂ) / α n m).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 K, (-e) * ((b n m : ℂ) / α n m).im :=
            Finset.sum_le_sum fun n hn ↦ hterm_le n m (Finset.mem_Icc.mp hn).1 hm
        _ = (-e) * ∑ n ∈ Finset.Icc 1 K, ((b n m : ℂ) / α n m).im := (Finset.mul_sum ..).symm
        _ ≤ |(-e) * ∑ n ∈ Finset.Icc 1 K, ((b n m : ℂ) / α n m).im| := le_abs_self _
        _ = |∑ n ∈ Finset.Icc 1 K, ((b n m : ℂ) / α n m).im| := by
            rw [abs_mul, abs_neg, habs_e, one_mul]
  · exact lower_bound_of_re_nonneg hε hmono hgrow hsum_diag fun n m hn hm ↦
      (abs_nonneg _).trans (hIII n m hn hm)
  · refine ⟨(1 - X) / 2, by linarith, by linarith, fun m hm ↦ ?_, fun m K hm ↦ ?_⟩
    · have hrm := summable_row_norm_div hε hmono hgrow hsum_diag hm
      have hnorm_le : ‖rowSum α b m‖ ≤ X := by
        rw [rowSum_def]
        calc ‖∑' k : ℕ, (b (k + 1) m : ℂ) / α (k + 1) m‖
            ≤ ∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖ := norm_tsum_le_tsum_norm hrm
          _ = ∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖ :=
              tsum_congr fun k ↦ by rw [norm_div, Complex.norm_natCast]
          _ ≤ X := hXsum m hm
      have htri := norm_sub_norm_le (1 : ℂ) (-rowSum α b m)
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    · have hrm := summable_row_norm_div hε hmono hgrow hsum_diag hm
      have hnorm_le : ‖rowPartialSum α b m K‖ ≤ X := by
        rw [rowPartialSum_def, sum_Icc_one_eq_sum_range]
        calc ‖∑ k ∈ Finset.range K, (b (k + 1) m : ℂ) / α (k + 1) m‖
            ≤ ∑ k ∈ Finset.range K, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖ := norm_sum_le _ _
          _ ≤ ∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖ :=
              hrm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
          _ = ∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖ :=
              tsum_congr fun k ↦ by rw [norm_div, Complex.norm_natCast]
          _ ≤ X := hXsum m hm
      have htri := norm_sub_norm_le (1 : ℂ) (-rowPartialSum α b m K)
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith

private lemma norm_one_add_inv_sq {z : ℂ} (hz : z ≠ 0) :
    ‖1 + z⁻¹‖ ^ 2 = 1 + (1 + 2 * z.re) / ‖z‖ ^ 2 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hz2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by rw [← hsq]; positivity
  have h1 : 1 + z⁻¹ = (z + 1) / z := by field_simp [hz]
  have hnum : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]; ring
  rw [h1, norm_div, div_pow, hnum, hsq]
  field_simp [hz2]
  ring

private lemma norm_one_add_inv_ge_one {z : ℂ} (hz : z ≠ 0) (hre : -(1 / 2 : ℝ) ≤ z.re) :
    1 ≤ ‖1 + z⁻¹‖ := by
  have hsq : 1 ≤ ‖1 + z⁻¹‖ ^ 2 := by
    rw [norm_one_add_inv_sq hz]
    linarith [div_nonneg (show 0 ≤ 1 + 2 * z.re by linarith) (sq_nonneg ‖z‖)]
  nlinarith [norm_nonneg (1 + z⁻¹)]

private lemma norm_one_add_inv_gt_one {z : ℂ} (hz : z ≠ 0) (hre : -(1 / 2 : ℝ) < z.re) :
    1 < ‖1 + z⁻¹‖ := by
  have hsq : 1 < ‖1 + z⁻¹‖ ^ 2 := by
    rw [norm_one_add_inv_sq hz]
    linarith [div_pos (show 0 < 1 + 2 * z.re by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  nlinarith [norm_nonneg (1 + z⁻¹)]

private lemma norm_one_add_inv_lt_one {z : ℂ} (hz : z ≠ 0) (hre : z.re < -(1 / 2 : ℝ)) :
    ‖1 + z⁻¹‖ < 1 := by
  have hsq : ‖1 + z⁻¹‖ ^ 2 < 1 := by
    rw [norm_one_add_inv_sq hz]
    linarith [div_neg_of_neg_of_pos (show 1 + 2 * z.re < 0 by linarith)
      (sq_pos_of_pos (norm_pos_iff.mpr hz))]
  nlinarith [norm_nonneg (1 + z⁻¹)]

private lemma diagPartialProd_step_eq {α : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℕ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hpart_ne : ∀ m K : ℕ, 1 ≤ m → 1 + rowPartialSum α b m K ≠ 0) (N : ℕ) :
    diagPartialProd α b (N + 1) =
      diagPartialProd α b N *
        ∏ m ∈ Finset.Icc 1 (N + 1),
          (1 + ((α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)) *
            (1 + rowPartialSum α b m (N + 1 - m)))⁻¹) := by
  have hprev : diagPartialProd α b N =
      ∏ m ∈ Finset.Icc 1 (N + 1), (1 + rowPartialSum α b m (N + 1 - m)) := by
    rw [diagPartialProd_def, Finset.prod_Icc_succ_top (Nat.succ_pos N), Nat.sub_self,
      rowPartialSum_zero, add_zero, mul_one]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    obtain ⟨_, hmN⟩ := Finset.mem_Icc.mp hm
    rw [show N - m + 1 = N + 1 - m by omega]
  rw [hprev, ← Finset.prod_mul_distrib, diagPartialProd_def]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hidx1 : 1 ≤ N + 1 - m + 1 := by omega
  have hα' : α (N + 1 - m + 1) m ≠ 0 := hα_ne _ _ hidx1 hm1
  have hb' : (b (N + 1 - m + 1) m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb _ _ hidx1 hm1))
  have hp' : 1 + rowPartialSum α b m (N + 1 - m) ≠ 0 := hpart_ne m (N + 1 - m) hm1
  have hsum_step : rowPartialSum α b m (N + 1 - m + 1) =
      rowPartialSum α b m (N + 1 - m) + (b (N + 1 - m + 1) m : ℂ) / α (N + 1 - m + 1) m := by
    rw [rowPartialSum_def, rowPartialSum_def, Finset.sum_Icc_succ_top hidx1]
  rw [hsum_step]; field_simp [hα', hb', hp']; ring

private lemma re_xi_eq (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (N m : ℕ) :
    let w : ℂ := α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)
    (w * (1 + rowPartialSum α b m (N + 1 - m))).re =
      w.re + ∑ n ∈ Finset.Icc 1 (N + 1 - m),
        (b n m : ℝ) * (w.re * (α n m).re + w.im * (α n m).im) / Complex.normSq (α n m) := by
  intro w
  rw [mul_add, mul_one, rowPartialSum_def, Finset.mul_sum, Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.mul_re, re_div_natCast_eq, im_div_natCast_eq]; ring

private lemma one_lt_prod_of_ge_one_of_gt_one {s : Finset ℕ} {f : ℕ → ℝ} {m : ℕ} (hm : m ∈ s)
    (hge : ∀ i ∈ s, 1 ≤ f i) (hgt : 1 < f m) : 1 < ∏ i ∈ s, f i := by
  have hsplit := Finset.mul_prod_erase s f hm
  have herase : 1 ≤ ∏ i ∈ s.erase m, f i :=
    Finset.one_le_prod₀ fun i hi ↦ hge i (Finset.mem_of_mem_erase hi)
  rw [← hsplit]; nlinarith

private lemma finite_fibers_and_ev_ne_of_mono_strict {x_seq : ℕ → ℂ} {x : ℂ} {M₀ : ℕ}
    (htend : Tendsto x_seq atTop (𝓝 x))
    (hmono : ∀ N : ℕ, M₀ ≤ N → ‖x_seq N‖ ≤ ‖x_seq (N + 1)‖)
    (hstrict : ∀ M : ℕ, ∃ K : ℕ, M ≤ K ∧ ‖x_seq K‖ < ‖x_seq (K + 1)‖) :
    (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ x_seq N = z}.Finite) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → x_seq N ≠ x := by
  have hle_of_le {a b : ℕ} (ha : M₀ ≤ a) (hab : a ≤ b) : ‖x_seq a‖ ≤ ‖x_seq b‖ := by
    induction hab with
    | refl => exact le_rfl
    | @step k hak ih => exact ih.trans (hmono k (ha.trans hak))
  constructor
  · intro z
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨N₁, ⟨_, hN₁z⟩, hN₁_gt⟩ := hinf.exists_gt M₀
    obtain ⟨K, hKN₁, hKlt⟩ := hstrict N₁
    obtain ⟨N₂, ⟨_, hN₂z⟩, hN₂_gt⟩ := hinf.exists_gt (K + 1)
    have h1 := hle_of_le hN₁_gt.le hKN₁
    have h2 := hle_of_le (by omega) hN₂_gt.le
    rw [hN₁z] at h1; rw [hN₂z] at h2; linarith
  · refine ⟨M₀, fun N hN hEq ↦ ?_⟩
    obtain ⟨K, hKN, hKlt⟩ := hstrict N
    have h1 := hle_of_le hN hKN
    have h2 : ‖x_seq (K + 1)‖ ≤ ‖x‖ :=
      ge_of_tendsto htend.norm (eventually_atTop.mpr ⟨K + 1, fun j hj ↦ hle_of_le (by omega) hj⟩)
    rw [hEq] at h1; linarith

private lemma finite_fibers_and_ev_ne_of_anti_strict {x_seq : ℕ → ℂ} {x : ℂ} {M₀ : ℕ}
    (htend : Tendsto x_seq atTop (𝓝 x))
    (hanti : ∀ N : ℕ, M₀ ≤ N → ‖x_seq (N + 1)‖ < ‖x_seq N‖) :
    (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ x_seq N = z}.Finite) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → x_seq N ≠ x := by
  have hle_of_le {a b : ℕ} (ha : M₀ ≤ a) (hab : a ≤ b) : ‖x_seq b‖ ≤ ‖x_seq a‖ := by
    induction hab with
    | refl => exact le_rfl
    | @step k hak ih => exact (hanti k (ha.trans hak)).le.trans ih
  constructor
  · intro z
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨N₁, ⟨_, hN₁z⟩, hN₁_gt⟩ := hinf.exists_gt M₀
    obtain ⟨N₂, ⟨_, hN₂z⟩, hN₂_gt⟩ := hinf.exists_gt (N₁ + 1)
    have h1 := hanti N₁ hN₁_gt.le
    have h2 := hle_of_le (by omega) hN₂_gt.le
    rw [hN₁z] at h1; rw [hN₂z] at h2; linarith
  · refine ⟨M₀, fun N hN hEq ↦ ?_⟩
    have h1 := hanti N hN
    have h2 : ‖x‖ ≤ ‖x_seq (N + 1)‖ :=
      le_of_tendsto htend.norm (eventually_atTop.mpr ⟨N + 1, fun j hj ↦ hle_of_le (by omega) hj⟩)
    rw [hEq] at h1; linarith

/-- **Lemma 17 (`lem:Re>`)**: Under the growth hypotheses of Theorem 2 and any of the four phase
conditions `PhaseCondition α b`:
1. There exists `C₀ ∈ (0, 1)` bounding `‖1 + rowSum α b m‖` and `‖1 + rowPartialSum α b m K‖`
   below uniformly in `m ≥ 1` and `K`.
2. The sequence `diagPartialProd α b N` takes no complex value infinitely often.
3. Eventually `diagPartialProd α b N ≠ doubleProd α b`. -/
theorem lemma_Re_gt {ε : ℝ} (hε : 0 < ε) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ C₀ < 1 ∧
      (∀ m : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowSum α b m‖) ∧
      (∀ m K : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowPartialSum α b m K‖)) ∧
    (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ diagPartialProd α b N = z}.Finite) ∧
    (∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → diagPartialProd α b N ≠ doubleProd α b) := by
  have hC₀_ex := exists_lower_bound_one_add_row_of_phase hε hmono hgrow hsum_diag hphase
  refine ⟨hC₀_ex, ?_⟩
  obtain ⟨C₀, hC₀_pos, _, _, hpart_lb⟩ := hC₀_ex
  have hpart_ne : ∀ m K : ℕ, 1 ≤ m → 1 + rowPartialSum α b m K ≠ 0 := fun m K hm ↦
    norm_pos_iff.mp (hC₀_pos.trans_le (hpart_lb m K hm))
  have hxN_pos (N : ℕ) : 0 < ‖diagPartialProd α b N‖ := by
    rw [diagPartialProd_def, norm_prod]
    exact Finset.prod_pos fun m hm ↦ hC₀_pos.trans_le (hpart_lb m _ (Finset.mem_Icc.mp hm).1)
  have htend := tendsto_diagPartialProd hε hmono hgrow hsum_diag
  let ξ : ℕ → ℕ → ℂ := fun N m ↦
    (α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)) * (1 + rowPartialSum α b m (N + 1 - m))
  have hξ_ne (N m : ℕ) (hm : 1 ≤ m) : ξ N m ≠ 0 := by
    have hidx : 1 ≤ N + 1 - m + 1 := by omega
    exact mul_ne_zero (div_ne_zero (hα_ne _ _ hidx hm)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb _ _ hidx hm)))) (hpart_ne m _ hm)
  have hnorm_step (N : ℕ) :
      ‖diagPartialProd α b (N + 1)‖ =
        ‖diagPartialProd α b N‖ * ∏ m ∈ Finset.Icc 1 (N + 1), ‖1 + (ξ N m)⁻¹‖ := by
    rw [diagPartialProd_step_eq hb hα_ne hpart_ne N, norm_mul, norm_prod]
  have hfrom_re_nn (hre_nn : ∀ N m, m ∈ Finset.Icc 1 (N + 1) → 0 ≤ (ξ N m).re) :
      (∀ z : ℂ, {N : ℕ | 1 ≤ N ∧ diagPartialProd α b N = z}.Finite) ∧
        ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → diagPartialProd α b N ≠ doubleProd α b := by
    have hstrict (N : ℕ) : ‖diagPartialProd α b N‖ < ‖diagPartialProd α b (N + 1)‖ := by
      rw [hnorm_step N]
      have h1mem : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos N⟩
      exact lt_mul_of_one_lt_right (hxN_pos N) <| one_lt_prod_of_ge_one_of_gt_one h1mem
        (fun m hm ↦ norm_one_add_inv_ge_one (hξ_ne N m (Finset.mem_Icc.mp hm).1)
          (by linarith [hre_nn N m hm]))
        (norm_one_add_inv_gt_one (hξ_ne N 1 le_rfl) (by linarith [hre_nn N 1 h1mem]))
    exact finite_fibers_and_ev_ne_of_mono_strict (M₀ := 0) htend
      (fun N _ ↦ (hstrict N).le) (fun M ↦ ⟨M, le_rfl, hstrict M⟩)
  rcases hphase with ⟨e, he, hI⟩ | ⟨e, he, ⟨M₀, hII_ge⟩, hII_gt, hII_im⟩ | hIII |
      ⟨X, R, -, -, -, hXR_lt, hXsum, hIV⟩
  · have he2 : e * e = 1 := by
      rcases he with rfl | rfl
      · norm_num
      · norm_num
    refine hfrom_re_nn fun N m hm ↦ ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hidx : 1 ≤ N + 1 - m + 1 := by omega
    have hbpos : (0 : ℝ) < (b (N + 1 - m + 1) m : ℝ) := by exact_mod_cast hb _ _ hidx hm1
    rw [show (ξ N m).re = _ from re_xi_eq α b N m]
    set w : ℂ := α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)
    have hw_re : 0 ≤ w.re := by
      rw [div_natCast_re]; exact div_nonneg (hI _ _ hidx hm1).1 hbpos.le
    have hw_im : 0 ≤ e * w.im := by
      rw [div_natCast_im, ← mul_div_assoc]; exact div_nonneg (hI _ _ hidx hm1).2 hbpos.le
    refine add_nonneg hw_re (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hprod_im : 0 ≤ w.im * (α n m).im := by
      have h : w.im * (α n m).im = (e * w.im) * (e * (α n m).im) := by
        calc w.im * (α n m).im = (e * e) * (w.im * (α n m).im) := by rw [he2, one_mul]
          _ = (e * w.im) * (e * (α n m).im) := by ring
      rw [h]; exact mul_nonneg hw_im (hI n m hn1 hm1).2
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg hw_re (hI n m hn1 hm1).1) hprod_im)) (Complex.normSq_nonneg _)
  · have he2 : e * e = 1 := by
      rcases he with rfl | rfl
      · norm_num
      · norm_num
    have hre_ge (N m : ℕ) (hm : m ∈ Finset.Icc 1 (N + 1)) :
        (α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)).re ≤ (ξ N m).re := by
      obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
      have hidx : 1 ≤ N + 1 - m + 1 := by omega
      have hbpos : (0 : ℝ) < (b (N + 1 - m + 1) m : ℝ) := by exact_mod_cast hb _ _ hidx hm1
      rw [show (ξ N m).re = _ from re_xi_eq α b N m]
      set w : ℂ := α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)
      have hw_im : |w.re| ≤ e * w.im := by
        rw [div_natCast_re, div_natCast_im, abs_div, abs_of_pos hbpos, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hII_im _ _ hidx hm1) hbpos.le
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun n hn ↦ ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hprod_ge : |w.re| * |(α n m).re| ≤ w.im * (α n m).im := by
        have h : w.im * (α n m).im = (e * w.im) * (e * (α n m).im) := by
          calc w.im * (α n m).im = (e * e) * (w.im * (α n m).im) := by rw [he2, one_mul]
            _ = (e * w.im) * (e * (α n m).im) := by ring
        rw [h]
        exact mul_le_mul hw_im (hII_im n m hn1 hm1) (abs_nonneg _) ((abs_nonneg _).trans hw_im)
      have hsum_nn : 0 ≤ w.re * (α n m).re + w.im * (α n m).im := by
        have hneg : -(w.re * (α n m).re) ≤ |w.re| * |(α n m).re| := by
          rw [← abs_mul]; exact neg_le_abs _
        linarith
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsum_nn) (Complex.normSq_nonneg _)
    have hfac_ge (N : ℕ) (hN : M₀ ≤ N) (m : ℕ) (hm : m ∈ Finset.Icc 1 (N + 1)) :
        1 ≤ ‖1 + (ξ N m)⁻¹‖ := by
      obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
      exact norm_one_add_inv_ge_one (hξ_ne N m hm1)
        ((hII_ge _ _ (by omega) hm1 (by omega)).trans (hre_ge N m hm))
    have hmono_step (N : ℕ) (hN : M₀ ≤ N) :
        ‖diagPartialProd α b N‖ ≤ ‖diagPartialProd α b (N + 1)‖ := by
      rw [hnorm_step N]
      exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ (hfac_ge N hN))
    have hstrict_io (M : ℕ) :
        ∃ K : ℕ, M ≤ K ∧ ‖diagPartialProd α b K‖ < ‖diagPartialProd α b (K + 1)‖ := by
      obtain ⟨n, m, hn1, hm1, hnm, hgt⟩ := hII_gt (max M M₀ + 2)
      let K : ℕ := n + m - 2
      have hm_mem : m ∈ Finset.Icc 1 (K + 1) := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
      refine ⟨K, by omega, ?_⟩
      rw [hnorm_step K]
      have hre_gt : -(1 / 2 : ℝ) < (ξ K m).re := by
        have h := hre_ge K m hm_mem
        rw [show K + 1 - m + 1 = n by omega] at h; linarith
      exact lt_mul_of_one_lt_right (hxN_pos K) <| one_lt_prod_of_ge_one_of_gt_one hm_mem
        (hfac_ge K (by omega)) (norm_one_add_inv_gt_one (hξ_ne K m hm1) hre_gt)
    exact finite_fibers_and_ev_ne_of_mono_strict htend hmono_step hstrict_io
  · refine hfrom_re_nn fun N m hm ↦ ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hidx : 1 ≤ N + 1 - m + 1 := by omega
    have hbpos : (0 : ℝ) < (b (N + 1 - m + 1) m : ℝ) := by exact_mod_cast hb _ _ hidx hm1
    rw [show (ξ N m).re = _ from re_xi_eq α b N m]
    set w : ℂ := α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)
    have hw_im : |w.im| ≤ w.re := by
      rw [div_natCast_re, div_natCast_im, abs_div, abs_of_pos hbpos]
      exact div_le_div_of_nonneg_right (hIII _ _ hidx hm1) hbpos.le
    have hw_re : 0 ≤ w.re := (abs_nonneg _).trans hw_im
    refine add_nonneg hw_re (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hprod_le : |w.im * (α n m).im| ≤ w.re * (α n m).re := by
      rw [abs_mul]; exact mul_le_mul hw_im (hIII n m hn1 hm1) (abs_nonneg _) hw_re
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [neg_abs_le (w.im * (α n m).im)]))
      (Complex.normSq_nonneg _)
  · have hdiag_zero := (summable_diag_norm_div hε hmono hgrow hsum_diag).tendsto_atTop_zero
    set S_R : ℝ := Real.sqrt (1 + R ^ 2)
    have hSR_pos : 0 < S_R := Real.sqrt_pos.mpr (by positivity)
    set δ : ℝ := 2 * (1 - X * S_R) / S_R
    have h1X_pos : 0 < 1 - X * S_R := by linarith
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hdiag_zero.eventually (gt_mem_nhds hδ_pos))
    have hanti_step (N : ℕ) (hN : M₀ ≤ N) :
        ‖diagPartialProd α b (N + 1)‖ < ‖diagPartialProd α b N‖ := by
      rw [hnorm_step N]
      have hlt1_fac (m : ℕ) (hm : m ∈ Finset.Icc 1 (N + 1)) : ‖1 + (ξ N m)⁻¹‖ < 1 := by
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
        have hidx : 1 ≤ N + 1 - m + 1 := by omega
        have hbpos : (0 : ℝ) < (b (N + 1 - m + 1) m : ℝ) := by exact_mod_cast hb _ _ hidx hm1
        set w : ℂ := α (N + 1 - m + 1) m / (b (N + 1 - m + 1) m : ℂ)
        have hw_re_le : w.re ≤ 0 := by
          rw [div_natCast_re]; exact div_nonpos_of_nonpos_of_nonneg (hIV _ _ hidx hm1).1 hbpos.le
        have hw_im_le : |w.im| ≤ R * |w.re| := by
          rw [div_natCast_re, div_natCast_im, abs_div, abs_div, abs_of_pos hbpos, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hIV _ _ hidx hm1).2 hbpos.le
        have hw_norm_le : ‖w‖ ≤ S_R * |w.re| := by
          have hsq : ‖w‖ ^ 2 ≤ (S_R * |w.re|) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity),
              sq_abs]
            have him2 : w.im ^ 2 ≤ (R * |w.re|) ^ 2 := by
              rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) hw_im_le 2
            rw [mul_pow, sq_abs] at him2; nlinarith
          nlinarith [norm_nonneg w, mul_nonneg hSR_pos.le (abs_nonneg w.re)]
        have hrm := summable_row_norm_div hε hmono hgrow hsum_diag hm1
        have hsum_X : ∑ n ∈ Finset.Icc 1 (N + 1 - m), ‖(b n m : ℂ) / α n m‖ ≤ X := by
          rw [sum_Icc_one_eq_sum_range]
          calc ∑ k ∈ Finset.range (N + 1 - m), ‖(b (k + 1) m : ℂ) / α (k + 1) m‖
              ≤ ∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖ :=
                hrm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
            _ = ∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖ :=
                tsum_congr fun k ↦ by rw [norm_div, Complex.norm_natCast]
            _ ≤ X := hXsum m hm1
        have hξ_re_le : (ξ N m).re ≤ -|w.re| * (1 - X * S_R) := by
          have h1 : (ξ N m).re = w.re +
              ∑ n ∈ Finset.Icc 1 (N + 1 - m), (w * ((b n m : ℂ) / α n m)).re := by
            dsimp [ξ]; rw [mul_add, mul_one, rowPartialSum_def, Finset.mul_sum,
              Complex.add_re, Complex.re_sum]
          have h2 : ∑ n ∈ Finset.Icc 1 (N + 1 - m), (w * ((b n m : ℂ) / α n m)).re ≤
              ‖w‖ * ∑ n ∈ Finset.Icc 1 (N + 1 - m), ‖(b n m : ℂ) / α n m‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun n _ ↦ (Complex.re_le_norm _).trans_eq (norm_mul _ _)
          have hw_eq : w.re = -|w.re| := by rw [abs_of_nonpos hw_re_le, neg_neg]
          have h3 : ‖w‖ * ∑ n ∈ Finset.Icc 1 (N + 1 - m), ‖(b n m : ℂ) / α n m‖ ≤
              (S_R * |w.re|) * X :=
            mul_le_mul hw_norm_le hsum_X (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg hSR_pos.le (abs_nonneg _))
          linarith
        have hterm_lt : ‖(b (N + 1 - m + 1) m : ℂ) / α (N + 1 - m + 1) m‖ < δ :=
          (Finset.single_le_sum
            (f := fun j ↦ ‖(b (N + 1 - j + 1) j : ℂ) / α (N + 1 - j + 1) j‖)
            (fun _ _ ↦ norm_nonneg _) hm).trans_lt (hM₀ N hN)
        have hw_inv : ‖w‖⁻¹ = ‖(b (N + 1 - m + 1) m : ℂ) / α (N + 1 - m + 1) m‖ := by
          dsimp [w]; rw [norm_div, inv_div, norm_div]
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr <| div_ne_zero (hα_ne _ _ hidx hm1)
          (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hb _ _ hidx hm1)))
        have hδ_inv : δ⁻¹ < ‖w‖ := by
          rw [← inv_inv ‖w‖, hw_inv]
          exact inv_strictAnti₀ (by rw [← hw_inv]; positivity) hterm_lt
        have hw_re_gt : 1 / (2 * (1 - X * S_R)) < |w.re| := by
          have h1 : 1 / (2 * (1 - X * S_R)) = δ⁻¹ / S_R := by
            dsimp [δ]; field_simp [hSR_pos.ne', h1X_pos.ne']
          rw [h1]
          exact (div_lt_div_of_pos_right hδ_inv hSR_pos).trans_le
            ((div_le_iff₀' hSR_pos).mpr hw_norm_le)
        have hmul : 1 / 2 < |w.re| * (1 - X * S_R) := by
          calc (1 / 2 : ℝ) = (1 / (2 * (1 - X * S_R))) * (1 - X * S_R) := by
                field_simp [h1X_pos.ne']
            _ < |w.re| * (1 - X * S_R) := mul_lt_mul_of_pos_right hw_re_gt h1X_pos
        exact norm_one_add_inv_lt_one (hξ_ne N m hm1) (by linarith)
      have h1mem : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos N⟩
      have hsplit := Finset.mul_prod_erase (Finset.Icc 1 (N + 1)) (fun m ↦ ‖1 + (ξ N m)⁻¹‖) h1mem
      have herase_le : ∏ m ∈ (Finset.Icc 1 (N + 1)).erase 1, ‖1 + (ξ N m)⁻¹‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          (fun m hm ↦ (hlt1_fac m (Finset.mem_of_mem_erase hm)).le)
      have hprod_lt : ∏ m ∈ Finset.Icc 1 (N + 1), ‖1 + (ξ N m)⁻¹‖ < 1 := by
        rw [← hsplit]
        exact (mul_le_of_le_one_right (norm_nonneg _) herase_le).trans_lt (hlt1_fac 1 h1mem)
      exact mul_lt_of_lt_one_right (hxN_pos N) hprod_lt
    exact finite_fibers_and_ev_ne_of_anti_strict htend hanti_step

end Papers.arxiv_2502_03154
