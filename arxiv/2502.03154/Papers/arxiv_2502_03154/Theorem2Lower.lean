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

public import Papers.arxiv_2502_03154.Defs
public import Papers.arxiv_2502_03154.Theorem2Phase
public import Papers.arxiv_2502_03154.Theorem2UpperLarge
public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PaperLib.NumberTheory.Height.PolyEval
import Papers.arxiv_2502_03154.DoubleLogAux
import Papers.arxiv_2502_03154.HeightAux
import Papers.arxiv_2502_03154.SeriesAux
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Lower Bound Lemma for Theorem 2 (`lem:lower bound 2`)

This module formalizes the lower bound lemma from Section 4 of *Infinite products with algebraic
numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under
standard Lean axioms.

Given a double array of nonzero algebraic integers `α : ℕ → ℕ → ℂ` and positive integers
`b : ℕ → ℕ → ℕ` satisfying the growth, antidiagonal sum, antidiagonal house product, and phase
hypotheses of Theorem 2, if `doubleProd α b` has degree at most `D` over the antidiagonal union
field `⨆ n, diagTower α n`, then `thm2Z D (diagAbsDeg α) ε α` diverges to `+∞`.

## Main declarations

- `Papers.arxiv_2502_03154.lemma_lower_bound_2`: divergence of `thm2Z D (diagAbsDeg α) ε α`
  under `algDeg (⨆ n, diagTower α n) (doubleProd α b) ≤ D`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 4):
  - Lemma 18 (`lem:lower bound 2`, lines 990–1096): `lemma_lower_bound_2`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter NumberField Real Set
open scoped Topology

/-! ### Auxiliary reindexing and product helpers -/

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

private lemma sum_antidiag_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N - m + 1), f n m =
      ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 k, f (k - j + 1) j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2 - 1, p.1⟩)
    (fun q ↦ ⟨q.2, q.1 - q.2 + 1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    dsimp only; congr 1; omega

private lemma prod_antidiag_Icc {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M) (N : ℕ) :
    ∏ m ∈ Finset.Icc 1 N, ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m =
      ∏ k ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_nbij' (fun p ↦ ⟨p.1 + p.2 - 1, p.1⟩)
    (fun q ↦ ⟨q.2, q.1 - q.2 + 1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢
    omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    dsimp only; congr 1; omega

private lemma two_mul_sum_antidiag_exp (N : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 N, (N - m + 2) = N * (N + 3) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.sub_self, zero_add]
    have hcongr : ∑ m ∈ Finset.Icc 1 k, (k + 1 - m + 2) =
        ∑ m ∈ Finset.Icc 1 k, ((k - m + 2) + 1) :=
      Finset.sum_congr rfl fun m hm ↦ by
        obtain ⟨_, hmk⟩ := Finset.mem_Icc.mp hm
        omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul, mul_one]
    linarith

private lemma prod_Icc_split {M : Type*} [CommMonoid M] (f : ℕ → M) {m N : ℕ}
    (hm : 1 ≤ m) (hN : m ≤ N) :
    ∏ k ∈ Finset.Icc 1 N, f k =
      (∏ k ∈ Finset.Icc 1 (m - 1), f k) * ∏ k ∈ Finset.Icc m N, f k := by
  have hunion : Finset.Icc 1 N = Finset.Icc 1 (m - 1) ∪ Finset.Icc m N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma isAlgebraic_sum_Icc {n : ℕ} {f : ℕ → ℂ}
    (hf : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ Finset.Icc 1 n, f i) := by
  induction n with
  | zero => simpa using isAlgebraic_zero (R := ℚ) (A := ℂ)
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    exact (ih fun i hi ↦ hf i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi)).add
      (hf (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩))

private lemma isAlgebraic_div_natCast {b : ℕ} {z : ℂ} (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ ((b : ℂ) / z) := by
  rw [div_eq_mul_inv]
  exact (isAlgebraic_natCast (R := ℚ) b).mul hz.inv

private lemma prod_mul_tprod_nat_add {f : ℕ → ℂ} (hf : Multipliable f) (N : ℕ)
    (hshift : Multipliable (fun k : ℕ ↦ f (N + k))) :
    (∏ k ∈ Finset.range N, f k) * (∏' k : ℕ, f (N + k)) = ∏' k : ℕ, f k := by
  have h1 : Tendsto (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k))
      atTop (𝓝 ((∏ k ∈ Finset.range N, f k) * ∏' k : ℕ, f (N + k))) :=
    hshift.hasProd.tendsto_prod_nat.const_mul _
  have h2 : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k) atTop (𝓝 (∏' k : ℕ, f k)) := by
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact hf.hasProd.tendsto_prod_nat.comp hadd
  have heq : (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k)) =
      fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k := by
    funext M; rw [Finset.prod_range_add]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Step 1: Height bound on `diagPartialProd α b N` -/

private lemma absMulHeight₁_diagPartialProd_le {ε : ℝ} {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) :
    ∃ C_H : ℝ, 0 < C_H ∧ ∃ N_H : ℕ, 1 ≤ N_H ∧ ∀ N : ℕ, N_H ≤ N →
      absMulHeight₁ (diagPartialProd α b N) ≤
        C_H * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) *
          ∏ n ∈ Finset.Icc 1 N,
            ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)) := by
  obtain ⟨n_s, hn_s1, hn_s⟩ := hsum_diag
  obtain ⟨n_h, hn_h1, hn_h⟩ := hprod_house
  set n₁ : ℕ := max n_s n_h
  have hn₁1 : 1 ≤ n₁ := hn_s1.trans (le_max_left _ _)
  have hα_alg : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m) := fun n m hn hm ↦
    ((hα_int n m hn hm).tower_top (A := ℚ)).isAlgebraic
  let L : ℕ → ℝ := fun k ↦ (Real.log (Real.log ‖α k 1‖)) ^ (3 + ε)
  let g : ℕ → ℝ := fun k ↦ ‖α k 1‖ ^ ((k : ℝ) + ((k : ℝ) + 2) / L k)
  let f : ℕ → ℕ → ℝ := fun n m ↦ (b n m : ℝ) * absMulHeight₁ (α n m)
  have hg_pos (k : ℕ) (hk : 1 ≤ k) : 0 < g k :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (hα_ne k 1 hk le_rfl)) _
  have hf_nn (n m : ℕ) : 0 ≤ f n m :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_absMulHeight₁ _))
  have hdiag_le (k : ℕ) (hk : n₁ ≤ k) :
      (∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j) ≤ g k := by
    have hk1 : 1 ≤ k := hn₁1.trans hk
    have hαk_pos : 0 < ‖α k 1‖ := norm_pos_iff.mpr (hα_ne k 1 hk1 le_rfl)
    have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 k) :
        f (k - j + 1) j ≤
          ‖α k 1‖ ^ (-1 + 1 / L k) * (TauCeti.house (α (k - j + 1) j)) ^ 2 := by
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hidx : 1 ≤ k - j + 1 := by omega
      have hdiv_le : (b (k - j + 1) j : ℝ) / ‖α (k - j + 1) j‖ ≤ ‖α k 1‖ ^ (-1 + 1 / L k) := by
        have hsingle := Finset.single_le_sum
          (f := fun r ↦ ‖(b (k - r + 1) r : ℂ) / α (k - r + 1) r‖)
          (fun _ _ ↦ norm_nonneg _) hj
        rw [norm_div, Complex.norm_natCast] at hsingle
        exact hsingle.trans (hn_s k ((le_max_left _ _).trans hk))
      have hnorm_pos : 0 < ‖α (k - j + 1) j‖ := norm_pos_iff.mpr (hα_ne _ _ hidx hj1)
      have hb_le : (b (k - j + 1) j : ℝ) ≤ ‖α k 1‖ ^ (-1 + 1 / L k) * ‖α (k - j + 1) j‖ :=
        (div_le_iff₀ hnorm_pos).mp hdiv_le
      have hnorm_house : ‖α (k - j + 1) j‖ ≤ TauCeti.house (α (k - j + 1) j) :=
        TauCeti.norm_le_house (hα_alg _ _ hidx hj1)
      have hH_house : absMulHeight₁ (α (k - j + 1) j) ≤ TauCeti.house (α (k - j + 1) j) :=
        absMulHeight₁_le_house_of_isIntegral (hα_int _ _ hidx hj1) (hα_ne _ _ hidx hj1)
      have hhouse_nn : 0 ≤ TauCeti.house (α (k - j + 1) j) :=
        (norm_nonneg _).trans hnorm_house
      have hrpow_nn : 0 ≤ ‖α k 1‖ ^ (-1 + 1 / L k) := Real.rpow_nonneg (norm_nonneg _) _
      calc f (k - j + 1) j
          = (b (k - j + 1) j : ℝ) * absMulHeight₁ (α (k - j + 1) j) := rfl
        _ ≤ (‖α k 1‖ ^ (-1 + 1 / L k) * ‖α (k - j + 1) j‖) *
              TauCeti.house (α (k - j + 1) j) :=
            mul_le_mul hb_le hH_house (zero_le_one.trans (one_le_absMulHeight₁ _))
              (mul_nonneg hrpow_nn hnorm_pos.le)
        _ ≤ (‖α k 1‖ ^ (-1 + 1 / L k) * TauCeti.house (α (k - j + 1) j)) *
              TauCeti.house (α (k - j + 1) j) := by gcongr
        _ = ‖α k 1‖ ^ (-1 + 1 / L k) * (TauCeti.house (α (k - j + 1) j)) ^ 2 := by ring
    have hprod_house_nn : 0 ≤ ∏ j ∈ Finset.Icc 1 k, TauCeti.house (α (k - j + 1) j) :=
      Finset.prod_nonneg fun j hj ↦ by
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        exact (norm_nonneg _).trans (TauCeti.norm_le_house (hα_alg _ _ (by omega) hj1))
    have hhouse_sq :
        (∏ j ∈ Finset.Icc 1 k, TauCeti.house (α (k - j + 1) j)) ^ 2 ≤
          ‖α k 1‖ ^ (2 * ((k : ℝ) + 1 / L k)) := by
      calc (∏ j ∈ Finset.Icc 1 k, TauCeti.house (α (k - j + 1) j)) ^ 2
          ≤ (‖α k 1‖ ^ ((k : ℝ) + 1 / L k)) ^ 2 :=
            pow_le_pow_left₀ hprod_house_nn (hn_h k ((le_max_right _ _).trans hk)) 2
        _ = ‖α k 1‖ ^ (2 * ((k : ℝ) + 1 / L k)) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
    have hconst_prod :
        ∏ _j ∈ Finset.Icc 1 k, ‖α k 1‖ ^ (-1 + 1 / L k) =
          ‖α k 1‖ ^ ((k : ℝ) * (-1 + 1 / L k)) := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _), mul_comm]
    calc ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j
        ≤ ∏ j ∈ Finset.Icc 1 k,
            (‖α k 1‖ ^ (-1 + 1 / L k) * (TauCeti.house (α (k - j + 1) j)) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hf_nn _ _) hterm
      _ = (∏ _j ∈ Finset.Icc 1 k, ‖α k 1‖ ^ (-1 + 1 / L k)) *
            (∏ j ∈ Finset.Icc 1 k, TauCeti.house (α (k - j + 1) j)) ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ = ‖α k 1‖ ^ ((k : ℝ) * (-1 + 1 / L k)) *
            (∏ j ∈ Finset.Icc 1 k, TauCeti.house (α (k - j + 1) j)) ^ 2 := by rw [hconst_prod]
      _ ≤ ‖α k 1‖ ^ ((k : ℝ) * (-1 + 1 / L k)) * ‖α k 1‖ ^ (2 * ((k : ℝ) + 1 / L k)) := by
          gcongr
      _ = ‖α k 1‖ ^ ((k : ℝ) * (-1 + 1 / L k) + 2 * ((k : ℝ) + 1 / L k)) :=
          (Real.rpow_add hαk_pos _ _).symm
      _ = g k := by
          dsimp only [g]; congr 1; simp only [div_eq_mul_inv]; ring
  set P_num : ℝ := ∏ k ∈ Finset.Icc 1 (n₁ - 1), ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j
  set P_den : ℝ := ∏ k ∈ Finset.Icc 1 (n₁ - 1), g k
  have hP_den_pos : 0 < P_den :=
    Finset.prod_pos fun k hk ↦ hg_pos k (Finset.mem_Icc.mp hk).1
  set C_H : ℝ := max 1 (P_num / P_den)
  have hC_H_pos : 0 < C_H := zero_lt_one.trans_le (le_max_left _ _)
  have hP_num_le : P_num ≤ C_H * P_den := by
    have hdiv : P_num / P_den ≤ C_H := le_max_right _ _
    exact (div_le_iff₀ hP_den_pos).mp hdiv
  refine ⟨C_H, hC_H_pos, n₁, hn₁1, fun N hN ↦ ?_⟩
  have hfac_alg (m : ℕ) (hm : m ∈ Finset.Icc 1 N) :
      IsAlgebraic ℚ (1 + rowPartialSum α b m (N - m + 1)) := by
    rw [rowPartialSum_def]
    exact (isAlgebraic_one (R := ℚ)).add <| isAlgebraic_sum_Icc fun n hn ↦
      isAlgebraic_div_natCast (hα_alg n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1)
  have hfac_H (m : ℕ) (hm : m ∈ Finset.Icc 1 N) :
      absMulHeight₁ (1 + rowPartialSum α b m (N - m + 1)) ≤
        (2 : ℝ) ^ (N - m + 2) * ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hrow_alg : IsAlgebraic ℚ (rowPartialSum α b m (N - m + 1)) := by
      rw [rowPartialSum_def]
      exact isAlgebraic_sum_Icc fun n hn ↦
        isAlgebraic_div_natCast (hα_alg n m (Finset.mem_Icc.mp hn).1 hm1)
    have hterm_H (n : ℕ) (hn : n ∈ Finset.Icc 1 (N - m + 1)) :
        absMulHeight₁ ((b n m : ℂ) / α n m) ≤ f n m := by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      calc absMulHeight₁ ((b n m : ℂ) / α n m)
          ≤ absMulHeight₁ (b n m : ℂ) * absMulHeight₁ (α n m) :=
            absMulHeight₁_div_le (isAlgebraic_natCast (R := ℚ) (b n m)) (hα_alg n m hn1 hm1)
        _ = f n m := by rw [absMulHeight₁_natCast_eq (b n m) (hb n m hn1 hm1)]
    calc absMulHeight₁ (1 + rowPartialSum α b m (N - m + 1))
        ≤ 2 * absMulHeight₁ (1 : ℂ) * absMulHeight₁ (rowPartialSum α b m (N - m + 1)) :=
          absMulHeight₁_add_le (isAlgebraic_one (R := ℚ)) hrow_alg
      _ = 2 * absMulHeight₁ (∑ n ∈ Finset.Icc 1 (N - m + 1), (b n m : ℂ) / α n m) := by
          rw [absMulHeight₁_one, mul_one, rowPartialSum_def]
      _ ≤ 2 * ((2 : ℝ) ^ (N - m + 1) *
            ∏ n ∈ Finset.Icc 1 (N - m + 1), absMulHeight₁ ((b n m : ℂ) / α n m)) :=
          mul_le_mul_of_nonneg_left
            (absMulHeight₁_sum_Icc_le (N - m + 1) fun n hn ↦
              isAlgebraic_div_natCast (hα_alg n m (Finset.mem_Icc.mp hn).1 hm1)) zero_le_two
      _ ≤ 2 * ((2 : ℝ) ^ (N - m + 1) * ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            zero_le_two
          exact Finset.prod_le_prod₀
            (fun n _ ↦ zero_le_one.trans (one_le_absMulHeight₁ ((b n m : ℂ) / α n m)))
            hterm_H
      _ = (2 : ℝ) ^ (N - m + 2) * ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m := by
          rw [← mul_assoc, ← pow_succ']
  have hprod_f :
      (∏ k ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j) ≤
        C_H * ∏ k ∈ Finset.Icc 1 N, g k := by
    rw [prod_Icc_split _ hn₁1 hN, prod_Icc_split g hn₁1 hN]
    have htail :
        (∏ k ∈ Finset.Icc n₁ N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j) ≤
          ∏ k ∈ Finset.Icc n₁ N, g k :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _)
        fun k hk ↦ hdiag_le k (Finset.mem_Icc.mp hk).1
    have htail_nn : 0 ≤ ∏ k ∈ Finset.Icc n₁ N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j :=
      Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _
    calc P_num * (∏ k ∈ Finset.Icc n₁ N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j)
        ≤ (C_H * P_den) * (∏ k ∈ Finset.Icc n₁ N, g k) :=
          mul_le_mul hP_num_le htail htail_nn (by positivity)
      _ = C_H * (P_den * ∏ k ∈ Finset.Icc n₁ N, g k) := by ring
  calc absMulHeight₁ (diagPartialProd α b N)
      ≤ ∏ m ∈ Finset.Icc 1 N, absMulHeight₁ (1 + rowPartialSum α b m (N - m + 1)) := by
        rw [diagPartialProd_def]; exact absMulHeight₁_prod_Icc_le N hfac_alg
    _ ≤ ∏ m ∈ Finset.Icc 1 N,
          ((2 : ℝ) ^ (N - m + 2) * ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (one_le_absMulHeight₁ _)) hfac_H
    _ = (∏ m ∈ Finset.Icc 1 N, (2 : ℝ) ^ (N - m + 2)) *
          ∏ m ∈ Finset.Icc 1 N, ∏ n ∈ Finset.Icc 1 (N - m + 1), f n m :=
        Finset.prod_mul_distrib
    _ = (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) *
          ∏ k ∈ Finset.Icc 1 N, ∏ j ∈ Finset.Icc 1 k, f (k - j + 1) j := by
        rw [Finset.prod_pow_eq_pow_sum, prod_antidiag_Icc]
    _ ≤ (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) *
          (C_H * ∏ k ∈ Finset.Icc 1 N, g k) := by gcongr
    _ = C_H * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) *
          ∏ n ∈ Finset.Icc 1 N, g n := by ring

/-! ### Step 2: Liouville–Mignotte lower bound on `‖doubleProd α b - diagPartialProd α b N‖` -/

private lemma norm_sub_diagPartialProd_ge {D : ℕ} {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b)
    (hdeg : algDeg (⨆ n, diagTower α n) (doubleProd α b) ≤ (D : ℕ∞)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) *
        ∏ n ∈ Finset.Icc 1 N,
          ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))) ^
        (-((D * diagAbsDeg α N : ℕ) : ℝ)) ≤
      ‖doubleProd α b - diagPartialProd α b N‖ := by
  have hα_alg : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m) := fun n m hn hm ↦
    ((hα_int n m hn hm).tower_top (A := ℚ)).isAlgebraic
  obtain ⟨N_deg, hN_deg1, hdeg_N⟩ := exists_algDeg_le_of_iSup_le (diagTower_mono α) hdeg
  obtain ⟨_, _, ⟨N_ne, hN_ne⟩⟩ := lemma_Re_gt hε hb hα_ne hmono hgrow hsum_diag hphase
  obtain ⟨C_H, hC_H_pos, N_H, hN_H1, hheight⟩ :=
    absMulHeight₁_diagPartialProd_le hb hα_int hα_ne hsum_diag hprod_house
  set x : ℂ := doubleProd α b
  set C₁ : ℝ := 4 * absMulHeight₁ x * C_H
  have hC₁_pos : 0 < C₁ := by have := one_le_absMulHeight₁ x; positivity
  set K₁ : ℕ := Nat.ceil C₁
  have hC₁_le_pow : C₁ ≤ (2 : ℝ) ^ K₁ := by
    calc C₁ ≤ (K₁ : ℝ) := Nat.le_ceil C₁
      _ ≤ ((2 ^ K₁ : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := K₁)).le
      _ = (2 : ℝ) ^ K₁ := by push_cast; rfl
  set N₀ : ℕ := max (max N_deg N_ne) (max N_H (6 * K₁ + 10))
  have hN₀1 : 1 ≤ N₀ := hN_deg1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have hN_deg : N_deg ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_ne' : N_ne ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_H : N_H ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_K : 6 * K₁ + 10 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  set xN : ℂ := diagPartialProd α b N
  have hfin : FiniteDimensional ℚ (diagTower α N) := finiteDimensional_diagTower hα_alg N
  have hxN_mem : xN ∈ diagTower α N := by
    dsimp only [xN]
    rw [diagPartialProd_def]
    simpa [rowPartialSum_def] using prod_one_add_sum_div_mem_diagTower α b N
  obtain ⟨hx_alg, hsub_alg, hmin_deg⟩ :=
    isAlgebraic_sub_and_natDegree_minpoly_le hxN_mem (hdeg_N N hN_deg)
  rw [← diagAbsDeg_def, mul_comm] at hmin_deg
  have hxN_alg : IsAlgebraic ℚ xN :=
    IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨xN, hxN_mem⟩ : diagTower α N))
  have hsub_ne : x - xN ≠ 0 := sub_ne_zero.mpr (hN_ne N hN_ne').symm
  have hliouv : (2 * absMulHeight₁ (x - xN)) ^ (-((D * diagAbsDeg α N : ℕ) : ℝ)) ≤ ‖x - xN‖ := by
    have hbase1 : 1 ≤ 2 * absMulHeight₁ (x - xN) := by
      have := one_le_absMulHeight₁ (x - xN); linarith
    have hexp_le : -((D * diagAbsDeg α N : ℕ) : ℝ) ≤ -((minpoly ℚ (x - xN)).natDegree : ℝ) :=
      neg_le_neg (by exact_mod_cast hmin_deg)
    exact (Real.rpow_le_rpow_of_exponent_le hbase1 hexp_le).trans
      (norm_ge_two_mul_absMulHeight₁_rpow hsub_alg hsub_ne)
  have hpow2_le :
      C₁ * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) ≤
        (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) := by
    have hsum_R : ((∑ m ∈ Finset.Icc 1 N, (N - m + 2) : ℕ) : ℝ) =
        ((N : ℝ) ^ 2 + 3 * (N : ℝ)) / 2 := by
      have h2 : (2 : ℝ) * ((∑ m ∈ Finset.Icc 1 N, (N - m + 2) : ℕ) : ℝ) =
          (N : ℝ) * ((N : ℝ) + 3) := by exact_mod_cast two_mul_sum_antidiag_exp N
      linarith
    have hexp_le :
        (K₁ : ℝ) + ((∑ m ∈ Finset.Icc 1 N, (N - m + 2) : ℕ) : ℝ) ≤
          (2 / 3 : ℝ) * (N : ℝ) ^ 2 := by
      rw [hsum_R]
      have hNR : 6 * (K₁ : ℝ) + 10 ≤ (N : ℝ) := by exact_mod_cast hN_K
      have hK1_nn : (0 : ℝ) ≤ (K₁ : ℝ) := Nat.cast_nonneg K₁
      nlinarith
    calc C₁ * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2))
        ≤ (2 : ℝ) ^ K₁ * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) :=
          mul_le_mul_of_nonneg_right hC₁_le_pow (by positivity)
      _ = (2 : ℝ) ^ (K₁ + ∑ m ∈ Finset.Icc 1 N, (N - m + 2)) := (pow_add _ _ _).symm
      _ = (2 : ℝ) ^ ((K₁ : ℝ) + ((∑ m ∈ Finset.Icc 1 N, (N - m + 2) : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  set P_N : ℝ := ∏ n ∈ Finset.Icc 1 N,
    ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))
  have hP_N_nn : 0 ≤ P_N :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have h2H_le : 2 * absMulHeight₁ (x - xN) ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * P_N := by
    calc 2 * absMulHeight₁ (x - xN)
        ≤ 2 * (2 * absMulHeight₁ x * absMulHeight₁ xN) :=
          mul_le_mul_of_nonneg_left (absMulHeight₁_sub_le hx_alg hxN_alg) zero_le_two
      _ ≤ 2 * (2 * absMulHeight₁ x *
            (C_H * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2)) * P_N)) := by
          have := one_le_absMulHeight₁ x
          gcongr
          exact hheight N hN_H
      _ = (C₁ * (2 : ℝ) ^ (∑ m ∈ Finset.Icc 1 N, (N - m + 2))) * P_N := by
          dsimp only [C₁]; ring
      _ ≤ (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * P_N :=
          mul_le_mul_of_nonneg_right hpow2_le hP_N_nn
  have h2H_pos : 0 < 2 * absMulHeight₁ (x - xN) := by
    have := one_le_absMulHeight₁ (x - xN); positivity
  exact (Real.rpow_le_rpow_of_nonpos h2H_pos h2H_le
    (neg_nonpos.mpr (Nat.cast_nonneg (D * diagAbsDeg α N)))).trans hliouv

/-! ### Step 3: Upper bound on `‖doubleProd α b - diagPartialProd α b N‖` -/

private lemma norm_rowSum_sub_rowPartialSum_le {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    ‖rowSum α b m - rowPartialSum α b m K‖ ≤
      ∑' j : ℕ, ‖(b (K + 1 + j) m : ℂ) / α (K + 1 + j) m‖ := by
  have hrm := summable_row_norm_div hε hmono hgrow hsum_diag hm
  have hsplit := hrm.of_norm.sum_add_tsum_nat_add K
  have hsub : rowSum α b m - rowPartialSum α b m K =
      ∑' j : ℕ, (b (K + 1 + j) m : ℂ) / α (K + 1 + j) m := by
    rw [rowSum_def, rowPartialSum_def, sum_Icc_one_eq_sum_range, ← hsplit, add_sub_cancel_left]
    refine tsum_congr fun j ↦ ?_
    rw [show j + K + 1 = K + 1 + j by omega]
  rw [hsub]
  have hshift : Summable (fun j : ℕ ↦ ‖(b (K + 1 + j) m : ℂ) / α (K + 1 + j) m‖) := by
    have h := (summable_nat_add_iff K).mpr hrm
    exact h.congr fun j ↦ by rw [show j + K + 1 = K + 1 + j by omega]
  exact norm_tsum_le_tsum_norm hshift

private noncomputable def diagResidualFactor (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (N m : ℕ) : ℂ :=
  if m ≤ N then
    (rowSum α b m - rowPartialSum α b m (N - m + 1)) /
      (1 + rowPartialSum α b m (N - m + 1))
  else
    rowSum α b m

private lemma diagPartialProd_mul_tprod_residual {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ} {C₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hpart_lb : ∀ m K : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowPartialSum α b m K‖)
    (hrow_sum : Summable (fun k : ℕ ↦ ‖rowSum α b (k + 1)‖))
    (hmult_row : Multipliable (fun k : ℕ ↦ 1 + rowSum α b (k + 1))) (N : ℕ) :
    Summable (fun k : ℕ ↦ ‖diagResidualFactor α b N (k + 1)‖) ∧
      doubleProd α b =
        diagPartialProd α b N * ∏' k : ℕ, (1 + diagResidualFactor α b N (k + 1)) := by
  have hw_gt (k : ℕ) : diagResidualFactor α b N (k + N + 1) = rowSum α b (k + N + 1) := by
    dsimp only [diagResidualFactor]
    rw [ite_eq_right_iff.mpr (by omega)]
  have hw_sum : Summable (fun k : ℕ ↦ ‖diagResidualFactor α b N (k + 1)‖) := by
    rw [← summable_nat_add_iff N]
    have hshift : Summable (fun k : ℕ ↦ ‖rowSum α b (k + N + 1)‖) :=
      (summable_nat_add_iff N).mpr hrow_sum
    exact hshift.congr fun k ↦ by rw [hw_gt k]
  have hmult_w : Multipliable (fun k : ℕ ↦ 1 + diagResidualFactor α b N (k + 1)) :=
    Complex.multipliable_one_add_of_summable hw_sum.of_norm
  refine ⟨hw_sum, ?_⟩
  have hshift_row : Multipliable (fun k : ℕ ↦ 1 + rowSum α b (N + k + 1)) :=
    Complex.multipliable_one_add_of_summable <|
      (((summable_nat_add_iff N).mpr hrow_sum).congr fun k ↦ by
        rw [show k + N + 1 = N + k + 1 by omega]).of_norm
  have hshift_w : Multipliable (fun k : ℕ ↦ 1 + diagResidualFactor α b N (N + k + 1)) :=
    hshift_row.congr fun k ↦ by
      rw [show N + k + 1 = k + N + 1 by omega, hw_gt k]
  rw [doubleProd_def, ← prod_mul_tprod_nat_add hmult_row N hshift_row,
    ← prod_mul_tprod_nat_add hmult_w N hshift_w, ← mul_assoc]
  have htail_eq : (∏' k : ℕ, (1 + diagResidualFactor α b N (N + k + 1))) =
      ∏' k : ℕ, (1 + rowSum α b (N + k + 1)) :=
    tprod_congr fun k ↦ by rw [show N + k + 1 = k + N + 1 by omega, hw_gt k]
  rw [htail_eq]
  congr 1
  rw [diagPartialProd_def, prod_Icc_one_eq_prod_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
  have hne : 1 + rowPartialSum α b (k + 1) (N - (k + 1) + 1) ≠ 0 :=
    norm_pos_iff.mp (hC₀_pos.trans_le (hpart_lb (k + 1) _ (Nat.succ_pos k)))
  dsimp only [diagResidualFactor]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkN h)]
  field_simp [hne]
  ring

private lemma summable_prod_swap_lo {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2)) :
    Summable (fun p : ℕ × ℕ ↦ f p.2 p.1) :=
  hf.comp_injective Prod.swap_injective

private lemma tsum_diagResidualFactor_le {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ} {C₀ : ℝ} {N : ℕ}
    (hC₀_pos : 0 < C₀) (hC₀_lt : C₀ < 1)
    (hpart_lb : ∀ m K : ℕ, 1 ≤ m → C₀ ≤ ‖1 + rowPartialSum α b m K‖)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hw_sum : Summable (fun k : ℕ ↦ ‖diagResidualFactor α b N (k + 1)‖)) :
    (∑' k : ℕ, ‖diagResidualFactor α b N (k + 1)‖) ≤
      C₀⁻¹ * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
  have hswap : Summable (fun p : ℕ × ℕ ↦
      ‖(b (p.2 + 1) (p.1 + 1) : ℂ) / α (p.2 + 1) (p.1 + 1)‖) :=
    summable_prod_swap_lo (f := fun i j ↦ ‖(b (i + 1) (j + 1) : ℂ) / α (i + 1) (j + 1)‖)
      (summable_prod_norm_div hε hmono hgrow hsum_diag)
  rw [← hw_sum.sum_add_tsum_nat_add N, ← tsum_tail_row_norm_div_eq_tsum_diag hε hmono hgrow
    hsum_diag N, mul_add]
  refine add_le_add ?_ ?_
  · rw [← sum_Icc_one_eq_sum_range (fun m ↦ ‖diagResidualFactor α b N m‖) N, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    dsimp only [diagResidualFactor]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmN h), norm_div, div_eq_mul_inv, mul_comm]
    have hnum := norm_rowSum_sub_rowPartialSum_le hε hmono hgrow hsum_diag hm1 (N - m + 1)
    have hden : ‖1 + rowPartialSum α b m (N - m + 1)‖⁻¹ ≤ C₀⁻¹ :=
      inv_anti₀ hC₀_pos (hpart_lb m _ hm1)
    have hidx_eq : ∀ j : ℕ, N - m + 1 + 1 + j = N - m + 2 + j := fun j ↦ by omega
    simp_rw [hidx_eq] at hnum
    exact mul_le_mul hden hnum (norm_nonneg _) (inv_nonneg.mpr hC₀_pos.le)
  · have hsum_tail_rows : Summable (fun j : ℕ ↦
        ∑' r : ℕ, ‖(b (r + 1) (N + j + 1) : ℂ) / α (r + 1) (N + j + 1)‖) :=
      ((summable_nat_add_iff N).mpr hswap.prod).congr fun j ↦ by
        dsimp only
        rw [show j + N + 1 = N + j + 1 by omega]
    rw [← tsum_mul_left]
    refine ((summable_nat_add_iff N).mpr hw_sum).tsum_le_tsum (fun j ↦ ?_)
      (hsum_tail_rows.mul_left C₀⁻¹)
    have hw_gt : diagResidualFactor α b N (j + N + 1) = rowSum α b (N + j + 1) := by
      dsimp only [diagResidualFactor]
      rw [ite_eq_right_iff.mpr (by omega), show j + N + 1 = N + j + 1 by omega]
    rw [hw_gt, rowSum_def]
    have hle_row : ‖∑' r : ℕ, (b (r + 1) (N + j + 1) : ℂ) / α (r + 1) (N + j + 1)‖ ≤
        ∑' r : ℕ, ‖(b (r + 1) (N + j + 1) : ℂ) / α (r + 1) (N + j + 1)‖ :=
      norm_tsum_le_tsum_norm (summable_row_norm_div hε hmono hgrow hsum_diag (by omega))
    have h1_le_inv : 1 ≤ C₀⁻¹ := (one_le_inv₀ hC₀_pos).mpr hC₀_lt.le
    exact hle_row.trans (le_mul_of_one_le_left (tsum_nonneg fun _ ↦ norm_nonneg _) h1_le_inv)

private lemma norm_sub_diagPartialProd_le {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ‖doubleProd α b - diagPartialProd α b N‖ ≤
        C' * ∑' k : ℕ,
          ‖α (N + k + 1) 1‖ ^
            (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε)) := by
  obtain ⟨⟨C₀, hC₀_pos, hC₀_lt, _, hpart_lb⟩, _, _⟩ :=
    lemma_Re_gt hε hb hα_ne hmono hgrow hsum_diag hphase
  have hdiag_sum := summable_diag_norm_div hε hmono hgrow hsum_diag
  have hrow_sum := summable_norm_rowSum hε hmono hgrow hsum_diag
  have hmult_row := multipliable_one_add_rowSum hε hmono hgrow hsum_diag
  set S_total : ℝ := ∑' k : ℕ,
    ∑ j ∈ Finset.Icc 1 (k + 1), ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖
  set C' : ℝ := Real.exp S_total * Real.exp (C₀⁻¹ * S_total) * C₀⁻¹
  have hC'_pos : 0 < C' := by positivity
  obtain ⟨N_rpow, hN_rpow1, hN_rpow⟩ := tsum_rpow_lt_of_rpow_le hε hmono hgrow
  obtain ⟨n_s, hn_s1, hn_s⟩ := hsum_diag
  refine ⟨C', hC'_pos, max N_rpow n_s, hN_rpow1.trans (le_max_left _ _), fun N hN ↦ ?_⟩
  obtain ⟨hw_sum, hfact⟩ :=
    diagPartialProd_mul_tprod_residual hC₀_pos hpart_lb hrow_sum hmult_row N
  obtain ⟨_, _, hprod_bound⟩ := norm_one_sub_tprod_one_add_le hw_sum
  have htsum_w_le := tsum_diagResidualFactor_le hε hC₀_pos hC₀_lt hpart_lb hmono hgrow
    ⟨n_s, hn_s1, hn_s⟩ hw_sum
  let w : ℕ → ℂ := diagResidualFactor α b N
  have hdiag_tail_le_total :
      (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖) ≤ S_total := by
    have hsplit := hdiag_sum.sum_add_tsum_nat_add N
    have hfin_nn : 0 ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.Icc 1 (k + 1),
        ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hcongr : (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖) =
        ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (k + N + 1),
          ‖(b (k + N + 1 - j + 1) j : ℂ) / α (k + N + 1 - j + 1) j‖ :=
      tsum_congr fun k ↦ by rw [show N + k + 1 = k + N + 1 by omega]
    rw [hcongr]
    linarith [hsplit]
  have hsSup_le :
      sSup ((fun K : ℕ ↦ ∏ n ∈ Finset.Icc 1 (K - 1), ‖1 + w n‖) '' Ici 1) ≤
        Real.exp (C₀⁻¹ * S_total) := by
    refine csSup_le ⟨_, ⟨1, mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨K, _, rfl⟩
    dsimp only
    rw [prod_Icc_one_eq_prod_range (fun n ↦ ‖1 + w n‖)]
    calc ∏ k ∈ Finset.range (K - 1), ‖1 + w (k + 1)‖
        ≤ ∏ k ∈ Finset.range (K - 1), (1 + ‖w (k + 1)‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
            simpa using norm_add_le (1 : ℂ) (w (k + 1))
      _ ≤ Real.exp (∑ k ∈ Finset.range (K - 1), ‖w (k + 1)‖) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ norm_nonneg _
      _ ≤ Real.exp (∑' k : ℕ, ‖w (k + 1)‖) :=
          Real.exp_le_exp.mpr (hw_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
      _ ≤ Real.exp (C₀⁻¹ * S_total) :=
          Real.exp_le_exp.mpr (htsum_w_le.trans
            (mul_le_mul_of_nonneg_left hdiag_tail_le_total (inv_nonneg.mpr hC₀_pos.le)))
  have hxN_le : ‖diagPartialProd α b N‖ ≤ Real.exp S_total := by
    rw [diagPartialProd_def, norm_prod]
    calc ∏ m ∈ Finset.Icc 1 N, ‖1 + rowPartialSum α b m (N - m + 1)‖
        ≤ ∏ m ∈ Finset.Icc 1 N, (1 + ‖rowPartialSum α b m (N - m + 1)‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ by
            simpa using norm_add_le (1 : ℂ) (rowPartialSum α b m (N - m + 1))
      _ ≤ Real.exp (∑ m ∈ Finset.Icc 1 N, ‖rowPartialSum α b m (N - m + 1)‖) :=
          Real.prod_one_add_le_exp_sum _ fun _ ↦ norm_nonneg _
      _ ≤ Real.exp (∑ m ∈ Finset.Icc 1 N,
            ∑ n ∈ Finset.Icc 1 (N - m + 1), ‖(b n m : ℂ) / α n m‖) :=
          Real.exp_le_exp.mpr <| Finset.sum_le_sum fun m _ ↦ by
            rw [rowPartialSum_def]; exact norm_sum_le _ _
      _ = Real.exp (∑ k ∈ Finset.range N,
            ∑ j ∈ Finset.Icc 1 (k + 1),
              ‖(b (k + 1 - j + 1) j : ℂ) / α (k + 1 - j + 1) j‖) := by
          rw [sum_antidiag_Icc, sum_Icc_one_eq_sum_range]
      _ ≤ Real.exp S_total :=
          Real.exp_le_exp.mpr <| hdiag_sum.sum_le_tsum _ fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hdiag_tail_le_rpow :
      (∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖) ≤
      ∑' k : ℕ, ‖α (N + k + 1) 1‖ ^
        (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε)) := by
    have hdiag_shift : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.Icc 1 (N + k + 1),
        ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖) :=
      ((summable_nat_add_iff N).mpr hdiag_sum).congr fun k ↦ by
        rw [show k + N + 1 = N + k + 1 by omega]
    have hrpow_shift : Summable (fun k : ℕ ↦
        ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε))) :=
      (hN_rpow (N + 1) (by have := (le_max_left N_rpow n_s).trans hN; omega)).1.congr fun k ↦ by
        rw [show N + 1 + k = N + k + 1 by omega]
    refine hdiag_shift.tsum_le_tsum (fun k ↦ ?_) hrpow_shift
    exact hn_s (N + k + 1) (by have := (le_max_right N_rpow n_s).trans hN; omega)
  have hsub_norm : ‖doubleProd α b - diagPartialProd α b N‖ =
      ‖diagPartialProd α b N‖ * ‖1 - ∏' k : ℕ, (1 + w (k + 1))‖ := by
    dsimp only [w]
    rw [norm_sub_rev, hfact, show diagPartialProd α b N -
      diagPartialProd α b N * ∏' k : ℕ, (1 + diagResidualFactor α b N (k + 1)) =
      diagPartialProd α b N * (1 - ∏' k : ℕ, (1 + diagResidualFactor α b N (k + 1))) by ring,
      norm_mul]
  rw [hsub_norm]
  calc ‖diagPartialProd α b N‖ * ‖1 - ∏' k : ℕ, (1 + w (k + 1))‖
      ≤ Real.exp S_total * (Real.exp (C₀⁻¹ * S_total) * ∑' k : ℕ, ‖w (k + 1)‖) := by
        refine mul_le_mul hxN_le ?_ (norm_nonneg _) (Real.exp_pos _).le
        exact hprod_bound.trans
          (mul_le_mul_of_nonneg_right hsSup_le (tsum_nonneg fun _ ↦ norm_nonneg _))
    _ ≤ Real.exp S_total * (Real.exp (C₀⁻¹ * S_total) *
          (C₀⁻¹ * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
            ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖)) := by
        dsimp only [w]; gcongr
    _ = C' * ∑' k : ℕ, ∑ j ∈ Finset.Icc 1 (N + k + 1),
          ‖(b (N + k + 1 - j + 1) j : ℂ) / α (N + k + 1 - j + 1) j‖ := by
        dsimp only [C']; ring
    _ ≤ C' * ∑' k : ℕ, ‖α (N + k + 1) 1‖ ^
          (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε)) :=
        mul_le_mul_of_nonneg_left hdiag_tail_le_rpow hC'_pos.le

/-! ### Step 4: Main lower bound divergence (`lem:lower bound 2`) -/

/-- **Lemma 18 (`lem:lower bound 2`)**: Under the standing hypotheses of Theorem 2 (without the
final root-divergence assumption) together with any of the four phase conditions
`PhaseCondition α b`, if `doubleProd α b` has degree at most `D` over `⨆ n, diagTower α n`,
then `thm2Z D (diagAbsDeg α) ε α` diverges to `+∞`. -/
theorem lemma_lower_bound_2 {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b)
    (hdeg : algDeg (⨆ n, diagTower α n) (doubleProd α b) ≤ D) :
    Filter.Tendsto (thm2Z D (diagAbsDeg α) ε α) Filter.atTop Filter.atTop := by
  have hα_alg : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m) := fun n m hn hm ↦
    ((hα_int n m hn hm).tower_top (A := ℚ)).isAlgebraic
  obtain ⟨N_lo, _, hlower⟩ :=
    norm_sub_diagPartialProd_ge hε hb hα_int hα_ne hmono hgrow hsum_diag hprod_house hphase hdeg
  obtain ⟨C', hC'_pos, N_hi, _, hupper⟩ :=
    norm_sub_diagPartialProd_le hε hb hα_ne hmono hgrow hsum_diag hphase
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const hC'_pos)
  refine eventually_atTop.mpr ⟨max (max N_lo N_hi) 3, fun N hN ↦ ?_⟩
  have hN_lo : N_lo ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_hi : N_hi ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hcomb := (hlower N hN_lo).trans (hupper N hN_hi)
  set P : ℝ := ∏ n ∈ Finset.Icc 1 N,
    ‖α n 1‖ ^ ((n : ℝ) + ((n : ℝ) + 2) / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε))
  have hP_pos : 0 < P := Finset.prod_pos fun n hn ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (hα_ne n 1 (Finset.mem_Icc.mp hn).1 le_rfl)) _
  set A : ℝ := (2 : ℝ) ^ ((2 / 3 : ℝ) * (N : ℝ) ^ 2) * P
  set B : ℝ := (2 : ℝ) ^ ((N : ℝ) ^ 2) * P
  set E : ℕ := D * diagAbsDeg α N
  set T : ℝ := ∑' k : ℕ,
    ‖α (N + k + 1) 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α (N + k + 1) 1‖)) ^ (3 + ε))
  have hA_pos : 0 < A := by positivity
  have hE1 : 1 ≤ E := Nat.mul_pos hD (one_le_diagAbsDeg hα_alg N)
  have hT_ge : (A ^ E)⁻¹ / C' ≤ T := by
    rw [Real.rpow_neg hA_pos.le, Real.rpow_natCast] at hcomb
    exact (div_le_iff₀' hC'_pos).mpr hcomb
  have hBA : B / A = (2 : ℝ) ^ ((1 / 3 : ℝ) * (N : ℝ) ^ 2) := by
    dsimp only [A, B]
    rw [mul_div_mul_right _ _ hP_pos.ne', ← Real.rpow_sub zero_lt_two]
    congr 1; ring
  have hpow_ge : (2 : ℝ) ^ N ≤ (B / A) ^ E := by
    rw [hBA, ← Real.rpow_natCast _ E, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 N]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hNR3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hER1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE1
    have hN_le_sq : (N : ℝ) ≤ (1 / 3 : ℝ) * (N : ℝ) ^ 2 := by nlinarith
    calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((1 / 3 : ℝ) * (N : ℝ) ^ 2) * (E : ℝ) :=
        mul_le_mul hN_le_sq hER1 zero_le_one (by positivity)
  rw [thm2Z_def]
  calc (2 : ℝ) ^ N / C'
      ≤ (B / A) ^ E / C' := div_le_div_of_nonneg_right hpow_ge hC'_pos.le
    _ = B ^ E * ((A ^ E)⁻¹ / C') := by rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ B ^ E * T := mul_le_mul_of_nonneg_left hT_ge (by positivity)

end Papers.arxiv_2502_03154
