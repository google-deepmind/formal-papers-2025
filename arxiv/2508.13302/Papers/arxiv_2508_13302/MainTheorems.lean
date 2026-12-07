module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chee-Khian Sim, "A First Order Algorithm on
   an Optimization Problem with Improved Convergence when Problem is Convex", arXiv:2508.13302,
   https://arxiv.org/abs/2508.13302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13302.Convergence

import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Iteration Complexity and Convex Asymptotic Convergence Rates of Algorithm mFISTA

Formalizes the iteration-complexity bounds of Theorem 4.2 (line 731:
`\mathcal{O}(\epsilon^{-2})` in general and `\mathcal{O}(\epsilon^{-2/3})` when `f` is convex on
`\Omega`) and Subsection 4.1 Theorem 4.4 (line 819: asymptotic `o(n^{-3/2})` and
`o(\epsilon^{-2/3})` rates when `f` is convex on `\Omega`) from Chee-Khian Sim, *A First Order
Algorithm on an Optimization Problem with Improved Convergence when Problem is Convex*
(`arXiv:2508.13302`, Section 4).

## Main declarations

* `Papers.arxiv_2508_13302.firstApproxIter_spec`: attainment specification of `firstApproxIter`.
* `Papers.arxiv_2508_13302.nonconvex_iteration_complexity`,
  `Papers.arxiv_2508_13302.nonconvex_iteration_complexity_all_pos`: Theorem 4.2
  `\mathcal{O}(\epsilon^{-2})` iteration complexity in the general nonconvex setting.
* `Papers.arxiv_2508_13302.convex_iteration_complexity`,
  `Papers.arxiv_2508_13302.convex_iteration_complexity_all_pos`: Theorem 4.2
  `\mathcal{O}(\epsilon^{-2/3})` iteration complexity when `f` is convex on `\Omega`.
* `Papers.arxiv_2508_13302.convex_asymptotic_grad_norm_rate`,
  `Papers.arxiv_2508_13302.convex_asymptotic_iteration_complexity`: Theorem 4.4 (line 819)
  asymptotic `o(n^{-3/2})` and `o(\epsilon^{-2/3})` rates when `f` is convex on `\Omega`.

## Source correspondence

Read against `NonconvexFISTA_Ver6.tex`:

* Theorem 4.2 (line 731): `nonconvex_iteration_complexity`,
  `nonconvex_iteration_complexity_all_pos`, `convex_iteration_complexity`,
  `convex_iteration_complexity_all_pos`.
* Theorem 4.4 (line 819), Eq. (31)–(32) (lines 790–817):
  `convex_asymptotic_grad_norm_rate`, `convex_asymptotic_iteration_complexity`.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

/-- Whenever at least one iterate `k ≥ 1` is an `ε`-approximate solution, `firstApproxIter` is
at least `1` and attains `IsApproxSolution`. -/
theorem firstApproxIter_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {h : H → EReal} {ε : ℝ} {y v : ℕ → H}
    (hex : ∃ k : ℕ, 1 ≤ k ∧ IsApproxSolution f h ε (y k) (v k)) :
    1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) :=
  Nat.sInf_mem (show {k : ℕ | 1 ≤ k ∧ IsApproxSolution f h ε (y k) (v k)}.Nonempty from hex)

section ComplexityHelpers

private lemma firstApproxIter_le_of_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hvk : ‖v k‖ ≤ ε) :
    firstApproxIter f h ε y v ≤ k := by
  refine Nat.sInf_le ⟨hk, ?_⟩
  rw [isApproxSolution_iff]
  exact ⟨hs.y_mem_dom hy₀ k, hs.v_sub_grad_mem_subdifferential hp hy₀ hk, hvk⟩

private lemma rpow_neg_three_half_le_of_ge {ε : ℝ} (hε : 0 < ε) {K n : ℝ}
    (hK : 0 < K) (hn : (K / ε) ^ ((2 : ℝ) / 3) ≤ n) :
    K * n ^ (-(3 : ℝ) / 2) ≤ ε := by
  have hbase : 0 < K / ε := div_pos hK hε
  have hpow : n ^ (-(3 : ℝ) / 2) ≤ ((K / ε) ^ ((2 : ℝ) / 3)) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase _) hn (by norm_num)
  have hcancel : ((K / ε) ^ ((2 : ℝ) / 3)) ^ (-(3 : ℝ) / 2) = ε / K := by
    rw [← Real.rpow_mul hbase.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  rw [hcancel] at hpow
  calc K * n ^ (-(3 : ℝ) / 2) ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = ε := by field_simp

private lemma rpow_neg_half_le_of_ge {ε : ℝ} (hε : 0 < ε) {K n : ℝ}
    (hK : 0 < K) (hn : (K / ε) ^ (2 : ℝ) ≤ n) :
    K * n ^ (-(1 : ℝ) / 2) ≤ ε := by
  have hbase : 0 < K / ε := div_pos hK hε
  have hpow : n ^ (-(1 : ℝ) / 2) ≤ ((K / ε) ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase _) hn (by norm_num)
  have hcancel : ((K / ε) ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) = ε / K := by
    rw [← Real.rpow_mul hbase.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  rw [hcancel] at hpow
  calc K * n ^ (-(1 : ℝ) / 2) ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = ε := by field_simp

private lemma sum_Icc_succ_sq_ge_cube (n : ℕ) :
    (n : ℝ) ^ 3 ≤ ∑ k ∈ Finset.Icc (n + 1) (2 * n), (k : ℝ) ^ 2 := by
  have hle : ∑ _k ∈ Finset.Icc (n + 1) (2 * n), (n : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc (n + 1) (2 * n), (k : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (by have := (Finset.mem_Icc.1 hk).1; omega)
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
  have hcard : 2 * n + 1 - (n + 1) = n := by omega
  rw [hcard] at hle
  linarith [show (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 by ring]

private lemma sum_Icc_sub_succ_eq (g : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc (m + 1) (2 * m), (g (k - 1) - g k) = g m - g (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hset : Finset.Icc 2 2 = {2} := Finset.Icc_self 2
    rw [hset, Finset.sum_singleton]
  | succ r hr ih =>
    have h2r2 : Finset.Icc (r + 1) (2 * r + 2) =
        insert (2 * r + 2) (insert (2 * r + 1) (Finset.Icc (r + 1) (2 * r))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2r2' : Finset.Icc (r + 1) (2 * r + 2) =
        insert (r + 1) (Finset.Icc (r + 1 + 1) (2 * r + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (2 * r + 2) ∉ insert (2 * r + 1) (Finset.Icc (r + 1) (2 * r)))
    have hs2 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (2 * r + 1) ∉ Finset.Icc (r + 1) (2 * r))
    have hs3 := Finset.sum_insert (f := fun k ↦ g (k - 1) - g k)
      (by simp : (r + 1) ∉ Finset.Icc (r + 1 + 1) (2 * r + 2))
    rw [← h2r2] at hs1; rw [hs2] at hs1; rw [← h2r2'] at hs3
    have h2eq : 2 * (r + 1) = 2 * r + 2 := by omega
    have hn1 : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    have hn2 : 2 * r + 2 - 2 = 2 * r := by omega
    have hn3 : 2 * r + 1 - 1 = 2 * r := by omega
    have hn4 : r + 1 - 1 = r := by omega
    rw [hn1] at hs1
    rw [hn3] at hs1
    rw [hn4] at hs3
    rw [h2eq]
    linarith [ih]

private lemma little_o_rpow_complexity_of_min_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {p q : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq : p * q = 1)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p *
      sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))) atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ε ^ q * (firstApproxIter f h ε y v : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  have hη2p : 0 < (η / 2) ^ p := Real.rpow_pos_of_pos hη2 p
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hrate) ((η / 2) ^ p) hη2p
  set N := max 2 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  set δ := min ((η / 2) ^ p) (((η / 2) / (N : ℝ)) ^ p)
  have hδ : 0 < δ := lt_min hη2p (Real.rpow_pos_of_pos (by positivity) p)
  refine ⟨δ, hδ, fun ε hε_mem hε_dist ↦ ?_⟩
  have hε : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hε_dist
  have hε_lt1 : ε < (η / 2) ^ p := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hε_lt2 : ε < ((η / 2) / (N : ℝ)) ^ p := lt_of_lt_of_le hε_dist (min_le_right _ _)
  set M_real := (η / 2) * ε ^ (-q)
  have hM_pos : 0 < M_real := mul_pos hη2 (Real.rpow_pos_of_pos hε (-q))
  have hN_lt_M : (N : ℝ) < M_real := by
    have h1 : ε ^ q < (((η / 2) / (N : ℝ)) ^ p) ^ q :=
      Real.rpow_lt_rpow hε.le hε_lt2 hq_pos
    rw [← Real.rpow_mul (by positivity), hpq, Real.rpow_one] at h1
    have h2 : (N : ℝ) < (η / 2) / ε ^ q := by
      rw [lt_div_iff₀ (Real.rpow_pos_of_pos hε q)]
      have h1' := (lt_div_iff₀ hN_pos).1 h1
      linarith
    simpa [M_real, div_eq_mul_inv, Real.rpow_neg hε.le] using h2
  set n := ⌈M_real⌉₊
  have hM_le_n : M_real ≤ (n : ℝ) := Nat.le_ceil M_real
  have hn_lt_M1 : (n : ℝ) < M_real + 1 := Nat.ceil_lt_add_one hM_pos.le
  have hN_le_n : N ≤ n := by
    rw [← @Nat.cast_le ℝ]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hN₀_le_n : N₀ ≤ n := (le_max_right 2 N₀).trans hN_le_n
  have hspec := hN₀ n hN₀_le_n
  rw [Real.dist_eq, sub_zero] at hspec
  have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)).Nonempty :=
    ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
  have hbdd : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
    ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
  have hsInf_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
    le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by positivity) hsInf_nonneg)] at hspec
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc 1 n)
    (fun k ↦ ‖v k‖) (Finset.nonempty_Icc.2 (by omega : 1 ≤ n))
  have hk0_1 : 1 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
  have hk0_n : k0 ≤ n := (Finset.mem_Icc.1 hk0_mem).2
  have hvk0_eq : ‖v k0‖ = sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) := by
    apply le_antisymm
    · refine le_csInf hset_ne ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hk0_min k hk
    · exact csInf_le hbdd ⟨k0, hk0_mem, rfl⟩
  rw [← hvk0_eq] at hspec
  have hvk0_le_eps : ‖v k0‖ ≤ ε := by
    have h1 : ‖v k0‖ ≤ ((η / 2) / (n : ℝ)) ^ p := by
      rw [Real.div_rpow hη2.le hn_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos p)]
      nlinarith [hspec.le]
    have h2 : (η / 2) / (n : ℝ) ≤ ε ^ q := by
      rw [div_le_iff₀ hn_pos]
      have hM_eq : M_real * ε ^ q = η / 2 := by
        dsimp [M_real]
        rw [mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one]
      nlinarith [Real.rpow_pos_of_pos hε q]
    have h3 : ((η / 2) / (n : ℝ)) ^ p ≤ (ε ^ q) ^ p :=
      Real.rpow_le_rpow (by positivity) h2 hp_pos.le
    rw [← Real.rpow_mul hε.le, mul_comm q p, hpq, Real.rpow_one] at h3
    exact h1.trans h3
  have hfirst : (firstApproxIter f h ε y v : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.2 ((firstApproxIter_le_of_exists hs hp hy₀ hk0_1 hvk0_le_eps).trans hk0_n)
  have heps_q_lt : ε ^ q < η / 2 := by
    have h1 : ε ^ q < ((η / 2) ^ p) ^ q := Real.rpow_lt_rpow hε.le hε_lt1 hq_pos
    rwa [← Real.rpow_mul hη2.le, hpq, Real.rpow_one] at h1
  have hprod_lt : ε ^ q * (firstApproxIter f h ε y v : ℝ) < η := by
    have h1 : ε ^ q * (firstApproxIter f h ε y v : ℝ) ≤ ε ^ q * (M_real + 1) :=
      mul_le_mul_of_nonneg_left (hfirst.trans hn_lt_M1.le) (Real.rpow_pos_of_pos hε q).le
    have h2 : ε ^ q * M_real = η / 2 := by
      dsimp [M_real]
      rw [mul_left_comm, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [mul_add, mul_one, h2] at h1
    linarith
  have hprod_nonneg : 0 ≤ ε ^ q * (firstApproxIter f h ε y v : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nonneg]
  exact hprod_lt

end ComplexityHelpers

section NonAsymptoticComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 4.2 (Nonconvex global iteration bound)**: For every `ε > 0`, Algorithm mFISTA
outputs an `ε`-approximate solution in at most `M * ε ^ (-2 : ℝ) + 3` iterations. -/
theorem nonconvex_iteration_complexity_all_pos {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    ∃ M > 0, ∀ ε > 0,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-2 : ℝ) + 3 := by
  set B := (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
      2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 +
      8 * C ^ 2 * (lowerCurvatureModulus f Ω + L)
  set K := 48 * Real.sqrt (3 * L * B) + 1
  have hL := hp.lip_nonneg
  have hm := lowerCurvatureModulus_nonneg f Ω
  have hC := hp.bound_pos
  have hgap0 : 0 ≤ TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar :=
    sub_nonneg.2 (hmin y₀ hy₀)
  have hB : 0 ≤ B := by positivity
  have hK : 0 < K := by positivity
  refine ⟨K ^ (2 : ℝ), by positivity, fun ε hε ↦ ?_⟩
  set N := max 2 ⌈(K / ε) ^ (2 : ℝ)⌉₊
  have hN2 : 2 ≤ N := le_max_left _ _
  obtain ⟨k, hk_mem, hvk⟩ := nonconvex_grad_norm_rate hs hp hy₀ hyStar hmin hN2
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk_mem).1
  have hkN : k ≤ N := (Finset.mem_Icc.1 hk_mem).2
  have hN_ge : (K / ε) ^ (2 : ℝ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hvk_eps : ‖v k‖ ≤ ε := by
    have hcoeff : 48 * Real.sqrt (3 * L * B) ≤ K := by dsimp [K]; linarith
    have h1 : 48 * Real.sqrt (3 * L * B) * ((N : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        K * ((N : ℝ) ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    exact (hvk.trans h1).trans (rpow_neg_half_le_of_ge hε hK hN_ge)
  have hsol_k : IsApproxSolution f h ε (y k) (v k) := by
    rw [isApproxSolution_iff]
    exact ⟨hs.y_mem_dom hy₀ k, hs.v_sub_grad_mem_subdifferential hp hy₀ hk1, hvk_eps⟩
  have hatt := firstApproxIter_spec ⟨k, hk1, hsol_k⟩
  have hfirst : (firstApproxIter f h ε y v : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.2 ((firstApproxIter_le_of_exists hs hp hy₀ hk1 hvk_eps).trans hkN)
  have hN_le : (N : ℝ) ≤ 2 + ((K / ε) ^ (2 : ℝ) + 1) := by
    have hceil : (⌈(K / ε) ^ (2 : ℝ)⌉₊ : ℝ) ≤ (K / ε) ^ (2 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (N : ℝ) = max (2 : ℝ) (⌈(K / ε) ^ (2 : ℝ)⌉₊ : ℝ) := by
      simp [N, Nat.cast_max]
    rw [hmax]
    exact max_le (by linarith [show (0 : ℝ) ≤ (K / ε) ^ (2 : ℝ) by positivity]) (by linarith)
  have hdiv_pow : (K / ε) ^ (2 : ℝ) = K ^ (2 : ℝ) * ε ^ (-2 : ℝ) := by
    rw [Real.div_rpow hK.le hε.le, div_eq_mul_inv, ← Real.rpow_neg hε.le]
  exact ⟨hatt.1, hatt.2, by linarith⟩

/-- **Theorem 4.2 (Nonconvex `O(ε^{-2})` complexity)**: For any tolerance `ε ∈ (0, 1)`,
Algorithm mFISTA outputs an `ε`-approximate solution to the smooth composite optimization problem
in at most `M * ε ^ (-2 : ℝ)` iterations. -/
theorem nonconvex_iteration_complexity {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-2 : ℝ) := by
  obtain ⟨M₀, hM₀, hbound⟩ := nonconvex_iteration_complexity_all_pos hs hp hy₀ hyStar hmin
  refine ⟨M₀ + 3, by positivity, fun ε hε ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  have h3_le : (3 : ℝ) ≤ 3 * ε ^ (-2 : ℝ) := by linarith
  obtain ⟨hge1, hsol, hb⟩ := hbound ε hε.1
  refine ⟨hge1, hsol, ?_⟩
  calc (firstApproxIter f h ε y v : ℝ) ≤ M₀ * ε ^ (-2 : ℝ) + 3 := hb
    _ ≤ M₀ * ε ^ (-2 : ℝ) + 3 * ε ^ (-2 : ℝ) := by linarith
    _ = (M₀ + 3) * ε ^ (-2 : ℝ) := by ring

/-- **Theorem 4.2 (Convex global iteration bound)**: When `f` is convex on `Ω`, for every `ε > 0`,
Algorithm mFISTA outputs an `ε`-approximate solution in at most `M * ε ^ (-(2 : ℝ) / 3) + 3`
iterations. -/
theorem convex_iteration_complexity_all_pos {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    ∃ M > 0, ∀ ε > 0,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-(2 : ℝ) / 3) + 3 := by
  set B := (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
      2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2
  set K := 20 * Real.sqrt (6 * L * B) + 1
  have hL := hp.lip_nonneg
  have hgap0 : 0 ≤ TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar :=
    sub_nonneg.2 (hmin y₀ hy₀)
  have hB : 0 ≤ B := by positivity
  have hK : 0 < K := by positivity
  refine ⟨K ^ ((2 : ℝ) / 3), by positivity, fun ε hε ↦ ?_⟩
  set N := max 2 ⌈(K / ε) ^ ((2 : ℝ) / 3)⌉₊
  have hN2 : 2 ≤ N := le_max_left _ _
  obtain ⟨k, hk_mem, hvk⟩ := convex_grad_norm_rate hs hp hy₀ hconv hyStar hmin hN2
  have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk_mem).1
  have hkN : k ≤ N := (Finset.mem_Icc.1 hk_mem).2
  have hN_ge : (K / ε) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hvk_eps : ‖v k‖ ≤ ε := by
    have hcoeff : 20 * Real.sqrt (6 * L * B) ≤ K := by dsimp [K]; linarith
    have h1 : 20 * Real.sqrt (6 * L * B) * ((N : ℝ) ^ (-(3 : ℝ) / 2)) ≤
        K * ((N : ℝ) ^ (-(3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    exact (hvk.trans h1).trans (rpow_neg_three_half_le_of_ge hε hK hN_ge)
  have hsol_k : IsApproxSolution f h ε (y k) (v k) := by
    rw [isApproxSolution_iff]
    exact ⟨hs.y_mem_dom hy₀ k, hs.v_sub_grad_mem_subdifferential hp hy₀ hk1, hvk_eps⟩
  have hatt := firstApproxIter_spec ⟨k, hk1, hsol_k⟩
  have hfirst : (firstApproxIter f h ε y v : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.2 ((firstApproxIter_le_of_exists hs hp hy₀ hk1 hvk_eps).trans hkN)
  have hN_le : (N : ℝ) ≤ 2 + ((K / ε) ^ ((2 : ℝ) / 3) + 1) := by
    have hceil : (⌈(K / ε) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) ≤ (K / ε) ^ ((2 : ℝ) / 3) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (N : ℝ) = max (2 : ℝ) (⌈(K / ε) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) := by
      simp [N, Nat.cast_max]
    rw [hmax]
    exact max_le (by linarith [show (0 : ℝ) ≤ (K / ε) ^ ((2 : ℝ) / 3) by positivity]) (by linarith)
  have hdiv_pow : (K / ε) ^ ((2 : ℝ) / 3) = K ^ ((2 : ℝ) / 3) * ε ^ (-(2 : ℝ) / 3) := by
    rw [Real.div_rpow hK.le hε.le, div_eq_mul_inv, ← Real.rpow_neg hε.le]
    ring_nf
  exact ⟨hatt.1, hatt.2, by linarith⟩

/-- **Theorem 4.2 (Convex `O(ε^{-2/3})` complexity)**: When `f` is convex on `Ω`, for any
tolerance `ε ∈ (0, 1)`, Algorithm mFISTA outputs an `ε`-approximate solution to the smooth
composite optimization problem in at most `M * ε ^ (-(2 : ℝ) / 3)` iterations. -/
theorem convex_iteration_complexity {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-(2 : ℝ) / 3) := by
  obtain ⟨M₀, hM₀, hbound⟩ := convex_iteration_complexity_all_pos hs hp hy₀ hconv hyStar hmin
  refine ⟨M₀ + 3, by positivity, fun ε hε ↦ ?_⟩
  have h1_le : (1 : ℝ) ≤ ε ^ (-(2 : ℝ) / 3) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  have h3_le : (3 : ℝ) ≤ 3 * ε ^ (-(2 : ℝ) / 3) := by linarith
  obtain ⟨hge1, hsol, hb⟩ := hbound ε hε.1
  refine ⟨hge1, hsol, ?_⟩
  calc (firstApproxIter f h ε y v : ℝ) ≤ M₀ * ε ^ (-(2 : ℝ) / 3) + 3 := hb
    _ ≤ M₀ * ε ^ (-(2 : ℝ) / 3) + 3 * ε ^ (-(2 : ℝ) / 3) := by linarith
    _ = (M₀ + 3) * ε ^ (-(2 : ℝ) / 3) := by ring

end NonAsymptoticComplexity

section AsymptoticRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Subsection 4.1, Theorem 4.4 (Asymptotic `o(n^{-3/2})` rate in the convex case)**:
When `f` is convex on `Ω`, `n^{3/2} * min_{1 ≤ k ≤ n} ‖v k‖ → 0` as `n → ∞`. -/
theorem convex_asymptotic_grad_norm_rate {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) *
      sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))) atTop (𝓝 0) := by
  have hL := hp.lip_nonneg
  have hm0 : lowerCurvatureModulus f Ω = 0 :=
    (lowerCurvatureModulus_eq_zero_iff_convexOn hp.2.1 hp.2.2.1 hp.lip_nonneg
      hp.2.2.2.2.1).2 hconv
  have hLk_zero : ∀ k : ℕ, 1 ≤ k → Lseq k = 0 := fun k hk ↦
    hs.Lseq_eq_zero_of_convexOn hp hy₀ hconv hk
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ ((3 : ℝ) / 2) * sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hv1 := hs.norm_v_le hp hy₀ le_rfl
      rw [hLk_zero 1 le_rfl] at hv1
      simp only [mul_zero, zero_mul, add_zero] at hv1
      have hv0 : ‖v 1‖ = 0 := le_antisymm hv1 (norm_nonneg _)
      have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)).Nonempty :=
        ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, rfl⟩
      have hbdd : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
        ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
      have hs0 : sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) = 0 := by
        apply le_antisymm
        · exact (csInf_le hbdd ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, rfl⟩).trans hv0.le
        · exact le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
      rw [hs0, mul_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · set E : ℕ → ℝ := fun k ↦
      TauCeti.nesterovWeight (k - 1) ^ 2 *
        (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStar) +
      2 * L * ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2
    have hE_nonneg : ∀ k : ℕ, 0 ≤ E k := fun k ↦ by
      have hgap := sub_nonneg.2 (hmin (y k) (hs.y_mem_dom hy₀ k))
      dsimp [E]; positivity
    have hE_step : ∀ k : ℕ, 2 ≤ k →
        E k + L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤ E (k - 1) := by
      intro k hk
      have hkey := key_inequality hs hp hy₀ hk hyStar
      rw [hm0, hLk_zero k (by omega)] at hkey
      simp only [zero_sub, neg_zero, zero_div, zero_mul, add_zero] at hkey
      dsimp [E]
      have hk12 : k - 1 - 1 = k - 2 := by omega
      rw [hk12]
      linarith
    have hE_anti : Antitone (fun i : ℕ ↦ E (i + 1)) := by
      refine antitone_nat_of_succ_le fun i ↦ ?_
      have hstep := hE_step (i + 2) (by omega)
      simp only [show i + 2 - 1 = i + 1 by omega] at hstep
      have hpos : 0 ≤ L * TauCeti.nesterovWeight (i + 1) ^ 2 * ‖y (i + 2) - x (i + 2)‖ ^ 2 := by
        positivity
      linarith
    have hE_bdd : BddBelow (range (fun i : ℕ ↦ E (i + 1))) :=
      ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ hE_nonneg (i + 1)⟩
    have hE_lim_shift : Tendsto (fun i : ℕ ↦ E (i + 1)) atTop (𝓝 (⨅ i : ℕ, E (i + 1))) :=
      tendsto_atTop_ciInf hE_anti hE_bdd
    have hE_lim : Tendsto E atTop (𝓝 (⨅ i : ℕ, E (i + 1))) := by
      rwa [← tendsto_add_atTop_iff_nat 1]
    have hE_diff_lim : Tendsto (fun m : ℕ ↦ E m - E (2 * m)) atTop (𝓝 0) := by
      have h2m : Tendsto (fun m : ℕ ↦ E (2 * m)) atTop (𝓝 (⨅ i : ℕ, E (i + 1))) :=
        hE_lim.comp (tendsto_atTop_mono (fun m ↦ by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
      simpa using hE_lim.sub h2m
    have hhalf_lim : Tendsto (fun m : ℕ ↦
        ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
        (h := fun m : ℕ ↦ 20 * Real.sqrt (8 * L * (E m - E (2 * m)))) ?_ ?_ ?_
      · have hmul : Tendsto (fun m : ℕ ↦ 8 * L * (E m - E (2 * m))) atTop (𝓝 0) := by
          simpa using hE_diff_lim.const_mul (8 * L)
        simpa using (hmul.sqrt).const_mul 20
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
          ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
        have hs_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
          le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
        exact mul_nonneg (by positivity) hs_nonneg
      · filter_upwards [eventually_ge_atTop 1] with m hm
        have hsum_step : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
            L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤ E m - E (2 * m) := by
          have h1 : ∑ k ∈ Finset.Icc (m + 1) (2 * m),
              L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
              ∑ k ∈ Finset.Icc (m + 1) (2 * m), (E (k - 1) - E k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
            linarith [hE_step k hk2]
          exact h1.trans_eq (sum_Icc_sub_succ_eq E hm)
        have hne_Ioc : (Finset.Icc (m + 1) (2 * m)).Nonempty :=
          Finset.nonempty_Icc.2 (by omega)
        obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc (m + 1) (2 * m))
          (fun k ↦ ‖y k - x k‖ ^ 2) hne_Ioc
        have hk0_ge : m + 1 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
        have hk0_le : k0 ≤ 2 * m := (Finset.mem_Icc.1 hk0_mem).2
        have hlow : (L / 16) * ((m : ℝ) ^ 3 * ‖y k0 - x k0‖ ^ 2) ≤ E m - E (2 * m) := by
          have hterm : ∀ k ∈ Finset.Icc (m + 1) (2 * m),
              (L / 16) * (‖y k0 - x k0‖ ^ 2 * (k : ℝ) ^ 2) ≤
                L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
            intro k hk
            have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
            have ha_ge : (k : ℝ) / 4 ≤ TauCeti.nesterovWeight (k - 1) := by
              have h := nesterovWeight_ge_quarter_add_one (k - 1)
              have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                rw [Nat.cast_sub hk1, Nat.cast_one]; ring
              linarith
            have ha_sq : (1 / 16 : ℝ) * (k : ℝ) ^ 2 ≤ TauCeti.nesterovWeight (k - 1) ^ 2 := by
              have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              nlinarith
            have h1 : (L / 16) * (‖y k0 - x k0‖ ^ 2 * (k : ℝ) ^ 2) ≤
                (L / 16) * (‖y k - x k‖ ^ 2 * (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hk0_min k hk) (sq_nonneg _)) (by positivity)
            have h2 : (L / 16) * (‖y k - x k‖ ^ 2 * (k : ℝ) ^ 2) ≤
                L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
              have hm2 :=
                mul_le_mul_of_nonneg_left ha_sq (show 0 ≤ L * ‖y k - x k‖ ^ 2 by positivity)
              linarith [show (L / 16) * (‖y k - x k‖ ^ 2 * (k : ℝ) ^ 2) =
                (L * ‖y k - x k‖ ^ 2) * ((1 / 16 : ℝ) * (k : ℝ) ^ 2) by ring,
                show L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 =
                (L * ‖y k - x k‖ ^ 2) * TauCeti.nesterovWeight (k - 1) ^ 2 by ring]
            exact h1.trans h2
          have hsum1 := Finset.sum_le_sum hterm
          rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
          have hcube := sum_Icc_succ_sq_ge_cube m
          have hcube' : (L / 16) * (‖y k0 - x k0‖ ^ 2 * (m : ℝ) ^ 3) ≤
              (L / 16) * (‖y k0 - x k0‖ ^ 2 * ∑ k ∈ Finset.Icc (m + 1) (2 * m), (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcube (sq_nonneg _)) (by positivity)
          linarith [show (L / 16) * ((m : ℝ) ^ 3 * ‖y k0 - x k0‖ ^ 2) =
            (L / 16) * (‖y k0 - x k0‖ ^ 2 * (m : ℝ) ^ 3) by ring]
        have hv_k0 : ‖v k0‖ ≤ 5 * L * ‖y k0 - x k0‖ := by
          have hyk0 : y k0 ∈ Ω := hp.dom_subset (hs.y_mem_dom hy₀ k0)
          have hxk0 : x k0 ∈ Ω := hs.x_mem hp hy₀ (by omega : 1 ≤ k0)
          have hv_eq :
              v k0 = (gradient f (y k0) - gradient f (x k0)) + (4 * L) • (x k0 - y k0) := by
            rw [hs.2.2.2.2.1 k0 (by omega : 1 ≤ k0), hLk_zero k0 (by omega : 1 ≤ k0), zero_smul,
              add_zero]
          rw [hv_eq]
          calc ‖(gradient f (y k0) - gradient f (x k0)) + (4 * L) • (x k0 - y k0)‖
              ≤ ‖gradient f (y k0) - gradient f (x k0)‖ + ‖(4 * L) • (x k0 - y k0)‖ :=
                norm_add_le _ _
            _ ≤ L * ‖y k0 - x k0‖ + 4 * L * ‖y k0 - x k0‖ := by
                refine add_le_add (hp.norm_gradient_sub_le hyk0 hxk0) ?_
                rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
            _ = 5 * L * ‖y k0 - x k0‖ := by ring
        have hbdd : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
          ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
        have hsInf_le : sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) ≤ ‖v k0‖ :=
          csInf_le hbdd ⟨k0, Finset.mem_Icc.2 ⟨by omega, hk0_le⟩, rfl⟩
        have hset_ne : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
          ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
        have hsInf_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
          le_csInf hset_ne fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
        have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        have hsq_bound : (((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
            sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2 ≤
            (20 * Real.sqrt (8 * L * (E m - E (2 * m)))) ^ 2 := by
          have hrpow2 : (((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 * (m : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
            ring
          have hEdiff_nonneg : 0 ≤ E m - E (2 * m) := by
            have h1 := hE_anti (show m - 1 ≤ 2 * m - 1 by omega)
            dsimp only at h1
            have hm1 : m - 1 + 1 = m := by omega
            have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
            rw [hm1, h2m1] at h1
            linarith
          have hsqrt2 : Real.sqrt (8 * L * (E m - E (2 * m))) ^ 2 = 8 * L * (E m - E (2 * m)) :=
            Real.sq_sqrt (by positivity)
          have hv2 : (sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2 ≤
              25 * L ^ 2 * ‖y k0 - x k0‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ hsInf_nonneg (hsInf_le.trans hv_k0) 2
            linarith [show (5 * L * ‖y k0 - x k0‖) ^ 2 = 25 * L ^ 2 * ‖y k0 - x k0‖ ^ 2 by ring]
          rw [mul_pow, mul_pow, hrpow2, hsqrt2]
          calc 8 * (m : ℝ) ^ 3 * (sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) ^ 2
              ≤ 8 * (m : ℝ) ^ 3 * (25 * L ^ 2 * ‖y k0 - x k0‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hv2 (by positivity)
            _ = 3200 * L * ((L / 16) * ((m : ℝ) ^ 3 * ‖y k0 - x k0‖ ^ 2)) := by ring
            _ ≤ 3200 * L * (E m - E (2 * m)) := mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = 20 ^ 2 * (8 * L * (E m - E (2 * m))) := by ring
        exact (sq_le_sq₀ (mul_nonneg (by positivity) hsInf_nonneg) (by positivity)).1 hsq_bound
    -- Deduce full sequence convergence from the `2 * m` subsequence using monotonicity of `sInf`
    rw [Metric.tendsto_atTop] at hhalf_lim ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hhalf_lim (ε / 4) (by positivity)
    refine ⟨max 2 (2 * M₀), fun n hn ↦ ?_⟩
    set m := n / 2
    have hm_ge : M₀ ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hn_le : (n : ℝ) ≤ 2 * ((2 * m : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (2 * m) := by omega
      exact_mod_cast h1
    have hset_n : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)).Nonempty :=
      ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
    have hbdd_n : BddBelow ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
      ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩
    have hsub : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) ⊆
        ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) := by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by
        have := (Finset.mem_Icc.1 hk).2; omega⟩, rfl⟩
    have hset_2m : ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)).Nonempty :=
      ⟨‖v 1‖, 1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, rfl⟩
    have hsInf_mono : sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) ≤
        sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
      csInf_le_csInf hbdd_n hset_2m hsub
    have hsInf_n_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ)) :=
      le_csInf hset_n fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
    have hsInf_2m_nonneg : 0 ≤ sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
      le_csInf hset_2m fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
    have hspec := hM₀ m hm_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) hsInf_2m_nonneg)] at hspec
    have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 * ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
      have h1 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 * ((2 * m : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
      have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
        have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 4 ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (sq_le_sq₀ (by positivity) (by norm_num)).1 hsq
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
      nlinarith [show (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) by positivity]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hsInf_n_nonneg)]
    calc (n : ℝ) ^ ((3 : ℝ) / 2) * sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 n : Set ℕ))
        ≤ (4 * ((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
            sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ)) :=
          mul_le_mul hrpow_le hsInf_mono hsInf_n_nonneg (by positivity)
      _ = 4 * (((2 * m : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
            sInf ((fun k ↦ ‖v k‖) '' (Finset.Icc 1 (2 * m) : Set ℕ))) := by ring
      _ < 4 * (ε / 4) := by linarith
      _ = ε := by ring

/-- **Subsection 4.1, Theorem 4.4 (Asymptotic `o(ε^{-2/3})` complexity in the convex case)**:
When `f` is convex on `Ω`, `ε^{2/3} * firstApproxIter f h ε y v → 0` as `ε → 0^+` and
`firstApproxIter` attains an `ε`-approximate solution for every `ε > 0`. -/
theorem convex_asymptotic_iteration_complexity {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    (∀ ε > 0, 1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v))) ∧
      Tendsto (fun ε : ℝ ↦ ε ^ ((2 : ℝ) / 3) * (firstApproxIter f h ε y v : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, _, hbound⟩ := convex_iteration_complexity_all_pos hs hp hy₀ hconv hyStar hmin
  exact ⟨fun ε hε ↦ ⟨(hbound ε hε).1, (hbound ε hε).2.1⟩,
    little_o_rpow_complexity_of_min_rate hs hp hy₀ (by norm_num) (by norm_num) (by norm_num)
      (convex_asymptotic_grad_norm_rate hs hp hy₀ hconv hyStar hmin)⟩

end AsymptoticRates

end Papers.arxiv_2508_13302

end
