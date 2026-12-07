module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Tran Thanh Tung, "On a
   result by Meshulam", arXiv:2506.22553v2, https://arxiv.org/abs/2506.22553v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22553.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Approaching Reflections in Alternating Relaxed Projections

Formalization of Section 5 of Bauschke and Tung, *On a result by Meshulam* (`arXiv:2506.22553`),
analyzing one-dimensional alternating relaxed projections `altRelaxedSeq` between `{a}` and `{b}`
when `limsup_n λ_n = 2`:

- **Asymptotic parameters & summability equivalence (Subsection 5.1)**: when `1 < λ_n < 2` and
  `λ_n → 2`, `ε_n → 0`, `γ_n → 1⁻`, `δ_n → 0⁺`, `d_n → 2(b - a)`, and `∑ δ_n < ∞ ↔ ∑ ε_n < ∞`.
- **Summable reflection gaps (Subsubsection 5.1.1)**: `Γ_{0, n-1} → ℓ > 0`, and for `a ≠ b` the
  even and odd subsequences diverge to `±∞` with opposite signs determined by `sign(b - a)`.
- **Non-summable reflection gaps (Subsubsection 5.1.2)**: `Γ_{0, n-1} → 0`, and for the closed-form
  sequence `λ_n = (2n + 3) / (n + 2)` the even and odd subsequences still diverge to `±∞`.
- **Oscillating relaxation parameters (Subsection 5.2)**: `λ_{2n} = 2 - ρ_n` (`ρ_n → 0`) with
  `λ_{2n+1} = 1` gives `x_{2n} → b` and `x_{2n+1} → 2a - b` (bounded), whereas growing blocks of
  `μ_j` punctuated by `1`s yield an unbounded sequence with `liminf_n |x_n| ≤ |b|`.

## Main declarations

- `Papers.arxiv_2506_22553.altRelaxedSeq_neg`,
  `Papers.arxiv_2506_22553.tendsto_reflection_params`,
  `Papers.arxiv_2506_22553.deltaParam_sum_bounds`,
  `Papers.arxiv_2506_22553.summable_deltaParam_iff_summable_epsParam`.
- `Papers.arxiv_2506_22553.gammaProd_tendsto_pos_of_summable`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_tendsto_of_summable`.
- `Papers.arxiv_2506_22553.gammaProd_tendsto_zero_of_not_summable`,
  `Papers.arxiv_2506_22553.harmonicReflectionSeq`,
  `Papers.arxiv_2506_22553.gammaParam_harmonicReflectionSeq`,
  `Papers.arxiv_2506_22553.deltaParam_harmonicReflectionSeq`,
  `Papers.arxiv_2506_22553.gammaProd_harmonicReflectionSeq`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_harmonicReflectionSeq_even`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_harmonicReflectionSeq_tendsto`.
- `Papers.arxiv_2506_22553.altRelaxedSeq_even_reflect_odd_proj`,
  `Papers.arxiv_2506_22553.blockResetSeq`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_blockReset_even_subseq`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_blockReset_unbounded`,
  `Papers.arxiv_2506_22553.altRelaxedSeq_blockReset_geometric_unbounded`.

## Source correspondence

- `revision.tex`: Section 5 (`\label{s:reflections}`,
  Subsections 5.1–5.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_22553

section Helpers

private theorem altRelaxedSeq_step (a b : ℝ) (lam : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    altRelaxedSeq a b lam x₀ (n + 1) =
      (1 - lam n) * altRelaxedSeq a b lam x₀ n + lam n * (if Even n then a else b) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := (two_mul k).symm
    rw [h2, altRelaxedSeq_two_mul_add_one, ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul k)).elim]
  · have h2 : (2 * k + 1) + 1 = 2 * k + 2 := by ring
    rw [h2, altRelaxedSeq_two_mul_add_two, ite_eq_right_iff.mpr fun h ↦ by simp at h]

/-- Reflection symmetry `(a, b, x₀) ↦ (-a, -b, -x₀)` negates every iterate of `altRelaxedSeq`. -/
theorem altRelaxedSeq_neg (a b : ℝ) (lam : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    altRelaxedSeq (-a) (-b) lam (-x₀) n = -altRelaxedSeq a b lam x₀ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [altRelaxedSeq_step, altRelaxedSeq_step, ih]; split_ifs <;> ring

private theorem epsParam_bounds {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) (n : ℕ) : 0 < epsParam lam n ∧ epsParam lam n < 1 := by
  have := hlam1 n; have := hlam2 n; rw [epsParam_def]; exact ⟨by linarith, by linarith⟩

private theorem gammaParam_bounds {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) (n : ℕ) : 0 < gammaParam lam n ∧ gammaParam lam n < 1 := by
  have he0 := epsParam_bounds hlam1 hlam2 (2 * n)
  have he1 := epsParam_bounds hlam1 hlam2 (2 * n + 1)
  have hgam : gammaParam lam n = (1 - epsParam lam (2 * n)) * (1 - epsParam lam (2 * n + 1)) := by
    rw [gammaParam_eq_eps]; ring
  rw [hgam]; exact ⟨by nlinarith, by nlinarith⟩

private theorem deltaParam_bounds {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) (n : ℕ) : 0 < deltaParam lam n ∧ deltaParam lam n < 1 := by
  have := gammaParam_bounds hlam1 hlam2 n; rw [deltaParam_def]; exact ⟨by linarith, by linarith⟩

private theorem gammaProd_bounds {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) (k m : ℕ) : 0 < gammaProd lam k m ∧ gammaProd lam k m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [gammaProd_succ_right lam hkm]
      have hg := gammaParam_bounds hlam1 hlam2 m
      exact ⟨mul_pos ih.1 hg.1, by nlinarith [ih.1, ih.2, hg.1, hg.2]⟩
    · rw [gammaProd_of_le lam (by omega)]; norm_num

private theorem gammaProd_antitone {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) : Antitone (gammaProd lam 0) := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [gammaProd_succ_right lam (Nat.zero_le k)]
    nlinarith [(gammaProd_bounds hlam1 hlam2 0 k).1, (gammaParam_bounds hlam1 hlam2 k).2]

private theorem tendsto_affine_nat_atTop (a b : ℕ) (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ ↦ a * n + b) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun _ hn ↦ by nlinarith⟩

private theorem tendsto_mul_atBot_of_tendsto_neg_of_atTop {u v : ℕ → ℝ} {c : ℝ} (hc : c < 0)
    (hu : Filter.Tendsto u Filter.atTop (nhds c))
    (hv : Filter.Tendsto v Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ u n * v n) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]; intro M; rw [Filter.eventually_atTop]
  have hc2 : c < c / 2 := by linarith
  have hc2_neg : c / 2 < 0 := by linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hu.eventually (Iio_mem_nhds hc2))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hv (max 0 (M / (c / 2))))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hv_ge := hN₂ n (le_of_max_le_right hn)
  calc u n * v n ≤ (c / 2) * v n := mul_le_mul_of_nonneg_right
        (hN₁ n (le_of_max_le_left hn)).le ((le_max_left _ _).trans hv_ge)
    _ ≤ (c / 2) * (M / (c / 2)) :=
        mul_le_mul_of_nonpos_left ((le_max_right _ _).trans hv_ge) hc2_neg.le
    _ = M := mul_div_cancel₀ M hc2_neg.ne

private theorem tendsto_odd_atBot_of_even_atTop (a b : ℝ) {lam : ℕ → ℝ}
    (hlim : Filter.Tendsto lam Filter.atTop (nhds 2)) (x₀ : ℝ)
    (heven : Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1))
      Filter.atTop Filter.atBot := by
  have hlim_even : Filter.Tendsto (fun n ↦ lam (2 * n)) Filter.atTop (nhds 2) :=
    hlim.comp (tendsto_affine_nat_atTop 2 0 (by omega))
  have hcoeff : Filter.Tendsto (fun n ↦ 1 - lam (2 * n)) Filter.atTop (nhds (-1)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_even; norm_num at h; exact h
  simpa only [altRelaxedSeq_two_mul_add_one] using Filter.Tendsto.atBot_add
    (tendsto_mul_atBot_of_tendsto_neg_of_atTop (by norm_num) hcoeff heven)
    (hlim_even.mul_const a)

private theorem sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) = ∑ j ∈ Finset.range (2 * n), f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

end Helpers

section ApproachingTwo

/-- When `1 < lam n < 2` and `lam n → 2`, we have `epsParam lam n → 0`, `gammaParam lam n → 1⁻`,
`deltaParam lam n → 0⁺`, and `driftParam a b lam n → 2 * (b - a)`. -/
theorem tendsto_reflection_params (a b : ℝ) {lam : ℕ → ℝ}
    (hlam1 : ∀ n, 1 < lam n) (hlam2 : ∀ n, lam n < 2)
    (hlim : Filter.Tendsto lam Filter.atTop (nhds 2)) :
    Filter.Tendsto (epsParam lam) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (gammaParam lam) Filter.atTop (nhdsWithin 1 (Set.Iio 1)) ∧
      Filter.Tendsto (deltaParam lam) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) ∧
      Filter.Tendsto (driftParam a b lam) Filter.atTop (nhds (2 * (b - a))) := by
  have heps : Filter.Tendsto (epsParam lam) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub hlim; norm_num at h
    exact h.congr fun n ↦ (epsParam_def lam n).symm
  have hlim_even : Filter.Tendsto (fun n ↦ lam (2 * n)) Filter.atTop (nhds 2) :=
    hlim.comp (tendsto_affine_nat_atTop 2 0 (by omega))
  have hlim_odd : Filter.Tendsto (fun n ↦ lam (2 * n + 1)) Filter.atTop (nhds 2) :=
    hlim.comp (tendsto_affine_nat_atTop 2 1 (by omega))
  have hgam_nhds : Filter.Tendsto (gammaParam lam) Filter.atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_even).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_odd)
    norm_num at h; exact h.congr fun n ↦ (gammaParam_def lam n).symm
  have hdel_nhds : Filter.Tendsto (deltaParam lam) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hgam_nhds; norm_num at h
    exact h.congr fun n ↦ (deltaParam_def lam n).symm
  have hdrift : Filter.Tendsto (driftParam a b lam) Filter.atTop (nhds (2 * (b - a))) := by
    have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_odd).mul hlim_even).mul_const a).add
      (hlim_odd.mul_const b)
    have hval : (1 - (2 : ℝ)) * 2 * a + 2 * b = 2 * (b - a) := by ring
    rw [hval] at h1; exact h1.congr fun n ↦ (driftParam_def a b lam n).symm
  exact ⟨heps, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hgam_nhds
      (Filter.Eventually.of_forall fun n ↦ (gammaParam_bounds hlam1 hlam2 n).2),
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdel_nhds
      (Filter.Eventually.of_forall fun n ↦ (deltaParam_bounds hlam1 hlam2 n).1), hdrift⟩

/-- Partial-sum comparison `(1 / 2) * ∑_{k < 2n} ε_k ≤ ∑_{k < n} δ_k ≤ ∑_{k < 2n} ε_k` when
`1 < lam n < 2` for all `n`. -/
theorem deltaParam_sum_bounds {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) (n : ℕ) :
    (1 / 2) * ∑ k ∈ Finset.range (2 * n), epsParam lam k ≤
        ∑ k ∈ Finset.range n, deltaParam lam k ∧
      ∑ k ∈ Finset.range n, deltaParam lam k ≤
        ∑ k ∈ Finset.range (2 * n), epsParam lam k := by
  have hterm : ∀ k : ℕ,
      (1 / 2) * (epsParam lam (2 * k) + epsParam lam (2 * k + 1)) ≤ deltaParam lam k ∧
        deltaParam lam k ≤ epsParam lam (2 * k) + epsParam lam (2 * k + 1) := by
    intro k
    have ⟨he0_pos, he0_lt⟩ := epsParam_bounds hlam1 hlam2 (2 * k)
    have ⟨he1_pos, he1_lt⟩ := epsParam_bounds hlam1 hlam2 (2 * k + 1)
    rw [deltaParam_eq_eps]
    have hprod_nonneg : 0 ≤ epsParam lam (2 * k) * epsParam lam (2 * k + 1) := by positivity
    have hsq0 : epsParam lam (2 * k) ^ 2 ≤ epsParam lam (2 * k) := by nlinarith
    have hsq1 : epsParam lam (2 * k + 1) ^ 2 ≤ epsParam lam (2 * k + 1) := by nlinarith
    have hamgm : 2 * (epsParam lam (2 * k) * epsParam lam (2 * k + 1)) ≤
        epsParam lam (2 * k) ^ 2 + epsParam lam (2 * k + 1) ^ 2 := by
      nlinarith [sq_nonneg (epsParam lam (2 * k) - epsParam lam (2 * k + 1))]
    exact ⟨by linarith, by linarith⟩
  rw [← sum_range_two_mul (epsParam lam) n, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (hterm k).1, Finset.sum_le_sum fun k _ ↦ (hterm k).2⟩

/-- When `1 < lam n < 2` for all `n`, `deltaParam lam` is summable if and only if `epsParam lam`
is summable. -/
theorem summable_deltaParam_iff_summable_epsParam {lam : ℕ → ℝ} (hlam1 : ∀ n, 1 < lam n)
    (hlam2 : ∀ n, lam n < 2) :
    Summable (deltaParam lam) ↔ Summable (epsParam lam) := by
  have heps_nonneg : ∀ k, 0 ≤ epsParam lam k := fun k ↦ (epsParam_bounds hlam1 hlam2 k).1.le
  have hdel_nonneg : ∀ k, 0 ≤ deltaParam lam k := fun k ↦ (deltaParam_bounds hlam1 hlam2 k).1.le
  constructor
  · intro hdel
    refine summable_of_sum_range_le (c := 2 * ∑' k, deltaParam lam k) heps_nonneg fun m ↦ ?_
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := epsParam lam)
      (Finset.range_mono (by omega : m ≤ 2 * m)) (fun _ _ _ ↦ heps_nonneg _)
    have hle2 := (deltaParam_sum_bounds hlam1 hlam2 m).1
    have hle3 := hdel.sum_le_tsum (Finset.range m) (fun k _ ↦ hdel_nonneg k)
    linarith
  · intro heps
    refine summable_of_sum_range_le (c := ∑' k, epsParam lam k) hdel_nonneg fun m ↦ ?_
    exact (deltaParam_sum_bounds hlam1 hlam2 m).2.trans
      (heps.sum_le_tsum (Finset.range (2 * m)) (fun k _ ↦ heps_nonneg k))

end ApproachingTwo

section SummableGaps

/-- When `1 < lam n < 2`, `lam n → 2`, and `Summable (epsParam lam)`, the partial product
`gammaProd lam 0 n` converges to a strictly positive limit `ℓ > 0`. -/
theorem gammaProd_tendsto_pos_of_summable {lam : ℕ → ℝ}
    (hlam1 : ∀ n, 1 < lam n) (hlam2 : ∀ n, lam n < 2)
    (hlim : Filter.Tendsto lam Filter.atTop (nhds 2))
    (heps : Summable (epsParam lam)) :
    ∃ ℓ > 0, Filter.Tendsto (gammaProd lam 0) Filter.atTop (nhds ℓ) := by
  have hdel_sum := (summable_deltaParam_iff_summable_epsParam hlam1 hlam2).mpr heps
  have hdel_lim := tendsto_nhds_of_tendsto_nhdsWithin
    (tendsto_reflection_params 0 0 hlam1 hlam2 hlim).2.2.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hdel_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hlog_bound : ∀ j, 0 ≤ -Real.log (gammaParam lam (j + N)) ∧
      -Real.log (gammaParam lam (j + N)) ≤ 2 * deltaParam lam (j + N) := by
    intro j
    have ⟨hg_pos, hg_lt⟩ := gammaParam_bounds hlam1 hlam2 (j + N)
    have hd_le := hN (j + N) (Nat.le_add_left N j)
    have hlog_le := Real.log_nonpos hg_pos.le hg_lt.le
    have hlog_ge := Real.one_sub_inv_le_log_of_pos hg_pos
    have hmul : (-2 * deltaParam lam (j + N)) * gammaParam lam (j + N) ≤
        (1 - (gammaParam lam (j + N))⁻¹) * gammaParam lam (j + N) := by
      rw [sub_mul, inv_mul_cancel₀ hg_pos.ne']
      have hdel_eq : 1 - gammaParam lam (j + N) = deltaParam lam (j + N) := by rw [deltaParam_def]
      nlinarith
    have hinv_bound := le_of_mul_le_mul_right hmul hg_pos
    exact ⟨by linarith, by linarith⟩
  have hsum_neg_log_shift := Summable.of_nonneg_of_le
    (fun j ↦ (hlog_bound j).1) (fun j ↦ (hlog_bound j).2)
    ((hdel_sum.comp_injective (add_left_injective N)).mul_left 2)
  have hsum_log : Summable (fun j ↦ Real.log (gammaParam lam j)) := by
    rw [← summable_nat_add_iff N]; simpa using hsum_neg_log_shift.neg
  have hlog_prod : ∀ n, Real.log (gammaProd lam 0 n) =
      ∑ j ∈ Finset.range n, Real.log (gammaParam lam j) := fun n ↦ by
    rw [gammaProd_def, Finset.range_eq_Ico]
    exact Real.log_prod fun j _ ↦ (gammaParam_bounds hlam1 hlam2 j).1.ne'
  have hlog_tendsto : Filter.Tendsto (fun n ↦ Real.log (gammaProd lam 0 n))
      Filter.atTop (nhds (∑' j, Real.log (gammaParam lam j))) := by
    simpa only [hlog_prod] using hsum_log.hasSum.tendsto_sum_nat
  refine ⟨Real.exp (∑' j, Real.log (gammaParam lam j)), Real.exp_pos _, ?_⟩
  exact ((Real.continuous_exp.tendsto _).comp hlog_tendsto).congr
    fun n ↦ Real.exp_log (gammaProd_bounds hlam1 hlam2 0 n).1

private theorem altRelaxedSeq_tendsto_of_summable_of_lt (a b : ℝ) (hab : a < b) {lam : ℕ → ℝ}
    (hlam1 : ∀ n, 1 < lam n) (hlam2 : ∀ n, lam n < 2)
    (hlim : Filter.Tendsto lam Filter.atTop (nhds 2))
    (heps : Summable (epsParam lam)) (x₀ : ℝ) :
    Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1)) Filter.atTop Filter.atBot := by
  rcases gammaProd_tendsto_pos_of_summable hlam1 hlam2 hlim heps with ⟨ℓ, hℓ_pos, hℓ_lim⟩
  have hℓ_le := fun n ↦ (gammaProd_antitone hlam1 hlam2).le_of_tendsto hℓ_lim n
  have hprod_tail_ge : ∀ k n, k + 1 ≤ n → ℓ ≤ gammaProd lam (k + 1) n := by
    intro k n hkn
    have hsplit : gammaProd lam 0 n = gammaProd lam 0 (k + 1) * gammaProd lam (k + 1) n := by
      rw [gammaProd_def, gammaProd_def, gammaProd_def,
        Finset.prod_Ico_consecutive _ (Nat.zero_le (k + 1)) hkn]
    have hb0 := gammaProd_bounds hlam1 hlam2 0 (k + 1)
    have hb1 := gammaProd_bounds hlam1 hlam2 (k + 1) n
    have hle_n := hℓ_le n; nlinarith [hb0.1, hb0.2, hb1.1]
  have hdrift_lim := (tendsto_reflection_params a b hlam1 hlam2 hlim).2.2.2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (hdrift_lim.eventually (Ici_mem_nhds (by linarith : b - a < 2 * (b - a))))
  have hmul_bound : ∀ {g y : ℝ}, 0 < g → g ≤ 1 → -|y| ≤ g * y := by
    intro g y hg0 hg1
    have h1 : |g * y| ≤ |y| := by
      rw [abs_mul, abs_of_pos hg0]; exact mul_le_of_le_one_left (abs_nonneg y) hg1
    linarith [neg_abs_le (g * y)]
  have heven : Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
    set c : ℝ := (b - a) * ℓ
    have hc_pos : 0 < c := mul_pos hba_pos hℓ_pos
    set B : ℝ := -|x₀| - ∑ k ∈ Finset.range m, |driftParam a b lam k|
    obtain ⟨K, hK⟩ := exists_nat_gt ((M - B) / c)
    refine ⟨m + K, fun n hn ↦ ?_⟩
    have hmn : m ≤ n := by omega
    rw [altRelaxedSeq_even_closed_form, ← Finset.sum_range_add_sum_Ico _ hmn]
    have hterm0 := hmul_bound (y := x₀) (gammaProd_bounds hlam1 hlam2 0 n).1
      (gammaProd_bounds hlam1 hlam2 0 n).2
    have hhead : -(∑ k ∈ Finset.range m, |driftParam a b lam k|) ≤
        ∑ k ∈ Finset.range m, driftParam a b lam k * gammaProd lam (k + 1) n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm]
      exact hmul_bound (gammaProd_bounds hlam1 hlam2 (k + 1) n).1
        (gammaProd_bounds hlam1 hlam2 (k + 1) n).2
    have htail : ((n : ℝ) - m) * c ≤
        ∑ k ∈ Finset.Ico m n, driftParam a b lam k * gammaProd lam (k + 1) n := by
      have hsum : ∑ k ∈ Finset.Ico m n, c ≤
          ∑ k ∈ Finset.Ico m n, driftParam a b lam k * gammaProd lam (k + 1) n :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          exact mul_le_mul (hm k hk.1) (hprod_tail_ge k n (Nat.succ_le_of_lt hk.2))
            hℓ_pos.le (hba_pos.le.trans (hm k hk.1))
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn] at hsum; exact hsum
    have hKn_real : (m : ℝ) + (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hK_mul : M - B < (K : ℝ) * c := (div_lt_iff₀ hc_pos).mp hK
    have hn_mul : M - B ≤ ((n : ℝ) - m) * c := by nlinarith
    linarith
  exact ⟨heven, tendsto_odd_atBot_of_even_atTop a b hlim x₀ heven⟩

/-- When `1 < lam n < 2`, `lam n → 2`, and `Summable (epsParam lam)`, the even and odd
subsequences of `altRelaxedSeq a b lam x₀` diverge to `+∞` and `-∞` with signs determined by
`sign(b - a)`. -/
theorem altRelaxedSeq_tendsto_of_summable (a b : ℝ) {lam : ℕ → ℝ}
    (hlam1 : ∀ n, 1 < lam n) (hlam2 : ∀ n, lam n < 2)
    (hlim : Filter.Tendsto lam Filter.atTop (nhds 2))
    (heps : Summable (epsParam lam)) (x₀ : ℝ) :
    (a < b →
        Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n))
            Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1))
            Filter.atTop Filter.atBot) ∧
      (b < a →
        Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n))
            Filter.atTop Filter.atBot ∧
          Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1))
            Filter.atTop Filter.atTop) := by
  refine ⟨fun hab ↦ altRelaxedSeq_tendsto_of_summable_of_lt a b hab hlam1 hlam2 hlim heps x₀, ?_⟩
  intro hba
  have hneg := altRelaxedSeq_tendsto_of_summable_of_lt (-a) (-b) (neg_lt_neg hba)
    hlam1 hlam2 hlim heps (-x₀)
  simp only [altRelaxedSeq_neg] at hneg
  exact ⟨Filter.tendsto_neg_atTop_iff.mp hneg.1, Filter.tendsto_neg_atBot_iff.mp hneg.2⟩

end SummableGaps

section NonSummableGaps

/-- When `1 < lam n < 2` and `¬ Summable (epsParam lam)`, the partial product `gammaProd lam 0 n`
converges to `0`. -/
theorem gammaProd_tendsto_zero_of_not_summable {lam : ℕ → ℝ}
    (hlam1 : ∀ n, 1 < lam n) (hlam2 : ∀ n, lam n < 2)
    (hnot_eps : ¬ Summable (epsParam lam)) :
    Filter.Tendsto (gammaProd lam 0) Filter.atTop (nhds 0) := by
  have hnot_del : ¬ Summable (deltaParam lam) := by
    rwa [summable_deltaParam_iff_summable_epsParam hlam1 hlam2]
  have hsum_top : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range n, deltaParam lam j)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      fun j ↦ (deltaParam_bounds hlam1 hlam2 j).1.le).mp hnot_del
  have hexp_lim : Filter.Tendsto (fun n ↦ Real.exp (-∑ j ∈ Finset.range n, deltaParam lam j))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun n ↦ (gammaProd_bounds hlam1 hlam2 0 n).1.le) (fun n ↦ ?_)
  have hlog_le : Real.log (gammaProd lam 0 n) ≤ -∑ j ∈ Finset.range n, deltaParam lam j := by
    rw [gammaProd_def, Finset.range_eq_Ico,
      Real.log_prod fun j _ ↦ (gammaParam_bounds hlam1 hlam2 j).1.ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := Real.log_le_sub_one_of_pos (gammaParam_bounds hlam1 hlam2 j).1
    rw [deltaParam_def]; linarith
  calc gammaProd lam 0 n
      = Real.exp (Real.log (gammaProd lam 0 n)) :=
        (Real.exp_log (gammaProd_bounds hlam1 hlam2 0 n).1).symm
    _ ≤ Real.exp (-∑ j ∈ Finset.range n, deltaParam lam j) := Real.exp_le_exp.mpr hlog_le

/-- Closed-form telescoping relaxation sequence `λ_n = (2n + 3) / (n + 2)` from Subsubsection 5.1.2
of Bauschke and Tung (`arXiv:2506.22553`). -/
@[expose] noncomputable def harmonicReflectionSeq (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 3) / ((n : ℝ) + 2)

/-- Definitional unfolding of `harmonicReflectionSeq`. -/
theorem harmonicReflectionSeq_def :
    harmonicReflectionSeq = fun n : ℕ ↦ (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) := rfl

/-- Evaluation formula for `harmonicReflectionSeq`. -/
@[simp] theorem harmonicReflectionSeq_apply (n : ℕ) :
    harmonicReflectionSeq n = (2 * (n : ℝ) + 3) / ((n : ℝ) + 2) := rfl

/-- Every term of `harmonicReflectionSeq` is strictly greater than `1`. -/
theorem harmonicReflectionSeq_gt_one (n : ℕ) : 1 < harmonicReflectionSeq n := by
  rw [harmonicReflectionSeq_apply, one_lt_div (by positivity)]; linarith

/-- Every term of `harmonicReflectionSeq` is strictly less than `2`. -/
theorem harmonicReflectionSeq_lt_two (n : ℕ) : harmonicReflectionSeq n < 2 := by
  rw [harmonicReflectionSeq_apply, div_lt_iff₀ (by positivity)]; linarith

/-- `harmonicReflectionSeq` converges to `2`. -/
theorem tendsto_harmonicReflectionSeq :
    Filter.Tendsto harmonicReflectionSeq Filter.atTop (nhds 2) := by
  have heq : harmonicReflectionSeq = fun n : ℕ ↦ 2 - 1 / ((n : ℝ) + 2) := by
    ext n; rw [harmonicReflectionSeq_apply]; field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]; ring
  rw [heq]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h2

/-- Closed-form expression `γ_n = (2n + 1) / (2n + 3)` for `harmonicReflectionSeq`. -/
theorem gammaParam_harmonicReflectionSeq (n : ℕ) :
    gammaParam harmonicReflectionSeq n = (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 3) := by
  rw [gammaParam_def, harmonicReflectionSeq_apply, harmonicReflectionSeq_apply]; push_cast
  field_simp [show 2 * (n : ℝ) + 2 ≠ 0 by positivity, show 2 * (n : ℝ) + 3 ≠ 0 by positivity]; ring

/-- Closed-form expression `δ_n = 2 / (2n + 3)` for `harmonicReflectionSeq`. -/
theorem deltaParam_harmonicReflectionSeq (n : ℕ) :
    deltaParam harmonicReflectionSeq n = 2 / (2 * (n : ℝ) + 3) := by
  rw [deltaParam_def, gammaParam_harmonicReflectionSeq]
  field_simp [show 2 * (n : ℝ) + 3 ≠ 0 by positivity]; ring

/-- Telescoping closed form `gammaProd harmonicReflectionSeq k (n + 1) = (2k + 1) / (2n + 3)`
for `k ≤ n`. -/
theorem gammaProd_harmonicReflectionSeq {k n : ℕ} (hkn : k ≤ n) :
    gammaProd harmonicReflectionSeq k (n + 1) = (2 * (k : ℝ) + 1) / (2 * (n : ℝ) + 3) := by
  induction hkn with
  | refl =>
    rw [gammaProd_succ_right harmonicReflectionSeq le_rfl, gammaProd_of_le _ le_rfl, one_mul,
      gammaParam_harmonicReflectionSeq]
  | @step m hkm ih =>
    rw [gammaProd_succ_right harmonicReflectionSeq (Nat.le_succ_of_le hkm), ih,
      gammaParam_harmonicReflectionSeq]; push_cast
    field_simp [show 2 * (m : ℝ) + 3 ≠ 0 by positivity,
      show 2 * ((m : ℝ) + 1) + 3 ≠ 0 by positivity]; ring

/-- Closed-form expression for the even iterates of `altRelaxedSeq a b harmonicReflectionSeq x₀`. -/
theorem altRelaxedSeq_harmonicReflectionSeq_even (a b x₀ : ℝ) (n : ℕ) :
    altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n) =
      (x₀ + ∑ k ∈ Finset.range n,
          driftParam a b harmonicReflectionSeq k * (2 * (k : ℝ) + 3)) /
        (2 * (n : ℝ) + 1) := by
  rw [altRelaxedSeq_even_closed_form]
  cases n with
  | zero => simp
  | succ m =>
    have h0 : gammaProd harmonicReflectionSeq 0 (m + 1) = 1 / (2 * ((m : ℝ) + 1) + 1) := by
      rw [gammaProd_harmonicReflectionSeq (Nat.zero_le m)]; push_cast; ring
    have hsum :
        (∑ k ∈ Finset.range (m + 1),
            driftParam a b harmonicReflectionSeq k *
              gammaProd harmonicReflectionSeq (k + 1) (m + 1)) =
          (∑ k ∈ Finset.range (m + 1),
              driftParam a b harmonicReflectionSeq k * (2 * (k : ℝ) + 3)) /
            (2 * ((m : ℝ) + 1) + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m + 1 := Finset.mem_range.mp hk
      by_cases hkm : k < m
      · rw [gammaProd_harmonicReflectionSeq (Nat.succ_le_of_lt hkm)]; push_cast; ring
      · have hkeq : k = m := by omega
        subst hkeq; rw [gammaProd_of_le _ le_rfl]
        field_simp [show 2 * ((k : ℝ) + 1) + 1 ≠ 0 by positivity]; ring
    push_cast; rw [h0, hsum]; ring

private theorem altRelaxedSeq_harmonicReflectionSeq_tendsto_of_lt (a b : ℝ) (hab : a < b) (x₀ : ℝ) :
    Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n + 1))
        Filter.atTop Filter.atBot := by
  have hdrift_lim := (tendsto_reflection_params a b harmonicReflectionSeq_gt_one
    harmonicReflectionSeq_lt_two tendsto_harmonicReflectionSeq).2.2.2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hdrift_lim.eventually (Ici_mem_nhds (by linarith : b - a < 2 * (b - a))))
  have heven : Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (3 * (M + 1) / (b - a))
    set N : ℕ := max 1 (max N₀ N₁)
    set C : ℝ := x₀ + ∑ k ∈ Finset.range N,
      driftParam a b harmonicReflectionSeq k * (2 * (k : ℝ) + 3)
    obtain ⟨K, hK⟩ := exists_nat_gt |C|
    refine ⟨max (2 * N) K, fun n hn ↦ ?_⟩
    have h2Nn : 2 * N ≤ n := le_of_max_le_left hn
    have hNn : N ≤ n := by omega
    rw [altRelaxedSeq_harmonicReflectionSeq_even, ← Finset.sum_range_add_sum_Ico _ hNn,
      le_div_iff₀ (by positivity)]
    have htail : ((n : ℝ) - N) * ((b - a) * (2 * (N : ℝ) + 3)) ≤
        ∑ k ∈ Finset.Ico N n, driftParam a b harmonicReflectionSeq k * (2 * (k : ℝ) + 3) := by
      have hsum : ∑ k ∈ Finset.Ico N n, (b - a) * (2 * (N : ℝ) + 3) ≤
          ∑ k ∈ Finset.Ico N n, driftParam a b harmonicReflectionSeq k * (2 * (k : ℝ) + 3) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          have hk_ge : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
          have hN0_le : N₀ ≤ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk.1
          exact mul_le_mul (hN₀ k hN0_le) (by linarith) (by positivity)
            (hba_pos.le.trans (hN₀ k hN0_le))
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNn] at hsum; exact hsum
    have hC_ge : -(2 * (n : ℝ) + 1) ≤ C := by
      have h2 : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_max_le_right hn)
      linarith [neg_abs_le C]
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (le_max_left _ _)
    have hn_real : 2 * (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2Nn
    have hN1_real : (N₁ : ℝ) ≤ (N : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
    have hM_bound : 3 * (M + 1) < (N : ℝ) * (b - a) := by
      have h1 : 3 * (M + 1) < (N₁ : ℝ) * (b - a) := (div_lt_iff₀ hba_pos).mp hN₁; nlinarith
    have hpoly : (2 * (n : ℝ) + 1) * (N : ℝ) ≤ 3 * ((n : ℝ) - N) * (2 * (N : ℝ) + 3) := by
      nlinarith
    have hstep : 3 * ((M + 1) * (2 * (n : ℝ) + 1)) ≤
        3 * (((n : ℝ) - N) * ((b - a) * (2 * (N : ℝ) + 3))) :=
      calc 3 * ((M + 1) * (2 * (n : ℝ) + 1))
          ≤ ((N : ℝ) * (b - a)) * (2 * (n : ℝ) + 1) := by nlinarith
        _ = (b - a) * ((2 * (n : ℝ) + 1) * (N : ℝ)) := by ring
        _ ≤ (b - a) * (3 * ((n : ℝ) - N) * (2 * (N : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left hpoly hba_pos.le
        _ = 3 * (((n : ℝ) - N) * ((b - a) * (2 * (N : ℝ) + 3))) := by ring
    rw [← add_assoc]; linarith
  exact ⟨heven, tendsto_odd_atBot_of_even_atTop a b tendsto_harmonicReflectionSeq x₀ heven⟩

/-- For the closed-form telescoping sequence `harmonicReflectionSeq`, when `a ≠ b` the even and
odd subsequences diverge to `+∞` and `-∞` with signs determined by `sign(b - a)`. -/
theorem altRelaxedSeq_harmonicReflectionSeq_tendsto (a b x₀ : ℝ) :
    (a < b →
        Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n))
            Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n + 1))
            Filter.atTop Filter.atBot) ∧
      (b < a →
        Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n))
            Filter.atTop Filter.atBot ∧
          Filter.Tendsto (fun n ↦ altRelaxedSeq a b harmonicReflectionSeq x₀ (2 * n + 1))
            Filter.atTop Filter.atTop) := by
  refine ⟨fun hab ↦ altRelaxedSeq_harmonicReflectionSeq_tendsto_of_lt a b hab x₀, ?_⟩
  intro hba
  have hneg := altRelaxedSeq_harmonicReflectionSeq_tendsto_of_lt (-a) (-b) (neg_lt_neg hba) (-x₀)
  simp only [altRelaxedSeq_neg] at hneg
  exact ⟨Filter.tendsto_neg_atTop_iff.mp hneg.1, Filter.tendsto_neg_atBot_iff.mp hneg.2⟩

end NonSummableGaps

section OscillatingParameters

/-- Subsubsection 5.2.1: if `lam (2 * n) = 2 - rho n` with `rho n → 0` and `lam (2 * n + 1) = 1`,
then `x_{2(n+1)} = b` for all `n`, `x_{2n} → b`, `x_{2n+1} → 2a - b`, and `(x_n)` is bounded. -/
theorem altRelaxedSeq_even_reflect_odd_proj (a b : ℝ) {lam rho : ℕ → ℝ}
    (hlam_even : ∀ n, lam (2 * n) = 2 - rho n)
    (hlam_odd : ∀ n, lam (2 * n + 1) = 1)
    (hrho : Filter.Tendsto rho Filter.atTop (nhds 0)) (x₀ : ℝ) :
    (∀ n, altRelaxedSeq a b lam x₀ (2 * (n + 1)) = b) ∧
      Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n)) Filter.atTop (nhds b) ∧
      Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1))
        Filter.atTop (nhds (2 * a - b)) ∧
      Bornology.IsBounded (Set.range (altRelaxedSeq a b lam x₀)) := by
  have heven_succ : ∀ n, altRelaxedSeq a b lam x₀ (2 * (n + 1)) = b := fun n ↦ by
    rw [altRelaxedSeq_even_succ, gammaParam_def, driftParam_def, hlam_odd]; ring
  have heven_lim : Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n))
      Filter.atTop (nhds b) := by
    rw [Filter.tendsto_atTop']; intro s hs
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [heven_succ]; exact mem_of_mem_nhds hs
  have hodd_lim : Filter.Tendsto (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1))
      Filter.atTop (nhds (2 * a - b)) := by
    have hformula : ∀ n, altRelaxedSeq a b lam x₀ (2 * (n + 1) + 1) =
        (rho (n + 1) - 1) * b + (2 - rho (n + 1)) * a := fun n ↦ by
      rw [altRelaxedSeq_two_mul_add_one, heven_succ, hlam_even]; ring
    have hrho1 := hrho.comp (Filter.tendsto_add_atTop_nat 1)
    have hshift : Filter.Tendsto (fun n ↦ (rho (n + 1) - 1) * b + (2 - rho (n + 1)) * a)
        Filter.atTop (nhds ((0 - 1) * b + (2 - 0) * a)) :=
      ((hrho1.sub tendsto_const_nhds).mul_const b).add
        ((tendsto_const_nhds.sub hrho1).mul_const a)
    have hval : ((0 : ℝ) - 1) * b + (2 - 0) * a = 2 * a - b := by ring
    rw [hval] at hshift; rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact hshift.congr fun n ↦ (hformula n).symm
  have hsub : Set.range (altRelaxedSeq a b lam x₀) ⊆
      Set.range (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n)) ∪
        Set.range (fun n ↦ altRelaxedSeq a b lam x₀ (2 * n + 1)) := by
    rintro _ ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, by ring_nf⟩
    · exact Or.inr ⟨n, rfl⟩
  exact ⟨heven_succ, heven_lim, hodd_lim,
    (heven_lim.cauchySeq.isBounded_range.union hodd_lim.cauchySeq.isBounded_range).subset hsub⟩

/-- Triangular-block index `m` such that `m * (m + 1) ≤ n < (m + 1) * (m + 2)`. -/
@[expose] noncomputable def blockIndex (n : ℕ) : ℕ :=
  Nat.find (⟨n, by nlinarith⟩ : ∃ m, n < (m + 1) * (m + 2))

private theorem blockIndex_bounds (n : ℕ) :
    blockIndex n * (blockIndex n + 1) ≤ n ∧ n < (blockIndex n + 1) * (blockIndex n + 2) := by
  refine ⟨?_, Nat.find_spec (⟨n, by nlinarith⟩ : ∃ m, n < (m + 1) * (m + 2))⟩
  unfold blockIndex; generalize hk : Nat.find (⟨n, by nlinarith⟩ : ∃ m, n < (m + 1) * (m + 2)) = k
  cases k with
  | zero => simp
  | succ m =>
    have hnot := Nat.find_min (⟨n, by nlinarith⟩ : ∃ r, n < (r + 1) * (r + 2))
      (by rw [hk]; exact Nat.lt_succ_self m)
    have hmul : (m + 1) * (m + 2) = (m + 1) * (m + 1 + 1) := by ring
    omega

private theorem blockIndex_eq_of_bounds {m n : ℕ} (hlo : m * (m + 1) ≤ n)
    (hhi : n < (m + 1) * (m + 2)) : blockIndex n = m := by
  have ⟨hlo', hhi'⟩ := blockIndex_bounds n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (blockIndex n + 1) * (blockIndex n + 2) ≤ m * (m + 1) := by nlinarith
    omega
  · have hstep : (m + 1) * (m + 2) ≤ blockIndex n * (blockIndex n + 1) := by nlinarith
    omega

/-- Block-reset relaxation sequence from Subsubsection 5.2.2 of Bauschke and Tung
(`arXiv:2506.22553`), where block `m` (indices `m * (m + 1) + j` for `0 ≤ j ≤ 2 * m + 1`)
takes values `mu 0, …, mu (2 * m), 1`. -/
@[expose] noncomputable def blockResetSeq (mu : ℕ → ℝ) (n : ℕ) : ℝ :=
  let m := blockIndex n; let j := n - m * (m + 1); if j = 2 * m + 1 then 1 else mu j

/-- Definitional unfolding of `blockResetSeq`. -/
theorem blockResetSeq_def (mu : ℕ → ℝ) :
    blockResetSeq mu = fun n : ℕ ↦
      let m := blockIndex n; let j := n - m * (m + 1); if j = 2 * m + 1 then 1 else mu j := rfl

/-- Evaluation formula for `blockResetSeq`. -/
@[simp] theorem blockResetSeq_apply (mu : ℕ → ℝ) (n : ℕ) :
    blockResetSeq mu n =
      if n - blockIndex n * (blockIndex n + 1) = 2 * blockIndex n + 1 then 1
      else mu (n - blockIndex n * (blockIndex n + 1)) := rfl

/-- Inside block `m`, for `j ≤ 2 * m`, `blockResetSeq mu (m * (m + 1) + j) = mu j`. -/
theorem blockResetSeq_block_apply_of_le (mu : ℕ → ℝ) (m j : ℕ) (hj : j ≤ 2 * m) :
    blockResetSeq mu (m * (m + 1) + j) = mu j := by
  have hm := blockIndex_eq_of_bounds (m := m) (n := m * (m + 1) + j) (by omega) (by nlinarith)
  rw [blockResetSeq_apply, hm, Nat.add_sub_cancel_left, ite_eq_right_iff]; intro h; omega

/-- At the end of block `m`, `blockResetSeq mu (m * (m + 1) + (2 * m + 1)) = 1`. -/
theorem blockResetSeq_block_end (mu : ℕ → ℝ) (m : ℕ) :
    blockResetSeq mu (m * (m + 1) + (2 * m + 1)) = 1 := by
  have hm := blockIndex_eq_of_bounds (m := m) (n := m * (m + 1) + (2 * m + 1))
    (by omega) (by nlinarith)
  rw [blockResetSeq_apply, hm, Nat.add_sub_cancel_left, ite_eq_left_iff]
  intro h; exact False.elim (h rfl)

/-- For every `n ≥ 1`, `blockResetSeq mu (n * (n + 1) - 1) = 1`. -/
theorem blockResetSeq_pred_mul_succ (mu : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    blockResetSeq mu (n * (n + 1) - 1) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hid : (m + 1) * (m + 2) - 1 = m * (m + 1) + (2 * m + 1) := by
    have : (m + 1) * (m + 2) = m * (m + 1) + (2 * m + 1) + 1 := by ring
    omega
  rw [hid]; exact blockResetSeq_block_end mu m

/-- For every `n ≥ 1`, the block-reset trajectory hits `b` at index `n * (n + 1)`. -/
theorem altRelaxedSeq_blockReset_even_subseq (a b : ℝ) (mu : ℕ → ℝ) (x₀ : ℝ) {n : ℕ}
    (hn : 1 ≤ n) : altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1)) = b := by
  have hpred_eq : (n * (n + 1) - 1) + 1 = n * (n + 1) := by
    have hpos : 1 ≤ n * (n + 1) := Nat.mul_pos hn (by omega)
    omega
  have hodd : ¬ Even (n * (n + 1) - 1) := by
    have heven := Nat.even_mul_succ_self n; rw [← hpred_eq, Nat.even_add_one] at heven; exact heven
  rw [← hpred_eq, altRelaxedSeq_step, blockResetSeq_pred_mul_succ mu hn]; simp [hodd]

private theorem altRelaxedSeq_blockReset_within_block (a b : ℝ) (mu : ℕ → ℝ) (x₀ : ℝ)
    (m j : ℕ) (hj : j ≤ 2 * m + 1) :
    altRelaxedSeq a b (blockResetSeq mu) x₀ (m * (m + 1) + j) =
      altRelaxedSeq a b mu (altRelaxedSeq a b (blockResetSeq mu) x₀ (m * (m + 1))) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ 2 * m := Nat.le_of_succ_le_succ hj
    have hidx : m * (m + 1) + (j + 1) = (m * (m + 1) + j) + 1 := by ring
    have heven_iff : Even (m * (m + 1) + j) ↔ Even j := by
      simp [Nat.even_add, Nat.even_mul_succ_self]
    rw [hidx, altRelaxedSeq_step, altRelaxedSeq_step, ih (Nat.le_succ_of_le hj_le),
      blockResetSeq_block_apply_of_le mu m j hj_le]; simp only [heven_iff]

/-- Subsubsection 5.2.2: if `|altRelaxedSeq a b mu z₀ k| → +∞` for every starting point `z₀`,
then `|altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1) - 1)| → +∞`, so the block-reset
sequence is unbounded while `liminf_n |x_n| ≤ |b|`. -/
theorem altRelaxedSeq_blockReset_unbounded (a b : ℝ) {mu : ℕ → ℝ}
    (hmu : ∀ z₀ : ℝ, Filter.Tendsto (fun k ↦ |altRelaxedSeq a b mu z₀ k|) Filter.atTop Filter.atTop)
    (x₀ : ℝ) :
    Filter.Tendsto (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1) - 1)|)
        Filter.atTop Filter.atTop ∧
      ¬ Bornology.IsBounded (Set.range (altRelaxedSeq a b (blockResetSeq mu) x₀)) ∧
      Filter.liminf (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ n|) Filter.atTop ≤ |b| := by
  have hsubseq_top : Filter.Tendsto
      (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1) - 1)|)
      Filter.atTop Filter.atTop := by
    rw [← Filter.tendsto_add_atTop_iff_nat 2]
    refine ((hmu b).comp (tendsto_affine_nat_atTop 2 3 (by omega))).congr fun m ↦ ?_
    have hid : (m + 2) * (m + 3) - 1 = (m + 1) * (m + 2) + (2 * (m + 1) + 1) := by
      have : (m + 2) * (m + 3) = (m + 1) * (m + 2) + (2 * (m + 1) + 1) + 1 := by ring
      omega
    have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
    dsimp only [Function.comp_apply]
    rw [hid, altRelaxedSeq_blockReset_within_block a b mu x₀ (m + 1) (2 * (m + 1) + 1) le_rfl,
      altRelaxedSeq_blockReset_even_subseq a b mu x₀ (by omega), hidx]
  have hunbounded :
      ¬ Bornology.IsBounded (Set.range (altRelaxedSeq a b (blockResetSeq mu) x₀)) := by
    intro hbdd; rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbdd
    rcases hbdd with ⟨R, hR⟩
    rcases (hsubseq_top.eventually (Filter.eventually_gt_atTop R)).exists with ⟨n, hn⟩
    have hmem : |altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1) - 1)| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        hR ⟨n * (n + 1) - 1, rfl⟩
    linarith
  have hliminf : Filter.liminf (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ n|)
      Filter.atTop ≤ |b| := by
    have hfreq : ∃ᶠ n in Filter.atTop, |altRelaxedSeq a b (blockResetSeq mu) x₀ n| ≤ |b| := by
      rw [Filter.frequently_atTop]; intro N
      refine ⟨(N + 1) * (N + 2), by nlinarith, ?_⟩
      rw [altRelaxedSeq_blockReset_even_subseq a b mu x₀ (by omega)]
    simpa only [Filter.limsup_const] using Filter.liminf_le_limsup_of_frequently_le hfreq
      (Filter.isBoundedUnder_of ⟨(0 : ℝ), fun _ ↦ abs_nonneg _⟩)
      (Filter.isBoundedUnder_of ⟨|b|, fun _ : ℕ ↦ le_rfl⟩)
  exact ⟨hsubseq_top, hunbounded, hliminf⟩

/-- Concrete instantiation of Subsubsection 5.2.2 with `mu n = 2 - 1 / 2 ^ (n + 1)` and `a ≠ b`. -/
theorem altRelaxedSeq_blockReset_geometric_unbounded {a b : ℝ} (hab : a ≠ b) (x₀ : ℝ) :
    let mu : ℕ → ℝ := fun n ↦ 2 - 1 / (2 : ℝ) ^ (n + 1)
    Filter.Tendsto (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ (n * (n + 1) - 1)|)
        Filter.atTop Filter.atTop ∧
      ¬ Bornology.IsBounded (Set.range (altRelaxedSeq a b (blockResetSeq mu) x₀)) ∧
      Filter.liminf (fun n ↦ |altRelaxedSeq a b (blockResetSeq mu) x₀ n|) Filter.atTop ≤ |b| := by
  intro mu; refine altRelaxedSeq_blockReset_unbounded a b (fun z₀ ↦ ?_) x₀
  have hmu1 : ∀ n, 1 < mu n := fun n ↦ by
    have hp : (1 : ℝ) / (2 : ℝ) ^ (n + 1) < 1 := by
      rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    simp only [mu]; linarith
  have hmu2 : ∀ n, mu n < 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
    simp only [mu]; linarith
  have hlim : Filter.Tendsto mu Filter.atTop (nhds 2) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have heq : mu = fun n : ℕ ↦ 2 - ((1 : ℝ) / 2) ^ (n + 1) := by ext n; simp [mu, one_div, inv_pow]
    rw [heq]; simpa using tendsto_const_nhds.sub hpow
  have heps : Summable (epsParam mu) := by
    have heq : epsParam mu = fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1) := by
      ext n; simp [epsParam_def, mu, one_div, inv_pow]
    rw [heq]; exact summable_geometric_two.comp_injective (add_left_injective 1)
  have hsub := altRelaxedSeq_tendsto_of_summable a b hmu1 hmu2 hlim heps z₀
  have habs_even_odd :
      Filter.Tendsto (fun n ↦ |altRelaxedSeq a b mu z₀ (2 * n)|) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n ↦ |altRelaxedSeq a b mu z₀ (2 * n + 1)|)
          Filter.atTop Filter.atTop := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨Filter.tendsto_abs_atTop_atTop.comp (hsub.1 hlt).1,
        Filter.tendsto_abs_atBot_atTop.comp (hsub.1 hlt).2⟩
    · exact ⟨Filter.tendsto_abs_atBot_atTop.comp (hsub.2 hgt).1,
        Filter.tendsto_abs_atTop_atTop.comp (hsub.2 hgt).2⟩
  rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atTop]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp habs_even_odd.1 M)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp habs_even_odd.2 M)
  refine ⟨2 * max N₁ N₂ + 1, fun k hk ↦ ?_⟩
  rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simpa [two_mul] using hN₁ n (by omega)
  · exact hN₂ n (by omega)

/-- Section 5.3 summary remark: when `x₀ = a = b`, `altRelaxedSeq a a lam a` is constant. -/
theorem altRelaxedSeq_const_of_eq (a : ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    altRelaxedSeq a a lam a n = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altRelaxedSeq_step, ih]
    split_ifs <;> ring

end OscillatingParameters

end Papers.arxiv_2506_22553
