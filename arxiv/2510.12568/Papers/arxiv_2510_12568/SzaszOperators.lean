module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2510_12568.FunctionSpaces
public import Papers.arxiv_2510_12568.PowerSeriesMethod

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Szász–Mirakjan Operators, Holhoş Exponential Bounds, and Alternating-Sign Example

This module formalizes the Szász–Mirakjan positive linear operators on `C_*[0, ∞)`, their exact
action on exponential test functions, Holhoş's exponential approximation bounds (including the
sharp vanishing bound for `φ_2`), and the alternating-sign operator family from Example 1 of
Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type theorems including exponential test functions
on infinite intervals through power series convergence"* (`arXiv:2510.12568`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2510_12568.szaszOp`: the Szász–Mirakjan positive linear operator
  `S_n : CConv →ₚ[ℝ] CConv` for `n : ℕ+`, with continuity, boundedness, preservation of limits at
  infinity (`szaszOp_cConvLim`), and exact evaluations on `expTestFun ν` (`szaszOp_expTestFun`,
  `szaszOp_expTestFun_zero`, `szaszOp_expTestFun_one`, `szaszOp_expTestFun_two`).
* `Papers.arxiv_2510_12568.holhosBeta` and `Papers.arxiv_2510_12568.holhosEta`: the
  exponential moment parameters `β_m = m (1 - e^{-1/m})` and `θ_m = (m/2) (1 - e^{-2/m})`, with
  bounds `0 < β_m < 1`, `0 < θ_m < 1`, and limits `β_m → 1`, `θ_m → 1`.
* `Papers.arxiv_2510_12568.holhosBeta_exp_sub_le` and
  `Papers.arxiv_2510_12568.holhosEta_exp_sub_le`: Holhoş's uniform exponential bounds for `φ_1`
  and the sharp vanishing bound `(1 - θ_m^2) / (2 e θ_m)` for `φ_2`, yielding uniform
  convergence `‖szaszOp ⟨m + 1, _⟩ (expTestFun ν) - expTestFun ν‖ → 0` for `ν = 0, 1, 2`.
* `Papers.arxiv_2510_12568.nonnegSMulPLM`, `Papers.arxiv_2510_12568.altSign`, and
  `Papers.arxiv_2510_12568.example1Op`: the alternating-sign operators
  `L_m = (1 + (-1)^m) S_{m+1} : CConv →ₚ[ℝ] BConv` from Example 1, proofs that
  `‖L_m φ_0 - φ_0‖ = 1` does not tend to `0`, Borel nullity of `(-1)^m`
  (`borelMethod_altSign_isConvergentTo_zero`), and Borel convergence of `L_m φ_ν` to `φ_ν` for
  `ν = 0, 1, 2` (`tendsto_borel_example1Op_expTestFun`).

## Source correspondence

* Section 3, Eqs. (3.7)–(3.10) (`main.tex:420-435`) and Example 1 (`main.tex:398-478`):
  `szaszOp`, `szaszOp_expTestFun_zero`, `szaszOp_expTestFun_one`, `szaszOp_expTestFun_two`,
  `altSign`, `example1Op`, `example1Op_not_tendsto_zero`,
  `borelMethod_altSign_isConvergentTo_zero`, `tendsto_borel_example1Op_expTestFun`.
* Section 4, Example 2, Eqs. (4.17) and (4.19) (`main.tex:850-890`):
  `holhosBeta`, `holhosEta`, `holhosBeta_exp_sub_le_mid`, `holhosBeta_exp_sub_le`,
  `holhosEta_exp_sub_le_mid`, `holhosEta_exp_sub_le`.

## Formalization Notes

* Eq. (4.19) (`main.tex:886-890`, Section 4) bounds `e^{-2 ξ θ_m} - e^{-2 ξ}` by
  `(4 - θ_m^2) / (4 e θ_m)`, which tends to `3 / (4 e) ≠ 0` (`tendsto_holhosEta_paperExpr`)
  rather than `0`. Applying Eq. (4.17) (`main.tex:850-854`) to `2 ξ` and `θ_m` yields the sharp
  vanishing bound `(1 - θ_m^2) / (2 e θ_m) → 0` (`holhosEta_exp_sub_le`,
  `tendsto_holhosEta_bound_zero`).
-/

public section

noncomputable section

open Filter Finset Metric Set Topology

open scoped Nat

namespace Papers.arxiv_2510_12568

/-! ### 1. Szász–Mirakjan Operators on `C_*[0, ∞)` -/

/-- The `k`-th unnormalized Szász–Mirakjan summand `f(k / n) * ((n * ξ)^k / k!)`. -/
@[nolint defsWithUnderscore]
def szaszTerm (n : ℕ+) (f : CConv) (ξ : ℝ) (k : ℕ) : ℝ :=
  f.1 ⟨(k : ℝ) / (n : ℝ), Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))⟩ *
    (((n : ℝ) * ξ) ^ k / (k ! : ℝ))

/-- Definitional unfolding of `szaszTerm`. -/
theorem szaszTerm_def (n : ℕ+) (f : CConv) (ξ : ℝ) (k : ℕ) :
    szaszTerm n f ξ k =
      f.1 ⟨(k : ℝ) / (n : ℝ),
          Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))⟩ *
        (((n : ℝ) * ξ) ^ k / (k ! : ℝ)) := by
  rfl

/-- The pointwise Szász–Mirakjan transform `e^{-n ξ} ∑' k, f(k / n) * ((n ξ)^k / k!)` on `[0, ∞)`.
-/
@[nolint defsWithUnderscore]
def szaszFun (n : ℕ+) (f : CConv) (ξ : HalfLine) : ℝ :=
  Real.exp (-((n : ℝ) * (ξ : ℝ))) * ∑' k : ℕ, szaszTerm n f (ξ : ℝ) k

/-- Definitional unfolding of `szaszFun`. -/
theorem szaszFun_def (n : ℕ+) (f : CConv) (ξ : HalfLine) :
    szaszFun n f ξ =
      Real.exp (-((n : ℝ) * (ξ : ℝ))) * ∑' k : ℕ, szaszTerm n f (ξ : ℝ) k := by
  rfl

/-- Termwise absolute summability of the Szász–Mirakjan series for every `n : ℕ+`, `f : CConv`,
and `ξ : ℝ`. -/
theorem summable_szaszTerm (n : ℕ+) (f : CConv) (ξ : ℝ) :
    Summable (szaszTerm n f ξ) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial |(n : ℝ) * ξ|).mul_left ‖f‖) fun k ↦ ?_
  have hfac : |(k ! : ℝ)| = (k ! : ℝ) := abs_of_pos (Nat.cast_pos.2 (Nat.factorial_pos k))
  rw [szaszTerm_def, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
  exact mul_le_mul_of_nonneg_right (cConv_abs_apply_le_norm f _) (by positivity)

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' k : ℕ, x ^ k / (k ! : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Uniform pointwise bound `|S_n f(ξ)| ≤ ‖f‖` on `[0, ∞)`. -/
theorem abs_szaszFun_le_norm (n : ℕ+) (f : CConv) (ξ : HalfLine) :
    |szaszFun n f ξ| ≤ ‖f‖ := by
  have hnx : 0 ≤ (n : ℝ) * (ξ : ℝ) := mul_nonneg (Nat.cast_nonneg n) ξ.2
  have hdom : Summable (fun k : ℕ ↦ ‖f‖ * (((n : ℝ) * (ξ : ℝ)) ^ k / (k ! : ℝ))) :=
    (Real.summable_pow_div_factorial ((n : ℝ) * (ξ : ℝ))).mul_left ‖f‖
  have hnorm_le : ∀ k : ℕ,
      ‖szaszTerm n f (ξ : ℝ) k‖ ≤ ‖f‖ * (((n : ℝ) * (ξ : ℝ)) ^ k / (k ! : ℝ)) := by
    intro k
    rw [szaszTerm_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (pow_nonneg hnx k) (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_right (cConv_abs_apply_le_norm f _) (by positivity)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖szaszTerm n f (ξ : ℝ) k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hdom
  have htsum_le : |∑' k : ℕ, szaszTerm n f (ξ : ℝ) k| ≤
      ‖f‖ * Real.exp ((n : ℝ) * (ξ : ℝ)) := by
    calc |∑' k : ℕ, szaszTerm n f (ξ : ℝ) k|
        ≤ ∑' k : ℕ, ‖szaszTerm n f (ξ : ℝ) k‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖f‖ * (((n : ℝ) * (ξ : ℝ)) ^ k / (k ! : ℝ)) :=
          Summable.tsum_le_tsum hnorm_le hnorm_sum hdom
      _ = ‖f‖ * Real.exp ((n : ℝ) * (ξ : ℝ)) := by
          rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]
  rw [szaszFun_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-((n : ℝ) * (ξ : ℝ))) * |∑' k : ℕ, szaszTerm n f (ξ : ℝ) k|
      ≤ Real.exp (-((n : ℝ) * (ξ : ℝ))) * (‖f‖ * Real.exp ((n : ℝ) * (ξ : ℝ))) :=
        mul_le_mul_of_nonneg_left htsum_le (Real.exp_pos _).le
    _ = ‖f‖ := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Continuity of `ξ ↦ S_n f(ξ)` on `[0, ∞)` by uniform convergence on bounded intervals `[0, M]`.
-/
theorem continuous_szaszFun (n : ℕ+) (f : CConv) : Continuous (szaszFun n f) := by
  have hcont_exp : Continuous (fun ξ : HalfLine ↦ Real.exp (-((n : ℝ) * (ξ : ℝ)))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg
  refine hcont_exp.mul (continuous_iff_continuousAt.mpr fun ξ₀ ↦ ?_)
  set M : ℝ := (ξ₀ : ℝ) + 1
  let s : Set HalfLine := {ξ : HalfLine | (ξ : ℝ) ≤ M}
  have hs_nhds : s ∈ 𝓝 ξ₀ := by
    have hopen : IsOpen {ξ : HalfLine | (ξ : ℝ) < M} :=
      isOpen_Iio.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun ξ (hξ : (ξ : ℝ) < M) ↦
      (le_of_lt hξ : (ξ : ℝ) ≤ M)
    change (ξ₀ : ℝ) < (ξ₀ : ℝ) + 1
    linarith
  have hcontOn : ContinuousOn (fun ξ : HalfLine ↦ ∑' k : ℕ, szaszTerm n f (ξ : ℝ) k) s := by
    refine continuousOn_tsum (u := fun k : ℕ ↦ ‖f‖ * (((n : ℝ) * M) ^ k / (k ! : ℝ)))
      (fun k ↦ ?_) ((Real.summable_pow_div_factorial ((n : ℝ) * M)).mul_left ‖f‖)
      fun k ξ hξ ↦ ?_
    · refine Continuous.continuousOn ?_
      exact continuous_const.mul
        ((continuous_const.mul continuous_subtype_val).pow k |>.div_const _)
    · have hnx : 0 ≤ (n : ℝ) * (ξ : ℝ) := mul_nonneg (Nat.cast_nonneg n) ξ.2
      have hnx_le : (n : ℝ) * (ξ : ℝ) ≤ (n : ℝ) * M :=
        mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg n)
      rw [szaszTerm_def, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (pow_nonneg hnx k) (Nat.cast_nonneg _))]
      exact mul_le_mul (cConv_abs_apply_le_norm f _)
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hnx hnx_le k) (Nat.cast_nonneg _))
        (by positivity) (norm_nonneg f)
  exact (hcontOn ξ₀ (by change (ξ₀ : ℝ) ≤ (ξ₀ : ℝ) + 1; linarith)).continuousAt hs_nhds

/-- Convergence at infinity: `S_n f(ξ) → cConvLim f` as `ξ → ∞` along `[0, ∞)`. -/
theorem tendsto_szaszFun_cConvLim (n : ℕ+) (f : CConv) :
    Tendsto (szaszFun n f) (Filter.comap Subtype.val atTop) (𝓝 (cConvLim f)) := by
  rw [tendsto_comap_halfLine_iff_forall]
  intro ε hε
  obtain ⟨T, hT0, hT⟩ := tendsto_comap_halfLine_iff_forall.mp (tendsto_cConvLim f) (ε / 2)
    (by positivity)
  set K : ℕ := ⌊(n : ℝ) * T⌋₊ + 1
  let headFn : ℝ → ℝ := fun ξ ↦
    ∑ k ∈ Finset.range K,
      (2 * ‖f‖ / (k ! : ℝ)) * (((n : ℝ) * ξ) ^ k * Real.exp (-((n : ℝ) * ξ)))
  have hhead_lim : Tendsto headFn atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _k ∈ Finset.range K, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum (Finset.range K) fun k _ ↦ ?_
    have hmul : Tendsto (fun ξ : ℝ ↦ (n : ℝ) * ξ) atTop atTop :=
      tendsto_id.const_mul_atTop (Nat.cast_pos.2 n.pos)
    have hk : Tendsto (fun ξ : ℝ ↦ ((n : ℝ) * ξ) ^ k * Real.exp (-((n : ℝ) * ξ))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hmul
    simpa only [mul_zero] using hk.const_mul (2 * ‖f‖ / (k ! : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (hhead_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨max 0 M₀, le_max_left 0 M₀, fun ξ hξ hM ↦ ?_⟩
  have hM₀_le : M₀ ≤ ξ := (le_max_right 0 M₀).trans hM
  have hnx : 0 ≤ (n : ℝ) * ξ := mul_nonneg (Nat.cast_nonneg n) hξ
  let a : ℕ → ℝ := fun k ↦
    (f.1 ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ - cConvLim f) *
      (((n : ℝ) * ξ) ^ k / (k ! : ℝ))
  have ha_sum : Summable a := by
    have hL : Summable (fun k : ℕ ↦ cConvLim f * (((n : ℝ) * ξ) ^ k / (k ! : ℝ))) :=
      (Real.summable_pow_div_factorial ((n : ℝ) * ξ)).mul_left (cConvLim f)
    simpa only [a, sub_mul, szaszTerm_def] using (summable_szaszTerm n f ξ).sub hL
  have hdiff_eq : szaszFun n f ⟨ξ, hξ⟩ - cConvLim f =
      Real.exp (-((n : ℝ) * ξ)) * ∑' k : ℕ, a k := by
    have hL_sum : (∑' k : ℕ, cConvLim f * (((n : ℝ) * ξ) ^ k / (k ! : ℝ))) =
        cConvLim f * Real.exp ((n : ℝ) * ξ) := by
      rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]
    have hL_term : Summable (fun k : ℕ ↦ cConvLim f * (((n : ℝ) * ξ) ^ k / (k ! : ℝ))) :=
      (Real.summable_pow_div_factorial ((n : ℝ) * ξ)).mul_left (cConvLim f)
    have htsum_sub : (∑' k : ℕ, a k) =
        (∑' k : ℕ, szaszTerm n f ξ k) - cConvLim f * Real.exp ((n : ℝ) * ξ) := by
      rw [← hL_sum, ← (summable_szaszTerm n f ξ).tsum_sub hL_term]
      exact tsum_congr fun k ↦ by simp only [a, szaszTerm_def, sub_mul]
    rw [szaszFun_def, htsum_sub, mul_sub]
    congr 1
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _), ← ha_sum.sum_add_tsum_nat_add K]
  have hhead_bound :
      Real.exp (-((n : ℝ) * ξ)) * |∑ k ∈ Finset.range K, a k| < ε / 2 := by
    have hsum_abs : |∑ k ∈ Finset.range K, a k| ≤
        ∑ k ∈ Finset.range K, (2 * ‖f‖) * (((n : ℝ) * ξ) ^ k / (k ! : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hnx k) (Nat.cast_nonneg _))]
      have hcoef :
          |f.1 ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ -
              cConvLim f| ≤ 2 * ‖f‖ := by
        calc |f.1 ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩ -
                cConvLim f|
            ≤ |f.1 ⟨(k : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)⟩| +
                |cConvLim f| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (cConv_abs_apply_le_norm f _) (abs_cConvLim_le_norm f)
          _ = 2 * ‖f‖ := by ring
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hrewrite :
        Real.exp (-((n : ℝ) * ξ)) *
            ∑ k ∈ Finset.range K, (2 * ‖f‖) * (((n : ℝ) * ξ) ^ k / (k ! : ℝ)) =
          headFn ξ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    calc Real.exp (-((n : ℝ) * ξ)) * |∑ k ∈ Finset.range K, a k|
        ≤ Real.exp (-((n : ℝ) * ξ)) *
            ∑ k ∈ Finset.range K, (2 * ‖f‖) * (((n : ℝ) * ξ) ^ k / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_abs (Real.exp_pos _).le
      _ = headFn ξ := hrewrite
      _ < ε / 2 := hM₀ ξ hM₀_le
  have htail_bound :
      Real.exp (-((n : ℝ) * ξ)) * |∑' j : ℕ, a (j + K)| ≤ ε / 2 := by
    have hdom_shift : Summable (fun j : ℕ ↦ (ε / 2) * (((n : ℝ) * ξ) ^ (j + K) / ((j + K)! : ℝ))) :=
      ((summable_nat_add_iff K).2 (Real.summable_pow_div_factorial ((n : ℝ) * ξ))).mul_left (ε / 2)
    have hterm_le : ∀ j : ℕ,
        ‖a (j + K)‖ ≤ (ε / 2) * (((n : ℝ) * ξ) ^ (j + K) / ((j + K)! : ℝ)) := by
      intro j
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 n.pos
      have hnT_lt : (n : ℝ) * T < ((j + K : ℕ) : ℝ) := by
        have h1 : (n : ℝ) * T < (K : ℝ) := by
          simpa only [K, Nat.cast_add, Nat.cast_one] using
            Nat.lt_floor_add_one ((n : ℝ) * T)
        have h2 : (K : ℝ) ≤ ((j + K : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left K j
        exact h1.trans_le h2
      have hT_le : T ≤ ((j + K : ℕ) : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).2 (by linarith)
      have hsmall := hT (((j + K : ℕ) : ℝ) / (n : ℝ)) (by positivity) hT_le
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (pow_nonneg hnx _) (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_right hsmall.le (by positivity)
    have ha_shift_norm : Summable (fun j : ℕ ↦ ‖a (j + K)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_shift
    have htail_sum_le :
        (∑' j : ℕ, ((n : ℝ) * ξ) ^ (j + K) / ((j + K)! : ℝ)) ≤ Real.exp ((n : ℝ) * ξ) := by
      rw [← tsum_pow_div_factorial_eq_exp,
        ← (Real.summable_pow_div_factorial ((n : ℝ) * ξ)).sum_add_tsum_nat_add K]
      have hhead_nonneg : 0 ≤ ∑ k ∈ Finset.range K, ((n : ℝ) * ξ) ^ k / (k ! : ℝ) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hnx k) (Nat.cast_nonneg (k !))
      linarith
    have htsum_abs : |∑' j : ℕ, a (j + K)| ≤ (ε / 2) * Real.exp ((n : ℝ) * ξ) := by
      calc |∑' j : ℕ, a (j + K)|
          ≤ ∑' j : ℕ, ‖a (j + K)‖ := norm_tsum_le_tsum_norm ha_shift_norm
        _ ≤ ∑' j : ℕ, (ε / 2) * (((n : ℝ) * ξ) ^ (j + K) / ((j + K)! : ℝ)) :=
            Summable.tsum_le_tsum hterm_le ha_shift_norm hdom_shift
        _ = (ε / 2) * ∑' j : ℕ, ((n : ℝ) * ξ) ^ (j + K) / ((j + K)! : ℝ) := tsum_mul_left
        _ ≤ (ε / 2) * Real.exp ((n : ℝ) * ξ) :=
            mul_le_mul_of_nonneg_left htail_sum_le (by positivity)
    calc Real.exp (-((n : ℝ) * ξ)) * |∑' j : ℕ, a (j + K)|
        ≤ Real.exp (-((n : ℝ) * ξ)) * ((ε / 2) * Real.exp ((n : ℝ) * ξ)) :=
          mul_le_mul_of_nonneg_left htsum_abs (Real.exp_pos _).le
      _ = ε / 2 := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc Real.exp (-((n : ℝ) * ξ)) * |∑ k ∈ Finset.range K, a k + ∑' j : ℕ, a (j + K)|
      ≤ Real.exp (-((n : ℝ) * ξ)) *
          (|∑ k ∈ Finset.range K, a k| + |∑' j : ℕ, a (j + K)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp (-((n : ℝ) * ξ)) * |∑ k ∈ Finset.range K, a k| +
          Real.exp (-((n : ℝ) * ξ)) * |∑' j : ℕ, a (j + K)| := by rw [mul_add]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hhead_bound htail_bound
    _ = ε := add_halves ε

/-- `szaszFun n f` admits a finite limit at infinity. -/
theorem convAtInftyFun_szaszFun (n : ℕ+) (f : CConv) : ConvAtInftyFun (szaszFun n f) :=
  ⟨cConvLim f, tendsto_szaszFun_cConvLim n f⟩

/-- The `n`-th Szász–Mirakjan positive linear operator `S_n : C_*[0, ∞) →ₚ[ℝ] C_*[0, ∞)` for
`n : ℕ+`. -/
@[nolint defsWithUnderscore]
def szaszOp (n : ℕ+) : CConv →ₚ[ℝ] CConv where
  toFun f :=
    cConvOfContinuousTendsto (szaszFun n f) (continuous_szaszFun n f)
      (convAtInftyFun_szaszFun n f)
  map_add' f g := by
    ext ξ
    change (cConvOfContinuousTendsto (szaszFun n (f + g)) (continuous_szaszFun n (f + g))
        (convAtInftyFun_szaszFun n (f + g))).1 ξ =
      (cConvOfContinuousTendsto (szaszFun n f) (continuous_szaszFun n f)
        (convAtInftyFun_szaszFun n f)).1 ξ +
      (cConvOfContinuousTendsto (szaszFun n g) (continuous_szaszFun n g)
        (convAtInftyFun_szaszFun n g)).1 ξ
    simp only [cConvOfContinuousTendsto_apply, szaszFun_def]
    have hadd : (∑' k : ℕ, szaszTerm n (f + g) (ξ : ℝ) k) =
        (∑' k : ℕ, szaszTerm n f (ξ : ℝ) k) + (∑' k : ℕ, szaszTerm n g (ξ : ℝ) k) := by
      rw [← (summable_szaszTerm n f (ξ : ℝ)).tsum_add (summable_szaszTerm n g (ξ : ℝ))]
      refine tsum_congr fun k ↦ ?_
      simp only [szaszTerm_def, Submodule.coe_add, FunLike.coe_add, Pi.add_apply, add_mul]
    rw [hadd, mul_add]
  map_smul' c f := by
    ext ξ
    change (cConvOfContinuousTendsto (szaszFun n (c • f)) (continuous_szaszFun n (c • f))
        (convAtInftyFun_szaszFun n (c • f))).1 ξ =
      c * (cConvOfContinuousTendsto (szaszFun n f) (continuous_szaszFun n f)
        (convAtInftyFun_szaszFun n f)).1 ξ
    simp only [cConvOfContinuousTendsto_apply, szaszFun_def, szaszTerm_def, Submodule.coe_smul,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [tsum_mul_left]
    ring
  monotone' f g hfg := by
    intro ξ
    change (cConvOfContinuousTendsto (szaszFun n f) (continuous_szaszFun n f)
        (convAtInftyFun_szaszFun n f)).1 ξ ≤
      (cConvOfContinuousTendsto (szaszFun n g) (continuous_szaszFun n g)
        (convAtInftyFun_szaszFun n g)).1 ξ
    simp only [cConvOfContinuousTendsto_apply, szaszFun_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_szaszTerm n f (ξ : ℝ))
      (summable_szaszTerm n g (ξ : ℝ))
    have hnx : 0 ≤ (n : ℝ) * (ξ : ℝ) := mul_nonneg (Nat.cast_nonneg n) ξ.2
    exact mul_le_mul_of_nonneg_right
      (hfg ⟨(k : ℝ) / (n : ℝ),
        Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))⟩)
      (div_nonneg (pow_nonneg hnx k) (Nat.cast_nonneg _))

/-- Characterization of `szaszOp` in terms of `szaszFun`. -/
theorem szaszOp_apply_eq_szaszFun (n : ℕ+) (f : CConv) (ξ : HalfLine) :
    (szaszOp n f).1 ξ = szaszFun n f ξ := by
  change (cConvOfContinuousTendsto (szaszFun n f) (continuous_szaszFun n f)
    (convAtInftyFun_szaszFun n f)).1 ξ = szaszFun n f ξ
  exact cConvOfContinuousTendsto_apply _ _ _ _

/-- Pointwise evaluation formula for `szaszOp`. -/
@[simp, grind =]
theorem szaszOp_apply (n : ℕ+) (f : CConv) (ξ : HalfLine) :
    (szaszOp n f).1 ξ =
      Real.exp (-((n : ℝ) * (ξ : ℝ))) *
        ∑' k : ℕ, f.1 ⟨(k : ℝ) / (n : ℝ),
            Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))⟩ *
          (((n : ℝ) * (ξ : ℝ)) ^ k / (k ! : ℝ)) := by
  rw [szaszOp_apply_eq_szaszFun, szaszFun_def]
  simp_rw [szaszTerm_def]

/-- Contraction bound `‖szaszOp n f‖ ≤ ‖f‖`. -/
theorem szaszOp_norm_apply_le (n : ℕ+) (f : CConv) : ‖szaszOp n f‖ ≤ ‖f‖ :=
  cConv_norm_le_iff.mpr fun ξ ↦ by
    rw [szaszOp_apply_eq_szaszFun]
    exact abs_szaszFun_le_norm n f ξ

/-- `szaszOp n` preserves the limit at infinity. -/
@[simp]
theorem szaszOp_cConvLim (n : ℕ+) (f : CConv) : cConvLim (szaszOp n f) = cConvLim f :=
  cConvLim_eq_of_tendsto ((tendsto_szaszFun_cConvLim n f).congr fun _ ↦
    (szaszOp_apply_eq_szaszFun n f _).symm)

/-- Exact evaluation of `szaszOp n` on any exponential test function `expTestFun ν`. -/
theorem szaszOp_expTestFun (n : ℕ+) (ν : ℕ) (ξ : HalfLine) :
    (szaszOp n (expTestFun ν)).1 ξ =
      Real.exp ((n : ℝ) * (ξ : ℝ) * (Real.exp (-((ν : ℝ) / (n : ℝ))) - 1)) := by
  rw [szaszOp_apply]
  have hterm : (fun k : ℕ ↦
      (expTestFun ν).1 ⟨(k : ℝ) / (n : ℝ),
          Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))⟩ *
        (((n : ℝ) * (ξ : ℝ)) ^ k / (k ! : ℝ))) =
      fun k : ℕ ↦ ((n : ℝ) * (ξ : ℝ) * Real.exp (-((ν : ℝ) / (n : ℝ)))) ^ k / (k ! : ℝ) := by
    ext k
    rw [expTestFun_apply]
    have hexp : Real.exp (-((ν : ℝ) * ((k : ℝ) / (n : ℝ)))) =
        (Real.exp (-((ν : ℝ) / (n : ℝ)))) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp, mul_pow, mul_pow]
    ring
  rw [hterm, tsum_pow_div_factorial_eq_exp, ← Real.exp_add]
  congr 1
  ring

/-- `szaszOp n` fixes the constant exponential test function `expTestFun 0`. -/
theorem szaszOp_expTestFun_zero (n : ℕ+) : szaszOp n (expTestFun 0) = expTestFun 0 := by
  ext ξ
  rw [szaszOp_expTestFun]
  simp

/-- `S_n 1 = 1`. -/
@[simp]
theorem szaszOp_one (n : ℕ+) : szaszOp n 1 = 1 := by
  simpa only [expTestFun_zero] using szaszOp_expTestFun_zero n

/-- Exact formula for `szaszOp n (expTestFun 1)`. -/
theorem szaszOp_expTestFun_one (n : ℕ+) (ξ : HalfLine) :
    (szaszOp n (expTestFun 1)).1 ξ =
      Real.exp ((n : ℝ) * (ξ : ℝ) * (Real.exp (-1 / (n : ℝ)) - 1)) := by
  simpa only [Nat.cast_one, neg_div] using szaszOp_expTestFun n 1 ξ

/-- Exact formula for `szaszOp n (expTestFun 2)`. -/
theorem szaszOp_expTestFun_two (n : ℕ+) (ξ : HalfLine) :
    (szaszOp n (expTestFun 2)).1 ξ =
      Real.exp ((n : ℝ) * (ξ : ℝ) * (Real.exp (-2 / (n : ℝ)) - 1)) := by
  simpa only [Nat.cast_ofNat, neg_div] using szaszOp_expTestFun n 2 ξ

/-! ### 2. Holhoş Parameters and Uniform Exponential Convergence Bounds -/

/-- Holhoş parameter `β_m = m (1 - e^{-1/m})`. -/
@[expose, nolint defsWithUnderscore] def holhosBeta (m : ℕ) : ℝ :=
  (m : ℝ) * (1 - Real.exp (-1 / (m : ℝ)))

/-- Definitional unfolding of `holhosBeta`. -/
theorem holhosBeta_def (m : ℕ) :
    holhosBeta m = (m : ℝ) * (1 - Real.exp (-1 / (m : ℝ))) := rfl

/-- Holhoş parameter `θ_m = (m / 2) (1 - e^{-2/m})`. -/
@[expose, nolint defsWithUnderscore] def holhosEta (m : ℕ) : ℝ :=
  ((m : ℝ) / 2) * (1 - Real.exp (-2 / (m : ℝ)))

/-- Definitional unfolding of `holhosEta`. -/
theorem holhosEta_def (m : ℕ) :
    holhosEta m = ((m : ℝ) / 2) * (1 - Real.exp (-2 / (m : ℝ))) := rfl

private noncomputable def holhosRatio (u : ℝ) : ℝ := (1 - Real.exp (-u)) / u

private lemma holhosRatio_pos {u : ℝ} (hu : 0 < u) : 0 < holhosRatio u :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))) hu

private lemma holhosRatio_lt_one {u : ℝ} (hu : 0 < u) : holhosRatio u < 1 := by
  have hlt : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  exact (div_lt_one hu).mpr (by linarith)

private lemma inv_one_add_le_holhosRatio {u : ℝ} (hu : 0 < u) :
    (1 + u)⁻¹ ≤ holhosRatio u := by
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by linarith) hexp).trans_eq (by ring_nf)
  have hsub : u / (1 + u) ≤ 1 - Real.exp (-u) := by
    have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [(by linarith : (1 + u : ℝ) ≠ 0)]
      ring
    linarith
  calc (1 + u)⁻¹ = (u / (1 + u)) / u := by
        field_simp [hu.ne', (by linarith : (1 + u : ℝ) ≠ 0)]
    _ ≤ (1 - Real.exp (-u)) / u := div_le_div_of_nonneg_right hsub hu.le

private lemma holhosRatio_eq_holhosBeta {m : ℕ} (hm : 1 ≤ m) :
    holhosBeta m = holhosRatio (1 / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [holhosBeta_def, holhosRatio]
  field_simp [hm_ne]

private lemma holhosRatio_eq_holhosEta {m : ℕ} (hm : 1 ≤ m) :
    holhosEta m = holhosRatio (2 / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [holhosEta_def, holhosRatio]
  field_simp [hm_ne]

/-- Strict positivity `0 < holhosBeta m` for `m ≥ 1`. -/
theorem holhosBeta_pos {m : ℕ} (hm : 1 ≤ m) : 0 < holhosBeta m := by
  rw [holhosRatio_eq_holhosBeta hm]
  exact holhosRatio_pos (by positivity)

/-- Upper bound `holhosBeta m < 1` for `m ≥ 1`. -/
theorem holhosBeta_lt_one {m : ℕ} (hm : 1 ≤ m) : holhosBeta m < 1 := by
  rw [holhosRatio_eq_holhosBeta hm]
  exact holhosRatio_lt_one (by positivity)

/-- Upper bound `holhosBeta m ≤ 1` for `m ≥ 1`. -/
theorem holhosBeta_le_one {m : ℕ} (hm : 1 ≤ m) : holhosBeta m ≤ 1 :=
  (holhosBeta_lt_one hm).le

/-- Strict positivity `0 < holhosEta m` for `m ≥ 1`. -/
theorem holhosEta_pos {m : ℕ} (hm : 1 ≤ m) : 0 < holhosEta m := by
  rw [holhosRatio_eq_holhosEta hm]
  exact holhosRatio_pos (by positivity)

/-- Upper bound `holhosEta m < 1` for `m ≥ 1`. -/
theorem holhosEta_lt_one {m : ℕ} (hm : 1 ≤ m) : holhosEta m < 1 := by
  rw [holhosRatio_eq_holhosEta hm]
  exact holhosRatio_lt_one (by positivity)

/-- Upper bound `holhosEta m ≤ 1` for `m ≥ 1`. -/
theorem holhosEta_le_one {m : ℕ} (hm : 1 ≤ m) : holhosEta m ≤ 1 :=
  (holhosEta_lt_one hm).le

private lemma tendsto_holhosRatio_div_nat (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ holhosRatio (c / (m : ℝ))) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun m : ℕ ↦ c / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun m : ℕ ↦ (1 + c / (m : ℝ))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 + c / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    simpa only [add_zero, inv_one] using h1.inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    exact inv_one_add_le_holhosRatio (div_pos hc hm_pos)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    exact (holhosRatio_lt_one (div_pos hc hm_pos)).le

/-- Limit `holhosBeta m → 1` as `m → ∞`. -/
theorem tendsto_holhosBeta_one : Tendsto holhosBeta atTop (𝓝 1) := by
  refine (tendsto_holhosRatio_div_nat 1 zero_lt_one).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (holhosRatio_eq_holhosBeta hm).symm

/-- Limit `holhosEta m → 1` as `m → ∞`. -/
theorem tendsto_holhosEta_one : Tendsto holhosEta atTop (𝓝 1) := by
  refine (tendsto_holhosRatio_div_nat 2 (by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (holhosRatio_eq_holhosEta hm).symm

private lemma exp_add_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (t - 1) * Real.exp t + (t + 1) * Real.exp (-t) := by
  let h : ℝ → ℝ := fun u ↦ (u - 1) * Real.exp u + (u + 1) * Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt h (u * (Real.exp u - Real.exp (-u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - 1) * Real.exp u)
        (1 * Real.exp u + (u - 1) * Real.exp u) u :=
      ((hasDerivAt_id u).sub_const 1).mul (Real.hasDerivAt_exp u)
    have h2 : HasDerivAt (fun u : ℝ ↦ (u + 1) * Real.exp (-u))
        (1 * Real.exp (-u) + (u + 1) * (Real.exp (-u) * -1)) u :=
      ((hasDerivAt_id u).add_const 1).mul (hasDerivAt_neg u).exp
    convert h1.add h2 using 1
    ring
  have hderiv_nonneg : ∀ u : ℝ, 0 ≤ u * (Real.exp u - Real.exp (-u)) := by
    intro u
    rcases le_total 0 u with hu | hu
    · exact mul_nonneg hu (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))
  have hmono : Monotone h := monotone_of_hasDerivAt_nonneg hderiv hderiv_nonneg
  have h0 : h 0 = 0 := by simp [h]
  simpa only [h0] using hmono ht

/-- Generic midpoint inequality underlying Holhoş's exponential moment bounds: for `β ≤ 1` and
`x ≥ 0`, `exp (-x β) - exp (-x) ≤ ((1 - β) / 2) * (x exp (-x β) + x exp (-x))`. -/
theorem holhos_exp_diff_mid {β x : ℝ} (hβ1 : β ≤ 1) (hx : 0 ≤ x) :
    Real.exp (-(x * β)) - Real.exp (-x) ≤
      ((1 - β) / 2) * (x * Real.exp (-(x * β)) + x * Real.exp (-x)) := by
  set t : ℝ := ((1 - β) / 2) * x
  set c : ℝ := ((1 + β) / 2) * x
  have ht0 : 0 ≤ t := mul_nonneg (by linarith) hx
  have hpos := mul_nonneg (Real.exp_pos (-c)).le (exp_add_sub_exp_neg_nonneg ht0)
  have h1 : Real.exp (-c) * Real.exp t = Real.exp (-(x * β)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [t, c]
    ring
  have h2 : Real.exp (-c) * Real.exp (-t) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [t, c]
    ring
  have hexpand : Real.exp (-c) * ((t - 1) * Real.exp t + (t + 1) * Real.exp (-t)) =
      ((1 - β) / 2) * (x * Real.exp (-(x * β)) + x * Real.exp (-x)) -
        (Real.exp (-(x * β)) - Real.exp (-x)) := by
    calc Real.exp (-c) * ((t - 1) * Real.exp t + (t + 1) * Real.exp (-t))
        = (t - 1) * (Real.exp (-c) * Real.exp t) +
            (t + 1) * (Real.exp (-c) * Real.exp (-t)) := by ring
      _ = (t - 1) * Real.exp (-(x * β)) + (t + 1) * Real.exp (-x) := by rw [h1, h2]
      _ = ((1 - β) / 2) * (x * Real.exp (-(x * β)) + x * Real.exp (-x)) -
            (Real.exp (-(x * β)) - Real.exp (-x)) := by
          dsimp only [t]
          ring
  linarith

/-- Generic Holhoş exponential bound: for `0 < β ≤ 1` and `x ≥ 0`,
`0 ≤ exp (-x β) - exp (-x) ≤ (1 - β^2) / (2 e β)`. -/
theorem holhos_exp_diff_bound {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hx : 0 ≤ x) :
    0 ≤ Real.exp (-(x * β)) - Real.exp (-x) ∧
      Real.exp (-(x * β)) - Real.exp (-x) ≤ (1 - β ^ 2) / (2 * Real.exp 1 * β) := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)), ?_⟩
  have hmid := holhos_exp_diff_mid hβ1 hx
  have hmul1 : x * Real.exp (-(x * β)) ≤ Real.exp (-1) / β := by
    have h := Real.mul_exp_neg_le_exp_neg_one (x * β)
    exact (le_div_iff₀ hβ0).mpr (by linarith)
  have hmul2 : x * Real.exp (-x) ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one x
  have hsum : x * Real.exp (-(x * β)) + x * Real.exp (-x) ≤
      Real.exp (-1) / β + Real.exp (-1) := add_le_add hmul1 hmul2
  have hfinal : ((1 - β) / 2) * (Real.exp (-1) / β + Real.exp (-1)) =
      (1 - β ^ 2) / (2 * Real.exp 1 * β) := by
    rw [Real.exp_neg]
    field_simp [hβ0.ne', (Real.exp_pos 1).ne']
    ring
  calc Real.exp (-(x * β)) - Real.exp (-x)
      ≤ ((1 - β) / 2) * (x * Real.exp (-(x * β)) + x * Real.exp (-x)) := hmid
    _ ≤ ((1 - β) / 2) * (Real.exp (-1) / β + Real.exp (-1)) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = (1 - β ^ 2) / (2 * Real.exp 1 * β) := hfinal

/-- Intermediate exponential moment inequality for `holhosBeta`. -/
theorem holhosBeta_exp_sub_le_mid {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.exp (-(ξ * holhosBeta m)) - Real.exp (-ξ) ≤
      ((1 - holhosBeta m) / 2) * (ξ * Real.exp (-(ξ * holhosBeta m)) + ξ * Real.exp (-ξ)) :=
  holhos_exp_diff_mid (holhosBeta_le_one hm) hξ

/-- Uniform Holhoş bound for `holhosBeta`: for `m ≥ 1` and `ξ ≥ 0`,
`0 ≤ exp (-ξ β_m) - exp (-ξ) ≤ (1 - β_m^2) / (2 e β_m)`. -/
theorem holhosBeta_exp_sub_le {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ Real.exp (-(ξ * holhosBeta m)) - Real.exp (-ξ) ∧
      Real.exp (-(ξ * holhosBeta m)) - Real.exp (-ξ) ≤
        (1 - holhosBeta m ^ 2) / (2 * Real.exp 1 * holhosBeta m) :=
  holhos_exp_diff_bound (holhosBeta_pos hm) (holhosBeta_le_one hm) hξ

/-- Vanishing of the Holhoş `holhosBeta` upper bound as `m → ∞`. -/
theorem tendsto_holhosBeta_bound_zero :
    Tendsto (fun m : ℕ ↦ (1 - holhosBeta m ^ 2) / (2 * Real.exp 1 * holhosBeta m)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun m : ℕ ↦ 1 - holhosBeta m ^ 2) atTop (𝓝 (1 - (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_holhosBeta_one.pow 2)
  have hden : Tendsto (fun m : ℕ ↦ 2 * Real.exp 1 * holhosBeta m) atTop (𝓝 (2 * Real.exp 1 * 1)) :=
    tendsto_holhosBeta_one.const_mul (2 * Real.exp 1)
  have hdiv : Tendsto (fun m : ℕ ↦ (1 - holhosBeta m ^ 2) / (2 * Real.exp 1 * holhosBeta m))
      atTop (𝓝 ((1 - (1 : ℝ) ^ 2) / (2 * Real.exp 1 * 1))) :=
    hnum.div hden (by positivity)
  simpa only [one_pow, sub_self, zero_div] using hdiv

/-- Intermediate exponential moment inequality for `holhosEta`: for `m ≥ 1` and `ξ ≥ 0`,
`exp (-2 ξ θ_m) - exp (-2 ξ) ≤ (1 - θ_m) * (ξ exp (-2 ξ θ_m) + ξ exp (-2 ξ))`. -/
theorem holhosEta_exp_sub_le_mid {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.exp (-(2 * ξ * holhosEta m)) - Real.exp (-(2 * ξ)) ≤
      (1 - holhosEta m) * (ξ * Real.exp (-(2 * ξ * holhosEta m)) + ξ * Real.exp (-(2 * ξ))) := by
  have h := holhos_exp_diff_mid (holhosEta_le_one hm) (by linarith : 0 ≤ 2 * ξ)
  linarith

/-- Sharp uniform Holhoş bound for `holhosEta`: for `m ≥ 1` and `ξ ≥ 0`,
`0 ≤ exp (-2 ξ θ_m) - exp (-2 ξ) ≤ (1 - θ_m^2) / (2 e θ_m)`. -/
theorem holhosEta_exp_sub_le {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ Real.exp (-(2 * ξ * holhosEta m)) - Real.exp (-(2 * ξ)) ∧
      Real.exp (-(2 * ξ * holhosEta m)) - Real.exp (-(2 * ξ)) ≤
        (1 - holhosEta m ^ 2) / (2 * Real.exp 1 * holhosEta m) :=
  holhos_exp_diff_bound (holhosEta_pos hm) (holhosEta_le_one hm) (by linarith)

/-- Weakened form of the `holhosEta` bound with denominator `e θ_m`. -/
theorem holhosEta_exp_sub_le' {m : ℕ} (hm : 1 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ Real.exp (-(2 * ξ * holhosEta m)) - Real.exp (-(2 * ξ)) ∧
      Real.exp (-(2 * ξ * holhosEta m)) - Real.exp (-(2 * ξ)) ≤
        (1 - holhosEta m ^ 2) / (Real.exp 1 * holhosEta m) := by
  have h := holhosEta_exp_sub_le hm hξ
  refine ⟨h.1, h.2.trans ?_⟩
  have hnum : 0 ≤ 1 - holhosEta m ^ 2 := by
    nlinarith [holhosEta_pos hm, holhosEta_le_one hm]
  have hden1 : 0 < Real.exp 1 * holhosEta m := mul_pos (Real.exp_pos 1) (holhosEta_pos hm)
  have hden2 : Real.exp 1 * holhosEta m ≤ 2 * Real.exp 1 * holhosEta m := by linarith
  exact div_le_div_of_nonneg_left hnum hden1 hden2

/-- Vanishing of the sharp `holhosEta` upper bound as `m → ∞`. -/
theorem tendsto_holhosEta_bound_zero :
    Tendsto (fun m : ℕ ↦ (1 - holhosEta m ^ 2) / (2 * Real.exp 1 * holhosEta m)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun m : ℕ ↦ 1 - holhosEta m ^ 2) atTop (𝓝 (1 - (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_holhosEta_one.pow 2)
  have hden : Tendsto (fun m : ℕ ↦ 2 * Real.exp 1 * holhosEta m) atTop (𝓝 (2 * Real.exp 1 * 1)) :=
    tendsto_holhosEta_one.const_mul (2 * Real.exp 1)
  have hdiv : Tendsto (fun m : ℕ ↦ (1 - holhosEta m ^ 2) / (2 * Real.exp 1 * holhosEta m))
      atTop (𝓝 ((1 - (1 : ℝ) ^ 2) / (2 * Real.exp 1 * 1))) :=
    hnum.div hden (by positivity)
  simpa only [one_pow, sub_self, zero_div] using hdiv

/-- Asymptotic limit `(4 - θ_m^2) / (4 e θ_m) → 3 / (4 e) ≠ 0` as `m → ∞`. -/
theorem tendsto_holhosEta_paperExpr :
    Tendsto (fun m : ℕ ↦ (4 - holhosEta m ^ 2) / (4 * Real.exp 1 * holhosEta m))
      atTop (𝓝 (3 / (4 * Real.exp 1))) := by
  have hnum : Tendsto (fun m : ℕ ↦ 4 - holhosEta m ^ 2) atTop (𝓝 (4 - (1 : ℝ) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_holhosEta_one.pow 2)
  have hden : Tendsto (fun m : ℕ ↦ 4 * Real.exp 1 * holhosEta m) atTop (𝓝 (4 * Real.exp 1 * 1)) :=
    tendsto_holhosEta_one.const_mul (4 * Real.exp 1)
  have hdiv : Tendsto (fun m : ℕ ↦ (4 - holhosEta m ^ 2) / (4 * Real.exp 1 * holhosEta m))
      atTop (𝓝 ((4 - (1 : ℝ) ^ 2) / (4 * Real.exp 1 * 1))) :=
    hnum.div hden (by positivity)
  simpa only [one_pow, mul_one, show (4 : ℝ) - 1 = 3 by norm_num] using hdiv

/-- Express `S_n φ_1(ξ)` using `holhosBeta`. -/
theorem szaszOp_expTestFun_one_eq_holhosBeta (n : ℕ+) (ξ : HalfLine) :
    (szaszOp n (expTestFun 1)).1 ξ = Real.exp (-((ξ : ℝ) * holhosBeta n)) := by
  rw [szaszOp_expTestFun_one, holhosBeta_def]
  congr 1
  ring

/-- Express `S_n φ_2(ξ)` using `holhosEta`. -/
theorem szaszOp_expTestFun_two_eq_holhosEta (n : ℕ+) (ξ : HalfLine) :
    (szaszOp n (expTestFun 2)).1 ξ = Real.exp (-(2 * (ξ : ℝ) * holhosEta n)) := by
  rw [szaszOp_expTestFun_two, holhosEta_def]
  congr 1
  ring

/-- Uniform error `‖S_n φ_0 - φ_0‖ = 0`. -/
theorem norm_szaszOp_expTestFun_zero_sub (n : ℕ+) :
    ‖szaszOp n (expTestFun 0) - expTestFun 0‖ = 0 := by
  rw [szaszOp_expTestFun_zero, sub_self, norm_zero]

/-- Uniform error bound `‖S_n φ_1 - φ_1‖ ≤ (1 - β_n^2) / (2 e β_n)`. -/
theorem norm_szaszOp_expTestFun_one_sub_le (n : ℕ+) :
    ‖szaszOp n (expTestFun 1) - expTestFun 1‖ ≤
      (1 - holhosBeta n ^ 2) / (2 * Real.exp 1 * holhosBeta n) := by
  rw [cConv_norm_le_iff]
  intro ξ
  have hbound := holhosBeta_exp_sub_le (Nat.succ_le_of_lt n.pos) ξ.2
  change |(szaszOp n (expTestFun 1)).1 ξ - (expTestFun 1).1 ξ| ≤ _
  rw [szaszOp_expTestFun_one_eq_holhosBeta, expTestFun_one_apply, abs_of_nonneg hbound.1]
  exact hbound.2

/-- Uniform error bound `‖S_n φ_2 - φ_2‖ ≤ (1 - θ_n^2) / (2 e θ_n)`. -/
theorem norm_szaszOp_expTestFun_two_sub_le (n : ℕ+) :
    ‖szaszOp n (expTestFun 2) - expTestFun 2‖ ≤
      (1 - holhosEta n ^ 2) / (2 * Real.exp 1 * holhosEta n) := by
  rw [cConv_norm_le_iff]
  intro ξ
  have hbound := holhosEta_exp_sub_le (Nat.succ_le_of_lt n.pos) ξ.2
  change |(szaszOp n (expTestFun 2)).1 ξ - (expTestFun 2).1 ξ| ≤ _
  rw [szaszOp_expTestFun_two_eq_holhosEta, expTestFun_two_apply, abs_of_nonneg hbound.1]
  exact hbound.2

/-- Uniform convergence `‖S_{m+1} φ_ν - φ_ν‖ → 0` as `m → ∞` for `ν = 0, 1, 2`. -/
theorem tendsto_norm_szaszOp_expTestFun_sub (ν : ℕ) (hν : ν ≤ 2) :
    Tendsto (fun m : ℕ ↦ ‖szaszOp ⟨m + 1, Nat.succ_pos m⟩ (expTestFun ν) - expTestFun ν‖)
      atTop (𝓝 0) := by
  interval_cases ν
  · have hzero : (fun m : ℕ ↦ ‖szaszOp ⟨m + 1, Nat.succ_pos m⟩ (expTestFun 0) - expTestFun 0‖) =
        fun _ ↦ 0 := funext fun m ↦ norm_szaszOp_expTestFun_zero_sub ⟨m + 1, Nat.succ_pos m⟩
    rw [hzero]
    exact tendsto_const_nhds
  · refine squeeze_zero (fun m ↦ norm_nonneg _)
      (fun m ↦ norm_szaszOp_expTestFun_one_sub_le ⟨m + 1, Nat.succ_pos m⟩) ?_
    exact tendsto_holhosBeta_bound_zero.comp (tendsto_add_atTop_nat 1)
  · refine squeeze_zero (fun m ↦ norm_nonneg _)
      (fun m ↦ norm_szaszOp_expTestFun_two_sub_le ⟨m + 1, Nat.succ_pos m⟩) ?_
    exact tendsto_holhosEta_bound_zero.comp (tendsto_add_atTop_nat 1)

/-! ### 3. Example 1 Operators and Borel Convergence on Test Functions -/

/-- Scale a positive linear map by a nonnegative real scalar `c ≥ 0`. -/
@[expose, nolint defsWithUnderscore] def nonnegSMulPLM {E₁ E₂ : Type*}
    [AddCommGroup E₁] [PartialOrder E₁] [IsOrderedAddMonoid E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [PartialOrder E₂] [IsOrderedAddMonoid E₂] [Module ℝ E₂]
    [PosSMulMono ℝ E₂] (c : ℝ) (hc : 0 ≤ c) (T : E₁ →ₚ[ℝ] E₂) : E₁ →ₚ[ℝ] E₂ :=
  PositiveLinearMap.mk₀ (c • T.toLinearMap) fun _ hf ↦
    smul_nonneg hc (PositiveLinearMap.map_nonneg T hf)

/-- Evaluation of `nonnegSMulPLM`. -/
@[simp, grind =]
theorem nonnegSMulPLM_apply {E₁ E₂ : Type*}
    [AddCommGroup E₁] [PartialOrder E₁] [IsOrderedAddMonoid E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [PartialOrder E₂] [IsOrderedAddMonoid E₂] [Module ℝ E₂]
    [PosSMulMono ℝ E₂] (c : ℝ) (hc : 0 ≤ c) (T : E₁ →ₚ[ℝ] E₂) (x : E₁) :
    nonnegSMulPLM c hc T x = c • T x :=
  rfl

/-- The alternating sign sequence `σ_m = (-1)^m`. -/
@[expose, nolint defsWithUnderscore] def altSign (m : ℕ) : ℝ := (-1 : ℝ) ^ m

/-- Definitional unfolding of `altSign`. -/
theorem altSign_def (m : ℕ) : altSign m = (-1 : ℝ) ^ m := rfl

/-- `altSign (2 * k) = 1`. -/
@[simp]
theorem altSign_even (k : ℕ) : altSign (2 * k) = 1 := by
  rw [altSign_def, pow_mul]
  norm_num

/-- `altSign (2 * k + 1) = -1`. -/
@[simp]
theorem altSign_odd (k : ℕ) : altSign (2 * k + 1) = -1 := by
  rw [altSign_def, pow_add, pow_mul]
  norm_num

/-- Nonnegativity `0 ≤ 1 + altSign m`. -/
theorem one_add_altSign_nonneg (m : ℕ) : 0 ≤ 1 + altSign m := by
  rw [altSign_def]
  have habs : |(-1 : ℝ) ^ m| ≤ 1 := by simp
  linarith [(abs_le.mp habs).1]

/-- Upper bound `1 + altSign m ≤ 2`. -/
theorem one_add_altSign_le_two (m : ℕ) : 1 + altSign m ≤ 2 := by
  rw [altSign_def]
  have habs : |(-1 : ℝ) ^ m| ≤ 1 := by simp
  linarith [(abs_le.mp habs).2]

/-- Unit modulus `|altSign m| = 1`. -/
@[simp]
theorem abs_altSign (m : ℕ) : |altSign m| = 1 := by
  rw [altSign_def, abs_pow, abs_neg, abs_one, one_pow]

/-- The alternating-sign positive linear operators `L_m = (1 + (-1)^m) S_{m+1} : CConv →ₚ[ℝ] BConv`.
-/
@[nolint defsWithUnderscore]
def example1Op (m : ℕ) : CConv →ₚ[ℝ] BConv :=
  nonnegSMulPLM (1 + altSign m) (one_add_altSign_nonneg m)
    (cConvToBConv.comp (szaszOp m.succPNat))

/-- Formula for `example1Op m f` as a scalar multiple in `BConv`. -/
theorem example1Op_eq_smul (m : ℕ) (f : CConv) :
    example1Op m f = (1 + altSign m) • cConvToBConv (szaszOp m.succPNat f) := by
  rfl

/-- Pointwise evaluation formula for `example1Op`. -/
@[simp, grind =]
theorem example1Op_apply (m : ℕ) (f : CConv) (ξ : HalfLine) :
    (example1Op m f).1 ξ = (1 + altSign m) * (szaszOp m.succPNat f).1 ξ := by
  rfl

/-- `L_m φ_0 = (1 + σ_m) • 1`. -/
theorem example1Op_expTestFun_zero (m : ℕ) :
    example1Op m (expTestFun 0) = (1 + altSign m) • (1 : BConv) := by
  rw [example1Op_eq_smul, szaszOp_expTestFun_zero, expTestFun_zero, cConvToBConv_one]

/-- Pointwise evaluation `L_m φ_0(ξ) = 1 + σ_m`. -/
theorem example1Op_expTestFun_zero_apply (m : ℕ) (ξ : HalfLine) :
    (example1Op m (expTestFun 0)).1 ξ = 1 + altSign m := by
  rw [example1Op_apply, szaszOp_expTestFun_zero, expTestFun_zero, cConv_one_apply, mul_one]

/-- Pointwise evaluation of `example1Op m (expTestFun 1)`. -/
theorem example1Op_expTestFun_one_apply (m : ℕ) (ξ : HalfLine) :
    (example1Op m (expTestFun 1)).1 ξ =
      (1 + altSign m) *
        Real.exp (((m + 1 : ℕ) : ℝ) * (ξ : ℝ) * (Real.exp (-1 / ((m + 1 : ℕ) : ℝ)) - 1)) := by
  rw [example1Op_apply, szaszOp_expTestFun_one, Nat.succPNat_coe]

/-- Pointwise evaluation of `example1Op m (expTestFun 2)`. -/
theorem example1Op_expTestFun_two_apply (m : ℕ) (ξ : HalfLine) :
    (example1Op m (expTestFun 2)).1 ξ =
      (1 + altSign m) *
        Real.exp (((m + 1 : ℕ) : ℝ) * (ξ : ℝ) * (Real.exp (-2 / ((m + 1 : ℕ) : ℝ)) - 1)) := by
  rw [example1Op_apply, szaszOp_expTestFun_two, Nat.succPNat_coe]

/-- `‖L_m φ_0‖ = 1 + σ_m`. -/
theorem norm_example1Op_expTestFun_zero (m : ℕ) :
    ‖example1Op m (expTestFun 0)‖ = 1 + altSign m := by
  rw [example1Op_expTestFun_zero, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (one_add_altSign_nonneg m)]

/-- `‖L_m φ_0 - φ_0‖ = 1` for every `m : ℕ`. -/
theorem norm_example1Op_expTestFun_zero_sub (m : ℕ) :
    ‖example1Op m (expTestFun 0) - expTestFunB 0‖ = 1 := by
  rw [example1Op_expTestFun_zero, expTestFunB_zero]
  have hsub : (1 + altSign m) • (1 : BConv) - (1 : BConv) = altSign m • (1 : BConv) := by
    rw [add_smul, one_smul, add_sub_cancel_left]
  rw [hsub, norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_altSign]

/-- `L_m φ_0` does not converge uniformly to `φ_0`, so the classical exponential Korovkin theorem
does not apply to `L_m`. -/
theorem example1Op_not_tendsto_zero :
    ¬ Tendsto (fun m : ℕ ↦ ‖example1Op m (expTestFun 0) - expTestFunB 0‖) atTop (𝓝 0) := by
  simp only [norm_example1Op_expTestFun_zero_sub]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Borel summability of the alternating sign sequence `σ_m = (-1)^m` to `0`. -/
theorem borelMethod_altSign_isConvergentTo_zero :
    borelMethod.IsConvergentTo altSign 0 := by
  rw [borelMethod_isConvergentTo_iff]
  refine ⟨fun y _ ↦ ?_, ?_⟩
  · have hfun : (fun m : ℕ ↦ altSign m / (m ! : ℝ) * y ^ m) =
        fun m : ℕ ↦ (-y) ^ m / (m ! : ℝ) := by
      ext m
      rw [altSign_def, neg_eq_neg_one_mul y, mul_pow]
      ring
    rw [hfun]
    exact Real.summable_pow_div_factorial (-y)
  · have hlim : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    refine hlim.congr fun y ↦ ?_
    have hfun : (fun m : ℕ ↦ altSign m / (m ! : ℝ) * y ^ m) =
        fun m : ℕ ↦ (-y) ^ m / (m ! : ℝ) := by
      ext m
      rw [altSign_def, neg_eq_neg_one_mul y, mul_pow]
      ring
    rw [hfun, tsum_pow_div_factorial_eq_exp, ← Real.exp_add]
    congr 1
    ring

/-- Borel growth summability `∑' m, ‖L_m φ_0‖ * (y^m / m!) < ∞` for all `y ≥ 0`. -/
theorem summable_norm_example1Op_expTestFun_zero_borel {y : ℝ} (hy : 0 ≤ y) :
    Summable (fun m : ℕ ↦ ‖example1Op m (expTestFun 0)‖ * (borelMethod.coeff m * y ^ m)) := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy m))) (fun m ↦ ?_)
    ((borelMethod.summable_on hy
      (by rw [borelMethod_radius]; exact ENNReal.ofReal_lt_top)).mul_left 2)
  rw [norm_example1Op_expTestFun_zero]
  exact mul_le_mul_of_nonneg_right (one_add_altSign_le_two m)
    (mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy m))

/-- Summability of `∑' m, (y^m / m!) • L_m f` in `BConv` for every `y ≥ 0` and `f : CConv`. -/
theorem summable_borel_example1Op {y : ℝ} (hy : 0 ≤ y) (f : CConv) :
    Summable (fun m : ℕ ↦ (borelMethod.coeff m * y ^ m) • example1Op m f) := by
  refine borelMethod.summable_smul_of_norm_le hy
    (by rw [borelMethod_radius]; exact ENNReal.ofReal_lt_top) (C := 2 * ‖f‖) fun m ↦ ?_
  rw [example1Op_eq_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_add_altSign_nonneg m),
    norm_cConvToBConv]
  exact mul_le_mul (one_add_altSign_le_two m) (szaszOp_norm_apply_le _ f) (norm_nonneg _)
    (by norm_num)

private lemma cConvToBConv_expTestFun (ν : ℕ) :
    cConvToBConv (expTestFun ν) = expTestFunB ν := by
  ext t
  rw [cConvToBConv_apply, expTestFun_apply, expTestFunB_apply]

private lemma tendsto_borel_example1Op_of_tendsto (f : CConv)
    (hszasz : Tendsto (fun m : ℕ ↦ ‖szaszOp m.succPNat f - f‖) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ Real.exp (-y) *
        ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • (example1Op m f - cConvToBConv f)‖)
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun m ↦ 2 * ‖szaszOp m.succPNat f - f‖
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero] using hszasz.const_mul 2
  have ha_borel := ((borelMethod_isConvergentTo_iff a 0).1 (borelMethod_isRegular a 0 ha_lim)).2
  have hexp_lim : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * y)) * ‖f‖) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    simpa only [zero_mul, Function.comp_def, id_eq] using h1.mul_const ‖f‖
  have hupper : Tendsto (fun y : ℝ ↦
      Real.exp (-y) * (∑' m : ℕ, a m / (m ! : ℝ) * y ^ m) + Real.exp (-(2 * y)) * ‖f‖)
      atTop (𝓝 (0 + 0)) := ha_borel.add hexp_lim
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact eventually_atTop.2 ⟨1, fun y _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)⟩
  · refine eventually_atTop.2 ⟨1, fun y hy1 ↦ ?_⟩
    have hy0 : 0 ≤ y := by linarith
    have hy_pos : 0 < y := by linarith
    have hyR : ENNReal.ofReal y < borelMethod.radius := by
      rw [borelMethod_radius]; exact ENNReal.ofReal_lt_top
    let f₁ : ℕ → BConv := fun m ↦
      (1 + altSign m) • (cConvToBConv (szaszOp m.succPNat f) - cConvToBConv f)
    let f₂ : ℕ → BConv := fun m ↦ altSign m • cConvToBConv f
    have hdecomp : ∀ m : ℕ, example1Op m f - cConvToBConv f = f₁ m + f₂ m := by
      intro m
      dsimp only [f₁, f₂]
      rw [example1Op_eq_smul, smul_sub]
      simp only [add_smul, one_smul]
      abel
    have hf₁_sum : Summable (fun m : ℕ ↦ (y ^ m / (m ! : ℝ)) • f₁ m) := by
      have hs := borelMethod.summable_smul_of_norm_le hy0 hyR (f := f₁) (C := 4 * ‖f‖) fun m ↦ ?_
      · refine hs.congr fun m ↦ ?_
        rw [borelMethod_coeff, inv_mul_eq_div]
      · dsimp only [f₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_add_altSign_nonneg m),
          ← map_sub, norm_cConvToBConv]
        have hdiff : ‖szaszOp m.succPNat f - f‖ ≤ 2 * ‖f‖ :=
          (norm_sub_le _ _).trans (by linarith [szaszOp_norm_apply_le m.succPNat f])
        calc (1 + altSign m) * ‖szaszOp m.succPNat f - f‖
            ≤ 2 * (2 * ‖f‖) :=
              mul_le_mul (one_add_altSign_le_two m) hdiff (norm_nonneg _) (by norm_num)
          _ = 4 * ‖f‖ := by ring
    have hf₂_sum : Summable (fun m : ℕ ↦ (y ^ m / (m ! : ℝ)) • f₂ m) := by
      have hs := borelMethod.summable_smul_of_norm_le hy0 hyR (f := f₂) (C := ‖f‖) fun m ↦ ?_
      · refine hs.congr fun m ↦ ?_
        rw [borelMethod_coeff, inv_mul_eq_div]
      · dsimp only [f₂]
        rw [norm_smul, Real.norm_eq_abs, abs_altSign, one_mul, norm_cConvToBConv]
    have htsum_eq : (∑' m : ℕ, (y ^ m / (m ! : ℝ)) • (example1Op m f - cConvToBConv f)) =
        (∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₁ m) + (∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₂ m) := by
      rw [← hf₁_sum.tsum_add hf₂_sum]
      exact tsum_congr fun m ↦ by rw [hdecomp m, smul_add]
    have hnorm₁ : ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₁ m‖ ≤
        ∑' m : ℕ, a m / (m ! : ℝ) * y ^ m := by
      have hdom : Summable (fun m : ℕ ↦ a m / (m ! : ℝ) * y ^ m) :=
        ((borelMethod_isConvergentTo_iff a 0).1 (borelMethod_isRegular a 0 ha_lim)).1 y hy_pos
      have hle : ∀ m : ℕ, ‖(y ^ m / (m ! : ℝ)) • f₁ m‖ ≤ a m / (m ! : ℝ) * y ^ m := by
        intro m
        have hw : 0 ≤ y ^ m / (m ! : ℝ) := by positivity
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
        dsimp only [f₁, a]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_add_altSign_nonneg m),
          ← map_sub, norm_cConvToBConv]
        calc (y ^ m / (m ! : ℝ)) *
              ((1 + altSign m) * ‖szaszOp m.succPNat f - f‖)
            ≤ (y ^ m / (m ! : ℝ)) * (2 * ‖szaszOp m.succPNat f - f‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (one_add_altSign_le_two m)
                (norm_nonneg _)) hw
          _ = 2 * ‖szaszOp m.succPNat f - f‖ / (m ! : ℝ) * y ^ m := by ring
      have hnorm_sum : Summable (fun m : ℕ ↦ ‖(y ^ m / (m ! : ℝ)) • f₁ m‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hle hnorm_sum hdom)
    have hnorm₂ : ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₂ m‖ = Real.exp (-y) * ‖f‖ := by
      have hscalar_sum : Summable (fun m : ℕ ↦ altSign m * (y ^ m / (m ! : ℝ))) := by
        have hs := (borelMethod_isConvergentTo_iff altSign 0).1
          borelMethod_altSign_isConvergentTo_zero |>.1 y hy_pos
        exact hs.congr fun m ↦ by ring
      have hfun : (fun m : ℕ ↦ (y ^ m / (m ! : ℝ)) • f₂ m) =
          fun m : ℕ ↦ (altSign m * (y ^ m / (m ! : ℝ))) • cConvToBConv f := by
        ext m
        dsimp only [f₂]
        rw [smul_smul, mul_comm]
      have hscalar_eval : (∑' m : ℕ, altSign m * (y ^ m / (m ! : ℝ))) = Real.exp (-y) := by
        have hfun' : (fun m : ℕ ↦ altSign m * (y ^ m / (m ! : ℝ))) =
            fun m : ℕ ↦ (-y) ^ m / (m ! : ℝ) := by
          ext m
          rw [altSign_def, neg_eq_neg_one_mul y, mul_pow]
          ring
        rw [hfun', tsum_pow_div_factorial_eq_exp]
      rw [hfun, hscalar_sum.tsum_smul_const (cConvToBConv f), hscalar_eval, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_cConvToBConv]
    have hexp_sq : Real.exp (-y) * (Real.exp (-y) * ‖f‖) = Real.exp (-(2 * y)) * ‖f‖ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    calc Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • (example1Op m f - cConvToBConv f)‖
        = Real.exp (-y) * ‖(∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₁ m) +
            (∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₂ m)‖ := by rw [htsum_eq]
      _ ≤ Real.exp (-y) * (‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₁ m‖ +
            ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • f₂ m‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (-y) * ((∑' m : ℕ, a m / (m ! : ℝ) * y ^ m) + Real.exp (-y) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hnorm₁ hnorm₂.le) (Real.exp_pos _).le
      _ = Real.exp (-y) * (∑' m : ℕ, a m / (m ! : ℝ) * y ^ m) +
            Real.exp (-(2 * y)) * ‖f‖ := by rw [mul_add, hexp_sq]

/-- Borel convergence of `example1Op` on the three Korovkin test functions `expTestFun ν`
(`ν = 0, 1, 2`). -/
theorem tendsto_borel_example1Op_expTestFun (ν : ℕ) (hν : ν ≤ 2) :
    Tendsto (fun y : ℝ ↦ Real.exp (-y) *
        ‖∑' m : ℕ, (y ^ m / (m ! : ℝ)) • (example1Op m (expTestFun ν) - expTestFunB ν)‖)
      atTop (𝓝 0) := by
  simpa only [cConvToBConv_expTestFun] using
    tendsto_borel_example1Op_of_tendsto (expTestFun ν) (tendsto_norm_szaszOp_expTestFun_sub ν hν)

/-- `PowerSeriesMethod` formulation of Borel convergence of `example1Op` on `expTestFun ν`
(`ν = 0, 1, 2`). -/
theorem tendsto_borelMethod_example1Op_expTestFun (ν : ℕ) (hν : ν ≤ 2) :
    Tendsto (fun y : ℝ ↦ (borelMethod.eval y)⁻¹ *
        ‖∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
          (example1Op m (expTestFun ν) - expTestFunB ν)‖)
      borelMethod.leftFilter (𝓝 0) := by
  rw [borelMethod_leftFilter]
  refine (tendsto_borel_example1Op_expTestFun ν hν).congr fun y ↦ ?_
  rw [borelMethod_eval, ← Real.exp_neg]
  congr 2
  refine tsum_congr fun m ↦ ?_
  rw [borelMethod_coeff, inv_mul_eq_div]

end Papers.arxiv_2510_12568

end
