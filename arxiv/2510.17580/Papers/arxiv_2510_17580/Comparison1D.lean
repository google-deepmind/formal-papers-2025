module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhang, Tao Xiao, Weizong Wang, Bijiao
   He, "Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
   Particle-in-Cell Simulations", arXiv:2510.17580 (v2), https://arxiv.org/abs/2510.17580, DOI:
   https://doi.org/10.3390/computation14010013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17580.Defs
public import Papers.arxiv_2510_17580.ErrorAnalysis1D
public import Papers.arxiv_2510_17580.Truncation1D

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Boundary Error Isolation, Decomposition, and Scheme Comparisons

Formalization of the boundary-error isolations, interior Green's integral representation,
additive error decomposition, critical-angle extremizers, scheme crossover thresholds, special
RHS weight upgrade, and trapped-node robustness results from `arXiv:2510.17580v2` (*Numerical
Error Analysis of the Poisson Equation under RHS Inaccuracies in Particle-in-Cell Simulations*,
Kai Zhang, Tao Xiao, Weizong Wang, and Bijiao He), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17580.linearErrorGreen1D_left_isolated`,
  `Papers.arxiv_2510_17580.linearErrorGreen1D_right_isolated`,
  `Papers.arxiv_2510_17580.quadraticErrorGreen1D_left_isolated`, and
  `Papers.arxiv_2510_17580.quadraticErrorGreen1D_right_isolated`: isolation of left and right
  boundary error components from the discrete Green's-function formulas (Eqs. (15)–(16), (22)–(23)).
- `Papers.arxiv_2510_17580.linearBoundaryErrorLeft1D_mul_tau_neg`,
  `Papers.arxiv_2510_17580.quadraticBoundaryErrorLeft1D_mul_tau_neg`, and
  `Papers.arxiv_2510_17580.linear_vs_quadratic_rhs_boundaryErrorLeft1D_opposite_sign`: sign
  opposition between boundary truncation errors and boundary numerical errors, and opposite sign
  between RHS-affected linear and quadratic boundary errors.
- `Papers.arxiv_2510_17580.interiorErrorIntegral1D_eq_green`,
  `Papers.arxiv_2510_17580.linearErrorGreen1D_decomp`, and
  `Papers.arxiv_2510_17580.quadraticErrorGreen1D_decomp`: Green's-kernel identity for the
  interior error integral `\label{eqn:inner_contrib}` (Eq. (17)) and additive decomposition into
  left-boundary, right-boundary, and interior components.
- `Papers.arxiv_2510_17580.linear_noRhs_boundary_coeff_max`,
  `Papers.arxiv_2510_17580.linear_rhs_boundary_coeff_max`, and
  `Papers.arxiv_2510_17580.quadratic_rhs_boundary_coeff_max`: exact critical-angle maximizers
  `θ = 1/2` (`1/8`), `θ = 2/3` (`2/27`), and `θ = (√17 - 1)/8`.
- `Papers.arxiv_2510_17580.tau1_rhs_linear_lt_quadratic_of_lt_half`,
  `Papers.arxiv_2510_17580.xiL_rhs_linear_lt_quadratic_of_lt_sqrt2_sub_one`, and
  `Papers.arxiv_2510_17580.linearBoundaryLeftSpecialWeightTruncationError_isBigO`: crossover
  thresholds `θ = 1/2` (Figure 4) and `θ = √2 - 1` (Figure 5), and first-order truncation
  upgrade under the special RHS weight `b̄_i = ((1 + θ)/2) b_i`.
- `Papers.arxiv_2510_17580.trappedNode_linear_truncation_isBigO` and
  `Papers.arxiv_2510_17580.trappedNode_quadratic_spurious_inner_blowup`: `O(1)` robustness of
  the linear scheme versus `O(1/Δ)` blowup of the quadratic stencil on a node trapped between
  two Dirichlet boundaries (Section 4.2.2, Table 1, and Conclusions).

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 3.1.1 (lines 365–386, Eqs. (15)–(17)): isolated linear
  boundary errors, interior Green's integral, and
  additive decomposition.
- `KaiZhang_MainTEXT.tex`, Section 3.1.2 (lines 429–442, Eqs. (22)–(23)): isolated quadratic
  boundary errors, `θ ≈ 0.3904` maximizer, and sign opposition.
- `KaiZhang_MainTEXT.tex`, Section 3.1.3 (lines 444–466): truncation and boundary-error
  comparisons, crossovers `θ = 1/2` and
  `θ = √2 - 1`, and special RHS weight `((1 + θ)/2) b_i`.
- `KaiZhang_MainTEXT.tex`, Section 4.2.2 (line 710) and Section 5
  (line 951): linear fallback robustness on nodes trapped between two Dirichlet interfaces.
-/

public section

namespace Papers.arxiv_2510_17580

open scoped Asymptotics Topology
open Filter MeasureTheory Set

/-! ### 1. Isolated Boundary Error Components and Sign Opposition (Eqs. (15)–(16), (22)–(23)) -/

section BoundaryIsolation

private lemma sum_Icc_eq_single_left {N : ℕ} (hN : 3 ≤ N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 2 (N - 1), f k = 0) :
    ∑ k ∈ Finset.Icc 1 (N - 1), f k = f 1 := by
  have hsplit : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : (1 : ℕ) ∉ Finset.Icc 2 (N - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hmem, Finset.sum_eq_zero hf, add_zero]

private lemma sum_Icc_eq_single_right {N : ℕ} (hN : 3 ≤ N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 (N - 2), f k = 0) :
    ∑ k ∈ Finset.Icc 1 (N - 1), f k = f (N - 1) := by
  have hsplit : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc 1 (N - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem : N - 1 ∉ Finset.Icc 1 (N - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hmem, Finset.sum_eq_zero hf, add_zero]

private lemma sum_tail_eq_single_right {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc 1 (N - 2), f k = 0) :
    ∑ k ∈ Finset.Icc (i + 1) (N - 1), f k = if i = N - 1 then 0 else f (N - 1) := by
  split_ifs with hi
  · subst hi
    have hemp : Finset.Icc (N - 1 + 1) (N - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]
  · have hsplit : Finset.Icc (i + 1) (N - 1) = insert (N - 1) (Finset.Icc (i + 1) (N - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : N - 1 ∉ Finset.Icc (i + 1) (N - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem,
      Finset.sum_eq_zero (fun k hk ↦ by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact hf k (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)),
      add_zero]

/-- Exact left-boundary isolation of `linearErrorGreen1D` when `θR = 1` and `τ_k = 0` for
`2 ≤ k ≤ N - 1` (Section 3.1.1, Eq. (15)). -/
theorem linearErrorGreen1D_left_isolated {N : ℕ} (hN : 3 ≤ N) (Δx θL : ℝ) (τ : ℕ → ℝ)
    (hτ : ∀ k ∈ Finset.Icc 2 (N - 1), τ k = 0) {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    linearErrorGreen1D N Δx θL 1 τ i =
      (((i : ℝ) + θL - 1) / ((N : ℝ) + θL - 1) - 1) * θL * τ 1 * Δx ^ 2 := by
  rw [Finset.mem_Icc] at hi
  rw [linearErrorGreen1D_def]
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k = θL * τ 1 := by
    rw [sum_Icc_eq_single_left hN _ fun k hk ↦ by rw [hτ k hk, mul_zero]]
    push_cast; ring
  have hsum2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hτ k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩), mul_zero]
  have hden : (N : ℝ) + θL + 1 - 2 = (N : ℝ) + θL - 1 := by ring
  rw [hsum1, hsum2, hden, sub_zero]
  ring

/-- Difference between the exact isolated left-boundary Green's component and the large-`N`
approximation `linearBoundaryErrorLeft1D N i Δx θL (τ 1)` (Eq. (15)), showing `O(1/N)` relative
agreement. -/
theorem linearErrorGreen1D_left_isolated_sub_boundaryError_eq {N : ℕ} (hN : 3 ≤ N)
    {θL : ℝ} (hθL : 0 < θL) (Δx : ℝ) (τ : ℕ → ℝ)
    (hτ : ∀ k ∈ Finset.Icc 2 (N - 1), τ k = 0) {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    linearErrorGreen1D N Δx θL 1 τ i - linearBoundaryErrorLeft1D N i Δx θL (τ 1) =
      (((N : ℝ) - (i : ℝ)) * (θL - 1) / ((N : ℝ) * ((N : ℝ) + θL - 1))) *
        θL * τ 1 * Δx ^ 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hden_pos : 0 < (N : ℝ) + θL - 1 := by linarith
  rw [linearErrorGreen1D_left_isolated hN Δx θL τ hτ hi, linearBoundaryErrorLeft1D_def]
  field_simp [hN_pos.ne', hden_pos.ne']
  ring

/-- Substituting the leading RHS-affected linear truncation error `τ_1 = ((θ_L - θ_L²)/2) φ''_1`
into `linearBoundaryErrorLeft1D` gives `((i / N - 1) θ_L² (1 - θ_L) / 2) φ''_1 Δx²` (Eq. (15)). -/
theorem linearBoundaryErrorLeft1D_rhs_leading (N i : ℕ) (Δx θL φ''₁ : ℝ) :
    linearBoundaryErrorLeft1D N i Δx θL (((θL - θL ^ 2) / 2) * φ''₁) =
      ((i : ℝ) / (N : ℝ) - 1) * (θL ^ 2 * (1 - θL) / 2) * φ''₁ * Δx ^ 2 := by
  rw [linearBoundaryErrorLeft1D_def]; ring

/-- Substituting the leading exact-RHS linear truncation error `τ_1 = ((1 - θ_L)/2) φ''_1` into
`linearBoundaryErrorLeft1D` gives `((i / N - 1) θ_L (1 - θ_L) / 2) φ''_1 Δx²` (Jomaa–Macaskill
formula, Section 3.1.1). -/
theorem linearBoundaryErrorLeft1D_noRhs_leading (N i : ℕ) (Δx θL φ''₁ : ℝ) :
    linearBoundaryErrorLeft1D N i Δx θL (((1 - θL) / 2) * φ''₁) =
      ((i : ℝ) / (N : ℝ) - 1) * (θL * (1 - θL) / 2) * φ''₁ * Δx ^ 2 := by
  rw [linearBoundaryErrorLeft1D_def]; ring

/-- Exact right-boundary isolation of `linearErrorGreen1D` when `θL = 1` and `τ_k = 0` for
`1 ≤ k ≤ N - 2` (Section 3.1.1, Eq. (16)). -/
theorem linearErrorGreen1D_right_isolated {N : ℕ} (hN : 3 ≤ N) {θR : ℝ} (hθR : 0 < θR)
    (Δx : ℝ) (τ : ℕ → ℝ) (hτ : ∀ k ∈ Finset.Icc 1 (N - 2), τ k = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    linearErrorGreen1D N Δx 1 θR τ i =
      -((i : ℝ) / ((N : ℝ) + θR - 1)) * θR * τ (N - 1) * Δx ^ 2 := by
  rw [Finset.mem_Icc] at hi
  have hden_pos : 0 < (N : ℝ) + θR - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hcast_Nm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [linearErrorGreen1D_def]
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + 1 - 1) * τ k = ((N : ℝ) - 1) * τ (N - 1) := by
    rw [sum_Icc_eq_single_right hN _ fun k hk ↦ by rw [hτ k hk, mul_zero], hcast_Nm1]
    ring
  have hsum2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k =
        ((i : ℝ) - ((N : ℝ) - 1)) * τ (N - 1) := by
    rw [sum_tail_eq_single_right hi.1 hi.2 _ fun k hk ↦ by rw [hτ k hk, mul_zero]]
    split_ifs with hiNm1
    · subst hiNm1; rw [hcast_Nm1]; ring
    · rw [hcast_Nm1]
  have hden : (N : ℝ) + 1 + θR - 2 = (N : ℝ) + θR - 1 := by ring
  rw [hsum1, hsum2, hden]
  field_simp [hden_pos.ne']
  ring

/-- Substituting the leading RHS-affected linear truncation error
`τ_{N-1} = ((θ_R - θ_R²)/2) φ''_{N-1}` into `linearBoundaryErrorRight1D` gives Eq. (16). -/
theorem linearBoundaryErrorRight1D_rhs_leading (N i : ℕ) (Δx θR φ''Nm1 : ℝ) :
    linearBoundaryErrorRight1D N i Δx θR (((θR - θR ^ 2) / 2) * φ''Nm1) =
      -((i : ℝ) / (N : ℝ)) * (θR ^ 2 * (1 - θR) / 2) * φ''Nm1 * Δx ^ 2 := by
  rw [linearBoundaryErrorRight1D_def]; ring

/-- Exact left-boundary isolation of `quadraticErrorGreen1D` when `θR = 1` and `τ_k = 0` for
`2 ≤ k ≤ N - 1` (Section 3.1.2, Eq. (22)). -/
theorem quadraticErrorGreen1D_left_isolated {N : ℕ} (hN : 3 ≤ N) {θL : ℝ} (hθL : 0 < θL)
    (Δx : ℝ) (τ : ℕ → ℝ) (hτ : ∀ k ∈ Finset.Icc 2 (N - 1), τ k = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    quadraticErrorGreen1D N Δx θL 1 τ i =
      (1 / 2 : ℝ) * (((i : ℝ) + θL - 1) / ((N : ℝ) + θL - 1) - 1) *
        θL * (1 + θL) * τ 1 * Δx ^ 2 := by
  rw [Finset.mem_Icc] at hi
  have hden_pos : 0 < (N : ℝ) + θL - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hflux :
      quadraticFluxRight1D N Δx θL 1 τ =
        Δx * (θL * (1 + θL) / 2 * τ 1) / ((N : ℝ) + θL - 1) := by
    rw [quadraticFluxRight1D_def]
    have hsum : ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hτ k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩), mul_zero]
    have hτNm1 : τ (N - 1) = 0 := hτ (N - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hden : (N : ℝ) + θL + 1 - 2 = (N : ℝ) + θL - 1 := by ring
    rw [hsum, hτNm1, hden]; ring
  have hsum1 :
      ∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hτ k hk, mul_zero]
  have hsum2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [hτ k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩), mul_zero]
  rw [quadraticErrorGreen1D_def, hflux, hsum1, hsum2]
  by_cases hΔx : Δx = 0
  · subst hΔx; simp
  · field_simp [hΔx, hden_pos.ne']; ring

/-- Substituting the leading RHS-affected quadratic truncation error
`τ_1 = (-1/2 θ_L² + θ_L - 1/2) φ''_1` into `quadraticBoundaryErrorLeft1D` gives Eq. (22). -/
theorem quadraticBoundaryErrorLeft1D_rhs_leading (N i : ℕ) (Δx θL φ''₁ : ℝ) :
    quadraticBoundaryErrorLeft1D N i Δx θL ((-(1 / 2 : ℝ) * θL ^ 2 + θL - 1 / 2) * φ''₁) =
      (1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) - 1) * θL * (1 + θL) *
        (-(1 / 2 : ℝ) * θL ^ 2 + θL - 1 / 2) * φ''₁ * Δx ^ 2 := by
  rw [quadraticBoundaryErrorLeft1D_def]; ring

/-- Exact right-boundary isolation of `quadraticErrorGreen1D` when `θL = 1` and `τ_k = 0` for
`1 ≤ k ≤ N - 2` (Section 3.1.2, Eq. (23)). -/
theorem quadraticErrorGreen1D_right_isolated {N : ℕ} (hN : 3 ≤ N) {θR : ℝ} (hθR : 0 < θR)
    (Δx : ℝ) (τ : ℕ → ℝ) (hτ : ∀ k ∈ Finset.Icc 1 (N - 2), τ k = 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (N - 1)) :
    quadraticErrorGreen1D N Δx 1 θR τ i =
      -((i : ℝ) / (2 * ((N : ℝ) + θR - 1))) * θR * (1 + θR) * τ (N - 1) * Δx ^ 2 := by
  rw [Finset.mem_Icc] at hi
  have hden_pos : 0 < (N : ℝ) + θR - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hcast_Nm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hflux :
      quadraticFluxRight1D N Δx 1 θR τ =
        Δx * ((((N : ℝ) - 1) + θR * (1 - θR) / 2) * τ (N - 1)) / ((N : ℝ) + θR - 1) := by
    rw [quadraticFluxRight1D_def]
    have hsum : ∑ k ∈ Finset.Icc 2 (N - 2), (1 - 1 - (k : ℝ)) * τ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [hτ k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩), mul_zero]
    have hτ1 : τ 1 = 0 := hτ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hden : (N : ℝ) + 1 + θR - 2 = (N : ℝ) + θR - 1 := by ring
    rw [hsum, hτ1, hden]; ring
  have hsum1 :
      ∑ k ∈ Finset.Icc 2 (N - 1), (1 - 1 - (k : ℝ)) * τ k = -(((N : ℝ) - 1) * τ (N - 1)) := by
    have hsplit : Finset.Icc 2 (N - 1) = insert (N - 1) (Finset.Icc 2 (N - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : N - 1 ∉ Finset.Icc 2 (N - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem,
      Finset.sum_eq_zero (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [hτ k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩), mul_zero]),
      add_zero, hcast_Nm1]
    ring
  have hsum2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k =
        ((i : ℝ) - ((N : ℝ) - 1)) * τ (N - 1) := by
    rw [sum_tail_eq_single_right hi.1 hi.2 _ fun k hk ↦ by rw [hτ k hk, mul_zero]]
    split_ifs with hiNm1
    · subst hiNm1; rw [hcast_Nm1]; ring
    · rw [hcast_Nm1]
  have hτ1 : τ 1 = 0 := hτ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [quadraticErrorGreen1D_def, hflux, hτ1, hsum1, hsum2]
  by_cases hΔx : Δx = 0
  · subst hΔx; simp
  · field_simp [hΔx, hden_pos.ne']; ring

/-- Substituting the leading RHS-affected quadratic truncation error
`τ_{N-1} = (-1/2 θ_R² + θ_R - 1/2) φ''_{N-1}` into `quadraticBoundaryErrorRight1D` gives
Eq. (23). -/
theorem quadraticBoundaryErrorRight1D_rhs_leading (N i : ℕ) (Δx θR φ''Nm1 : ℝ) :
    quadraticBoundaryErrorRight1D N i Δx θR ((-(1 / 2 : ℝ) * θR ^ 2 + θR - 1 / 2) * φ''Nm1) =
      -((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) *
        (-(1 / 2 : ℝ) * θR ^ 2 + θR - 1 / 2) * φ''Nm1 * Δx ^ 2 := by
  rw [quadraticBoundaryErrorRight1D_def]; ring

/-- Sign opposition (Section 3.1.1, line 373): for `1 ≤ i ≤ N - 1`, `0 < Δx`, `0 < θL`, and
`τ1 ≠ 0`, the linear left-boundary error component `ξ_i^L` has sign strictly opposite to `τ_1`. -/
theorem linearBoundaryErrorLeft1D_mul_tau_neg {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1)
    {Δx θL τ1 : ℝ} (hΔx : 0 < Δx) (hθL : 0 < θL) (hτ1 : τ1 ≠ 0) :
    linearBoundaryErrorLeft1D N i Δx θL τ1 * τ1 < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith
  have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
  have hfactor : (i : ℝ) / (N : ℝ) - 1 < 0 := by rw [sub_lt_zero, div_lt_one hN_pos]; exact hi_lt
  rw [linearBoundaryErrorLeft1D_def]
  have hprod :
      ((i : ℝ) / (N : ℝ) - 1) * θL * τ1 * Δx ^ 2 * τ1 =
        ((i : ℝ) / (N : ℝ) - 1) * (θL * Δx ^ 2 * τ1 ^ 2) := by ring
  rw [hprod]
  have hpos_rhs : 0 < θL * Δx ^ 2 * τ1 ^ 2 := by
    have hτsq : 0 < τ1 ^ 2 := sq_pos_of_ne_zero hτ1
    positivity
  exact mul_neg_of_neg_of_pos hfactor hpos_rhs

/-- Sign opposition (Section 3.1.1, line 373): for `1 ≤ i ≤ N - 1`, `0 < Δx`, `0 < θR`, and
`τNm1 ≠ 0`, the linear right-boundary error component `ξ_i^R` has sign strictly opposite to
`τ_{N-1}`. -/
theorem linearBoundaryErrorRight1D_mul_tau_neg {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1)
    {Δx θR τNm1 : ℝ} (hΔx : 0 < Δx) (hθR : 0 < θR) (hτNm1 : τNm1 ≠ 0) :
    linearBoundaryErrorRight1D N i Δx θR τNm1 * τNm1 < 0 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [linearBoundaryErrorRight1D_def]
  have hprod :
      -((i : ℝ) / (N : ℝ)) * θR * τNm1 * Δx ^ 2 * τNm1 =
        -(((i : ℝ) / (N : ℝ)) * θR * Δx ^ 2 * τNm1 ^ 2) := by ring
  rw [hprod]
  have hpos_rhs : 0 < ((i : ℝ) / (N : ℝ)) * θR * Δx ^ 2 * τNm1 ^ 2 := by
    have hτsq : 0 < τNm1 ^ 2 := sq_pos_of_ne_zero hτNm1
    positivity
  exact neg_lt_zero.mpr hpos_rhs

/-- Sign opposition (Section 3.1.2, line 439): for `1 ≤ i ≤ N - 1`, `0 < Δx`, `0 < θL`, and
`τ1 ≠ 0`, the quadratic left-boundary error component `ξ_i^L` has sign strictly opposite to
`τ_1`. -/
theorem quadraticBoundaryErrorLeft1D_mul_tau_neg {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1)
    {Δx θL τ1 : ℝ} (hΔx : 0 < Δx) (hθL : 0 < θL) (hτ1 : τ1 ≠ 0) :
    quadraticBoundaryErrorLeft1D N i Δx θL τ1 * τ1 < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
  have hfactor : (i : ℝ) / (N : ℝ) - 1 < 0 := by rw [sub_lt_zero, div_lt_one hN_pos]; exact hi_lt
  rw [quadraticBoundaryErrorLeft1D_def]
  have hprod :
      (1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) - 1) * θL * (1 + θL) * τ1 * Δx ^ 2 * τ1 =
        ((i : ℝ) / (N : ℝ) - 1) * ((1 / 2 : ℝ) * θL * (1 + θL) * Δx ^ 2 * τ1 ^ 2) := by ring
  rw [hprod]
  have hpos_rhs : 0 < (1 / 2 : ℝ) * θL * (1 + θL) * Δx ^ 2 * τ1 ^ 2 := by
    have hτsq : 0 < τ1 ^ 2 := sq_pos_of_ne_zero hτ1
    positivity
  exact mul_neg_of_neg_of_pos hfactor hpos_rhs

/-- Sign opposition (Section 3.1.2, line 439): for `1 ≤ i ≤ N - 1`, `0 < Δx`, `0 < θR`, and
`τNm1 ≠ 0`, the quadratic right-boundary error component `ξ_i^R` has sign strictly opposite to
`τ_{N-1}`. -/
theorem quadraticBoundaryErrorRight1D_mul_tau_neg {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N - 1)
    {Δx θR τNm1 : ℝ} (hΔx : 0 < Δx) (hθR : 0 < θR) (hτNm1 : τNm1 ≠ 0) :
    quadraticBoundaryErrorRight1D N i Δx θR τNm1 * τNm1 < 0 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [quadraticBoundaryErrorRight1D_def]
  have hprod :
      -((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) * τNm1 * Δx ^ 2 * τNm1 =
        -(((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) * Δx ^ 2 * τNm1 ^ 2) := by ring
  rw [hprod]
  have hpos_rhs : 0 < ((i : ℝ) / (2 * (N : ℝ))) * θR * (1 + θR) * Δx ^ 2 * τNm1 ^ 2 := by
    have hτsq : 0 < τNm1 ^ 2 := sq_pos_of_ne_zero hτNm1
    positivity
  exact neg_lt_zero.mpr hpos_rhs

/-- Opposite sign between the RHS-affected linear and RHS-affected quadratic left-boundary error
components across all `θ ∈ (0, 1)` when `φ'' ≠ 0` (Section 3.1.3, line 464, and Section 4.1,
lines 586 and 595). -/
theorem linear_vs_quadratic_rhs_boundaryErrorLeft1D_opposite_sign {N i : ℕ} (hi1 : 1 ≤ i)
    (hiN : i ≤ N - 1) {Δx θ φ'' : ℝ} (hΔx : 0 < Δx) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hφ'' : φ'' ≠ 0) :
    linearBoundaryErrorLeft1D N i Δx θ (((θ - θ ^ 2) / 2) * φ'') *
      quadraticBoundaryErrorLeft1D N i Δx θ ((-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2) * φ'') < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_lt : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
  have hfactor_sq : 0 < ((i : ℝ) / (N : ℝ) - 1) ^ 2 :=
    sq_pos_of_neg (by rw [sub_lt_zero, div_lt_one hN_pos]; exact hi_lt)
  rw [linearBoundaryErrorLeft1D_rhs_leading, quadraticBoundaryErrorLeft1D_rhs_leading]
  have hquad_neg : -(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2 = -((1 - θ) ^ 2 / 2) := by ring
  rw [hquad_neg]
  have hprod :
      ((i : ℝ) / (N : ℝ) - 1) * (θ ^ 2 * (1 - θ) / 2) * φ'' * Δx ^ 2 *
        ((1 / 2 : ℝ) * ((i : ℝ) / (N : ℝ) - 1) * θ * (1 + θ) * (-((1 - θ) ^ 2 / 2)) * φ'' *
          Δx ^ 2) =
        -(((i : ℝ) / (N : ℝ) - 1) ^ 2 * (θ ^ 3 * (1 + θ) * (1 - θ) ^ 3 / 8) *
          φ'' ^ 2 * Δx ^ 4) := by ring
  rw [hprod]
  have hθ0 := hθ.1
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hθ_coeff : 0 < θ ^ 3 * (1 + θ) * (1 - θ) ^ 3 / 8 := by positivity
  exact neg_lt_zero.mpr (mul_pos (mul_pos (mul_pos hfactor_sq hθ_coeff) (sq_pos_of_ne_zero hφ''))
    (pow_pos hΔx 4))

end BoundaryIsolation

/-! ### 2. Interior Green's Integral Eq. (17) and Additive Error Decomposition -/

section InteriorAndDecomposition

/-- Exact Green's-kernel representation of `interiorErrorIntegral1D` (`\label{eqn:inner_contrib}`,
Eq. (17)): on `[x_L, x_R]` (`x_R ≠ x_L`), `interiorErrorIntegral1D Δx xL xR xi φ` equals
`(Δx² / 12) ∫_{x_L}^{x_R} G(x_i, x) φ⁽⁴⁾(x) dx`, where `G` is the 1D Dirichlet Green's function. -/
theorem interiorErrorIntegral1D_eq_green (Δx xL xR xi : ℝ) (hxLR : xR - xL ≠ 0) {φ : ℝ → ℝ}
    (hSplit4 : IntervalIntegrable (iteratedDeriv 4 φ) volume xL xi ∧
      IntervalIntegrable (iteratedDeriv 4 φ) volume xi xR) :
    interiorErrorIntegral1D Δx xL xR xi φ =
      (Δx ^ 2 / 12) *
        (((xR - xi) / (xR - xL)) *
            (∫ x in xL..xi, (x - xL) * iteratedDeriv 4 φ x) +
          ((xi - xL) / (xR - xL)) *
            (∫ x in xi..xR, (xR - x) * iteratedDeriv 4 φ x)) := by
  have hIntX4_left : IntervalIntegrable (fun x ↦ x * iteratedDeriv 4 φ x) volume xL xi :=
    hSplit4.1.continuousOn_mul continuous_id.continuousOn
  have hIntX4_right : IntervalIntegrable (fun x ↦ x * iteratedDeriv 4 φ x) volume xi xR :=
    hSplit4.2.continuousOn_mul continuous_id.continuousOn
  have h1 :
      (∫ x in xL..xi, (x - xL) * iteratedDeriv 4 φ x) =
        (∫ x in xL..xi, x * iteratedDeriv 4 φ x) - xL * ∫ x in xL..xi, iteratedDeriv 4 φ x := by
    have hsub :
        (fun x ↦ (x - xL) * iteratedDeriv 4 φ x) =
          fun x ↦ x * iteratedDeriv 4 φ x - xL * iteratedDeriv 4 φ x := by
      ext x; ring
    rw [hsub, intervalIntegral.integral_sub hIntX4_left (hSplit4.1.const_mul xL),
      intervalIntegral.integral_const_mul]
  have h2 :
      (∫ x in xi..xR, (xR - x) * iteratedDeriv 4 φ x) =
        xR * (∫ x in xi..xR, iteratedDeriv 4 φ x) - ∫ x in xi..xR, x * iteratedDeriv 4 φ x := by
    have hsub :
        (fun x ↦ (xR - x) * iteratedDeriv 4 φ x) =
          fun x ↦ xR * iteratedDeriv 4 φ x - x * iteratedDeriv 4 φ x := by
      ext x; ring
    rw [hsub, intervalIntegral.integral_sub (hSplit4.2.const_mul xR) hIntX4_right,
      intervalIntegral.integral_const_mul]
  have hsum4 :
      (∫ x in xL..xi, iteratedDeriv 4 φ x) + (∫ x in xi..xR, iteratedDeriv 4 φ x) =
        ∫ x in xL..xR, iteratedDeriv 4 φ x :=
    intervalIntegral.integral_add_adjacent_intervals hSplit4.1 hSplit4.2
  have hsumX4 :
      (∫ x in xL..xi, x * iteratedDeriv 4 φ x) + (∫ x in xi..xR, x * iteratedDeriv 4 φ x) =
        ∫ x in xL..xR, x * iteratedDeriv 4 φ x :=
    intervalIntegral.integral_add_adjacent_intervals hIntX4_left hIntX4_right
  rw [interiorErrorIntegral1D_def, h1, h2]
  congr 1
  field_simp [hxLR]
  rw [← hsum4, ← hsumX4]
  ring

/-- Vanishing of the interior Green's integral `interiorErrorIntegral1D` at the left boundary
`x_i = x_L`. -/
theorem interiorErrorIntegral1D_left_endpoint (Δx xL xR : ℝ) (φ : ℝ → ℝ) :
    interiorErrorIntegral1D Δx xL xR xL φ = 0 := by
  rw [interiorErrorIntegral1D_def]
  simp

/-- Vanishing of the interior Green's integral `interiorErrorIntegral1D` at the right boundary
`x_i = x_R` when `x_R - x_L ≠ 0`. -/
theorem interiorErrorIntegral1D_right_endpoint (Δx xL xR : ℝ) (hxLR : xR - xL ≠ 0) (φ : ℝ → ℝ) :
    interiorErrorIntegral1D Δx xL xR xR φ = 0 := by
  rw [interiorErrorIntegral1D_def]
  simp only [intervalIntegral.integral_same, mul_zero, add_zero]
  field_simp [hxLR]
  ring

/-- Left near-boundary truncation-error restriction (`τ_1` at `k = 1`, zero elsewhere). -/
def leftOnlyTau (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 1 then τ 1 else 0

/-- Right near-boundary truncation-error restriction (`τ_{N-1}` at `k = N - 1`, zero elsewhere). -/
def rightOnlyTau (N : ℕ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = N - 1 then τ (N - 1) else 0

/-- Interior truncation-error restriction (`τ_k` for `k ≠ 1, N - 1`, zero at near-boundary
nodes). -/
def interiorOnlyTau (N : ℕ) (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 1 ∨ k = N - 1 then 0 else τ k

private lemma tau_split_three {N : ℕ} (hN : 3 ≤ N) (τ : ℕ → ℝ) (k : ℕ) :
    τ k = leftOnlyTau τ k + rightOnlyTau N τ k + interiorOnlyTau N τ k := by
  have h1Nm1 : (1 : ℕ) ≠ N - 1 := by omega
  simp only [leftOnlyTau, rightOnlyTau, interiorOnlyTau]
  split_ifs <;> simp_all

/-- Exact additive decomposition of the 1D linear Green's-function solution into left-boundary
(`k = 1`), right-boundary (`k = N - 1`), and interior (`2 ≤ k ≤ N - 2`) truncation error
contributions (Section 3.1.1, line 386: `ξ_i = ξ_i^L + ξ_i^R + ξ_i^{in}`). -/
theorem linearErrorGreen1D_decomp {N : ℕ} (hN : 3 ≤ N) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    linearErrorGreen1D N Δx θL θR τ i =
      linearErrorGreen1D N Δx θL θR (leftOnlyTau τ) i +
        linearErrorGreen1D N Δx θL θR (rightOnlyTau N τ) i +
        linearErrorGreen1D N Δx θL θR (interiorOnlyTau N τ) i := by
  let c : ℝ := ((i : ℝ) + θL - 1) / ((N : ℝ) + θL + θR - 2) - 1
  have hs1 :
      ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k =
        (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * leftOnlyTau τ k) +
          (∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * rightOnlyTau N τ k) +
          ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * interiorOnlyTau N τ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tau_split_three hN τ k]; ring
  have hs2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k =
        (∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * leftOnlyTau τ k) +
          (∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * rightOnlyTau N τ k) +
          ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * interiorOnlyTau N τ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tau_split_three hN τ k]; ring
  calc
    linearErrorGreen1D N Δx θL θR τ i
      = Δx ^ 2 *
          (c * ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) + θL - 1) * τ k -
            ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k) := by
        rw [linearErrorGreen1D_def]
    _ = linearErrorGreen1D N Δx θL θR (leftOnlyTau τ) i +
          linearErrorGreen1D N Δx θL θR (rightOnlyTau N τ) i +
          linearErrorGreen1D N Δx θL θR (interiorOnlyTau N τ) i := by
        rw [hs1, hs2, linearErrorGreen1D_def, linearErrorGreen1D_def, linearErrorGreen1D_def]
        dsimp only [c]; ring

/-- Exact additive decomposition of the 1D quadratic Green's-function solution into left-boundary
(`k = 1`), right-boundary (`k = N - 1`), and interior (`2 ≤ k ≤ N - 2`) truncation error
contributions (Section 3.1.2, line 441: `ξ_i = ξ_i^L + ξ_i^R + ξ_i^{in}`). -/
theorem quadraticErrorGreen1D_decomp {N : ℕ} (hN : 3 ≤ N) (Δx θL θR : ℝ) (τ : ℕ → ℝ) (i : ℕ) :
    quadraticErrorGreen1D N Δx θL θR τ i =
      quadraticErrorGreen1D N Δx θL θR (leftOnlyTau τ) i +
        quadraticErrorGreen1D N Δx θL θR (rightOnlyTau N τ) i +
        quadraticErrorGreen1D N Δx θL θR (interiorOnlyTau N τ) i := by
  have hflux :
      quadraticFluxRight1D N Δx θL θR τ =
        quadraticFluxRight1D N Δx θL θR (leftOnlyTau τ) +
          quadraticFluxRight1D N Δx θL θR (rightOnlyTau N τ) +
          quadraticFluxRight1D N Δx θL θR (interiorOnlyTau N τ) := by
    have h1 := tau_split_three hN τ 1
    have hNm1 := tau_split_three hN τ (N - 1)
    have hs :
        ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * τ k =
          (∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * leftOnlyTau τ k) +
            (∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * rightOnlyTau N τ k) +
            ∑ k ∈ Finset.Icc 2 (N - 2), (1 - θL - (k : ℝ)) * interiorOnlyTau N τ k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tau_split_three hN τ k]; ring
    rw [quadraticFluxRight1D_def, quadraticFluxRight1D_def, quadraticFluxRight1D_def,
      quadraticFluxRight1D_def, h1, hNm1, hs]
    ring
  have h1 := tau_split_three hN τ 1
  have hs1 :
      ∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * τ k =
        (∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * leftOnlyTau τ k) +
          (∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * rightOnlyTau N τ k) +
          ∑ k ∈ Finset.Icc 2 (N - 1), (1 - θL - (k : ℝ)) * interiorOnlyTau N τ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tau_split_three hN τ k]; ring
  have hs2 :
      ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * τ k =
        (∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * leftOnlyTau τ k) +
          (∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * rightOnlyTau N τ k) +
          ∑ k ∈ Finset.Icc (i + 1) (N - 1), ((i : ℝ) - (k : ℝ)) * interiorOnlyTau N τ k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tau_split_three hN τ k]; ring
  rw [quadraticErrorGreen1D_def, quadraticErrorGreen1D_def, quadraticErrorGreen1D_def,
    quadraticErrorGreen1D_def, hflux, h1, hs1, hs2]
  ring

end InteriorAndDecomposition

/-! ### 3. Section 3.1.3 Overview: Extremizers, Crossovers, Special Weight & Trapped Nodes -/

section OverviewAndComparison1D

/-- Jomaa–Macaskill exact-RHS linear boundary error coefficient `θ (1 - θ) / 2` attains its
unique maximum `1 / 8` on `[0, 1]` at `θ = 1 / 2` (Section 3.1.1, line 369). -/
theorem linear_noRhs_boundary_coeff_max (θ : ℝ) :
    θ * (1 - θ) / 2 ≤ 1 / 8 ∧ (θ * (1 - θ) / 2 = 1 / 8 ↔ θ = 1 / 2) := by
  have hid : 1 / 8 - θ * (1 - θ) / 2 = (θ - 1 / 2) ^ 2 / 2 := by ring
  constructor
  · nlinarith [sq_nonneg (θ - 1 / 2)]
  · constructor
    · intro h
      have hsq : (θ - 1 / 2) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; norm_num

/-- RHS-affected linear boundary error coefficient `θ² (1 - θ) / 2` attains its unique maximum
`2 / 27` on `[0, 1]` at `θ = 2 / 3` (Section 3.1.1, line 369). -/
theorem linear_rhs_boundary_coeff_max {θ : ℝ} (hθ : 0 ≤ θ) :
    θ ^ 2 * (1 - θ) / 2 ≤ 2 / 27 ∧ (θ ^ 2 * (1 - θ) / 2 = 2 / 27 ↔ θ = 2 / 3) := by
  have hid : 2 / 27 - θ ^ 2 * (1 - θ) / 2 = (3 * θ - 2) ^ 2 * (3 * θ + 1) / 54 := by ring
  have hpos : 0 < 3 * θ + 1 := by linarith
  constructor
  · have hnonneg : 0 ≤ (3 * θ - 2) ^ 2 * (3 * θ + 1) / 54 :=
      div_nonneg (mul_nonneg (sq_nonneg _) hpos.le) (by norm_num)
    linarith
  · constructor
    · intro h
      have hnum : (3 * θ - 2) ^ 2 * (3 * θ + 1) = 0 := by linarith
      have hsq : (3 * θ - 2) ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_right hpos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; norm_num

/-- Strict reduction of the linear boundary error coefficient across `θ ∈ (0, 1)` when PIC RHS
inaccuracies are present: `0 < θ² (1 - θ) / 2 < θ (1 - θ) / 2` (Section 3.1.3, line 464,
Figure 5 `\label{fig:xi_compare}`). -/
theorem linear_rhs_reduces_boundary_coeff {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    0 < θ ^ 2 * (1 - θ) / 2 ∧ θ ^ 2 * (1 - θ) / 2 < θ * (1 - θ) / 2 := by
  have hθ0 := hθ.1
  have hθ1 : 0 < 1 - θ := sub_pos.mpr hθ.2
  constructor
  · positivity
  · have hdiff : θ * (1 - θ) / 2 - θ ^ 2 * (1 - θ) / 2 = θ * (1 - θ) ^ 2 / 2 := by ring
    have hpos : 0 < θ * (1 - θ) ^ 2 / 2 := by positivity
    linarith

/-- Critical angle `θ_q = (√17 - 1) / 8` (`≈ 0.3904`) maximizing the RHS-affected quadratic
boundary error magnitude `(1 / 4) θ (1 + θ) (1 - θ)²` on `[0, 1]` (Section 3.1.2, lines 435 and
439). -/
noncomputable def quadraticRhsCriticalTheta : ℝ :=
  (Real.sqrt 17 - 1) / 8

/-- `quadraticRhsCriticalTheta = (√17 - 1) / 8` lies strictly inside `(0, 1)` and satisfies
`4 θ_q² + θ_q - 1 = 0`. -/
theorem quadraticRhsCriticalTheta_mem_Ioo_and_sq :
    quadraticRhsCriticalTheta ∈ Ioo (0 : ℝ) 1 ∧
      4 * quadraticRhsCriticalTheta ^ 2 + quadraticRhsCriticalTheta - 1 = 0 := by
  have h16 : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h25 : Real.sqrt 17 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [quadraticRhsCriticalTheta]; linarith
  · dsimp only [quadraticRhsCriticalTheta]; linarith
  · dsimp only [quadraticRhsCriticalTheta]
    linear_combination (1 / 16 : ℝ) * hsq17

/-- The RHS-affected quadratic boundary error coefficient `(1 / 4) θ (1 + θ) (1 - θ)²` attains its
unique maximum on `[0, 1]` at `θ = (√17 - 1) / 8` (Section 3.1.2, line 435). -/
theorem quadratic_rhs_boundary_coeff_max {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 ≤
      (1 / 4 : ℝ) * quadraticRhsCriticalTheta * (1 + quadraticRhsCriticalTheta) *
        (1 - quadraticRhsCriticalTheta) ^ 2 ∧
    ((1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 =
      (1 / 4 : ℝ) * quadraticRhsCriticalTheta * (1 + quadraticRhsCriticalTheta) *
        (1 - quadraticRhsCriticalTheta) ^ 2 ↔ θ = quadraticRhsCriticalTheta) := by
  obtain ⟨hq_mem, hq_eq⟩ := quadraticRhsCriticalTheta_mem_Ioo_and_sq
  let q := quadraticRhsCriticalTheta
  let P : ℝ := -θ ^ 2 + (1 - 2 * q) * θ + (1 + 2 * q - 3 * q ^ 2)
  have hP_pos : 0 < P := by
    have hθ_prod : 0 ≤ θ * (1 - θ) := mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)
    have hP_id :
        P = θ * (1 - θ) + (1 - θ) * ((1 + 11 * q) / 4) + θ * ((1 + 3 * q) / 4) -
          (3 / 4 : ℝ) * (4 * q ^ 2 + q - 1) := by
      dsimp only [P]; ring
    rw [hP_id, hq_eq]
    have hq0 := hq_mem.1
    have h1 : 0 ≤ (1 - θ) * ((1 + 11 * q) / 4) :=
      mul_nonneg (sub_nonneg.mpr hθ.2) (by linarith)
    have h2 : 0 ≤ θ * ((1 + 3 * q) / 4) :=
      mul_nonneg hθ.1 (by linarith)
    nlinarith [hθ.1, sub_nonneg.mpr hθ.2]
  have hdiff :
      (1 / 4 : ℝ) * q * (1 + q) * (1 - q) ^ 2 - (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 =
        (1 / 4 : ℝ) * ((θ - q) ^ 2 * P + (θ - q) * (1 - q) * (4 * q ^ 2 + q - 1)) := by
    dsimp only [P]; ring
  rw [hq_eq, mul_zero, add_zero] at hdiff
  constructor
  · have hnonneg : 0 ≤ (1 / 4 : ℝ) * ((θ - q) ^ 2 * P) := by positivity
    dsimp only [q] at hdiff
    linarith
  · constructor
    · intro heq
      dsimp only [q] at hdiff
      have hprod : (θ - quadraticRhsCriticalTheta) ^ 2 * P = 0 := by linarith
      have hsq : (θ - quadraticRhsCriticalTheta) ^ 2 = 0 :=
        (mul_eq_zero.mp hprod).resolve_right hP_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; rfl

/-- Boundary truncation error crossover at `θ = 1 / 2` (Section 3.1.3, line 453, Figure 4
`\label{fig:tau_compare}`): for `θ ∈ (0, 1 / 2)`, the RHS-affected linear leading coefficient
`|(θ - θ²) / 2|` is strictly smaller than the RHS-affected quadratic coefficient
`|-1/2 θ² + θ - 1/2|`. -/
theorem tau1_rhs_linear_lt_quadratic_of_lt_half {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    |(θ - θ ^ 2) / 2| < |-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2| := by
  have h1 : 0 < (θ - θ ^ 2) / 2 := by nlinarith [hθ.1, hθ.2]
  have h2 : -(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2 = -((1 - θ) ^ 2 / 2) := by ring
  have h3 : 0 < (1 - θ) ^ 2 / 2 := by nlinarith [hθ.2]
  rw [abs_of_pos h1, h2, abs_neg, abs_of_pos h3]
  nlinarith [hθ.1, hθ.2]

/-- At `θ = 1 / 2`, the leading boundary truncation error magnitudes of the RHS-affected linear
and quadratic schemes coincide at `1 / 8` (Section 3.1.3, line 453, Figure 4). -/
theorem tau1_rhs_linear_eq_quadratic_at_half :
    |((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2) / 2| =
      |-(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) - 1 / 2| := by
  norm_num

/-- For `θ ∈ (1 / 2, 1)`, the RHS-affected quadratic scheme has strictly smaller leading
boundary truncation error magnitude than the RHS-affected linear scheme (Section 3.1.3, line 453,
Figure 4 `\label{fig:tau_compare}`). -/
theorem tau1_rhs_quadratic_lt_linear_of_gt_half {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2 : ℝ) 1) :
    |-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2| < |(θ - θ ^ 2) / 2| := by
  have h1 : 0 < (θ - θ ^ 2) / 2 := by nlinarith [hθ.1, hθ.2]
  have h2 : -(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2 = -((1 - θ) ^ 2 / 2) := by ring
  have h3 : 0 < (1 - θ) ^ 2 / 2 := by nlinarith [hθ.2]
  rw [abs_of_pos h1, h2, abs_neg, abs_of_pos h3]
  nlinarith [hθ.1, hθ.2]

/-- Boundary numerical error crossover at `θ = √2 - 1` (`≈ 0.4142`, Section 3.1.3, line 464,
Figure 5 `\label{fig:xi_compare}`): for `θ ∈ (0, √2 - 1)`, the RHS-affected linear boundary error
magnitude `|θ² (1 - θ) / 2|` is strictly smaller than the RHS-affected quadratic boundary error
magnitude `|(1 / 2) θ (1 + θ) (-1/2 θ² + θ - 1/2)|`. -/
theorem xiL_rhs_linear_lt_quadratic_of_lt_sqrt2_sub_one {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (Real.sqrt 2 - 1)) :
    |θ ^ 2 * (1 - θ) / 2| <
      |(1 / 2 : ℝ) * θ * (1 + θ) * (-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2)| := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt1 : θ < 1 := by
    have : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hθ.2]
  have h1 : 0 < θ ^ 2 * (1 - θ) / 2 := by
    have := hθ.1
    have : 0 < 1 - θ := sub_pos.mpr hlt1
    positivity
  have h2 :
      (1 / 2 : ℝ) * θ * (1 + θ) * (-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2) =
        -((1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2) := by ring
  have h3 : 0 < (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 := by
    have := hθ.1
    have : 0 < 1 - θ := sub_pos.mpr hlt1
    positivity
  rw [abs_of_pos h1, h2, abs_neg, abs_of_pos h3]
  have hquad_pos : 0 < 1 - 2 * θ - θ ^ 2 := by
    have : (θ + 1) ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith [hθ.1, hθ.2]
    linarith
  have hdiff :
      (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 - θ ^ 2 * (1 - θ) / 2 =
        (1 / 4 : ℝ) * θ * (1 - θ) * (1 - 2 * θ - θ ^ 2) := by ring
  have hfactor_pos : 0 < (1 / 4 : ℝ) * θ * (1 - θ) * (1 - 2 * θ - θ ^ 2) := by
    have := hθ.1
    have : 0 < 1 - θ := sub_pos.mpr hlt1
    positivity
  linarith

/-- At `θ = √2 - 1`, the leading boundary numerical error magnitudes of the RHS-affected linear
and quadratic schemes are equal (Section 3.1.3, line 464, Figure 5). -/
theorem xiL_rhs_linear_eq_quadratic_at_sqrt2_sub_one :
    |(Real.sqrt 2 - 1) ^ 2 * (1 - (Real.sqrt 2 - 1)) / 2| =
      |(1 / 2 : ℝ) * (Real.sqrt 2 - 1) * (1 + (Real.sqrt 2 - 1)) *
        (-(1 / 2 : ℝ) * (Real.sqrt 2 - 1) ^ 2 + (Real.sqrt 2 - 1) - 1 / 2)| := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlhs : 0 < (Real.sqrt 2 - 1) ^ 2 * (1 - (Real.sqrt 2 - 1)) / 2 := by
    have : 0 < Real.sqrt 2 - 1 := by linarith
    have : 0 < 1 - (Real.sqrt 2 - 1) := by linarith
    positivity
  have hrhs_eq :
      (1 / 2 : ℝ) * (Real.sqrt 2 - 1) * (1 + (Real.sqrt 2 - 1)) *
          (-(1 / 2 : ℝ) * (Real.sqrt 2 - 1) ^ 2 + (Real.sqrt 2 - 1) - 1 / 2) =
        -((1 / 4 : ℝ) * (Real.sqrt 2 - 1) * (1 + (Real.sqrt 2 - 1)) *
          (1 - (Real.sqrt 2 - 1)) ^ 2) := by ring
  have hrhs_pos :
      0 < (1 / 4 : ℝ) * (Real.sqrt 2 - 1) * (1 + (Real.sqrt 2 - 1)) *
        (1 - (Real.sqrt 2 - 1)) ^ 2 := by
    have : 0 < Real.sqrt 2 - 1 := by linarith
    have : 0 < 1 - (Real.sqrt 2 - 1) := by linarith
    positivity
  rw [abs_of_pos hlhs, hrhs_eq, abs_neg, abs_of_pos hrhs_pos]
  linear_combination ((1 / 4 : ℝ) * (Real.sqrt 2 - 1) * (2 - Real.sqrt 2)) * hsq2

/-- For `θ ∈ (√2 - 1, 1)`, the RHS-affected quadratic scheme has strictly smaller leading
boundary numerical error magnitude than the RHS-affected linear scheme (Section 3.1.3, line 464,
Figure 5 `\label{fig:xi_compare}`). -/
theorem xiL_rhs_quadratic_lt_linear_of_gt_sqrt2_sub_one {θ : ℝ}
    (hθ : θ ∈ Ioo (Real.sqrt 2 - 1) 1) :
    |(1 / 2 : ℝ) * θ * (1 + θ) * (-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2)| <
      |θ ^ 2 * (1 - θ) / 2| := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt0 : 0 < θ := by
    have : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [hθ.1]
  have h1 : 0 < θ ^ 2 * (1 - θ) / 2 := by
    have : 0 < 1 - θ := sub_pos.mpr hθ.2
    positivity
  have h2 :
      (1 / 2 : ℝ) * θ * (1 + θ) * (-(1 / 2 : ℝ) * θ ^ 2 + θ - 1 / 2) =
        -((1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2) := by ring
  have h3 : 0 < (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 := by
    have : 0 < 1 - θ := sub_pos.mpr hθ.2
    positivity
  rw [abs_of_pos h1, h2, abs_neg, abs_of_pos h3]
  have hquad_neg : θ ^ 2 + 2 * θ - 1 > 0 := by
    have hgt_sq : Real.sqrt 2 < θ + 1 := by linarith [hθ.1]
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    have : Real.sqrt 2 ^ 2 < (θ + 1) ^ 2 := by nlinarith
    linarith
  have hdiff :
      θ ^ 2 * (1 - θ) / 2 - (1 / 4 : ℝ) * θ * (1 + θ) * (1 - θ) ^ 2 =
        (1 / 4 : ℝ) * θ * (1 - θ) * (θ ^ 2 + 2 * θ - 1) := by ring
  have hfactor_pos : 0 < (1 / 4 : ℝ) * θ * (1 - θ) * (θ ^ 2 + 2 * θ - 1) := by
    have : 0 < 1 - θ := sub_pos.mpr hθ.2
    positivity
  linarith

/-- Special RHS modification `b̄_1 = ((1 + θ_L) / 2) φ''(x_1)` (Section 3.1.3, line 453,
Figure 4 `\label{fig:tau_compare}`): cancels the leading zeroth-order truncation term of the
linear scheme identically, upgrading the boundary truncation error from `O(1)` to `O(Δx)`. -/
theorem linearBoundaryLeftSpecialWeightTruncationError_isBigO {φ : ℝ → ℝ} {x1 θL : ℝ}
    (hθL : 0 < θL) (hφ : ContDiffAt ℝ 3 φ x1) :
    (fun Δx : ℝ ↦
        ((1 + θL) / 2) * iteratedDeriv 2 φ x1 -
          (linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  have hbase := linearBoundaryLeftTruncationError_isBigO (x1 := x1) hθL hφ
  refine hbase.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  ring

private lemma taylor_order1_isBigO {φ : ℝ → ℝ} {x0 : ℝ} (hφ : ContDiffAt ℝ 2 φ x0) :
    (fun h : ℝ ↦ φ (x0 + h) - (φ x0 + deriv φ x0 * h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
  obtain ⟨u, hu_open, hx0_u, hfu_raw⟩ := hφ.contDiffOn' le_rfl (by simp)
  have hfu : ContDiffOn ℝ 2 φ u := by simpa using hfu_raw
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu_open.mem_nhds hx0_u)
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let I := Set.Icc (x0 - δ) (x0 + δ)
  have hI_ball : I ⊆ Metric.ball x0 r := by
    intro t ht; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [I, δ] at ht; constructor <;> linarith [ht.1, ht.2]
  have hfI : ContDiffOn ℝ 2 φ I := hfu.mono (hI_ball.trans hr_sub)
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hcont2 : ContinuousOn (iteratedDeriv 2 φ) I := by
    refine (hfI.continuousOn_iteratedDerivWithin le_rfl huI).congr fun t ht ↦ ?_
    have hft : ContDiffAt ℝ 2 φ t :=
      hfu.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hI_ball ht)) hr_sub)
    exact (iteratedDerivWithin_eq_iteratedDeriv huI hft ht).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont2
  have hderiv1 : ContDiffOn ℝ 1 (deriv φ) u :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hu_open).mp hfu).2.2
  have hderiv_lip : ∀ t ∈ I, |deriv φ t - deriv φ x0| ≤ max M 0 * |t - x0| := by
    intro t ht
    have hlip := (convex_Icc (x0 - δ) (x0 + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv φ) (f' := iteratedDeriv 2 φ)
      (fun y hy ↦ by
        have h1 : ContDiffAt ℝ 1 (deriv φ) y :=
          hderiv1.contDiffAt (hu_open.mem_nhds (hr_sub (hI_ball hy)))
        have hd1 : DifferentiableAt ℝ (deriv φ) y := h1.differentiableAt one_ne_zero
        have hd2 : deriv (deriv φ) y = iteratedDeriv 2 φ y := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [← hd2]
        exact hd1.hasDerivAt.hasDerivWithinAt)
      (fun y hy ↦ by
        have hyM : |iteratedDeriv 2 φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
        rw [Real.norm_eq_abs]
        exact hyM.trans (le_max_left M 0))
      (⟨by linarith, by linarith⟩ : x0 ∈ Icc (x0 - δ) (x0 + δ)) ht
    simpa [Real.norm_eq_abs] using hlip
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M 0 + 1, ?_⟩
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  let g : ℝ → ℝ := fun t ↦ φ (x0 + t) - (φ x0 + deriv φ x0 * t)
  have hg0 : g 0 = 0 := by simp [g]
  have hgh : g h - g 0 = φ (x0 + h) - (φ x0 + deriv φ x0 * h) := by simp [g]
  have hg_lip := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t ↦ deriv φ (x0 + t) - deriv φ x0)
    (fun t ht ↦ by
      have ht_le : |t| ≤ |h| := by
        rcases mem_uIcc.mp ht with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans hth)]; exact hth
        · rw [abs_of_nonpos ht0, abs_of_nonpos (hth.trans ht0)]; linarith
      have htI : x0 + t ∈ I := by
        have htb := abs_lt.mp (lt_of_le_of_lt ht_le hh)
        exact ⟨by linarith, by linarith⟩
      have hft : ContDiffAt ℝ 2 φ (x0 + t) :=
        hfu.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hI_ball htI)) hr_sub)
      have hd_φ : HasDerivAt (fun s : ℝ ↦ φ (x0 + s)) (deriv φ (x0 + t) * 1) t :=
        ((hft.differentiableAt (by norm_num)).hasDerivAt).comp t ((hasDerivAt_id t).const_add x0)
      rw [mul_one] at hd_φ
      have hd_lin : HasDerivAt (fun s : ℝ ↦ φ x0 + deriv φ x0 * s) (deriv φ x0) t := by
        simpa using ((hasDerivAt_id t).const_mul (deriv φ x0)).const_add (φ x0)
      exact (hd_φ.sub hd_lin).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht_le : |t| ≤ |h| := by
        rcases mem_uIcc.mp ht with ⟨ht0, hth⟩ | ⟨hth, ht0⟩
        · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans hth)]; exact hth
        · rw [abs_of_nonpos ht0, abs_of_nonpos (hth.trans ht0)]; linarith
      have htI : x0 + t ∈ I := by
        have htabs : |t| < δ := lt_of_le_of_lt ht_le hh
        have htb := abs_lt.mp htabs
        exact ⟨by linarith, by linarith⟩
      have hb := hderiv_lip (x0 + t) htI
      have htsub : x0 + t - x0 = t := by ring
      rw [htsub] at hb
      rw [Real.norm_eq_abs]
      exact hb.trans (mul_le_mul_of_nonneg_left ht_le (le_max_right M 0)))
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hgh]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hg_lip
  have hnonneg : 0 ≤ |h| ^ 2 := by positivity
  calc |g h - g 0| ≤ max M 0 * |h| * |h| := hg_lip
    _ = max M 0 * |h| ^ 2 := by ring
    _ ≤ (max M 0 + 1) * |h| ^ 2 := by nlinarith
    _ = (max M 0 + 1) * |h ^ 2| := by rw [abs_pow]

/-- Two-sided linear scheme robustness on a node trapped between two Dirichlet boundaries at
`x_0 - θ_L Δ` and `x_0 + θ_R Δ` (Section 4.2.2, line 710, and Section 5, line 951): using linear
ghost extrapolation on both sides requires no interior neighbor and preserves uniform `O(1)`
truncation error. -/
theorem trappedNode_linear_truncation_isBigO {φ : ℝ → ℝ} {x0 θL θR : ℝ}
    (hθL : 0 < θL) (hθR : 0 < θR) (hφ : ContDiffAt ℝ 3 φ x0) :
    (fun Δ : ℝ ↦
        iteratedDeriv 2 φ x0 -
          (linearGhost θL (φ (x0 - θL * Δ)) (φ x0) - 2 * φ x0 +
            linearGhost θR (φ (x0 + θR * Δ)) (φ x0)) / Δ ^ 2) =O[𝓝[≠] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hL := linearBoundaryLeftTruncationError_isBigO (x1 := x0) hθL hφ
  have hlin_to_one : (fun Δ : ℝ ↦ Δ) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with Δ hΔ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔ
    simp [hΔ.le]
  have hL1 := hL.trans hlin_to_one
  have hbig := taylor_order1_isBigO (hφ.of_le (by norm_num))
  have htendR : Tendsto (fun Δ : ℝ ↦ θR * Δ) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun Δ : ℝ ↦ θR * Δ) := by fun_prop
    have h0 : θR * (0 : ℝ) = 0 := by ring
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend1 : Tendsto (fun Δ : ℝ ↦ Δ) (𝓝[≠] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hR_rem :
      (fun Δ : ℝ ↦ φ (x0 + θR * Δ) - (φ x0 + deriv φ x0 * (θR * Δ))) =O[𝓝[≠] 0]
        (fun Δ : ℝ ↦ Δ ^ 2) := by
    have hcomp := hbig.comp_tendsto htendR
    have hsq : (fun Δ : ℝ ↦ (θR * Δ) ^ 2) =O[𝓝[≠] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
      have hrew : (fun Δ : ℝ ↦ (θR * Δ) ^ 2) = fun Δ : ℝ ↦ θR ^ 2 * Δ ^ 2 := by ext Δ; ring
      rw [hrew]
      exact (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ ^ 2) (𝓝[≠] 0)).const_mul_left (θR ^ 2)
    exact hcomp.trans hsq
  have h1_rem :
      (fun Δ : ℝ ↦ φ (x0 + Δ) - (φ x0 + deriv φ x0 * Δ)) =O[𝓝[≠] 0] (fun Δ : ℝ ↦ Δ ^ 2) :=
    hbig.comp_tendsto htend1
  have hdiff_num :
      (fun Δ : ℝ ↦ linearGhost θR (φ (x0 + θR * Δ)) (φ x0) - φ (x0 + Δ)) =O[𝓝[≠] 0]
        (fun Δ : ℝ ↦ Δ ^ 2) := by
    refine ((hR_rem.const_mul_left θR⁻¹).sub h1_rem).congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun Δ ↦ ?_
    simp only [linearGhost_apply]; field_simp [hθR.ne']; ring
  have hdiff_div :
      (fun Δ : ℝ ↦ (linearGhost θR (φ (x0 + θR * Δ)) (φ x0) - φ (x0 + Δ)) / Δ ^ 2) =O[𝓝[≠] 0]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff] at hdiff_num ⊢
    obtain ⟨C, hC⟩ := hdiff_num
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_nhdsWithin_of_forall fun _ h ↦ h] with Δ hΔ hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
      div_le_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr hne))]
    simpa [Real.norm_eq_abs] using hΔ
  let C0 : ℝ := (1 / 2 : ℝ) * (1 - θL) * iteratedDeriv 2 φ x0
  have hconst : (fun _ : ℝ ↦ C0) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[≠] 0)).const_mul_left C0
  have hcomb := (hL1.sub hdiff_div).add hconst
  refine hcomb.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δ ↦ ?_
  dsimp only [C0]
  ring

/-- Spurious `O(1 / Δ)` truncation-error blowup of the quadratic stencil at a trapped node when the
missing interior point `φ(x_0 - Δ)` is replaced by the opposite Dirichlet boundary value
`φ(x_0 - θ_L Δ)` with `θ_R ≠ -1` (Section 4.2.2, line 710, Table 1 `161 × 161` anomaly, and
Section 5, line 951). -/
theorem trappedNode_quadratic_spurious_inner_blowup {φ : ℝ → ℝ} {x0 θL θR : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x0) :
    (fun Δ : ℝ ↦
        ((1 - θR) / (1 + θR)) * (φ (x0 - θL * Δ) - φ (x0 - Δ)) / Δ ^ 2 -
          ((1 - θR) / (1 + θR)) * (1 - θL) * deriv φ x0 / Δ) =O[𝓝[≠] 0]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hsub_eq :
      ∀ Δ : ℝ,
        (φ (x0 - θL * Δ) - φ (x0 - Δ)) - (1 - θL) * deriv φ x0 * Δ =
          (φ (x0 - θL * Δ) - (φ x0 - θL * deriv φ x0 * Δ)) -
            (φ (x0 - Δ) - (φ x0 - deriv φ x0 * Δ)) := by
    intro Δ; ring
  have hbig := taylor_order1_isBigO hφ
  have htendL : Tendsto (fun Δ : ℝ ↦ -θL * Δ) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun Δ : ℝ ↦ -θL * Δ) := by fun_prop
    have h0 : -θL * (0 : ℝ) = 0 := by ring
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htendR : Tendsto (fun Δ : ℝ ↦ -Δ) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun Δ : ℝ ↦ -Δ) := by fun_prop
    have h0 : -(0 : ℝ) = 0 := by ring
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hL :
      (fun Δ : ℝ ↦ φ (x0 - θL * Δ) - (φ x0 - θL * deriv φ x0 * Δ)) =O[𝓝[≠] 0]
        (fun Δ : ℝ ↦ Δ ^ 2) := by
    have hcomp := hbig.comp_tendsto htendL
    have hsq : (fun Δ : ℝ ↦ (-θL * Δ) ^ 2) =O[𝓝[≠] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
      have hrew : (fun Δ : ℝ ↦ (-θL * Δ) ^ 2) = fun Δ : ℝ ↦ (-θL) ^ 2 * Δ ^ 2 := by ext Δ; ring
      rw [hrew]
      exact (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ ^ 2) (𝓝[≠] 0)).const_mul_left ((-θL) ^ 2)
    refine (hcomp.trans hsq).congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun Δ ↦ ?_
    dsimp only [Function.comp_def]
    have hx : x0 + -θL * Δ = x0 - θL * Δ := by ring
    rw [hx]; ring
  have hR :
      (fun Δ : ℝ ↦ φ (x0 - Δ) - (φ x0 - deriv φ x0 * Δ)) =O[𝓝[≠] 0]
        (fun Δ : ℝ ↦ Δ ^ 2) := by
    have hcomp := hbig.comp_tendsto htendR
    have hsq : (fun Δ : ℝ ↦ (-Δ) ^ 2) =O[𝓝[≠] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
      have hrew : (fun Δ : ℝ ↦ (-Δ) ^ 2) = fun Δ : ℝ ↦ (1 : ℝ) * Δ ^ 2 := by ext Δ; ring
      rw [hrew]
      exact (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ Δ ^ 2) (𝓝[≠] 0)).const_mul_left 1
    refine (hcomp.trans hsq).congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun Δ ↦ ?_
    dsimp only [Function.comp_def]
    have hx : x0 + -Δ = x0 - Δ := by ring
    rw [hx]; ring
  have hnum :
      (fun Δ : ℝ ↦
          ((1 - θR) / (1 + θR)) *
            ((φ (x0 - θL * Δ) - φ (x0 - Δ)) - (1 - θL) * deriv φ x0 * Δ)) =O[𝓝[≠] 0]
        (fun Δ : ℝ ↦ Δ ^ 2) := by
    have hdiff_O := (hL.sub hR).const_mul_left ((1 - θR) / (1 + θR))
    refine hdiff_O.congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun Δ ↦ ?_
    dsimp only; rw [hsub_eq Δ]
  have hmul := hnum.mul (Asymptotics.isBigO_refl (fun Δ : ℝ ↦ (Δ ^ 2)⁻¹) (𝓝[≠] 0))
  have hcongr1 :
      (fun Δ : ℝ ↦
          ((1 - θR) / (1 + θR)) * ((φ (x0 - θL * Δ) - φ (x0 - Δ)) - (1 - θL) * deriv φ x0 * Δ) *
            (Δ ^ 2)⁻¹) =ᶠ[𝓝[≠] 0]
        (fun Δ : ℝ ↦
          ((1 - θR) / (1 + θR)) * (φ (x0 - θL * Δ) - φ (x0 - Δ)) / Δ ^ 2 -
            ((1 - θR) / (1 + θR)) * (1 - θL) * deriv φ x0 / Δ) := by
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    field_simp [hΔ]
  have hcongr2 :
      (fun Δ : ℝ ↦ Δ ^ 2 * (Δ ^ 2)⁻¹) =ᶠ[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    exact mul_inv_cancel₀ (pow_ne_zero 2 hΔ)
  exact hmul.congr' hcongr1 hcongr2

end OverviewAndComparison1D

end Papers.arxiv_2510_17580
