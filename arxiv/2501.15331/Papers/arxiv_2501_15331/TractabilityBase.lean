module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.ErrorAnalysis

/-!
# Dimension Dependence and Summable-Weight Tractability Base

This module formalizes the base results for the dimension-dependence and tractability analysis of
the randomized median rank-1 lattice `L_2`-approximation algorithm on weighted Korobov spaces
(`arXiv:2501.15331v3`): finite and infinite weight sums `G_d` and `G_∞`, exponential
product-factor bounds under `τ = η / G_d`, high-probability `L_2` error bounds in terms of `G_d`,
dimension-independent strong polynomial tractability under `∑_j γ_j^{1/(2α)} < ∞`, the
logarithmic weight-sum growth lemma for the `limsup` regime, and uniform `O(N^η)` bounds on
`P_N(τ, d, γ)` for arbitrary fixed `τ > 0` in the summable regime.

## Main declarations

- `Papers.arxiv_2501_15331.korobovWeightSum`,
  `Papers.arxiv_2501_15331.korobovWeightSumInf`,
  `Papers.arxiv_2501_15331.korobovProdFactor_eta_div_le`: weight sums `G_d`, `G_∞` and the bound
  `P_L(η / G_d, d, γ) ≤ exp(G_d) L^η`.
- `Papers.arxiv_2501_15331.err_bound_weightSum_of_params`,
  `Papers.arxiv_2501_15331.exists_prime_odd_err_bound_weightSum`,
  `Papers.arxiv_2501_15331.exists_prime_odd_err_bound_weightSum_unitBall`: high-probability `L_2`
  error bound at `τ = η / G_d` and its unit-ball specialization.
- `Papers.arxiv_2501_15331.thm_error_bound_summable`,
  `Papers.arxiv_2501_15331.thm_error_bound_summable_unitBall`: dimension-independent
  tractability theorems under summable `γ_j^{1/(2α)}`.
- `Papers.arxiv_2501_15331.exists_pos_korobovWeightSum_le_mul_log`,
  `Papers.arxiv_2501_15331.limsup_sum_div_log_lt_top_of_summable`: logarithmic growth bound
  `G_d ≤ D log d` and its deduction from summability.
- `Papers.arxiv_2501_15331.exists_const_korobovProdFactor_le_rpow`: uniform
  `P_N(τ, d, γ) ≤ C N^η` bound for arbitrary `τ, η > 0` when `∑_j γ_j^{1/(2α)} < ∞`.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{sec:tractability}`, `\label{thm:error_bound}`.
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC

namespace Papers.arxiv_2501_15331

/-! ### 1. Finite and infinite Korobov weight sums and product-factor exponential bound -/

/-- Finite-dimensional Korobov weight sum `G_d = 2 ∑_{j = 1}^d γ_j^{1 / (2α)}`. -/
@[expose] noncomputable def korobovWeightSum {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) : ℝ :=
  2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))

lemma korobovWeightSum_def {d : ℕ} (α : ℝ) (γ : Fin d → ℝ) :
    korobovWeightSum α γ = 2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)) := rfl

@[simp] lemma korobovWeightSum_zero (α : ℝ) (γ : Fin 0 → ℝ) : korobovWeightSum α γ = 0 := by
  simp [korobovWeightSum_def]

/-- Nonnegativity of `korobovWeightSum α γ` when `γ_j ≥ 0`. -/
theorem korobovWeightSum_nonneg {d : ℕ} {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) :
    0 ≤ korobovWeightSum α γ :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hγ j) _)

/-- Strict positivity of `korobovWeightSum α γ` for `1 ≤ d` and `γ_j > 0`. -/
theorem korobovWeightSum_pos {d : ℕ} (hd : 1 ≤ d) {α : ℝ} {γ : Fin d → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < korobovWeightSum α γ :=
  mul_pos two_pos <| Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (hγ j).le _)
    ⟨⟨0, hd⟩, Finset.mem_univ _, Real.rpow_pos_of_pos (hγ ⟨0, hd⟩) _⟩

/-- Rewriting `korobovWeightSum` on `Fin d` as a sum over `Finset.range d`. -/
theorem korobovWeightSum_fin_eq_sum_range {d : ℕ} (α : ℝ) (γ : ℕ → ℝ) :
    korobovWeightSum α (fun j : Fin d ↦ γ j) =
      2 * ∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α)) := by
  rw [korobovWeightSum_def, Fin.sum_univ_eq_sum_range (fun j ↦ (γ j) ^ (1 / (2 * α))) d]

/-- Infinite-dimensional Korobov weight series `G_∞ = 2 ∑_{j = 0}^∞ γ_j^{1 / (2α)}`. -/
@[expose] noncomputable def korobovWeightSumInf (α : ℝ) (γ : ℕ → ℝ) : ℝ :=
  2 * ∑' j : ℕ, (γ j) ^ (1 / (2 * α))

lemma korobovWeightSumInf_def (α : ℝ) (γ : ℕ → ℝ) :
    korobovWeightSumInf α γ = 2 * ∑' j : ℕ, (γ j) ^ (1 / (2 * α)) := rfl

/-- Strict positivity of `korobovWeightSumInf α γ` when `γ_j^{1/(2α)}` is summable and
`γ_j > 0`. -/
theorem korobovWeightSumInf_pos {α : ℝ} {γ : ℕ → ℝ}
    (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α))) (hγ : ∀ j, 0 < γ j) :
    0 < korobovWeightSumInf α γ := by
  rw [korobovWeightSumInf_def]
  have h0 : 0 < ∑ j ∈ ({0} : Finset ℕ), (γ j) ^ (1 / (2 * α)) := by
    simpa using Real.rpow_pos_of_pos (hγ 0) (1 / (2 * α))
  exact mul_pos two_pos (h0.trans_le
    (hsum.sum_le_tsum {0} fun j _ ↦ Real.rpow_nonneg (hγ j).le _))

/-- Monotonicity `G_d ≤ G_∞` for every dimension `d : ℕ`. -/
theorem korobovWeightSum_le_korobovWeightSumInf (d : ℕ) {α : ℝ} {γ : ℕ → ℝ}
    (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α))) (hγ : ∀ j, 0 ≤ γ j) :
    korobovWeightSum α (fun j : Fin d ↦ γ j) ≤ korobovWeightSumInf α γ := by
  rw [korobovWeightSum_fin_eq_sum_range, korobovWeightSumInf_def]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (Finset.range d) fun j _ ↦ Real.rpow_nonneg (hγ j) _) zero_le_two

/-- Exponential bound `P_L(η / G_d, d, γ) ≤ exp(G_d) * L^η` for `1 ≤ d`, `0 < η`, `γ_j > 0`,
and `1 ≤ L`. -/
theorem korobovProdFactor_eta_div_le {d : ℕ} (hd : 1 ≤ d) {α η L : ℝ} {γ : Fin d → ℝ}
    (hη : 0 < η) (hγ : ∀ j, 0 < γ j) (hL : 1 ≤ L) :
    korobovProdFactor (η / korobovWeightSum α γ) α γ L ≤
      Real.exp (korobovWeightSum α γ) * L ^ η := by
  have hG : 0 < korobovWeightSum α γ := korobovWeightSum_pos hd hγ
  have hτ : 0 < η / korobovWeightSum α γ := div_pos hη hG
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  refine (korobovProdFactor_le_exp_sum hτ.le (fun j ↦ (hγ j).le) hL).trans_eq ?_
  have hsum_eq : (∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) *
      (1 + (η / korobovWeightSum α γ) * Real.log L)) =
      korobovWeightSum α γ + η * Real.log L := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← korobovWeightSum_def]
    field_simp [hG.ne']
  rw [hsum_eq, Real.exp_add, Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) η]

/-- Lower bound `2 ≤ P_L(η / G_d, d, γ)` whenever `1 ≤ d`, `0 < η`, `γ_j > 0`, and
`exp(η⁻¹) ≤ L`. -/
lemma two_le_korobovProdFactor_eta_div {d : ℕ} (hd : 1 ≤ d) {α η L : ℝ} {γ : Fin d → ℝ}
    (hη : 0 < η) (hγ : ∀ j, 0 < γ j) (hexp : Real.exp (η⁻¹) ≤ L) :
    2 ≤ korobovProdFactor (η / korobovWeightSum α γ) α γ L := by
  have hG : 0 < korobovWeightSum α γ := korobovWeightSum_pos hd hγ
  have hτ : 0 < η / korobovWeightSum α γ := div_pos hη hG
  have hL1 : 1 ≤ L := (Real.one_le_exp (inv_nonneg.mpr hη.le)).trans hexp
  have hlog : η⁻¹ ≤ Real.log L := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hη_log : 1 ≤ η * Real.log L := (mul_inv_cancel₀ hη.ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hlog hη.le)
  have hsum_eq : (∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) *
      (1 + (η / korobovWeightSum α γ) * Real.log L)) =
      korobovWeightSum α γ + η * Real.log L := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← korobovWeightSum_def]
    field_simp [hG.ne']
  linarith [one_add_sum_le_korobovProdFactor (α := α) hτ.le (fun j ↦ (hγ j).le) hL1]

/-- Polynomial growth bound `P_x(τ, d, γ) ≤ K * x^{p / 2}` for `1 ≤ x` and any `p > 0`. -/
lemma exists_korobovProdFactor_le_rpow_half {d : ℕ} {τ α p : ℝ} {γ : Fin d → ℝ}
    (hτ : 0 ≤ τ) (hγ : ∀ j, 0 ≤ γ j) (hp : 0 < p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → korobovProdFactor τ α γ x ≤ K * x ^ (p / 2) := by
  let r : ℝ := p / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := div_pos hp (by positivity)
  let B : ℝ := 1 + korobovWeightSum α γ * (1 + τ * r⁻¹)
  have hB : 1 ≤ B := le_add_of_nonneg_right <| mul_nonneg (korobovWeightSum_nonneg hγ)
    (add_nonneg zero_le_one (mul_nonneg hτ (inv_nonneg.mpr hr.le)))
  refine ⟨B ^ d, one_le_pow₀ hB, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog_pow : Real.log x ≤ r⁻¹ * x ^ r := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos r)
    rw [Real.log_rpow hx_pos] at hlog; rw [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]; linarith
  have hone : 1 ≤ x ^ r := Real.one_le_rpow hx hr.le
  rw [korobovProdFactor_def]
  refine ((Finset.prod_le_prod₀ (g := fun _ ↦ B * x ^ r) (fun j _ ↦ ?_) fun j _ ↦ ?_).trans_eq
    (c := B ^ d * x ^ ((d : ℝ) * r)) ?_).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx ?_) (pow_nonneg (zero_le_one.trans hB) d))
  · have := Real.rpow_nonneg (hγ j) (1 / (2 * α)); have := Real.log_nonneg hx; positivity
  · have hb_le : 2 * (γ j) ^ (1 / (2 * α)) ≤ korobovWeightSum α γ := by
      rw [korobovWeightSum_def]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun i _ ↦ Real.rpow_nonneg (hγ i) _) (Finset.mem_univ j)) zero_le_two
    have h1log : 0 ≤ 1 + τ * Real.log x := by linarith [mul_nonneg hτ (Real.log_nonneg hx)]
    have hG_nn : 0 ≤ korobovWeightSum α γ := korobovWeightSum_nonneg hγ
    have hstep1 : 1 + 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log x) ≤
        1 + korobovWeightSum α γ * (1 + τ * r⁻¹ * x ^ r) := by
      have hle1 := mul_le_mul_of_nonneg_right hb_le h1log
      have hle2 : korobovWeightSum α γ * (1 + τ * Real.log x) ≤
          korobovWeightSum α γ * (1 + τ * r⁻¹ * x ^ r) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hlog_pow]) hG_nn
      linarith
    dsimp only [B]; nlinarith [mul_nonneg hτ (inv_nonneg.mpr hr.le)]
  · rw [Finset.prod_const, Finset.card_fin, mul_pow, ← Real.rpow_natCast (x ^ r),
      ← Real.rpow_mul hx_pos.le, mul_comm r (d : ℝ)]
  · dsimp only [r]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; linarith

/-! ### 2. High-probability error bound in terms of `korobovWeightSum` -/

/-- Parametric high-probability `L_2` error bound at `τ = η / G_d` in terms of
`korobovWeightSum α γ` for given prime `N` and odd `R`. -/
theorem err_bound_weightSum_of_params {d N R : ℕ} (hd : 1 ≤ d) {α η δ : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hη : 0 < η) (hδ : 0 < δ)
    (hN : Nat.Prime N) (hR : Odd R)
    (hNstar₂ : korobovNStar N (η / korobovWeightSum α γ) α γ < (N : ℝ) / 2)
    (hN_cond : korobovProdFactor (η / korobovWeightSum α γ) α γ (N : ℝ) *
      Real.exp ((4 * (η / korobovWeightSum α γ)⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log (δ⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log (δ⁻¹) + 1)
    (f : KorobovSpace d α γ) :
    1 - δ ≤ (medianLatticeMeasure R N d).real
      {ω | ‖KorobovSpace.toL2 f -
          medianLatticeAlg N (η / korobovWeightSum α γ) α γ ω f‖ ^ 2 ≤
        ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSum α γ) δ α /
          ((R * N : ℕ) : ℝ) ^ (2 * α)) *
          Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γ) * (N : ℝ) ^ (2 * α * η)} := by
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  have hG : 0 < korobovWeightSum α γ := korobovWeightSum_pos hd fun j ↦ (hγ j).1
  have hτ : 0 < η / korobovWeightSum α γ := div_pos hη hG
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le (fun j ↦ (hγ j).1.le) hN1
  have hP_le := korobovProdFactor_eta_div_le (α := α) hd hη (fun j ↦ (hγ j).1) hN1
  set G := korobovWeightSum α γ
  set τ := η / G
  have hP_pow : (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) ≤
      Real.exp (2 * α * G) * (N : ℝ) ^ (2 * α * η) := by
    refine (Real.rpow_le_rpow hP_pos.le hP_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.exp_pos G).le (Real.rpow_nonneg hN_pos.le η), ← Real.exp_mul,
      ← Real.rpow_mul hN_pos.le, mul_comm G (2 * α), mul_comm η (2 * α)]
  have hexp_mul : Real.exp (2 * α * τ⁻¹) * (Real.exp (2 * α * G) * (N : ℝ) ^ (2 * α * η)) =
      Real.exp (2 * α * (η⁻¹ + 1) * G) * (N : ℝ) ^ (2 * α * η) := by
    rw [← mul_assoc, ← Real.exp_add]; congr 2
    dsimp only [τ]; field_simp [hη.ne', hG.ne']
  refine (cor_error_bound_of_params hα hγ hN hR hτ hδ hNstar₂ hN_cond hR_lo hR_hi f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hC_nn : 0 ≤ korobovRateConst N τ δ α := by
    by_cases hδ1 : δ ≤ 1
    · exact korobovRateConst_nonneg hN.two_le hτ.le ⟨hδ, hδ1⟩
    · push Not at hδ1
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.two_le
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR.pos
      rw [korobovRateConst_def]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (hR_pos.le.trans hR_hi) _))
        (add_nonneg (add_nonneg (by positivity) zero_le_one)
          (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.log_nonneg (by linarith))))
  have hpref_nn : 0 ≤ korobovRateConst N τ δ α * (‖f‖ ^ 2 / ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      Real.exp (2 * α * τ⁻¹) :=
    mul_nonneg (mul_nonneg hC_nn (div_nonneg (sq_nonneg _) (by positivity))) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hP_pow hpref_nn).trans_eq ?_
  rw [mul_assoc _ (Real.exp (2 * α * τ⁻¹)), hexp_mul]; ring

/-- High-probability `L_2` error bound at `τ = η / G_d` with `‖f‖^2` scaling (`1 ≤ d`, `1 / 2 < α`,
`γ_j ∈ (0, 1]`, `0 < η`, `δ ∈ (0, 1)`). -/
theorem exists_prime_odd_err_bound_weightSum {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {η δ : ℝ} (hη : 0 < η) (hδ : δ ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
      1 ≤ korobovNStar N (η / korobovWeightSum α γ) α γ ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      ∀ f : KorobovSpace d α γ,
        1 - δ ≤ (medianLatticeMeasure R N d).real
          {ω | ‖KorobovSpace.toL2 f -
              medianLatticeAlg N (η / korobovWeightSum α γ) α γ ω f‖ ^ 2 ≤
            ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSum α γ) δ α /
              ((R * N : ℕ) : ℝ) ^ (2 * α)) *
              Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γ) * (N : ℝ) ^ (2 * α * η)} := by
  intro N₀
  have hG : 0 < korobovWeightSum α γ := korobovWeightSum_pos hd fun j ↦ (hγ j).1
  have hτ : 0 < η / korobovWeightSum α γ := div_pos hη hG
  obtain ⟨K, hK1, hK_bound⟩ := exists_korobovProdFactor_le_rpow_half
    (τ := η / korobovWeightSum α γ) (α := α) hτ.le (fun j ↦ (hγ j).1.le) zero_lt_one
  let E : ℝ := Real.exp ((4 * (η / korobovWeightSum α γ)⁻¹ + 4) / Real.exp (-1))
  let B₀ : ℝ := max ((K * E + 1) ^ 2) (Real.exp (η⁻¹))
  obtain ⟨N, hNM₀, hN_prime⟩ := Nat.exists_infinite_primes (max N₀ (⌈B₀⌉₊ + 2))
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hNM₀
  have hN_ge : B₀ ≤ (N : ℝ) := by
    have hcast : ((⌈B₀⌉₊ + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hNM₀
    push_cast at hcast; linarith [Nat.le_ceil B₀]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_prime.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hN_cond : korobovProdFactor (η / korobovWeightSum α γ) α γ (N : ℝ) * E + 1 ≤ (N : ℝ) := by
    have hP := hK_bound (N : ℝ) hN1
    rw [← Real.sqrt_eq_rpow] at hP
    have hsqrt_ge : K * E + 1 ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hN_ge)
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hN1
    have hE_pos : 0 < E := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hP hE_pos.le
    nlinarith [Real.mul_self_sqrt hN_pos.le]
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ : 1 ≤ korobovNStar N (η / korobovWeightSum α γ) α γ :=
    (less_than_c_of_exp_bound hτ (fun j ↦ (hγ j).1.le) hc_mem hN_cond).1
  have hexp_N : Real.exp (η⁻¹) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  have hNstar₂ : korobovNStar N (η / korobovWeightSum α γ) α γ < (N : ℝ) / 2 :=
    korobovNStar_lt_half_of_two_le_mul hN_prime.one_le <| by
      nlinarith [two_le_korobovProdFactor_eta_div (α := α) hd hη (fun j ↦ (hγ j).1) hexp_N,
        Real.one_le_exp (inv_nonneg.mpr hτ.le)]
  obtain ⟨R, hR_odd, hR_lo, hR_hi, _⟩ := exists_odd_repetitions_coro hN_prime.two_le hδ
  exact ⟨N, R, hN0, hN_prime, hR_odd, hNstar₁, hR_hi, fun f ↦
    err_bound_weightSum_of_params hd hα hγ hη hδ.1 hN_prime hR_odd hNstar₂ hN_cond hR_lo hR_hi f⟩

/-- Unit-ball specialization (`‖f‖ ≤ 1`) of `exists_prime_odd_err_bound_weightSum`, where the
unsquared `‖f‖` right-hand side holds verbatim since `‖f‖^2 ≤ ‖f‖`. -/
theorem exists_prime_odd_err_bound_weightSum_unitBall {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {η δ : ℝ} (hη : 0 < η)
    (hδ : δ ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
      1 ≤ korobovNStar N (η / korobovWeightSum α γ) α γ ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      ∀ f : KorobovSpace d α γ, ‖f‖ ≤ 1 →
        1 - δ ≤ (medianLatticeMeasure R N d).real
          {ω | ‖KorobovSpace.toL2 f -
              medianLatticeAlg N (η / korobovWeightSum α γ) α γ ω f‖ ^ 2 ≤
            ‖f‖ * (korobovRateConst N (η / korobovWeightSum α γ) δ α /
              ((R * N : ℕ) : ℝ) ^ (2 * α)) *
              Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γ) * (N : ℝ) ^ (2 * α * η)} := by
  intro N₀
  obtain ⟨N, R, hN0, hN, hR, hNstar₁, hR_hi, herr⟩ :=
    exists_prime_odd_err_bound_weightSum hd hα hγ hη hδ N₀
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  refine ⟨N, R, hN0, hN, hR, hNstar₁, hR_hi, fun f hf ↦ (herr f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))⟩
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hτ_nn : 0 ≤ η / korobovWeightSum α γ :=
    div_nonneg hη.le (korobovWeightSum_pos hd fun j ↦ (hγ j).1).le
  have hC_nn := korobovRateConst_nonneg (α := α) hN.two_le hτ_nn ⟨hδ.1, hδ.2.le⟩
  have hrest_nn : 0 ≤ (korobovRateConst N (η / korobovWeightSum α γ) δ α /
      ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γ) * (N : ℝ) ^ (2 * α * η) :=
    mul_nonneg (mul_nonneg (div_nonneg hC_nn (by positivity)) (Real.exp_pos _).le) (by positivity)
  have hsq_le : ‖f‖ ^ 2 ≤ ‖f‖ := by nlinarith [norm_nonneg f]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq_le hrest_nn

/-! ### 3. Summable-weight tractability and logarithmic weight-sum bounds -/

/-- Fixed-point threshold: `(2 * A)^{(1 - η)⁻¹} ≤ x` implies `1 ≤ x` and `A * x^η + 1 ≤ x` for
`1 ≤ A` and `η ∈ (0, 1)`. -/
lemma rpow_eta_mul_add_one_le {A η x : ℝ} (hA : 1 ≤ A) (hη : η ∈ Ioo 0 1)
    (hx : (2 * A) ^ ((1 - η)⁻¹) ≤ x) : 1 ≤ x ∧ A * x ^ η + 1 ≤ x := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hx1 : 1 ≤ x := (Real.one_le_rpow (by linarith) (inv_nonneg.mpr h1η.le)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hpow := Real.rpow_le_rpow (by positivity) hx h1η.le
  rw [← Real.rpow_mul (by linarith : 0 ≤ 2 * A), inv_mul_cancel₀ h1η.ne', Real.rpow_one] at hpow
  have hmul : 2 * A * x ^ η ≤ x := (mul_le_mul_of_nonneg_right hpow
    (Real.rpow_nonneg hx_pos.le η)).trans_eq
      ((Real.rpow_add hx_pos (1 - η) η).symm.trans (by rw [sub_add_cancel, Real.rpow_one]))
  have hone_pow : 1 ≤ A * x ^ η :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hx1 hη.1.le)
  exact ⟨hx1, by linarith⟩

/-- Combined product-factor exponential bound at `τ = η / G_d` when `G_d ≤ B`. -/
lemma korobovProdFactor_eta_div_exp_le {d : ℕ} (hd : 1 ≤ d) {α η L B : ℝ}
    {γ : Fin d → ℝ} (hη : 0 < η) (hγ : ∀ j, 0 < γ j) (hL : 1 ≤ L)
    (hG_le : korobovWeightSum α γ ≤ B) :
    korobovProdFactor (η / korobovWeightSum α γ) α γ L *
      Real.exp ((4 * (η / korobovWeightSum α γ)⁻¹ + 4) / Real.exp (-1)) ≤
      Real.exp ((4 * Real.exp 1 * η⁻¹ + 1) * B + 4 * Real.exp 1) * L ^ η := by
  have hL_nn : 0 ≤ L ^ η := Real.rpow_nonneg (zero_le_one.trans hL) η
  have h1 := mul_le_mul_of_nonneg_right (korobovProdFactor_eta_div_le (α := α) hd hη hγ hL)
    (Real.exp_pos ((4 * (η / korobovWeightSum α γ)⁻¹ + 4) / Real.exp (-1))).le
  have hid : (Real.exp (korobovWeightSum α γ) * L ^ η) *
      Real.exp ((4 * (η / korobovWeightSum α γ)⁻¹ + 4) / Real.exp (-1)) =
      Real.exp ((4 * Real.exp 1 * η⁻¹ + 1) * korobovWeightSum α γ + 4 * Real.exp 1) * L ^ η := by
    rw [mul_right_comm, ← Real.exp_add]; congr 2
    rw [Real.exp_neg, div_inv_eq_mul, inv_div]; field_simp [hη.ne']; ring
  refine (h1.trans_eq hid).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hL_nn)
  have : 0 ≤ 4 * Real.exp 1 * η⁻¹ + 1 := by positivity
  nlinarith

/-- Dimension-independent high-probability `L_2` error bound when `∑_{j = 0}^∞ γ_j^{1/(2α)} < ∞`:
there exist arbitrarily large prime `N` and odd `R`, both independent of `d`, achieving the `G_∞`
error bound for all `d ≥ 1` and all `f ∈ KorobovSpace d α γ`. -/
theorem thm_error_bound_summable {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1) (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α)))
    {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      ∀ d : ℕ, 1 ≤ d →
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
          (fun j : Fin d ↦ γ j) ∧
        ∀ f : KorobovSpace d α (fun j : Fin d ↦ γ j),
          1 - δ ≤ (medianLatticeMeasure R N d).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
                  (fun j : Fin d ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ ^ 2 * (korobovRateConst N (η / korobovWeightSumInf α γ) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                Real.exp (2 * α * (η⁻¹ +
                  1) * korobovWeightSumInf α γ) * (N : ℝ) ^ (2 * α * η)} := by
  intro N₀
  have hG_inf_pos : 0 < korobovWeightSumInf α γ := korobovWeightSumInf_pos hsum fun j ↦ (hγ j).1
  let A : ℝ := Real.exp ((4 * Real.exp 1 * η⁻¹ + 1) * korobovWeightSumInf α γ + 4 * Real.exp 1)
  have hA1 : 1 ≤ A := Real.one_le_exp (by have := hη.1; positivity)
  let B₀ : ℝ := max ((2 * A) ^ ((1 - η)⁻¹)) (Real.exp (η⁻¹))
  obtain ⟨N, hNM₀, hN_prime⟩ := Nat.exists_infinite_primes (max N₀ (⌈B₀⌉₊ + 2))
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hNM₀
  have hN_ge : B₀ ≤ (N : ℝ) := by
    have hcast : ((⌈B₀⌉₊ + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N₀ _).trans hNM₀
    push_cast at hcast; linarith [Nat.le_ceil B₀]
  have hA_cond : A * (N : ℝ) ^ η + 1 ≤ (N : ℝ) :=
    (rpow_eta_mul_add_one_le hA1 hη ((le_max_left _ _).trans hN_ge)).2
  have hexp_N : Real.exp (η⁻¹) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  obtain ⟨R, hR_odd, hR_lo, hR_hi, _⟩ := exists_odd_repetitions_coro hN_prime.two_le hδ
  refine ⟨N, R, hN0, hN_prime, hR_odd, hR_hi, fun d hd ↦ ?_⟩
  let _ : Fact (Nat.Prime N) := ⟨hN_prime⟩
  let γd : Fin d → ℝ := fun j ↦ γ j
  have hGd_pos : 0 < korobovWeightSum α γd := korobovWeightSum_pos hd fun j ↦ (hγ j).1
  have hGd_le : korobovWeightSum α γd ≤ korobovWeightSumInf α γ :=
    korobovWeightSum_le_korobovWeightSumInf d hsum fun j ↦ (hγ j).1.le
  have hτd_pos : 0 < η / korobovWeightSum α γd := div_pos hη.1 hGd_pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_prime.one_le
  have hN_cond : korobovProdFactor (η / korobovWeightSum α γd) α γd (N : ℝ) *
      Real.exp ((4 * (η / korobovWeightSum α γd)⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) := by
    have hle := korobovProdFactor_eta_div_exp_le (γ := γd) hd hη.1 (fun j ↦ (hγ j).1) hN1 hGd_le
    linarith
  have hc_mem : Real.exp (-1) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hNstar₁ : 1 ≤ korobovNStar N (η / korobovWeightSum α γd) α γd :=
    (less_than_c_of_exp_bound hτd_pos (fun j ↦ (hγ j).1.le) hc_mem hN_cond).1
  have hNstar₂ : korobovNStar N (η / korobovWeightSum α γd) α γd < (N : ℝ) / 2 :=
    korobovNStar_lt_half_of_two_le_mul hN_prime.one_le <| by
      nlinarith [two_le_korobovProdFactor_eta_div (α := α) (γ := γd) hd hη.1
        (fun j ↦ (hγ j).1) hexp_N, Real.one_le_exp (inv_nonneg.mpr hτd_pos.le)]
  refine ⟨hNstar₁, fun f ↦ ?_⟩
  refine (err_bound_weightSum_of_params hd hα (fun j ↦ hγ j) hη.1 hδ.1 hN_prime hR_odd
    hNstar₂ hN_cond hR_lo hR_hi f).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hC_le : korobovRateConst N (η / korobovWeightSum α γd) δ α ≤
      korobovRateConst N (η / korobovWeightSumInf α γ) δ α :=
    korobovRateConst_anti_tau hN_prime.two_le (div_pos hη.1 hG_inf_pos)
      (div_le_div_of_nonneg_left hη.1.le hGd_pos hGd_le) ⟨hδ.1, hδ.2.le⟩
  have hexp_le : Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSum α γd) ≤
      Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSumInf α γ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hGd_le (by have := hη.1; positivity))
  have hC_nn := korobovRateConst_nonneg (α := α) hN_prime.two_le hτd_pos.le ⟨hδ.1, hδ.2.le⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hC_le (by positivity)) (sq_nonneg ‖f‖))
    hexp_le (Real.exp_pos _).le (mul_nonneg (sq_nonneg _)
      (div_nonneg (hC_nn.trans hC_le) (by positivity)))) (by positivity)

/-- Unit-ball specialization (`‖f‖ ≤ 1`) of `thm_error_bound_summable`, where the unsquared `‖f‖`
right-hand side holds verbatim. -/
theorem thm_error_bound_summable_unitBall {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ}
    (hγ : ∀ j, γ j ∈ Ioc 0 1) (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α)))
    {δ η : ℝ} (hδ : δ ∈ Ioo 0 1) (hη : η ∈ Ioo 0 1) :
    ∀ N₀ : ℕ, ∃ N R : ℕ, N₀ ≤ N ∧ Nat.Prime N ∧ Odd R ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log (δ⁻¹) + 1 ∧
      ∀ d : ℕ, 1 ≤ d →
        1 ≤ korobovNStar N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
          (fun j : Fin d ↦ γ j) ∧
        ∀ f : KorobovSpace d α (fun j : Fin d ↦ γ j), ‖f‖ ≤ 1 →
          1 - δ ≤ (medianLatticeMeasure R N d).real
            {ω | ‖KorobovSpace.toL2 f -
                medianLatticeAlg N (η / korobovWeightSum α (fun j : Fin d ↦ γ j)) α
                  (fun j : Fin d ↦ γ j) ω f‖ ^ 2 ≤
              ‖f‖ * (korobovRateConst N (η / korobovWeightSumInf α γ) δ α /
                ((R * N : ℕ) : ℝ) ^ (2 * α)) *
                Real.exp (2 * α * (η⁻¹ +
                  1) * korobovWeightSumInf α γ) * (N : ℝ) ^ (2 * α * η)} := by
  intro N₀
  obtain ⟨N, R, hN0, hN, hR, hR_hi, herr⟩ := thm_error_bound_summable hα hγ hsum hδ hη N₀
  let _ : Fact (Nat.Prime N) := ⟨hN⟩
  refine ⟨N, R, hN0, hN, hR, hR_hi, fun d hd ↦ ?_⟩
  obtain ⟨hNstar₁, herr_d⟩ := herr d hd
  refine ⟨hNstar₁, fun f hf ↦ (herr_d f).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))⟩
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hC_nn := korobovRateConst_nonneg (α := α) hN.two_le
    (div_nonneg hη.1.le (korobovWeightSumInf_pos hsum fun j ↦ (hγ j).1).le) ⟨hδ.1, hδ.2.le⟩
  have hrest_nn : 0 ≤ (korobovRateConst N (η / korobovWeightSumInf α γ) δ α /
      ((R * N : ℕ) : ℝ) ^ (2 * α)) *
      Real.exp (2 * α * (η⁻¹ + 1) * korobovWeightSumInf α γ) * (N : ℝ) ^ (2 * α * η) :=
    mul_nonneg (mul_nonneg (div_nonneg hC_nn (by positivity)) (Real.exp_pos _).le) (by positivity)
  have hsq_le : ‖f‖ ^ 2 ≤ ‖f‖ := by nlinarith [norm_nonneg f]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsq_le hrest_nn

/-- Logarithmic growth bound `G_d ≤ D * log d` for all `d ≥ 2` when
`limsup_{d → ∞} (∑_{j < d} γ_j^{1/(2α)}) / log d < ∞`. -/
theorem exists_pos_korobovWeightSum_le_mul_log {α : ℝ} {γ : ℕ → ℝ}
    (hlimsup : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℕ, 2 ≤ d →
      korobovWeightSum α (fun j : Fin d ↦ γ j) ≤ D * Real.log (d : ℝ) := by
  let u : ℕ → ℝ := fun d ↦ (∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ)
  have hex_B₀ : ∃ B₀ : ℝ, 0 < B₀ ∧
      Filter.limsup (fun d : ℕ ↦ (u d : EReal)) Filter.atTop < (B₀ : EReal) := by
    generalize hL : Filter.limsup (fun d : ℕ ↦ (u d : EReal)) Filter.atTop = L at hlimsup
    induction L using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
    | coe r => exact ⟨max r 0 + 1, by positivity,
        EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])⟩
    | top => exact absurd hlimsup (lt_irrefl ⊤)
  obtain ⟨B₀, -, hlt⟩ := hex_B₀
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
  let S : Finset ℕ := Finset.Icc 2 (max d₀ 2)
  have hS_ne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  let B₁ : ℝ := S.sup' hS_ne u
  let D : ℝ := max (2 * B₀) (max (2 * B₁) 1)
  refine ⟨D, zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _)), fun d hd ↦ ?_⟩
  have hlog_pos : 0 < Real.log (d : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hu_le : 2 * u d ≤ D := by
    by_cases hle : d ≤ max d₀ 2
    · have hmem : d ∈ S := Finset.mem_Icc.mpr ⟨hd, hle⟩
      have hsup : u d ≤ B₁ := Finset.le_sup' u hmem
      exact (by linarith : 2 * u d ≤ 2 * B₁).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hlt_B₀ : u d < B₀ := EReal.coe_lt_coe_iff.mp (hd₀ d (by omega))
      exact (by linarith : 2 * u d ≤ 2 * B₀).trans (le_max_left _ _)
  rw [korobovWeightSum_fin_eq_sum_range]
  have hu_mul : 2 * ∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α)) = (2 * u d) * Real.log (d : ℝ) := by
    dsimp only [u]; field_simp [hlog_pos.ne']
  rw [hu_mul]; exact mul_le_mul_of_nonneg_right hu_le hlog_pos.le

/-- Summability of `γ_j^{1/(2α)}` implies `limsup_{d → ∞} (∑_{j < d} γ_j^{1/(2α)}) / log d < ∞`. -/
theorem limsup_sum_div_log_lt_top_of_summable {α : ℝ} {γ : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α))) :
    Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤ := by
  let S : ℝ := ∑' j : ℕ, (γ j) ^ (1 / (2 * α))
  refine lt_of_le_of_lt (b := ((S / Real.log 2 : ℝ) : EReal)) ?_ (EReal.coe_lt_top _)
  refine Filter.limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  rw [EReal.coe_le_coe_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log two_pos (by exact_mod_cast hd)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α)) :=
    Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hγ j) _
  have hsum_le : ∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α)) ≤ S :=
    hsum.sum_le_tsum (Finset.range d) fun j _ ↦ Real.rpow_nonneg (hγ j) _
  exact (div_le_div_of_nonneg_left hsum_nn hlog2 hlog_le).trans
    (div_le_div_of_nonneg_right hsum_le hlog2.le)

/-! ### 4. Dimension-independent `O(N^η)` bound on `P_N(τ, d, γ)` for arbitrary fixed `τ > 0` -/

/-- When `∑_{j = 0}^∞ γ_j^{1 / (2α)} < ∞`, for any `τ > 0` and `η > 0` there exists `C > 0`
(independent of both `d` and `N`) such that `P_N(τ, d, γ) ≤ C * N^η` for all `d` and `N ≥ 1`. -/
theorem exists_const_korobovProdFactor_le_rpow {α : ℝ} {γ : ℕ → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α))) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) :
    ∃ C > 0, ∀ d N : ℕ, 1 ≤ N →
      korobovProdFactor τ α (fun j : Fin d ↦ γ j) (N : ℝ) ≤ C * (N : ℝ) ^ η := by
  let b : ℕ → ℝ := fun j ↦ (γ j) ^ (1 / (2 * α))
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ Real.rpow_nonneg (hγ j) _
  have htend : Tendsto (fun J : ℕ ↦ (∑' j : ℕ, b j) - ∑ j ∈ Finset.range J, b j) atTop (𝓝 0) := by
    simpa [b, sub_self] using
      (tendsto_const_nhds (x := ∑' j : ℕ, b j)).sub hsum.hasSum.tendsto_sum_nat
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (htend.eventually
    (gt_mem_nhds (div_pos hη (mul_pos (by norm_num : (0 : ℝ) < 4) hτ))))
  obtain ⟨K_pref, hK_pref1, hK_pref⟩ := exists_korobovProdFactor_le_rpow_half (d := J)
    (τ := τ) (α := α) (γ := fun j : Fin J ↦ γ j) hτ.le (fun j ↦ hγ j) hη
  let C : ℝ := K_pref * Real.exp (korobovWeightSumInf α γ)
  have hC_pos : 0 < C := mul_pos (zero_lt_one.trans_le hK_pref1) (Real.exp_pos _)
  refine ⟨C, hC_pos, fun d N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  let g : ℕ → ℝ := fun j ↦ 1 + 2 * b j * (1 + τ * Real.log (N : ℝ))
  have hg_ge1 : ∀ j, 1 ≤ g j := fun j ↦ by
    dsimp only [g]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (hb_nn j))
      (add_nonneg zero_le_one (mul_nonneg hτ.le (Real.log_nonneg hN1))))
  rw [korobovProdFactor_def, Fin.prod_univ_eq_prod_range g d]
  have hsplit : Finset.range d = Finset.range (min d J) ∪ Finset.Ico J d := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (min d J)) (Finset.Ico J d) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hpref_le : (∏ j ∈ Finset.range (min d J), g j) ≤ K_pref * (N : ℝ) ^ (η / 2) := by
    have hsplit_J : Finset.range J =
        Finset.range (min d J) ∪ Finset.Ico (min d J) J := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_J : Disjoint (Finset.range (min d J)) (Finset.Ico (min d J) J) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hsub : (∏ j ∈ Finset.range (min d J), g j) ≤ ∏ j ∈ Finset.range J, g j := by
      rw [hsplit_J, Finset.prod_union hdisj_J]
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hg_ge1 j))
        (Finset.one_le_prod₀ fun j _ ↦ hg_ge1 j)
    refine hsub.trans ?_
    rw [← Fin.prod_univ_eq_prod_range g J, ← korobovProdFactor_def]
    exact hK_pref (N : ℝ) hN1
  have htail_sum : ∑ j ∈ Finset.Ico J d, b j ≤ η / (4 * τ) := by
    have hdisj2 : Disjoint (Finset.range J) (Finset.Ico J d) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hunion_le := hsum.sum_le_tsum (Finset.range J ∪ Finset.Ico J d) fun j _ ↦ hb_nn j
    rw [Finset.sum_union hdisj2] at hunion_le
    linarith [hJ J le_rfl]
  have htail_all : 2 * ∑ j ∈ Finset.Ico J d, b j ≤ korobovWeightSumInf α γ := by
    rw [korobovWeightSumInf_def]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun j _ ↦ hb_nn j) zero_le_two
  have htail_le : (∏ j ∈ Finset.Ico J d, g j) ≤
      Real.exp (korobovWeightSumInf α γ) * (N : ℝ) ^ (η / 2) := by
    refine (Finset.prod_le_prod₀
      (g := fun j ↦ Real.exp (2 * b j * (1 + τ * Real.log (N : ℝ))))
      (fun j _ ↦ zero_le_one.trans (hg_ge1 j)) fun j _ ↦ ?_).trans ?_
    · dsimp only [g]; linarith [Real.add_one_le_exp (2 * b j * (1 + τ * Real.log (N : ℝ)))]
    rw [← Real.exp_sum, show (∑ j ∈ Finset.Ico J d, 2 * b j * (1 + τ * Real.log (N : ℝ))) =
        (2 * ∑ j ∈ Finset.Ico J d, b j) +
          (2 * τ * ∑ j ∈ Finset.Ico J d, b j) * Real.log (N : ℝ) by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring]
    have h2τ : 2 * τ * ∑ j ∈ Finset.Ico J d, b j ≤ η / 2 :=
      (mul_le_mul_of_nonneg_left htail_sum (by positivity)).trans_eq
        (by field_simp [hτ.ne']; ring)
    refine (Real.exp_le_exp.mpr (add_le_add htail_all
      (mul_le_mul_of_nonneg_right h2τ (Real.log_nonneg hN1)))).trans_eq ?_
    rw [Real.exp_add, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) (η / 2)]
  refine (mul_le_mul hpref_le htail_le
    (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hg_ge1 j)) (by positivity)).trans_eq ?_
  dsimp only [C]; rw [show K_pref * (N : ℝ) ^ (η / 2) *
      (Real.exp (korobovWeightSumInf α γ) * (N : ℝ) ^ (η / 2)) =
    K_pref * Real.exp (korobovWeightSumInf α γ) * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) by ring,
    ← Real.rpow_add hN_pos, add_halves]

end Papers.arxiv_2501_15331
