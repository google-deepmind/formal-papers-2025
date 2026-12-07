module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.TravellingWaveReduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Leading-Order Travelling-Wave Approximation (`Pe⁻¹ = 0`)

Formalization of Subsection 3.1 (`\label{prop1}`, lines 415–473) of J. Anglada Lloveras,
M. Aguareles, and E. Barrabés, *Analysis of travelling-wave equations in sorption processes*
(`arXiv:2507.16404v3`):

1. **Leading-order ODE (`\eqref{eq:leadProb}`, `\eqref{eq:lead}`, `\eqref{eq:lead_BC_ad}`)**:
   setting `Pe⁻¹ = 0` in `\eqref{eq:ODE2n}` yields the first-order autonomous ODE
   `q_e ^ (1 - n) / (q_e + Da) * F' = (1 - α) * F ^ n - α * F ^ m * (1 / q_e - F) ^ n = p(F)`.
2. **Equilibrium polynomial classification (`\eqref{eq:p}`, lines 444–469)**:
   - `p(0) = p(1) = 0` for `1 ≤ m`, `1 ≤ n`;
   - for `1 ≤ m ≤ n`, `p(u) < 0` on `(0, 1)`;
   - for `1 ≤ n < m`, `p(u) > 0` near `0⁺`, with `p(u) > 0` on all of `(0, 1)` when
     `1 / q_e ≥ m / (m - n)` and a unique interior equilibrium `c* ∈ (0, 1)` when
     `1 < 1 / q_e < m / (m - n)`.
3. **Global IVP well-posedness and Proposition 1 (`\label{prop1}`)**: global existence and
   uniqueness of the solution `F : ℝ → ℝ` of `\eqref{eq:lead}` with `F(0) = c₀ ∈ (0, 1)`, and
   proof that `F` is strictly decreasing with `F(-∞) = 1`, `F(+∞) = 0`, and `F'(±∞) = 0` if and
   only if `m ≤ n`, together with `G(η) = q_e * F(η)` (line 471).

## Main declarations

* `Papers.«arxiv-2507.16404».leadingOrderPoly`, `Papers.«arxiv-2507.16404».leadingOrderRHS`,
  `Papers.«arxiv-2507.16404».IsLeadingOrderSol`,
  `Papers.«arxiv-2507.16404».isSecondOrderTravellingWaveSol_zero_iff_isLeadingOrderSol`
* `Papers.«arxiv-2507.16404».leadingOrderPoly_neg_of_mem_Ioo`,
  `Papers.«arxiv-2507.16404».exists_pos_leadingOrderPoly_of_gt`,
  `Papers.«arxiv-2507.16404».leadingOrderPoly_pos_of_mem_Ioo_of_ge_threshold`,
  `Papers.«arxiv-2507.16404».existsUnique_root_leadingOrderPoly_of_lt_threshold`
* `Papers.«arxiv-2507.16404».existsUnique_leadingOrderIVP`,
  `Papers.«arxiv-2507.16404».prop1_iff`,
  `Papers.«arxiv-2507.16404».leadingOrder_coupledProfileG_asymptotics`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{eq:leadProb}`,
  `\label{eq:lead}`, `\label{eq:lead_BC_ad}`, `\label{prop1}`, `\label{eq:p}`, and lines 468–471
  (where `n, m ∈ ℕ` in `\ref{prop1}` denotes positive integers `1 ≤ m`, `1 ≤ n`).
-/

@[expose] public section

open Filter Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2507_16404

/-! ### 1. Leading-Order ODE and Equilibrium Polynomial -/

section LeadingOrderODE

/-- Equilibrium polynomial `p(u) = (1 - α) * u ^ n - α * u ^ m * (1 / q_e - u) ^ n`
(`\eqref{eq:p}`, line 445, with `a = 1 / q_e`). -/
noncomputable def leadingOrderPoly (α q_e : ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  (1 - α) * u ^ n - α * u ^ m * (1 / q_e - u) ^ n

theorem leadingOrderPoly_def (α q_e : ℝ) (m n : ℕ) (u : ℝ) :
    leadingOrderPoly α q_e m n u = (1 - α) * u ^ n - α * u ^ m * (1 / q_e - u) ^ n :=
  rfl

/-- Right-hand side `F' = leadingOrderRHS Da α q_e m n F` of the leading-order ODE
`\eqref{eq:lead}`. -/
noncomputable def leadingOrderRHS (Da α q_e : ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) * leadingOrderPoly α q_e m n u

theorem leadingOrderRHS_def (Da α q_e : ℝ) (m n : ℕ) (u : ℝ) :
    leadingOrderRHS Da α q_e m n u =
      (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) * leadingOrderPoly α q_e m n u :=
  rfl

theorem leadingOrderRHS_factor_pos {Da q_e : ℝ} (hDa : 0 < Da) (hq : 0 < q_e) (n : ℕ) :
    0 < (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) :=
  div_pos (by linarith) (zpow_pos hq _)

/-- Classical solution predicate for the leading-order ODE `\eqref{eq:lead}` on `ℝ`:
`q_e ^ (1 - n) / (q_e + Da) * F' = leadingOrderPoly α q_e m n F`. -/
def IsLeadingOrderSol (Da α q_e : ℝ) (m n : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,
    HasDerivAt F (deriv F η) η ∧
    q_e ^ ((1 : ℤ) - (n : ℤ)) / (q_e + Da) * deriv F η = leadingOrderPoly α q_e m n (F η)

/-- Equivalent form `deriv F η = leadingOrderRHS Da α q_e m n (F η)` (`q_e > 0`, `Da > 0`). -/
theorem isLeadingOrderSol_iff_deriv_eq {Da α q_e : ℝ} (hDa : 0 < Da) (hq : 0 < q_e)
    (m n : ℕ) (F : ℝ → ℝ) :
    IsLeadingOrderSol Da α q_e m n F ↔
      ∀ η : ℝ, HasDerivAt F (leadingOrderRHS Da α q_e m n (F η)) η := by
  have hqDa : q_e + Da ≠ 0 := by linarith
  have hqz : q_e ^ ((1 : ℤ) - (n : ℤ)) ≠ 0 := zpow_ne_zero _ hq.ne'
  constructor
  · intro h η
    obtain ⟨hd, heq⟩ := h η
    have hd_eq : deriv F η = leadingOrderRHS Da α q_e m n (F η) := by
      unfold leadingOrderRHS
      rw [div_mul_eq_mul_div, div_eq_iff hqDa] at heq
      rw [div_mul_eq_mul_div, eq_div_iff hqz]
      linarith
    exact hd_eq ▸ hd
  · intro h η
    have hd := h η
    refine ⟨hd.deriv ▸ hd, ?_⟩
    rw [hd.deriv]
    unfold leadingOrderRHS
    field_simp [hqDa, hqz]

/-- Setting `Pe⁻¹ = 0` in the second-order travelling-wave ODE `\eqref{eq:ODE2n}` yields the
leading-order ODE `\eqref{eq:lead}` (`q_e > 0`, `Da > 0`). Every `C¹` solution of
`\eqref{eq:lead}` is automatically `C²` since `leadingOrderRHS` is polynomial. -/
theorem isSecondOrderTravellingWaveSol_zero_iff_isLeadingOrderSol {Da α q_e : ℝ}
    (hDa : 0 < Da) (hq : 0 < q_e) (m n : ℕ) {F : ℝ → ℝ} :
    IsSecondOrderTravellingWaveSol Da 0 α q_e m n F ↔ IsLeadingOrderSol Da α q_e m n F := by
  have hqDa : q_e + Da ≠ 0 := by linarith
  have hqz : q_e ^ ((1 : ℤ) - (n : ℤ)) ≠ 0 := zpow_ne_zero _ hq.ne'
  have hq_rel : q_e ^ ((1 : ℤ) - (n : ℤ)) * q_e ^ n = q_e := by
    rw [← zpow_natCast q_e n, ← zpow_add₀ hq.ne']
    have hz : (1 : ℤ) - (n : ℤ) + (n : ℤ) = 1 := by ring
    rw [hz, zpow_one]
  constructor
  · intro h2 η
    obtain ⟨hd, _, heq⟩ := h2 η
    refine ⟨hd, ?_⟩
    simp only [zero_mul, add_zero, sub_zero] at heq
    have hpoly : q_e ^ n * leadingOrderPoly α q_e m n (F η) =
        (1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n := by
      unfold leadingOrderPoly
      rw [mul_sub, mul_pow]
      have hsub : q_e ^ n * (1 / q_e - F η) ^ n = (1 - q_e * F η) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hq.ne']
      rw [← hsub]; ring
    have hq_step : q_e * deriv F η =
        (q_e + Da) * ((1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n) := by
      rw [div_mul_eq_mul_div] at heq
      have hq_div : q_e * deriv F η / (q_e + Da) =
          (1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n := by linarith
      exact ((div_eq_iff hqDa).mp hq_div).trans (mul_comm _ _)
    have hmul := congr_arg (fun z ↦ q_e ^ ((1 : ℤ) - (n : ℤ)) * z) hq_step
    have hlhs : q_e ^ ((1 : ℤ) - (n : ℤ)) * (q_e * deriv F η) =
        (q_e + Da) * (q_e ^ ((1 : ℤ) - (n : ℤ)) / (q_e + Da) * deriv F η) * q_e := by
      field_simp [hqDa]
    have hrhs : q_e ^ ((1 : ℤ) - (n : ℤ)) *
        ((q_e + Da) * ((1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n)) =
        (q_e + Da) * leadingOrderPoly α q_e m n (F η) * q_e := by
      rw [← hpoly]
      calc q_e ^ ((1 : ℤ) - (n : ℤ)) *
              ((q_e + Da) * (q_e ^ n * leadingOrderPoly α q_e m n (F η)))
          = (q_e + Da) * leadingOrderPoly α q_e m n (F η) *
              (q_e ^ ((1 : ℤ) - (n : ℤ)) * q_e ^ n) := by ring
        _ = (q_e + Da) * leadingOrderPoly α q_e m n (F η) * q_e := by rw [hq_rel]
    apply mul_left_cancel₀ hqDa
    apply mul_right_cancel₀ hq.ne'
    linarith
  · intro h1 η
    obtain ⟨hd, heq⟩ := h1 η
    have hF_rhs : deriv F = fun t ↦ leadingOrderRHS Da α q_e m n (F t) := funext fun t ↦
      (((isLeadingOrderSol_iff_deriv_eq hDa hq m n F).mp h1) t).deriv
    have hF2 : HasDerivAt (deriv F) (deriv (deriv F) η) η := by
      have hrhs_diff : DifferentiableAt ℝ (leadingOrderRHS Da α q_e m n) (F η) := by
        unfold leadingOrderRHS leadingOrderPoly
        fun_prop
      have hcomp : DifferentiableAt ℝ (deriv F) η := by
        rw [hF_rhs]
        exact hrhs_diff.comp η hd.differentiableAt
      exact hcomp.hasDerivAt
    refine ⟨hd, hF2, ?_⟩
    simp only [zero_mul, add_zero, sub_zero]
    have hpoly : q_e ^ n * leadingOrderPoly α q_e m n (F η) =
        (1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n := by
      unfold leadingOrderPoly
      rw [mul_sub, mul_pow]
      have hsub : q_e ^ n * (1 / q_e - F η) ^ n = (1 - q_e * F η) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hq.ne']
      rw [← hsub]; ring
    have hd_eq : q_e ^ ((1 : ℤ) - (n : ℤ)) * deriv F η =
        (q_e + Da) * leadingOrderPoly α q_e m n (F η) := by
      have hsc : (q_e + Da) * (q_e ^ ((1 : ℤ) - (n : ℤ)) / (q_e + Da) * deriv F η) =
          (q_e + Da) * leadingOrderPoly α q_e m n (F η) :=
        congr_arg (fun z ↦ (q_e + Da) * z) heq
      calc q_e ^ ((1 : ℤ) - (n : ℤ)) * deriv F η
          = (q_e + Da) * (q_e ^ ((1 : ℤ) - (n : ℤ)) / (q_e + Da) * deriv F η) := by
            field_simp [hqDa]
        _ = (q_e + Da) * leadingOrderPoly α q_e m n (F η) := hsc
    have hmul : q_e ^ n * (q_e ^ ((1 : ℤ) - (n : ℤ)) * deriv F η) =
        q_e ^ n * ((q_e + Da) * leadingOrderPoly α q_e m n (F η)) :=
      congr_arg (fun z ↦ q_e ^ n * z) hd_eq
    have hlhs : q_e ^ n * (q_e ^ ((1 : ℤ) - (n : ℤ)) * deriv F η) = q_e * deriv F η := by
      calc q_e ^ n * (q_e ^ ((1 : ℤ) - (n : ℤ)) * deriv F η)
          = (q_e ^ ((1 : ℤ) - (n : ℤ)) * q_e ^ n) * deriv F η := by ring
        _ = q_e * deriv F η := by rw [hq_rel]
    rw [hlhs, show q_e ^ n * ((q_e + Da) * leadingOrderPoly α q_e m n (F η)) =
        (q_e + Da) * (q_e ^ n * leadingOrderPoly α q_e m n (F η)) by ring, hpoly] at hmul
    have hdiv : q_e / (q_e + Da) * deriv F η =
        (1 - α) * (q_e * F η) ^ n - α * F η ^ m * (1 - q_e * F η) ^ n := by
      rw [div_mul_eq_mul_div, div_eq_iff hqDa]
      linarith
    linarith

end LeadingOrderODE

/-! ### 2. Sign and Root Classification of the Equilibrium Polynomial -/

section PolynomialAnalysis

/-- Under `\eqref{eq:G_inf}`, `1 - α = α * (1 / q_e - 1) ^ n` (line 451). -/
theorem one_sub_alpha_eq_of_sips {α q_e : ℝ} (hα1 : 1 - α ≠ 0) (hq0 : q_e ≠ 0) (hq1 : 1 - q_e ≠ 0)
    (n : ℕ) (hsips : nonDimSipsRelation α q_e n) :
    1 - α = α * (1 / q_e - 1) ^ n := by
  rw [nonDimSipsRelation_iff] at hsips
  have h1 : q_e / (1 - q_e) = (1 / q_e - 1)⁻¹ := by
    field_simp [hq0, hq1]
  have hq_inv : 1 / q_e - 1 ≠ 0 := by
    have : 1 / q_e - 1 = (1 - q_e) / q_e := by field_simp [hq0]
    rw [this]; exact div_ne_zero hq1 hq0
  rw [h1, inv_pow, inv_eq_one_div, div_eq_div_iff hα1 (pow_ne_zero n hq_inv)] at hsips
  linarith

/-- Factored form `p(u) = α * ((1 / q_e - 1) ^ n * u ^ n - u ^ m * (1 / q_e - u) ^ n)`
(`\eqref{eq:p}`, line 445). -/
theorem leadingOrderPoly_eq_factored {α q_e : ℝ} (hα1 : 1 - α ≠ 0) (hq0 : q_e ≠ 0)
    (hq1 : 1 - q_e ≠ 0) (m n : ℕ) (hsips : nonDimSipsRelation α q_e n) (u : ℝ) :
    leadingOrderPoly α q_e m n u =
      α * ((1 / q_e - 1) ^ n * u ^ n - u ^ m * (1 / q_e - u) ^ n) := by
  unfold leadingOrderPoly
  rw [one_sub_alpha_eq_of_sips hα1 hq0 hq1 n hsips]
  ring

theorem leadingOrderPoly_zero (α q_e : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    leadingOrderPoly α q_e m n 0 = 0 := by
  unfold leadingOrderPoly
  simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : n ≠ 0)]

theorem leadingOrderPoly_one {α q_e : ℝ} (hα1 : 1 - α ≠ 0) (hq0 : q_e ≠ 0) (hq1 : 1 - q_e ≠ 0)
    (m n : ℕ) (hsips : nonDimSipsRelation α q_e n) :
    leadingOrderPoly α q_e m n 1 = 0 := by
  rw [leadingOrderPoly_eq_factored hα1 hq0 hq1 m n hsips]
  simp

/-- For `1 ≤ m ≤ n`, `p(u) < 0` for every `u ∈ (0, 1)` (line 462). -/
theorem leadingOrderPoly_neg_of_mem_Ioo {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    leadingOrderPoly α q_e m n u < 0 := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
    (sub_ne_zero.mpr hq1.ne') m n hsips]
  have ha1 : 0 < 1 / q_e - 1 := sub_pos.mpr ((one_lt_div hq0).mpr hq1)
  have hau : 1 / q_e - 1 < 1 / q_e - u := by linarith
  have hpow_a : (1 / q_e - 1) ^ n < (1 / q_e - u) ^ n :=
    pow_lt_pow_left₀ hau ha1.le (by omega)
  have hpow_u : u ^ n ≤ u ^ m := pow_le_pow_of_le_one hu0.le hu1.le hmn
  have hum : 0 < u ^ m := pow_pos hu0 m
  have ha_pos : 0 < (1 / q_e - 1) ^ n := pow_pos ha1 n
  have hcmp : (1 / q_e - 1) ^ n * u ^ n < u ^ m * (1 / q_e - u) ^ n := by
    calc (1 / q_e - 1) ^ n * u ^ n
        ≤ (1 / q_e - 1) ^ n * u ^ m := mul_le_mul_of_nonneg_left hpow_u ha_pos.le
      _ < (1 / q_e - u) ^ n * u ^ m := mul_lt_mul_of_pos_right hpow_a hum
      _ = u ^ m * (1 / q_e - u) ^ n := mul_comm _ _
  exact mul_neg_of_pos_of_neg hα0 (sub_neg.mpr hcmp)

/-- For `1 ≤ n < m`, there exists `δ ∈ (0, 1)` such that `p(u) > 0` on `(0, δ)` (line 464). -/
theorem exists_pos_leadingOrderPoly_of_gt {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo 0 δ, 0 < leadingOrderPoly α q_e m n u := by
  have ha : 1 < 1 / q_e := (one_lt_div hq0).mpr hq1
  have ha0 : 0 < 1 / q_e := by linarith
  have ha1 : 0 < 1 / q_e - 1 := by linarith
  let r : ℝ := ((1 / q_e - 1) / (1 / q_e)) ^ n
  have hr0 : 0 < r := pow_pos (div_pos ha1 ha0) n
  have hr1 : r < 1 := pow_lt_one₀ (div_nonneg ha1.le ha0.le)
    ((div_lt_one ha0).mpr (by linarith)) (by omega)
  refine ⟨min (1 / 2 : ℝ) r,
    ⟨lt_min (by norm_num) hr0,
      (min_le_left (1 / 2 : ℝ) r).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)⟩, ?_⟩
  intro u hu
  have hu1 : u < 1 :=
    hu.2.trans_le ((min_le_left (1 / 2 : ℝ) r).trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hur : u < r := hu.2.trans_le (min_le_right (1 / 2 : ℝ) r)
  rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
    (sub_ne_zero.mpr hq1.ne') m n hsips]
  have hsplit : u ^ m = u ^ n * u ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hnm.le]
  rw [hsplit]
  have hfactor : (1 / q_e - 1) ^ n * u ^ n - u ^ n * u ^ (m - n) * (1 / q_e - u) ^ n =
      u ^ n * ((1 / q_e - 1) ^ n - u ^ (m - n) * (1 / q_e - u) ^ n) := by ring
  rw [hfactor]
  have humn : u ^ (m - n) ≤ u := by
    conv_rhs => rw [← pow_one u]
    exact pow_le_pow_of_le_one hu.1.le hu1.le (by omega)
  have hau_pos : 0 < 1 / q_e - u := by linarith
  have hau_pow : (1 / q_e - u) ^ n < (1 / q_e) ^ n :=
    pow_lt_pow_left₀ (by linarith [hu.1]) hau_pos.le (by omega)
  have hsmall : u ^ (m - n) * (1 / q_e - u) ^ n < (1 / q_e - 1) ^ n := by
    calc u ^ (m - n) * (1 / q_e - u) ^ n
        ≤ u * (1 / q_e - u) ^ n := mul_le_mul_of_nonneg_right humn (pow_nonneg hau_pos.le n)
      _ < r * (1 / q_e) ^ n :=
          mul_lt_mul'' hur hau_pow hu.1.le (pow_nonneg hau_pos.le n)
      _ = (1 / q_e - 1) ^ n := by
          dsimp only [r]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n ha0.ne')]
  exact mul_pos hα0 (mul_pos (pow_pos hu.1 n) (sub_pos.mpr hsmall))

/-- Remark (line 469): when `1 ≤ n < m` and `1 / q_e ≥ m / (m - n)`, `p(u) > 0` on all of
`(0, 1)`. -/
theorem leadingOrderPoly_pos_of_mem_Ioo_of_ge_threshold {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : (m : ℝ) / ((m : ℝ) - (n : ℝ)) ≤ 1 / q_e) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < leadingOrderPoly α q_e m n u := by
  let a : ℝ := 1 / q_e
  have ha : 1 < a := (one_lt_div hq0).mpr hq1
  let r : ℝ → ℝ := fun x ↦ x ^ (m - n) * (a - x) ^ n
  have hr_deriv : ∀ x : ℝ, HasDerivAt r
      (x ^ (m - n - 1) * (a - x) ^ (n - 1) *
        (((m - n : ℕ) : ℝ) * a - (m : ℝ) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (m - n)) (((m - n : ℕ) : ℝ) * x ^ (m - n - 1)) x :=
      hasDerivAt_pow (m - n) x
    have h2 : HasDerivAt (fun t : ℝ ↦ (a - t) ^ n)
        ((n : ℝ) * (a - x) ^ (n - 1) * (-1)) x := by
      have hc := (hasDerivAt_pow n (a - x)).comp x ((hasDerivAt_id x).const_sub a)
      simpa [Function.comp_def] using hc
    have hmul := h1.mul h2
    convert hmul using 1
    obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - n ≠ 0)
    obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcast : ((m - n : ℕ) : ℝ) + (n : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hnm.le
    rw [hk1, hk2] at hcast ⊢
    simp only [Nat.succ_sub_one, pow_succ]
    linear_combination x ^ k1 * (a - x) ^ k2 * x * hcast
  have hr_mono : StrictMonoOn r (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun x _ ↦ (hr_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hr_deriv x).deriv]
    have hmn_pos : (0 : ℝ) < (m : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hnm)
    have hma : (m : ℝ) ≤ ((m - n : ℕ) : ℝ) * a := by
      rw [Nat.cast_sub hnm.le]
      have h1 := (div_le_iff₀ hmn_pos).mp hthr
      dsimp only [a]; linarith
    have hax : 0 < a - x := by linarith [hx.2]
    have hpos3 : 0 < ((m - n : ℕ) : ℝ) * a - (m : ℝ) * x := by nlinarith [hx.1, hx.2]
    exact mul_pos (mul_pos (pow_pos hx.1 _) (pow_pos hax _)) hpos3
  have hlt : r u < r 1 := hr_mono ⟨hu0.le, hu1.le⟩ (right_mem_Icc.mpr zero_le_one) hu1
  dsimp only [r] at hlt
  rw [one_pow, one_mul] at hlt
  rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
    (sub_ne_zero.mpr hq1.ne') m n hsips]
  have hsplit : u ^ m = u ^ n * u ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hnm.le]
  rw [hsplit]
  have hfactor : (1 / q_e - 1) ^ n * u ^ n - u ^ n * u ^ (m - n) * (1 / q_e - u) ^ n =
      u ^ n * ((a - 1) ^ n - u ^ (m - n) * (a - u) ^ n) := by
    dsimp only [a]; ring
  rw [hfactor]
  exact mul_pos hα0 (mul_pos (pow_pos hu0 n) (sub_pos.mpr hlt))

/-- Remark (line 468): when `1 ≤ n < m` and `1 < 1 / q_e < m / (m - n)`, there exists a unique
interior equilibrium `c_star ∈ (0, 1)` with `p(c_star) = 0`. -/
theorem existsUnique_root_leadingOrderPoly_of_lt_threshold {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hn : 1 ≤ n) (hnm : n < m)
    (hsips : nonDimSipsRelation α q_e n)
    (hthr : 1 / q_e < (m : ℝ) / ((m : ℝ) - (n : ℝ))) :
    ∃! c_star ∈ Ioo (0 : ℝ) 1, leadingOrderPoly α q_e m n c_star = 0 := by
  let a : ℝ := 1 / q_e
  have ha : 1 < a := (one_lt_div hq0).mpr hq1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m : ℝ) - (n : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hnm)
  let u_max : ℝ := ((m - n : ℕ) : ℝ) * a / (m : ℝ)
  have hu_max0 : 0 < u_max := by
    dsimp only [u_max]
    rw [Nat.cast_sub hnm.le]
    exact div_pos (mul_pos hmn_pos (by linarith)) hm_pos
  have hu_max1 : u_max < 1 := by
    dsimp only [u_max]
    rw [div_lt_one hm_pos, Nat.cast_sub hnm.le]
    have h1 := (lt_div_iff₀ hmn_pos).mp hthr
    dsimp only [a]; linarith
  let r : ℝ → ℝ := fun x ↦ x ^ (m - n) * (a - x) ^ n
  have hr_deriv : ∀ x : ℝ, HasDerivAt r
      (x ^ (m - n - 1) * (a - x) ^ (n - 1) *
        (((m - n : ℕ) : ℝ) * a - (m : ℝ) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (m - n)) (((m - n : ℕ) : ℝ) * x ^ (m - n - 1)) x :=
      hasDerivAt_pow (m - n) x
    have h2 : HasDerivAt (fun t : ℝ ↦ (a - t) ^ n)
        ((n : ℝ) * (a - x) ^ (n - 1) * (-1)) x := by
      have hc := (hasDerivAt_pow n (a - x)).comp x ((hasDerivAt_id x).const_sub a)
      simpa [Function.comp_def] using hc
    have hmul := h1.mul h2
    convert hmul using 1
    obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - n ≠ 0)
    obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hcast : ((m - n : ℕ) : ℝ) + (n : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hnm.le
    rw [hk1, hk2] at hcast ⊢
    simp only [Nat.succ_sub_one, pow_succ]
    linear_combination x ^ k1 * (a - x) ^ k2 * x * hcast
  have hr_mono : StrictMonoOn r (Icc 0 u_max) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u_max)
      (fun x _ ↦ (hr_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hr_deriv x).deriv]
    have hax : 0 < a - x := by linarith [hx.2.trans hu_max1]
    have hpos3 : 0 < ((m - n : ℕ) : ℝ) * a - (m : ℝ) * x := by
      have : (m : ℝ) * x < (m : ℝ) * u_max := mul_lt_mul_of_pos_left hx.2 hm_pos
      have : (m : ℝ) * u_max = ((m - n : ℕ) : ℝ) * a := by
        dsimp only [u_max]; field_simp [hm_pos.ne']
      linarith
    exact mul_pos (mul_pos (pow_pos hx.1 _) (pow_pos hax _)) hpos3
  have hr_anti : StrictAntiOn r (Icc u_max 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u_max 1)
      (fun x _ ↦ (hr_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hr_deriv x).deriv]
    have hax : 0 < a - x := by linarith [hx.2]
    have hneg3 : ((m - n : ℕ) : ℝ) * a - (m : ℝ) * x < 0 := by
      have : (m : ℝ) * u_max < (m : ℝ) * x := mul_lt_mul_of_pos_left hx.1 hm_pos
      have : (m : ℝ) * u_max = ((m - n : ℕ) : ℝ) * a := by
        dsimp only [u_max]; field_simp [hm_pos.ne']
      linarith
    exact mul_neg_of_pos_of_neg
      (mul_pos (pow_pos (hu_max0.trans hx.1) _) (pow_pos hax _)) hneg3
  have hr0 : r 0 = 0 := by
    dsimp only [r]; simp [zero_pow (by omega : m - n ≠ 0)]
  have hr1 : r 1 = (a - 1) ^ n := by
    dsimp only [r]; simp
  have hru_max : (a - 1) ^ n < r u_max := by
    rw [← hr1]
    exact hr_anti (left_mem_Icc.mpr hu_max1.le) (right_mem_Icc.mpr hu_max1.le) hu_max1
  obtain ⟨c_star, hc_mem, hc_eq⟩ := intermediate_value_Icc hu_max0.le
    (fun x _ ↦ (hr_deriv x).continuousAt.continuousWithinAt)
    ⟨by rw [hr0]; exact pow_nonneg (by linarith) n, hru_max.le⟩
  have hc0 : 0 < c_star := by
    by_contra hle
    have h0 : c_star = 0 := le_antisymm (not_lt.mp hle) hc_mem.1
    rw [h0, hr0] at hc_eq
    exact (pow_pos (by linarith : 0 < a - 1) n).ne' hc_eq.symm
  have hcu : c_star < u_max := by
    refine lt_of_le_of_ne hc_mem.2 fun heq ↦ ?_
    rw [heq] at hc_eq
    linarith
  have hp_zero : leadingOrderPoly α q_e m n c_star = 0 := by
    rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
      (sub_ne_zero.mpr hq1.ne') m n hsips]
    have hsplit : c_star ^ m = c_star ^ n * c_star ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnm.le]
    rw [hsplit]
    dsimp only [r, a] at hc_eq
    have hsub : (1 / q_e - 1) ^ n * c_star ^ n -
        c_star ^ n * c_star ^ (m - n) * (1 / q_e - c_star) ^ n =
        c_star ^ n * ((1 / q_e - 1) ^ n - c_star ^ (m - n) * (1 / q_e - c_star) ^ n) := by ring
    rw [hsub, hc_eq, sub_self, mul_zero, mul_zero]
  refine ⟨c_star, ⟨⟨hc0, hcu.trans hu_max1⟩, hp_zero⟩, ?_⟩
  rintro x ⟨⟨hx0, hx1⟩, hpx⟩
  rw [leadingOrderPoly_eq_factored (sub_ne_zero.mpr hα1.ne') hq0.ne'
    (sub_ne_zero.mpr hq1.ne') m n hsips] at hpx
  have hsplit : x ^ m = x ^ n * x ^ (m - n) := by
    rw [← pow_add, Nat.add_sub_of_le hnm.le]
  rw [hsplit] at hpx
  have hsub : (1 / q_e - 1) ^ n * x ^ n - x ^ n * x ^ (m - n) * (1 / q_e - x) ^ n =
      x ^ n * ((1 / q_e - 1) ^ n - x ^ (m - n) * (1 / q_e - x) ^ n) := by ring
  rw [hsub] at hpx
  have hrx : r x = (a - 1) ^ n := by
    have hzero : (1 / q_e - 1) ^ n - x ^ (m - n) * (1 / q_e - x) ^ n = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hpx).resolve_left hα0.ne')).resolve_left
        (pow_ne_zero n hx0.ne')
    dsimp only [r, a]; linarith
  rcases le_or_gt x u_max with hxu | hux
  · exact hr_mono.injOn ⟨hx0.le, hxu⟩ hc_mem (hrx.trans hc_eq.symm)
  · exfalso
    have hgt : r 1 < r x := hr_anti ⟨hux.le, hx1.le⟩ (right_mem_Icc.mpr hu_max1.le) hx1
    linarith [hr1]

end PolynomialAnalysis

/-! ### 3. Global IVP Well-Posedness and Proposition 1 -/

section Proposition1

private noncomputable def clampedLeadingOrderRHS (Da α q_e : ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  leadingOrderRHS Da α q_e m n (projIcc (-1 : ℝ) 2 (by norm_num) u : ℝ)

private lemma exists_lipschitzWith_clampedLeadingOrderRHS (Da α q_e : ℝ) (m n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedLeadingOrderRHS Da α q_e m n) := by
  let dRHS : ℝ → ℝ := fun u ↦
    (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) *
      ((1 - α) * ((n : ℝ) * u ^ (n - 1)) -
        α * (((m : ℝ) * u ^ (m - 1)) * (1 / q_e - u) ^ n +
          u ^ m * ((n : ℝ) * (1 / q_e - u) ^ (n - 1) * (-1))))
  have hderiv : ∀ u : ℝ, HasDerivAt (leadingOrderRHS Da α q_e m n) (dRHS u) u := by
    intro u
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 / q_e - t) ^ n)
        ((n : ℝ) * (1 / q_e - u) ^ (n - 1) * (-1)) u := by
      have hc := (hasDerivAt_pow n (1 / q_e - u)).comp u ((hasDerivAt_id u).const_sub (1 / q_e))
      simpa [Function.comp_def] using hc
    have h1 := ((hasDerivAt_pow n u).const_mul (1 - α)).sub
      (((hasDerivAt_pow m u).const_mul α).mul hsub)
    convert h1.const_mul ((q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ))) using 1
    · ext y
      unfold leadingOrderRHS leadingOrderPoly
      dsimp only [Pi.sub_apply, Pi.mul_apply]
    · dsimp only [dRHS]
      ring
  have hcont_d : ContinuousOn dRHS (Icc (-1) 2) := by
    dsimp only [dRHS]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont_d
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  set px : ℝ := (projIcc (-1 : ℝ) 2 (by norm_num) x : ℝ)
  set py : ℝ := (projIcc (-1 : ℝ) 2 (by norm_num) y : ℝ)
  have hpx : px ∈ Icc (-1 : ℝ) 2 := (projIcc (-1 : ℝ) 2 (by norm_num) x).2
  have hpy : py ∈ Icc (-1 : ℝ) 2 := (projIcc (-1 : ℝ) 2 (by norm_num) y).2
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hderiv z).differentiableAt)
    (fun z hz ↦ by rw [(hderiv z).deriv]; exact (hC z hz).trans (le_max_left C 0))
    (convex_Icc (-1 : ℝ) 2) hpy hpx
  have hproj_dist : |px - py| ≤ |x - y| := by
    dsimp only [px, py, projIcc]
    rcases le_total x y with hxy | hyx
    · have hle : max (-1 : ℝ) (min 2 x) ≤ max (-1 : ℝ) (min 2 y) :=
        max_le_max_left (-1) (min_le_min_left 2 hxy)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy)]
      simp only [max_def, min_def]; split_ifs <;> linarith
    · have hle : max (-1 : ℝ) (min 2 y) ≤ max (-1 : ℝ) (min 2 x) :=
        max_le_max_left (-1) (min_le_min_left 2 hyx)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx)]
      simp only [max_def, min_def]; split_ifs <;> linarith
  change dist (leadingOrderRHS Da α q_e m n px) (leadingOrderRHS Da α q_e m n py) ≤
    (K : ℝ) * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  exact hmv.trans (mul_le_mul_of_nonneg_left hproj_dist K.coe_nonneg)

private lemma clampedGlobalSolution_props {Da α q_e c₀ : ℝ} (hDa : 0 < Da)
    (hα1 : 1 - α ≠ 0) (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsips : nonDimSipsRelation α q_e n) (hc0 : 0 < c₀) (hc1 : c₀ < 1) :
    ∃ F : ℝ → ℝ,
      (∀ η : ℝ, F η ∈ Ioo 0 1) ∧
      IsLeadingOrderSol Da α q_e m n F ∧
      F 0 = c₀ ∧
      (∀ G : ℝ → ℝ, IsLeadingOrderSol Da α q_e m n G → G 0 = c₀ → G = F) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedLeadingOrderRHS Da α q_e m n
  let v := clampedLeadingOrderRHS Da α q_e m n
  have hproj_mem : ∀ x ∈ Icc (-1 : ℝ) 2,
      (projIcc (-1 : ℝ) 2 (by norm_num) x : ℝ) = x := fun x hx ↦
    congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 2) hx)
  have hv0 : v 0 = 0 := by
    dsimp only [v, clampedLeadingOrderRHS, leadingOrderRHS]
    rw [hproj_mem 0 (by norm_num), leadingOrderPoly_zero α q_e hm hn, mul_zero]
  have hv1 : v 1 = 0 := by
    dsimp only [v, clampedLeadingOrderRHS, leadingOrderRHS]
    rw [hproj_mem 1 (by norm_num),
      leadingOrderPoly_one hα1 hq0.ne' (sub_ne_zero.mpr hq1.ne') m n hsips, mul_zero]
  have hconst0 : ODE.globalSolution v hK 0 = fun _ ↦ 0 :=
    (ODE.eq_globalSolution v hK (fun t ↦ by rw [hv0]; exact hasDerivAt_const t (0 : ℝ))).symm
  have hconst1 : ODE.globalSolution v hK 1 = fun _ ↦ 1 :=
    (ODE.eq_globalSolution v hK (fun t ↦ by rw [hv1]; exact hasDerivAt_const t (1 : ℝ))).symm
  let F : ℝ → ℝ := ODE.globalSolution v hK c₀
  have hF0 : F 0 = c₀ := ODE.globalSolution_zero v hK c₀
  have hF_in_Ioo : ∀ η : ℝ, F η ∈ Ioo 0 1 := by
    intro η
    have hcont : Continuous F := ODE.continuous_globalSolution_apply v hK c₀
    refine ⟨?_, ?_⟩
    · by_contra hle
      have h0_mem : (0 : ℝ) ∈ uIcc (F 0) (F η) :=
        uIcc_comm (F 0) (F η) ▸ Icc_subset_uIcc ⟨not_lt.mp hle, hF0 ▸ hc0.le⟩
      obtain ⟨η₀, _, hη₀⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem
      have huniq : ODE.globalSolution v hK (F η₀) = ODE.globalSolution v hK 0 := by rw [hη₀]
      have hshift : F 0 = ODE.globalSolution v hK (F η₀) (-η₀) := by
        dsimp only [F]
        rw [← ODE.globalSolution_add v hK c₀ η₀ (-η₀), add_neg_cancel, ODE.globalSolution_zero]
      rw [huniq, hconst0] at hshift
      linarith
    · by_contra hge
      have h1_mem : (1 : ℝ) ∈ uIcc (F 0) (F η) :=
        Icc_subset_uIcc ⟨hF0 ▸ hc1.le, not_lt.mp hge⟩
      obtain ⟨η₁, _, hη₁⟩ := intermediate_value_uIcc hcont.continuousOn h1_mem
      have huniq : ODE.globalSolution v hK (F η₁) = ODE.globalSolution v hK 1 := by rw [hη₁]
      have hshift : F 0 = ODE.globalSolution v hK (F η₁) (-η₁) := by
        dsimp only [F]
        rw [← ODE.globalSolution_add v hK c₀ η₁ (-η₁), add_neg_cancel, ODE.globalSolution_zero]
      rw [huniq, hconst1] at hshift
      linarith
  have hF_sol : IsLeadingOrderSol Da α q_e m n F := by
    rw [isLeadingOrderSol_iff_deriv_eq hDa hq0 m n]
    intro η
    have hmem := hF_in_Ioo η
    have hd := ODE.hasDerivAt_globalSolution v hK c₀ η
    dsimp only [v, clampedLeadingOrderRHS] at hd
    rwa [hproj_mem (F η) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩] at hd
  refine ⟨F, hF_in_Ioo, hF_sol, hF0, ?_⟩
  intro G hG_sol hG0
  rw [isLeadingOrderSol_iff_deriv_eq hDa hq0 m n] at hG_sol
  have hG_in_Ioo : ∀ η : ℝ, G η ∈ Ioo 0 1 := by
    intro η
    have hcont : Continuous G :=
      continuous_iff_continuousAt.mpr fun t ↦ (hG_sol t).continuousAt
    by_contra hnot
    let S : Set ℝ := uIcc 0 η ∩ {t : ℝ | G t ≤ 0 ∨ 1 ≤ G t}
    have hS_ne : S.Nonempty := ⟨η, right_mem_uIcc, not_and_or.mp hnot |>.imp not_lt.mp not_lt.mp⟩
    have hS_comp : IsCompact S := isCompact_uIcc.inter_right
      ((isClosed_le hcont continuous_const).union (isClosed_le continuous_const hcont))
    obtain ⟨t_star, ht_mem, ht_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_abs.continuousOn
    have ht0 : t_star ≠ 0 := by
      rintro rfl
      rcases ht_mem.2 with h | h <;> linarith
    have huIcc_sub : uIcc 0 t_star ⊆ uIcc 0 η := uIcc_subset_uIcc_left ht_mem.1
    have hts_bounds : G t_star ∈ Icc 0 1 := by
      rcases ht_mem.2 with h0 | h1
      · refine ⟨?_, by linarith⟩
        by_contra hlt0
        have h0_mem : (0 : ℝ) ∈ uIcc (G 0) (G t_star) :=
          uIcc_comm (G 0) (G t_star) ▸ Icc_subset_uIcc ⟨(not_le.mp hlt0).le, hG0 ▸ hc0.le⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_uIcc hcont.continuousOn h0_mem
        have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
        have hs_abs : |s| < |t_star| := by
          rcases le_or_gt 0 t_star with hpos | hneg
          · rw [uIcc_of_le hpos] at hs_mem
            rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hpos]
            exact lt_of_le_of_ne hs_mem.2 hs_ne
          · rw [uIcc_of_ge hneg.le] at hs_mem
            rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hneg.le]
            linarith [lt_of_le_of_ne hs_mem.1 hs_ne.symm]
        exact hs_abs.not_ge (ht_min ⟨huIcc_sub hs_mem, Or.inl hs_eq.le⟩)
      · refine ⟨by linarith, ?_⟩
        by_contra hgt1
        have h1_mem : (1 : ℝ) ∈ uIcc (G 0) (G t_star) :=
          Icc_subset_uIcc ⟨hG0 ▸ hc1.le, (not_le.mp hgt1).le⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_uIcc hcont.continuousOn h1_mem
        have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
        have hs_abs : |s| < |t_star| := by
          rcases le_or_gt 0 t_star with hpos | hneg
          · rw [uIcc_of_le hpos] at hs_mem
            rw [abs_of_nonneg hs_mem.1, abs_of_nonneg hpos]
            exact lt_of_le_of_ne hs_mem.2 hs_ne
          · rw [uIcc_of_ge hneg.le] at hs_mem
            rw [abs_of_nonpos hs_mem.2, abs_of_nonpos hneg.le]
            linarith [lt_of_le_of_ne hs_mem.1 hs_ne.symm]
        exact hs_abs.not_ge (ht_min ⟨huIcc_sub hs_mem, Or.inr hs_eq.ge⟩)
    have hG_box : ∀ t ∈ uIcc 0 t_star, G t ∈ Icc (-1) 2 := by
      intro t ht
      by_cases heq : t = t_star
      · rw [heq]; exact ⟨by linarith [hts_bounds.1], by linarith [hts_bounds.2]⟩
      · have ht_abs : |t| < |t_star| := by
          rcases le_or_gt 0 t_star with hpos | hneg
          · rw [uIcc_of_le hpos] at ht
            rw [abs_of_nonneg ht.1, abs_of_nonneg hpos]
            exact lt_of_le_of_ne ht.2 heq
          · rw [uIcc_of_ge hneg.le] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hneg.le]
            linarith [lt_of_le_of_ne ht.1 (Ne.symm heq)]
        have ht_in : ¬ (G t ≤ 0 ∨ 1 ≤ G t) :=
          fun hbad ↦ ht_abs.not_ge (ht_min ⟨huIcc_sub ht, hbad⟩)
        push Not at ht_in
        exact ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
    have h0_eq : G 0 = G t_star := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · let H : ℝ → ℝ := fun t ↦ ODE.globalSolution v hK (G t_star) (t - t_star)
        have huniq_seg : EqOn G H (Icc t_star 0) := by
          refine ODE_solution_unique (v := fun _ y ↦ v y) (K := K)
            (fun _ ↦ hK) hcont.continuousOn (fun t ht ↦ ?_)
            (fun t _ ↦ ?_) (fun t _ ↦ ?_) ?_
          · have ht_u : t ∈ uIcc 0 t_star := by
              rw [uIcc_of_ge hneg.le]; exact Ico_subset_Icc_self ht
            have hd := hG_sol t
            dsimp only [v, clampedLeadingOrderRHS]
            rw [hproj_mem (G t) (hG_box t ht_u)]
            exact hd.hasDerivWithinAt
          · have hH_cont : Continuous H :=
              (ODE.continuous_globalSolution_apply v hK (G t_star)).comp
                (continuous_id.sub continuous_const)
            exact hH_cont.continuousWithinAt
          · have hlin : HasDerivAt (fun s : ℝ ↦ s - t_star) 1 t :=
              (hasDerivAt_id t).sub_const t_star
            have hd := (ODE.hasDerivAt_globalSolution v hK (G t_star) (t - t_star)).comp t hlin
            simp only [Function.comp_def, mul_one] at hd
            exact hd.hasDerivWithinAt
          · dsimp only [H]; rw [sub_self, ODE.globalSolution_zero]
        have h0 := huniq_seg (right_mem_Icc.mpr hneg.le)
        dsimp only [H] at h0
        rcases ht_mem.2 with h0_le | h1_ge
        · have hts0 : G t_star = 0 := le_antisymm h0_le hts_bounds.1
          rw [hts0, hconst0] at h0; exact h0.trans hts0.symm
        · have hts1 : G t_star = 1 := le_antisymm hts_bounds.2 h1_ge
          rw [hts1, hconst1] at h0; exact h0.trans hts1.symm
      · let G_rev : ℝ → ℝ := fun s ↦ G (-s)
        let H_rev : ℝ → ℝ := fun s ↦ ODE.globalSolution (-v) hK.neg (G t_star) (s - (-t_star))
        have huniq_seg : EqOn G_rev H_rev (Icc (-t_star) 0) := by
          refine ODE_solution_unique (v := fun _ y ↦ (-v) y) (K := K)
            (fun _ ↦ hK.neg) (hcont.comp continuous_neg).continuousOn (fun s hs ↦ ?_)
            (fun s _ ↦ ?_) (fun s _ ↦ ?_) ?_
          · have hs_u : -s ∈ uIcc 0 t_star := by
              rw [uIcc_of_le hpos.le]
              exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
            have hd := ((hG_sol (-s)).comp s (hasDerivAt_neg s))
            simp only [Function.comp_def, mul_neg_one] at hd
            dsimp only [G_rev, Pi.neg_apply, v, clampedLeadingOrderRHS]
            rw [hproj_mem (G (-s)) (hG_box (-s) hs_u)]
            exact hd.hasDerivWithinAt
          · have hH_cont : Continuous H_rev :=
              (ODE.continuous_globalSolution_apply (-v) hK.neg (G t_star)).comp
                (continuous_id.sub continuous_const)
            exact hH_cont.continuousWithinAt
          · have hlin : HasDerivAt (fun r : ℝ ↦ r - (-t_star)) 1 s :=
              (hasDerivAt_id s).sub_const (-t_star)
            have hd :=
              (ODE.hasDerivAt_globalSolution (-v) hK.neg (G t_star) (s - (-t_star))).comp s hlin
            simp only [Function.comp_def, mul_one] at hd
            exact hd.hasDerivWithinAt
          · dsimp only [G_rev, H_rev]; rw [neg_neg, sub_self, ODE.globalSolution_zero]
        have h0 := huniq_seg (right_mem_Icc.mpr (by linarith))
        dsimp only [G_rev, H_rev] at h0
        rw [neg_zero] at h0
        have hconst0_neg : ODE.globalSolution (-v) hK.neg 0 = fun _ ↦ 0 :=
          (ODE.eq_globalSolution (-v) hK.neg (fun t ↦ by
            change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-v 0) t
            rw [hv0, neg_zero]
            exact hasDerivAt_const t (0 : ℝ))).symm
        have hconst1_neg : ODE.globalSolution (-v) hK.neg 1 = fun _ ↦ 1 :=
          (ODE.eq_globalSolution (-v) hK.neg (fun t ↦ by
            change HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (-v 1) t
            rw [hv1, neg_zero]
            exact hasDerivAt_const t (1 : ℝ))).symm
        rcases ht_mem.2 with h0_le | h1_ge
        · have hts0 : G t_star = 0 := le_antisymm h0_le hts_bounds.1
          rw [hts0, hconst0_neg] at h0; exact h0.trans hts0.symm
        · have hts1 : G t_star = 1 := le_antisymm hts_bounds.2 h1_ge
          rw [hts1, hconst1_neg] at h0; exact h0.trans hts1.symm
    rcases ht_mem.2 with h0_le | h1_ge
    · linarith
    · linarith
  have hG_eq := ODE.eq_globalSolution v hK (fun t ↦ by
    have hmem := hG_in_Ioo t
    dsimp only [v, clampedLeadingOrderRHS]
    rw [hproj_mem (G t) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]
    exact hG_sol t)
  rw [hG0] at hG_eq
  exact hG_eq

/-- Global existence and uniqueness for the leading-order initial value problem `\eqref{eq:lead}`
with initial value `F(0) = c₀ ∈ (0, 1)`, together with confinement `0 < F(η) < 1`
for all `η ∈ ℝ`. -/
theorem existsUnique_leadingOrderIVP {Da α q_e c₀ : ℝ} (hDa : 0 < Da)
    (hα1 : 1 - α ≠ 0) (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsips : nonDimSipsRelation α q_e n) (hc0 : 0 < c₀) (hc1 : c₀ < 1) :
    ∃! F : ℝ → ℝ, IsLeadingOrderSol Da α q_e m n F ∧ F 0 = c₀ := by
  obtain ⟨F, _, hF_sol, hF0, huniq⟩ :=
    clampedGlobalSolution_props hDa hα1 hq0 hq1 hm hn hsips hc0 hc1
  exact ⟨F, ⟨hF_sol, hF0⟩, fun G ⟨hG_sol, hG0⟩ ↦ huniq G hG_sol hG0⟩

/-- **Proposition 1 (`\label{prop1}`, lines 431–436)**: for `1 ≤ m`, `1 ≤ n`, `Da > 0`,
`α, q_e ∈ (0, 1)` satisfying `\eqref{eq:G_inf}`, and any global solution `F : ℝ → ℝ` of the
leading-order ODE `\eqref{eq:lead}` with `F(0) = c₀ ∈ (0, 1)`, `F` is strictly decreasing on `ℝ`
and satisfies the heteroclinic boundary conditions `\eqref{eq:lead_BC_ad}` (`F(-∞) = 1`,
`F(+∞) = 0`, `F'(±∞) = 0`) if and only if `m ≤ n`. -/
theorem prop1_iff {Da α q_e c₀ : ℝ} (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsips : nonDimSipsRelation α q_e n) (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 = c₀) :
    (StrictAnti F ∧
      Tendsto F atBot (𝓝 1) ∧
      Tendsto F atTop (𝓝 0) ∧
      Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0)) ↔ m ≤ n := by
  obtain ⟨F_can, hF_can_Ioo, _, _, huniq⟩ :=
    clampedGlobalSolution_props hDa (sub_ne_zero.mpr hα1.ne') hq0 hq1 hm hn hsips hc0 hc1
  have hF_in_Ioo : ∀ η : ℝ, F η ∈ Ioo 0 1 := by
    rw [huniq F hF hF0]
    exact hF_can_Ioo
  have hF_rhs : ∀ η : ℝ, deriv F η = leadingOrderRHS Da α q_e m n (F η) := fun η ↦
    (((isLeadingOrderSol_iff_deriv_eq hDa hq0 m n F).mp hF) η).deriv
  have hcont_rhs : Continuous (leadingOrderRHS Da α q_e m n) := by
    unfold leadingOrderRHS leadingOrderPoly
    fun_prop
  constructor
  · rintro ⟨hanti, _, hF_top, _, _⟩
    by_contra hnot
    have hnm : n < m := Nat.lt_of_not_ge hnot
    obtain ⟨δ, hδ_mem, hδ_pos⟩ :=
      exists_pos_leadingOrderPoly_of_gt hα0 hα1 hq0 hq1 hn hnm hsips
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hF_top.eventually (Iio_mem_nhds hδ_mem.1))
    have hmemN := hF_in_Ioo N
    have hdN : 0 < deriv F N := by
      rw [hF_rhs N]
      unfold leadingOrderRHS
      exact mul_pos (leadingOrderRHS_factor_pos hDa hq0 n)
        (hδ_pos (F N) ⟨hmemN.1, hN N le_rfl⟩)
    obtain ⟨η₁, hη₁_gt, hη₁_lt⟩ : ∃ η₁ > N, F N < F η₁ := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp (hF N).1).mono_left
        (nhdsWithin_mono N fun x (hx : x ∈ Ioi N) ↦ ne_of_gt hx)
      have hne : (𝓝[>] N).NeBot := nhdsWithin_Ioi_neBot (le_refl N)
      obtain ⟨η₁, hsl_pos, hη₁_gt⟩ := ((hsl.eventually (Ioi_mem_nhds hdN)).and
        self_mem_nhdsWithin).exists
      rw [slope_def_field] at hsl_pos
      have hnum : 0 < F η₁ - F N := by
        have hgt := (div_pos_iff.mp hsl_pos).resolve_right
          (fun h ↦ (sub_pos.mpr hη₁_gt).not_gt h.2)
        exact hgt.1
      exact ⟨η₁, hη₁_gt, sub_pos.mp hnum⟩
    exact (hanti hη₁_gt).not_gt hη₁_lt
  · intro hmn
    have hderiv_neg : ∀ η : ℝ, deriv F η < 0 := by
      intro η
      rw [hF_rhs η]
      unfold leadingOrderRHS
      have hmem := hF_in_Ioo η
      exact mul_neg_of_pos_of_neg (leadingOrderRHS_factor_pos hDa hq0 n)
        (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips hmem.1 hmem.2)
    have hanti : StrictAnti F := by
      intro a b hab
      obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope F hab
        (fun x _ ↦ (hF x).1.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hF x).1.differentiableAt.differentiableWithinAt)
      have hneg := hderiv_neg ξ
      rw [hs, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
      linarith
    set L_top : ℝ := ⨅ η : ℝ, F η
    set L_bot : ℝ := ⨆ η : ℝ, F η
    have hbdd_below : BddBelow (range F) :=
      ⟨0, by rintro _ ⟨η, rfl⟩; exact (hF_in_Ioo η).1.le⟩
    have hbdd_above : BddAbove (range F) :=
      ⟨1, by rintro _ ⟨η, rfl⟩; exact (hF_in_Ioo η).2.le⟩
    have hlim_top : Tendsto F atTop (𝓝 L_top) := tendsto_atTop_ciInf hanti.antitone hbdd_below
    have hlim_bot : Tendsto F atBot (𝓝 L_bot) := tendsto_atBot_ciSup hanti.antitone hbdd_above
    have hLtop_mem : L_top ∈ Icc 0 c₀ := by
      refine ⟨le_ciInf fun η ↦ (hF_in_Ioo η).1.le, ?_⟩
      simpa [hF0] using ciInf_le hbdd_below 0
    have hLbot_mem : L_bot ∈ Icc c₀ 1 := by
      refine ⟨?_, ciSup_le fun η ↦ (hF_in_Ioo η).2.le⟩
      simpa [hF0] using le_ciSup hbdd_above 0
    have hd_lim_top : Tendsto (deriv F) atTop (𝓝 (leadingOrderRHS Da α q_e m n L_top)) := by
      rw [show deriv F = fun η ↦ leadingOrderRHS Da α q_e m n (F η) from funext hF_rhs]
      exact (hcont_rhs.tendsto L_top).comp hlim_top
    have hd_lim_bot : Tendsto (deriv F) atBot (𝓝 (leadingOrderRHS Da α q_e m n L_bot)) := by
      rw [show deriv F = fun η ↦ leadingOrderRHS Da α q_e m n (F η) from funext hF_rhs]
      exact (hcont_rhs.tendsto L_bot).comp hlim_bot
    have hd_top_zero : leadingOrderRHS Da α q_e m n L_top = 0 := by
      by_contra hne
      have hdiff : Tendsto (fun k : ℕ ↦ F ((k : ℝ) + 1) - F (k : ℝ)) atTop (𝓝 (L_top - L_top)) :=
        (hlim_top.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
          (hlim_top.comp tendsto_natCast_atTop_atTop)
      rw [sub_self] at hdiff
      have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
          deriv F ξ = F ((k : ℝ) + 1) - F (k : ℝ) := by
        intro k
        obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope F (by linarith : (k : ℝ) < (k : ℝ) + 1)
          (fun x _ ↦ (hF x).1.continuousAt.continuousWithinAt)
          (fun x _ ↦ (hF x).1.differentiableAt.differentiableWithinAt)
        refine ⟨ξ, hξ, ?_⟩
        have hden : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
        rwa [hden, div_one] at hs
      choose ξ hξ_mem hξ_eq using hmvt
      have hξ_top : Tendsto ξ atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (hξ_mem k).1.le) tendsto_natCast_atTop_atTop
      exact hne (tendsto_nhds_unique (hd_lim_top.comp hξ_top)
        (hdiff.congr fun k ↦ (hξ_eq k).symm))
    have hd_bot_zero : leadingOrderRHS Da α q_e m n L_bot = 0 := by
      by_contra hne
      have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hdiff :
          Tendsto (fun k : ℕ ↦ F (-(k : ℝ)) - F (-((k : ℝ) + 1))) atTop (𝓝 (L_bot - L_bot)) :=
        (hlim_bot.comp (tendsto_neg_atTop_atBot.comp hnat)).sub
          (hlim_bot.comp (tendsto_neg_atTop_atBot.comp (hnat.atTop_add tendsto_const_nhds)))
      rw [sub_self] at hdiff
      have hmvt : ∀ k : ℕ, ∃ ξ ∈ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)),
          deriv F ξ = F (-(k : ℝ)) - F (-((k : ℝ) + 1)) := by
        intro k
        obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope F (by linarith : -((k : ℝ) + 1) < -(k : ℝ))
          (fun x _ ↦ (hF x).1.continuousAt.continuousWithinAt)
          (fun x _ ↦ (hF x).1.differentiableAt.differentiableWithinAt)
        refine ⟨ξ, hξ, ?_⟩
        have hden : -(k : ℝ) - -((k : ℝ) + 1) = 1 := by ring
        rwa [hden, div_one] at hs
      choose ξ hξ_mem hξ_eq using hmvt
      have hξ_bot : Tendsto ξ atTop atBot :=
        tendsto_atBot_mono (fun k ↦ (hξ_mem k).2.le) (tendsto_neg_atTop_atBot.comp hnat)
      exact hne (tendsto_nhds_unique (hd_lim_bot.comp hξ_bot)
        (hdiff.congr fun k ↦ (hξ_eq k).symm))
    have hLtop_eq : L_top = 0 := by
      refine le_antisymm ?_ hLtop_mem.1
      by_contra hpos
      have hlt1 : L_top < 1 := hLtop_mem.2.trans_lt hc1
      have hneg := leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
        (not_le.mp hpos) hlt1
      unfold leadingOrderRHS at hd_top_zero
      exact ((mul_neg_of_pos_of_neg (leadingOrderRHS_factor_pos hDa hq0 n) hneg).ne) hd_top_zero
    have hLbot_eq : L_bot = 1 := by
      refine le_antisymm hLbot_mem.2 ?_
      by_contra hlt
      have hpos0 : 0 < L_bot := hc0.trans_le hLbot_mem.1
      have hneg := leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
        hpos0 (not_le.mp hlt)
      unfold leadingOrderRHS at hd_bot_zero
      exact ((mul_neg_of_pos_of_neg (leadingOrderRHS_factor_pos hDa hq0 n) hneg).ne) hd_bot_zero
    rw [hLtop_eq, leadingOrderRHS, leadingOrderPoly_zero α q_e hm hn, mul_zero] at hd_lim_top
    rw [hLbot_eq, leadingOrderRHS,
      leadingOrderPoly_one (sub_ne_zero.mpr hα1.ne') hq0.ne'
        (sub_ne_zero.mpr hq1.ne') m n hsips, mul_zero] at hd_lim_bot
    rw [hLtop_eq] at hlim_top
    rw [hLbot_eq] at hlim_bot
    exact ⟨hanti, hlim_bot, hlim_top, hd_lim_bot, hd_lim_top⟩

/-- Leading-order adsorbed profile `G(η) = coupledProfileG q_e Da 0 F η = q_e * F(η)`
(line 471): when `m ≤ n`, `G` is strictly decreasing with `G(-∞) = q_e` and `G(+∞) = 0`. -/
theorem leadingOrder_coupledProfileG_asymptotics {Da α q_e c₀ : ℝ} (hDa : 0 < Da)
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) (hc0 : 0 < c₀) (hc1 : c₀ < 1)
    {F : ℝ → ℝ} (hF : IsLeadingOrderSol Da α q_e m n F) (hF0 : F 0 = c₀) :
    coupledProfileG q_e Da 0 F = (fun η ↦ q_e * F η) ∧
      StrictAnti (coupledProfileG q_e Da 0 F) ∧
      Tendsto (coupledProfileG q_e Da 0 F) atBot (𝓝 q_e) ∧
      Tendsto (coupledProfileG q_e Da 0 F) atTop (𝓝 0) := by
  have hn : 1 ≤ n := hm.trans hmn
  obtain ⟨hanti, hF_bot, hF_top, _, _⟩ :=
    (prop1_iff hDa hα0 hα1 hq0 hq1 hm hn hsips hc0 hc1 hF hF0).mpr hmn
  have hGeq : coupledProfileG q_e Da 0 F = fun η ↦ q_e * F η := by
    ext η; rw [coupledProfileG_apply]; ring
  rw [hGeq]
  refine ⟨rfl, fun a b hab ↦ mul_lt_mul_of_pos_left (hanti hab) hq0, ?_, ?_⟩
  · simpa using hF_bot.const_mul q_e
  · simpa using hF_top.const_mul q_e

end Proposition1

end Papers.arxiv_2507_16404
