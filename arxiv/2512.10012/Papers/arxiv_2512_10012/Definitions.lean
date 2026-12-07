module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.TwoSmooth
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Definitions, Truncation Operators, and Conditional Centering Bounds (arXiv:2512.10012v2)

Foundational definitions and conditional truncation bounds for Mollenhauer–Fiedler (2025),
*"Fuk–Nagaev inequality in smooth Banach spaces"* (`arXiv:2512.10012v2`):

1. **Fuk–Nagaev constant** (`Papers.arxiv_2512_10012.fnConst`):
   $c_{q,D} = \frac{1}{2q} + \min\{\frac{1}{q}, \frac{1}{5}\} + 1 +
   \mathbf{1}_{q > 3}\frac{D^2 q}{3}$.
2. **Running maximum** (`Papers.arxiv_2512_10012.martingaleRunningMax`):
   $\max_{1 \le i \le n} \|M_i\|$ ($0$ at $n = 0$), with adaptedness, measurability, and scaling
   APIs.
3. **Truncations** (`Papers.arxiv_2512_10012.clampedTrunc`, `hardTrunc`): radial
   projection $\min(1, L / \|x\|) x$, tail bound
   $\|x - \mathrm{clampedTrunc}_L(x)\| \le \|x\|^q / (2 q L^{q - 1})$ ($q \ge 2$), and
   `rpow_add_le_of_pos_weight`.
4. **Conditional centering bounds** in `(2, D)`-smooth Banach spaces: centered increments, drift
   bounds, uniform bound $L + \min(\sigma, B)$, conditional variance sum $\min(D, 4)\sigma^2$, and
   conditional $q$-th moment sum $(1 + B)^q$.

## Main declarations

* `Papers.arxiv_2512_10012.fnConst`, `Papers.arxiv_2512_10012.martingaleRunningMax`,
  `Papers.arxiv_2512_10012.clampedTrunc`, `Papers.arxiv_2512_10012.hardTrunc`,
  `Papers.arxiv_2512_10012.norm_sub_clampedTrunc_le_rpow_div`,
  `Papers.arxiv_2512_10012.rpow_add_le_of_pos_weight`.
* `Papers.arxiv_2512_10012.condExp_clampedTrunc_sub_condExp_ae_zero`,
  `norm_condExp_clampedTrunc_ae_le`, `norm_condExp_clampedTrunc_le_sqrt_condExp_sq`,
  `norm_clampedTrunc_sub_condExp_ae_le`, `sum_condExp_norm_clampedTrunc_sub_condExp_sq_ae_le`,
  `sum_condExp_norm_clampedTrunc_sub_condExp_rpow_ae_le`.

## Source correspondence

* `main.tex` (Theorem 2.2, lines 240–278; Eq. (4.6), line 911).

## Source notes

* Line 740 (`main.tex`) defines $\tilde{\xi}_i =
  \mathbf{1}_{\{\|\xi_i\| \le L\}} \xi_i$, which is not automatically conditionally centered;
  `MainTheorems.lean` bounds the uncentered clamped truncation `clampedTrunc` directly via a
  predictable drift supermartingale, while this module also provides centered clamped-truncation
  moment bounds for reference.
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal

/-! ### Fuk–Nagaev constant -/

/-- Explicit constant $c_{q, D} = \frac{1}{2q} + \min\{\frac{1}{q}, \frac{1}{5}\} + 1 +
\mathbf{1}_{\{q > 3\}} \frac{D^2 q}{3}$ in the Banach-space Fuk–Nagaev inequality. -/
@[expose] noncomputable def fnConst (q D : ℝ) : ℝ :=
  1 / (2 * q) + min (1 / q) (1 / 5) + 1 + if 3 < q then D ^ 2 * q / 3 else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.fnConst`. -/
lemma fnConst_def (q D : ℝ) :
    fnConst q D = 1 / (2 * q) + min (1 / q) (1 / 5) + 1 + if 3 < q then D ^ 2 * q / 3 else 0 :=
  rfl

/-- For `0 < q`, `fnConst q D` is nonnegative. -/
theorem fnConst_nonneg {q : ℝ} (hq : 0 < q) (D : ℝ) : 0 ≤ fnConst q D := by
  rw [fnConst_def]
  have h3 : 0 ≤ if 3 < q then D ^ 2 * q / 3 else 0 := by split_ifs <;> positivity
  linarith [show 0 ≤ 1 / (2 * q) from by positivity,
    le_min (show 0 ≤ 1 / q from by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 5)]

/-- Simplification of `fnConst q D` when `q ≤ 3`. -/
theorem fnConst_le_three {q : ℝ} (hq : q ≤ 3) (D : ℝ) :
    fnConst q D = 1 / (2 * q) + min (1 / q) (1 / 5) + 1 := by
  rw [fnConst_def, ite_eq_right (not_lt.mpr hq), add_zero]

/-- Simplification of `fnConst q D` when `3 < q`. -/
theorem fnConst_three_lt {q : ℝ} (hq : 3 < q) (D : ℝ) :
    fnConst q D = 1 / (2 * q) + min (1 / q) (1 / 5) + 1 + D ^ 2 * q / 3 := by
  rw [fnConst_def, ite_eq_left hq]

/-! ### Running maximum of a discrete-time vector-valued process -/

section RunningMax

variable {Ω E : Type*}

/-- Running maximum norm $\max_{1 \le i \le n} \|M_i(\omega)\|$ of `M`, defaulting to `0` at
`n = 0`. -/
@[expose] noncomputable def martingaleRunningMax [SeminormedAddCommGroup E] (M : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) : ℝ :=
  if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ ‖M i ω‖) else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.martingaleRunningMax`. -/
lemma martingaleRunningMax_def [SeminormedAddCommGroup E] (M : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    martingaleRunningMax M n ω =
      if h : 1 ≤ n then
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) (fun i ↦ ‖M i ω‖)
      else 0 := rfl

/-- At horizon `n = 0`, `martingaleRunningMax` vanishes identically. -/
@[simp, grind =] lemma martingaleRunningMax_zero [SeminormedAddCommGroup E] (M : ℕ → Ω → E)
    (ω : Ω) : martingaleRunningMax M 0 ω = 0 := by
  rw [martingaleRunningMax_def, dite_eq_right (by omega)]

/-- `martingaleRunningMax` is nonnegative everywhere. -/
theorem martingaleRunningMax_nonneg [SeminormedAddCommGroup E] (M : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    0 ≤ martingaleRunningMax M n ω := by
  rw [martingaleRunningMax_def]; split_ifs with h
  · exact (norm_nonneg (M 1 ω)).trans
      (Finset.le_sup' (fun i ↦ ‖M i ω‖) (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))
  · exact le_rfl

/-- Every intermediate norm `‖M i ω‖` (`1 ≤ i ≤ n`) is bounded by `martingaleRunningMax M n ω`. -/
theorem norm_le_martingaleRunningMax [SeminormedAddCommGroup E] (M : ℕ → Ω → E) {i n : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (ω : Ω) : ‖M i ω‖ ≤ martingaleRunningMax M n ω := by
  rw [martingaleRunningMax_def, dite_eq_left (hi1.trans hin)]
  exact Finset.le_sup' (fun j ↦ ‖M j ω‖) (Finset.mem_Icc.mpr ⟨hi1, hin⟩)

/-- If `M` is strongly adapted to `ℱ`, `martingaleRunningMax M n` is strongly `ℱ n`-measurable. -/
theorem stronglyMeasurable_martingaleRunningMax {m0 : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E}
    (hM : StronglyAdapted ℱ M) (n : ℕ) :
    StronglyMeasurable[ℱ n] (martingaleRunningMax M n) := by
  by_cases hn : 1 ≤ n
  · have heq : martingaleRunningMax M n =
        (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) (fun i ω ↦ ‖M i ω‖) := by
      ext ω; rw [martingaleRunningMax_def, dite_eq_left hn, Finset.sup'_apply]
    rw [heq]
    let _ : MeasurableSpace Ω := ℱ n
    exact (Finset.measurable_sup' (Finset.nonempty_Icc.mpr hn) fun i hi ↦
      ((hM i).mono (ℱ.mono (Finset.mem_Icc.mp hi).2)).norm.measurable).stronglyMeasurable
  · rw [show martingaleRunningMax M n = 0 from by
      ext ω; rw [martingaleRunningMax_def, dite_eq_right hn, Pi.zero_apply]]
    exact stronglyMeasurable_const

/-- If `M` is strongly adapted to `ℱ`, `martingaleRunningMax M n` is measurable. -/
theorem measurable_martingaleRunningMax {m0 : MeasurableSpace Ω} [SeminormedAddCommGroup E]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E} (hM : StronglyAdapted ℱ M) (n : ℕ) :
    Measurable (martingaleRunningMax M n) :=
  (stronglyMeasurable_martingaleRunningMax hM n).measurable.mono (ℱ.le n) le_rfl

/-- Positive homogeneity of `martingaleRunningMax` under nonnegative scalar multiplication. -/
theorem martingaleRunningMax_smul [SeminormedAddCommGroup E] [NormedSpace ℝ E] (M : ℕ → Ω → E)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (ω : Ω) :
    martingaleRunningMax (fun k ω' ↦ c • M k ω') n ω = c * martingaleRunningMax M n ω := by
  rw [martingaleRunningMax_def, martingaleRunningMax_def]; split_ifs with hn
  · refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ‖M j ω‖) hi) hc
    · obtain ⟨j, hj, hsup⟩ :=
        Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hn) (fun i ↦ ‖M i ω‖)
      rw [hsup]; conv_lhs => rw [← Real.norm_of_nonneg hc, ← norm_smul]
      exact Finset.le_sup' (fun i ↦ ‖c • M i ω‖) hj
  · rw [mul_zero]

end RunningMax

/-! ### Continuous clamped truncation, hard truncation, and weighted `rpow` sum -/

section ClampedTrunc

variable {E : Type*}

/-- Continuous radial **clamped truncation** at radius `L`: `min 1 (L / ‖x‖) • x`. -/
@[expose]
noncomputable def clampedTrunc [SeminormedAddCommGroup E] [Module ℝ E] (L : ℝ) (x : E) : E :=
  min 1 (L / ‖x‖) • x

/-- Definitional equality for `Papers.arxiv_2512_10012.clampedTrunc`. -/
lemma clampedTrunc_def [SeminormedAddCommGroup E] [Module ℝ E] (L : ℝ) (x : E) :
    clampedTrunc L x = min 1 (L / ‖x‖) • x := rfl

/-- At `0`, `clampedTrunc L 0 = 0` for every `L : ℝ`. -/
@[simp, grind =] theorem clampedTrunc_zero [SeminormedAddCommGroup E] [Module ℝ E] (L : ℝ) :
    clampedTrunc L (0 : E) = 0 := by simp [clampedTrunc_def]

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `0 ≤ L`, `‖clampedTrunc L x‖ = min ‖x‖ L`. -/
theorem norm_clampedTrunc_eq {L : ℝ} (hL : 0 ≤ L) (x : E) : ‖clampedTrunc L x‖ = min ‖x‖ L := by
  rw [clampedTrunc_def, norm_smul]
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx0
  · rw [← hx0, mul_zero, min_eq_left hL]
  · rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hL hx0.le)),
      (monotone_mul_right_of_nonneg hx0.le).map_min, one_mul, div_mul_cancel₀ _ hx0.ne']

/-- For `0 ≤ L`, `‖clampedTrunc L x‖ ≤ ‖x‖`. -/
theorem norm_clampedTrunc_le_norm {L : ℝ} (hL : 0 ≤ L) (x : E) : ‖clampedTrunc L x‖ ≤ ‖x‖ :=
  (norm_clampedTrunc_eq hL x).trans_le (min_le_left _ _)

/-- For `0 ≤ L`, `‖clampedTrunc L x‖ ≤ L`. -/
theorem norm_clampedTrunc_le {L : ℝ} (hL : 0 ≤ L) (x : E) : ‖clampedTrunc L x‖ ≤ L :=
  (norm_clampedTrunc_eq hL x).trans_le (min_le_right _ _)

/-- For `0 ≤ L`, `‖x - clampedTrunc L x‖ = max (‖x‖ - L) 0`. -/
theorem norm_sub_clampedTrunc_eq {L : ℝ} (hL : 0 ≤ L) (x : E) :
    ‖x - clampedTrunc L x‖ = max (‖x‖ - L) 0 := by
  have hsub : x - clampedTrunc L x = (1 - min 1 (L / ‖x‖)) • x := by
    rw [clampedTrunc_def, sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), sub_mul, one_mul]
  have hmul : min 1 (L / ‖x‖) * ‖x‖ = min ‖x‖ L := by
    rw [← norm_clampedTrunc_eq hL x, clampedTrunc_def, norm_smul,
      Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hL (norm_nonneg x)))]
  rw [hmul]; rcases le_total ‖x‖ L with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

/-- For `0 ≤ L`, `clampedTrunc L : E → E` is continuous. -/
theorem continuous_clampedTrunc {L : ℝ} (hL : 0 ≤ L) : Continuous (clampedTrunc L : E → E) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rcases eq_or_lt_of_le (norm_nonneg x₀) with hx0 | hx0
  · rw [Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε, hε, fun {x} hx ↦ ?_⟩
    have hx_le : ‖x‖ < ε := by
      have htri := norm_le_insert' x x₀
      rw [← hx0, zero_add, ← dist_eq_norm] at htri; exact htri.trans_lt hx
    have h0 : clampedTrunc L x₀ = 0 := by
      rw [clampedTrunc_def, ← hx0, div_zero, min_eq_right zero_le_one, zero_smul]
    rw [dist_eq_norm, h0, sub_zero]; exact (norm_clampedTrunc_le_norm hL x).trans_lt hx_le
  · exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
      hx0.ne')).smul continuousAt_id

/-- Composition of `clampedTrunc L` (`0 ≤ L`) with a strongly measurable function preserves strong
measurability. -/
theorem stronglyMeasurable_clampedTrunc_comp {Ω : Type*} {m : MeasurableSpace Ω} {L : ℝ}
    (hL : 0 ≤ L) {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ clampedTrunc L (X ω)) :=
  (continuous_clampedTrunc hL).comp_stronglyMeasurable hX

/-- **Polynomial tail bound for clamped truncation**: for `0 < L` and `2 ≤ q`,
`‖x - clampedTrunc L x‖ ≤ ‖x‖ ^ q / (2 * q * L ^ (q - 1))`. -/
theorem norm_sub_clampedTrunc_le_rpow_div {L q : ℝ} (hL : 0 < L) (hq : 2 ≤ q) (x : E) :
    ‖x - clampedTrunc L x‖ ≤ ‖x‖ ^ q / (2 * q * L ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rw [norm_sub_clampedTrunc_eq hL.le]
  rcases le_or_gt ‖x‖ L with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle)]; positivity
  · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    set r : ℝ := ‖x‖ / L
    have hr0 : 0 < r := zero_lt_one.trans ((one_lt_div hL).mpr hgt)
    have hyoung : 2 * r ≤ r ^ q / q + (q - 1) / q * (2 : ℝ) ^ (q / (q - 1)) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := r ^ q)
        (p₂ := (2 : ℝ) ^ (q / (q - 1))) (w₁ := 1 / q) (w₂ := (q - 1) / q)
        (by positivity) (by positivity) (Real.rpow_nonneg hr0.le q) (by positivity)
        (by field_simp [hq0.ne']; ring)
      rwa [← Real.rpow_mul hr0.le, mul_one_div_cancel hq0.ne', Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show q / (q - 1) * ((q - 1) / q) = 1 by field_simp [hq0.ne', hq1.ne'],
        Real.rpow_one, mul_comm r 2, one_div_mul_eq_div] at hgm
    have hpow_le : (2 : ℝ) ^ (1 / (q - 1)) ≤ q / (q - 1) := by
      set t : ℝ := 1 / (q - 1)
      have hcvx := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2 (Set.mem_univ (0 : ℝ))
        (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr ((div_le_one hq1).mpr (by linarith)))
        (by positivity : 0 ≤ t) (by ring : (1 - t) + t = 1)
      dsimp only at hcvx
      rw [show (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t by simp [smul_eq_mul], smul_eq_mul, smul_eq_mul,
        Real.rpow_zero, Real.rpow_one, mul_one] at hcvx
      exact hcvx.trans_eq (by dsimp only [t]; field_simp [hq1.ne']; ring)
    have hsec : (q - 1) / q * (2 : ℝ) ^ (q / (q - 1)) ≤ 2 := by
      rw [show q / (q - 1) = 1 + 1 / (q - 1) by field_simp [hq1.ne']; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      calc (q - 1) / q * (2 * (2 : ℝ) ^ (1 / (q - 1)))
          ≤ (q - 1) / q * (2 * (q / (q - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
              (by positivity)
        _ = 2 := by field_simp [hq0.ne', hq1.ne']
    have hr_bound : r - 1 ≤ r ^ q / (2 * q) := by
      rw [show r ^ q / (2 * q) = (r ^ q / q) / 2 by ring]; linarith
    have hmulL := mul_le_mul_of_nonneg_left hr_bound hL.le
    have hrhs : L * (r ^ q / (2 * q)) = ‖x‖ ^ q / (2 * q * L ^ (q - 1)) := by
      dsimp only [r]; rw [Real.div_rpow (norm_nonneg x) hL.le, show L ^ q = L * L ^ (q - 1) by
        conv_lhs => rw [show q = 1 + (q - 1) by ring]
        rw [Real.rpow_add hL, Real.rpow_one]]
      field_simp [hL.ne', hq0.ne', (Real.rpow_pos_of_pos hL (q - 1)).ne']
    linarith [show L * (r - 1) = ‖x‖ - L by dsimp only [r]; field_simp [hL.ne']]

end ClampedTrunc

section HardTrunc

variable {E : Type*}

/-- Discontinuous indicator **hard truncation** at radius `L`: `if ‖x‖ ≤ L then x else 0`. -/
@[expose] noncomputable def hardTrunc [Zero E] [Norm E] (L : ℝ) (x : E) : E :=
  if ‖x‖ ≤ L then x else 0

/-- Definitional equality for `Papers.arxiv_2512_10012.hardTrunc`. -/
lemma hardTrunc_def [Zero E] [Norm E] (L : ℝ) (x : E) :
    hardTrunc L x = if ‖x‖ ≤ L then x else 0 := rfl

/-- `‖hardTrunc L x‖ ≤ ‖x‖` for every `L` and `x`. -/
theorem norm_hardTrunc_le_norm [SeminormedAddCommGroup E] (L : ℝ) (x : E) :
    ‖hardTrunc L x‖ ≤ ‖x‖ := by
  rw [hardTrunc_def]; split_ifs; exacts [le_rfl, (norm_zero (E := E)).symm ▸ norm_nonneg x]

/-- For `0 ≤ L`, `‖hardTrunc L x‖ ≤ L`. -/
theorem norm_hardTrunc_le [SeminormedAddCommGroup E] {L : ℝ} (hL : 0 ≤ L) (x : E) :
    ‖hardTrunc L x‖ ≤ L := by
  rw [hardTrunc_def]; split_ifs with h; exacts [h, by simpa using hL]

/-- Composition of `hardTrunc L` with a strongly measurable function preserves strong
measurability. -/
theorem stronglyMeasurable_hardTrunc_comp {Ω : Type*} {m : MeasurableSpace Ω}
    [SeminormedAddCommGroup E] (L : ℝ) {X : Ω → E} (hX : StronglyMeasurable[m] X) :
    StronglyMeasurable[m] (fun ω ↦ hardTrunc L (X ω)) := by
  simpa only [hardTrunc_def] using
    hX.ite (measurableSet_le hX.norm.measurable measurable_const) stronglyMeasurable_const

end HardTrunc

/-- **Weighted `rpow` triangle inequality**: for `0 ≤ a`, `0 ≤ b`, `0 < B`, and `1 ≤ q`,
`(a + b) ^ q ≤ (1 + B) ^ (q - 1) * a ^ q + ((1 + B) / B) ^ (q - 1) * b ^ q`. -/
theorem rpow_add_le_of_pos_weight {a b B q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 < B)
    (hq : 1 ≤ q) :
    (a + b) ^ q ≤ (1 + B) ^ (q - 1) * a ^ q + ((1 + B) / B) ^ (q - 1) * b ^ q := by
  have h1B : 0 < 1 + B := by linarith
  have hcvx := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (mul_nonneg h1B.le ha))
    (Set.mem_Ici.mpr (mul_nonneg (div_nonneg h1B.le hB.le) hb))
    (div_nonneg zero_le_one h1B.le) (div_nonneg hB.le h1B.le) (by field_simp [h1B.ne'])
  dsimp only at hcvx
  rw [show (1 / (1 + B)) • ((1 + B) * a) + (B / (1 + B)) • (((1 + B) / B) * b) = a + b by
      simp only [smul_eq_mul]; field_simp [h1B.ne', hB.ne'],
    smul_eq_mul, smul_eq_mul, Real.mul_rpow h1B.le ha,
    Real.mul_rpow (div_nonneg h1B.le hB.le) hb] at hcvx
  have hpow_split : ∀ {u : ℝ}, 0 < u → u⁻¹ * u ^ q = u ^ (q - 1) := fun {u} hu ↦ by
    have hq_eq : u ^ q = u * u ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add hu, Real.rpow_one]
    rw [hq_eq, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]
  rw [show (1 / (1 + B)) * ((1 + B) ^ q * a ^ q) = (1 + B) ^ (q - 1) * a ^ q by
      rw [one_div, ← mul_assoc, hpow_split h1B],
    show (B / (1 + B)) * (((1 + B) / B) ^ q * b ^ q) = ((1 + B) / B) ^ (q - 1) * b ^ q by
      rw [show B / (1 + B) = ((1 + B) / B)⁻¹ by field_simp [h1B.ne', hB.ne'],
        ← mul_assoc, hpow_split (div_pos h1B hB)]] at hcvx
  exact hcvx

/-! ### Conditional clamped-truncation and centering bounds in `(2, D)`-smooth Banach spaces -/

section CondExpClampedTrunc

private lemma memLp_clampedTrunc {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : ℕ → Ω → E} {L : ℝ}
    {k : ℕ} (p : ℝ≥0∞) (hL : 0 ≤ L) (hξ_sm : StronglyMeasurable (ξ k)) :
    MemLp (fun ω ↦ clampedTrunc L (ξ k ω)) p μ :=
  MemLp.of_bound ((continuous_clampedTrunc hL).comp_stronglyMeasurable hξ_sm).aestronglyMeasurable
    L (ae_of_all _ fun ω ↦ norm_clampedTrunc_le hL (ξ k ω))

private lemma integrable_clampedTrunc {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : ℕ → Ω → E} {L : ℝ}
    {k : ℕ} (hL : 0 ≤ L) (hξ_sm : StronglyMeasurable (ξ k)) :
    Integrable (fun ω ↦ clampedTrunc L (ξ k ω)) μ :=
  memLp_one_iff_integrable.mp (memLp_clampedTrunc 1 hL hξ_sm)

private lemma integrable_clampedTrunc_sq {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : ℕ → Ω → E} {L : ℝ}
    {k : ℕ} (hL : 0 ≤ L) (hξ_sm : StronglyMeasurable (ξ k)) :
    Integrable (fun ω ↦ ‖clampedTrunc L (ξ k ω)‖ ^ 2) μ := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memLp_clampedTrunc 2 hL hξ_sm).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma memLp_of_integrable_norm_rpow {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] {ξ : ℕ → Ω → E} {q : ℝ} {k : ℕ} (hq : 0 < q)
    (hξ_sm : StronglyMeasurable (ξ k)) (hξ_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ) :
    MemLp (ξ k) (ENNReal.ofReal q) μ :=
  (integrable_norm_rpow_iff hξ_sm.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal hq.le] using hξ_int)

private lemma integrable_norm_sq_of_integrable_norm_rpow {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] {ξ : ℕ → Ω → E} {q : ℝ}
    {k : ℕ} (hq : 2 ≤ q) (hξ_sm : StronglyMeasurable (ξ k))
    (hξ_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ) : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ := by
  have hmem2 : MemLp (ξ k) 2 μ :=
    (memLp_of_integrable_norm_rpow (by linarith) hξ_sm hξ_int).mono_exponent
      (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma ae_forall_lt_of_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (P : ℕ → Ω → Prop) (hP : ∀ k < n, ∀ᵐ ω ∂μ, P k ω) :
    ∀ᵐ ω ∂μ, ∀ k < n, P k ω := by
  rw [ae_all_iff]; intro k
  by_cases hk : k < n
  · filter_upwards [hP k hk] with ω hω _; exact hω
  · exact ae_of_all _ fun _ hlt ↦ absurd hlt hk

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) : ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  set S := ∑ i ∈ s, f i
  rcases (Finset.sum_nonneg hf).eq_or_lt with hS0 | hS_pos
  · have hall : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hf hi).trans hS0.symm.le) (hf i hi)
    have hq0 : q ≠ 0 := by linarith
    have hsum0 : ∑ i ∈ s, f i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, Real.zero_rpow hq0]
    rw [hsum0]; dsimp only [S]; rw [← hS0, Real.zero_rpow hq0]
  · have hsum : ∑ i ∈ s, (f i / S) ^ q ≤ 1 :=
      (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hS_pos.le)
        ((div_le_one hS_pos).mpr (Finset.single_le_sum hf hi)) hq).trans_eq
        (by rw [← Finset.sum_div, div_self hS_pos.ne'])
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hS_pos.le q)
    rw [Finset.sum_mul, one_mul] at hmul
    exact (Finset.sum_le_sum fun i hi ↦ by
      rw [Real.div_rpow (hf i hi) hS_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos q).ne']).trans hmul

/-- Centering a clamped truncation by its `ℱ k`-conditional expectation yields a conditional
mean-zero increment. -/
theorem condExp_clampedTrunc_sub_condExp_ae_zero {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E} {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hξ_sm : StronglyMeasurable (ξ k)) :
    μ[fun ω ↦ clampedTrunc L (ξ k ω) - μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω | ℱ k]
      =ᵐ[μ] 0 := by
  have hsub := condExp_sub (integrable_clampedTrunc (μ := μ) hL hξ_sm)
    (integrable_condExp (μ := μ) (m := ℱ k) (f := fun ω ↦ clampedTrunc L (ξ k ω))) (ℱ k)
  have hself : μ[μ[fun ω ↦ clampedTrunc L (ξ k ω) | ℱ k] | ℱ k] =
      μ[fun ω ↦ clampedTrunc L (ξ k ω) | ℱ k] :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  rw [hself, sub_self] at hsub
  exact hsub

/-- **Polynomial drift bound on clamped truncation**: when `μ[ξ k | ℱ k] =ᵐ[μ] 0`, `2 ≤ q`, and
`0 < L`, `‖μ[clampedTrunc L (ξ k) | ℱ k] ω‖ ≤ μ[‖ξ k‖ ^ q | ℱ k] ω / (2 * q * L ^ (q - 1))`
almost surely. -/
theorem norm_condExp_clampedTrunc_ae_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E} {q L : ℝ} (hq : 2 ≤ q) (hL : 0 < L)
    (k : ℕ) (hξ_sm : StronglyMeasurable (ξ k)) (hξ_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ)
    (hξ_zero : μ[ξ k | ℱ k] =ᵐ[μ] 0) :
    (fun ω ↦ ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω / (2 * q * L ^ (q - 1)) := by
  let tilde_ξ : Ω → E := fun ω ↦ clampedTrunc L (ξ k ω)
  have htilde_int : Integrable tilde_ξ μ := integrable_clampedTrunc hL.le hξ_sm
  have hξ1_int : Integrable (ξ k) μ := memLp_one_iff_integrable.mp
    ((memLp_of_integrable_norm_rpow (by linarith) hξ_sm hξ_int).mono_exponent
      (ENNReal.one_le_ofReal.mpr (by linarith)))
  have hdiff_int : Integrable (fun ω ↦ ξ k ω - tilde_ξ ω) μ := hξ1_int.sub htilde_int
  have hce_add : μ[tilde_ξ | ℱ k] + μ[fun ω ↦ ξ k ω - tilde_ξ ω | ℱ k] =ᵐ[μ] μ[ξ k | ℱ k] := by
    have h := (condExp_add htilde_int hdiff_int (ℱ k)).symm
    rwa [show tilde_ξ + (fun ω ↦ ξ k ω - tilde_ξ ω) = ξ k from by ext ω; simp] at h
  have hce_neg : μ[tilde_ξ | ℱ k] =ᵐ[μ] -μ[fun ω ↦ ξ k ω - tilde_ξ ω | ℱ k] := by
    filter_upwards [hce_add, hξ_zero] with ω ha hz; exact eq_neg_of_add_eq_zero_left (ha.trans hz)
  have hnorm_ce : (fun ω ↦ ‖μ[tilde_ξ | ℱ k] ω‖) ≤ᵐ[μ]
      μ[fun ω' ↦ ‖ξ k ω' - tilde_ξ ω'‖ | ℱ k] := by
    filter_upwards [hce_neg, norm_condExp_le (m := ℱ k) (fun ω ↦ ξ k ω - tilde_ξ ω)] with
      ω hneg hj
    rw [show μ[tilde_ξ | ℱ k] ω = -μ[fun ω ↦ ξ k ω - tilde_ξ ω | ℱ k] ω from hneg, norm_neg]
    exact hj
  have hmono := condExp_mono (m := ℱ k) hdiff_int.norm (hξ_int.smul (2 * q * L ^ (q - 1))⁻¹)
    (ae_of_all _ fun ω ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul] using
        norm_sub_clampedTrunc_le_rpow_div hL hq (ξ k ω))
  have hsmul := condExp_smul (μ := μ) (2 * q * L ^ (q - 1))⁻¹ (fun ω' ↦ ‖ξ k ω'‖ ^ q) (ℱ k)
  filter_upwards [hnorm_ce, hmono, hsmul] with ω hn hm hs
  exact hn.trans (hm.trans_eq (by simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hs))

/-- **Second-moment bound on the clamped-truncation conditional expectation**: for `0 ≤ L`,
`‖μ[clampedTrunc L (ξ k) | ℱ k] ω‖ ^ 2 ≤ μ[‖ξ k‖ ^ 2 | ℱ k] ω` almost surely. -/
theorem norm_condExp_clampedTrunc_le_sqrt_condExp_sq {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E} {L : ℝ} (hL : 0 ≤ L) (k : ℕ)
    (hξ_sm : StronglyMeasurable (ξ k)) (hξ2_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ) :
    (fun ω ↦ ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ^ 2) ≤ᵐ[μ]
      μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] := by
  have htilde2_int := integrable_clampedTrunc_sq (μ := μ) (ξ := ξ) hL hξ_sm
  have hjensen : (fun ω ↦ ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ^ 2) ≤ᵐ[μ]
      μ[fun ω' ↦ ‖clampedTrunc L (ξ k ω')‖ ^ 2 | ℱ k] := by
    simpa only [Real.rpow_two] using Integrable.norm_condExp_rpow_le (m := ℱ k) one_le_two
      (by simpa only [Real.rpow_two] using htilde2_int)
  exact hjensen.trans (condExp_mono (m := ℱ k) htilde2_int hξ2_int (ae_of_all _ fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTrunc_le_norm hL (ξ k ω)) 2))

/-- **Uniform norm bound on centered clamped truncations**: under cumulative conditional second
and `q`-th moment bounds `σ ^ 2` (`0 ≤ σ`) and `1`, for every `k < n`,
`‖clampedTrunc L (ξ k ω) - μ[clampedTrunc L (ξ k) | ℱ k] ω‖ ≤ L + min σ B` a.e., where
`B = 1 / (2 * q * L ^ (q - 1))`. -/
theorem norm_clampedTrunc_sub_condExp_ae_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E} {q L : ℝ} {n : ℕ}
    (hq : 2 < q) (hL : 0 < L) {σ : ℝ} (hσ_nn : 0 ≤ σ)
    (hξ_sm : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ)
    (hξ_zero : ∀ k < n, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hσ : ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hCq : ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1) :
    ∀ k < n, (fun ω ↦ ‖clampedTrunc L (ξ k ω) - μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖)
      ≤ᵐ[μ] fun _ ↦ L + min σ (1 / (2 * q * L ^ (q - 1))) := by
  intro k hk
  have hsm : StronglyMeasurable (ξ k) := (hξ_sm k hk).mono (ℱ.le (k + 1))
  have hb_sq := norm_condExp_clampedTrunc_le_sqrt_condExp_sq (ℱ := ℱ) hL.le k hsm
    (integrable_norm_sq_of_integrable_norm_rpow hq.le hsm (hξ_int k hk))
  have hb_q := norm_condExp_clampedTrunc_ae_le (ℱ := ℱ) hq.le hL k hsm (hξ_int k hk) (hξ_zero k hk)
  have hnn2 := ae_forall_lt_of_ae n (fun j ω ↦ 0 ≤ μ[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω)
    fun j _ ↦ condExp_nonneg (m := ℱ j) (ae_of_all _ fun ω ↦ sq_nonneg ‖ξ j ω‖)
  have hnnq := ae_forall_lt_of_ae n (fun j ω ↦ 0 ≤ μ[fun ω' ↦ ‖ξ j ω'‖ ^ q | ℱ j] ω)
    fun j _ ↦ condExp_nonneg (m := ℱ j)
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (norm_nonneg (ξ j ω)) q)
  filter_upwards [hb_sq, hb_q, hnn2, hnnq, hσ, hCq] with ω hω2 hωq h2nn hqnn hωσ hωC
  simp only [Finset.sum_apply] at hωσ hωC
  have hle_sum2 := Finset.single_le_sum (f := fun j ↦ μ[fun ω' ↦ ‖ξ j ω'‖ ^ 2 | ℱ j] ω)
    (fun j hj ↦ h2nn j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hk)
  have hle_sumq := Finset.single_le_sum (f := fun j ↦ μ[fun ω' ↦ ‖ξ j ω'‖ ^ q | ℱ j] ω)
    (fun j hj ↦ hqnn j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hk)
  have hb_le_σ : ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ≤ σ :=
    (abs_le_of_sq_le_sq' (hω2.trans (hle_sum2.trans hωσ)) hσ_nn).2
  have hb_le_B : ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ≤ 1 / (2 * q * L ^ (q - 1)) :=
    hωq.trans (div_le_div_of_nonneg_right (hle_sumq.trans hωC) (by positivity))
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_clampedTrunc_le hL.le (ξ k ω)) (le_min hb_le_σ hb_le_B))

/-- **Conditional variance sum bound for centered clamped truncations** in a `(2, D)`-smooth
Banach space: the sum of conditional second moments is bounded a.e. by `min D 4 * σ ^ 2`. -/
theorem sum_condExp_norm_clampedTrunc_sub_condExp_sq_ae_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E}
    {q L : ℝ} {n : ℕ} (hq : 2 ≤ q) (hL : 0 < L) {σ : ℝ}
    (hξ_sm : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ)
    (hσ : ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ ‖clampedTrunc L (ξ k ω') -
          μ[fun ω'' ↦ clampedTrunc L (ξ k ω'') | ℱ k] ω'‖ ^ 2 | ℱ k]
      ≤ᵐ[μ] fun _ ↦ min D 4 * σ ^ 2 := by
  have hmin_nn : 0 ≤ min D 4 :=
    le_min ((IsTwoSmoothWith.one_le_const E D).trans' zero_le_one) (by norm_num)
  have hterm : ∀ k < n,
      μ[fun ω' ↦ ‖clampedTrunc L (ξ k ω') -
        μ[fun ω'' ↦ clampedTrunc L (ξ k ω'') | ℱ k] ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ min D 4 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ω := fun k hk ↦ by
    have hsm : StronglyMeasurable (ξ k) := (hξ_sm k hk).mono (ℱ.le (k + 1))
    have htilde2_int := integrable_clampedTrunc_sq (μ := μ) (ξ := ξ) hL.le hsm
    have h2sm := IsTwoSmoothWith.condExp_norm_sub_condExp_sq_le_min (E := E) (D := D)
      (ℱ.le k) (integrable_clampedTrunc hL.le hsm) htilde2_int
    have hmono := condExp_mono (m := ℱ k) htilde2_int
      (integrable_norm_sq_of_integrable_norm_rpow hq hsm (hξ_int k hk)) (ae_of_all _ fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_clampedTrunc_le_norm hL.le (ξ k ω)) 2)
    filter_upwards [h2sm, hmono] with ω h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hmin_nn)
  filter_upwards [ae_forall_lt_of_ae n _ hterm, hσ] with ω hω hωσ
  simp only [Finset.sum_apply] at hωσ ⊢
  exact (Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hωσ hmin_nn))

/-- **Conditional `q`-th moment sum bound for centered clamped truncations**: for `2 ≤ q`, `0 < L`,
and `∑ k ∈ Finset.range n, μ[‖ξ k‖ ^ q | ℱ k] ≤ᵐ[μ] 1`, the sum of conditional `q`-th moments
is bounded almost surely by `(1 + B) ^ q` where `B = 1 / (2 * q * L ^ (q - 1))`. -/
theorem sum_condExp_norm_clampedTrunc_sub_condExp_rpow_ae_le {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → E} {q L : ℝ}
    {n : ℕ} (hq : 2 ≤ q) (hL : 0 < L)
    (hξ_sm : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k < n, Integrable (fun ω ↦ ‖ξ k ω‖ ^ q) μ)
    (hξ_zero : ∀ k < n, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hCq : ∑ k ∈ Finset.range n, μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ≤ᵐ[μ] fun _ ↦ 1) :
    let B := 1 / (2 * q * L ^ (q - 1))
    ∑ k ∈ Finset.range n,
        μ[fun ω' ↦ ‖clampedTrunc L (ξ k ω') -
          μ[fun ω'' ↦ clampedTrunc L (ξ k ω'') | ℱ k] ω'‖ ^ q | ℱ k]
      ≤ᵐ[μ] fun _ ↦ (1 + B) ^ q := by
  intro B
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hB : 0 < B := by dsimp only [B]; positivity
  have h1B : 0 < 1 + B := by linarith
  have hterm : ∀ k < n,
      μ[fun ω' ↦ ‖clampedTrunc L (ξ k ω') -
        μ[fun ω'' ↦ clampedTrunc L (ξ k ω'') | ℱ k] ω'‖ ^ q | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 + B) ^ (q - 1) * μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω +
        ((1 + B) / B) ^ (q - 1) * ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ^ q := by
    intro k hk
    have hsm : StronglyMeasurable (ξ k) := (hξ_sm k hk).mono (ℱ.le (k + 1))
    let tilde_ξ : Ω → E := fun ω ↦ clampedTrunc L (ξ k ω)
    let b : Ω → E := μ[tilde_ξ | ℱ k]
    have htilde_mem := memLp_clampedTrunc (μ := μ) (ξ := ξ) (ENNReal.ofReal q) hL.le hsm
    have hb_mem : MemLp b (ENNReal.ofReal q) μ :=
      htilde_mem.condExp (ENNReal.one_le_ofReal.mpr hq1)
    have hb_q_int : Integrable (fun ω ↦ ‖b ω‖ ^ q) μ := by
      simpa only [ENNReal.toReal_ofReal hq0.le] using
        hb_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    have hhat_q_int : Integrable (fun ω ↦ ‖tilde_ξ ω - b ω‖ ^ q) μ := by
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hq0.le] using
        (htilde_mem.sub hb_mem).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top
    have hmono := condExp_mono (m := ℱ k) hhat_q_int
      (((hξ_int k hk).smul ((1 + B) ^ (q - 1))).add
        (hb_q_int.smul (((1 + B) / B) ^ (q - 1)))) (ae_of_all _ fun ω ↦ by
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            (Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
              (add_le_add (norm_clampedTrunc_le_norm hL.le _) le_rfl)) hq0.le).trans
              (rpow_add_le_of_pos_weight (norm_nonneg _) (norm_nonneg _) hB hq1))
    have hadd := condExp_add ((hξ_int k hk).smul ((1 + B) ^ (q - 1)))
      (hb_q_int.smul (((1 + B) / B) ^ (q - 1))) (ℱ k)
    have hsmul1 := condExp_smul (μ := μ) ((1 + B) ^ (q - 1)) (fun ω' ↦ ‖ξ k ω'‖ ^ q) (ℱ k)
    have hsmul2 := condExp_smul (μ := μ) (((1 + B) / B) ^ (q - 1)) (fun ω' ↦ ‖b ω'‖ ^ q) (ℱ k)
    have hb_self : μ[fun ω' ↦ ‖b ω'‖ ^ q | ℱ k] = fun ω ↦ ‖b ω‖ ^ q :=
      condExp_of_stronglyMeasurable (ℱ.le k) ((Real.continuous_rpow_const
        hq0.le).comp_stronglyMeasurable stronglyMeasurable_condExp.norm) hb_q_int
    filter_upwards [hmono, hadd, hsmul1, hsmul2] with ω hm ha hs1 hs2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs2
    change μ[fun ω' ↦ ‖tilde_ξ ω' - b ω'‖ ^ q | ℱ k] ω ≤ _ at hm
    rwa [ha, hs1, hs2, hb_self] at hm
  have hb_ae := ae_forall_lt_of_ae n
    (fun k ω ↦ ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ≤
      B * μ[fun ω' ↦ ‖ξ k ω'‖ ^ q | ℱ k] ω)
    fun k hk ↦ by
      filter_upwards [norm_condExp_clampedTrunc_ae_le (ℱ := ℱ) hq hL k
        ((hξ_sm k hk).mono (ℱ.le (k + 1))) (hξ_int k hk) (hξ_zero k hk)] with ω hω
      simpa only [B, one_div, inv_mul_eq_div] using hω
  filter_upwards [ae_forall_lt_of_ae n _ hterm, hb_ae, hCq] with ω hω hωb hωC
  simp only [Finset.sum_apply] at hωC ⊢
  have hsum_b : ∑ k ∈ Finset.range n, ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ≤ B :=
    (Finset.sum_le_sum fun k hk ↦ hωb k (Finset.mem_range.mp hk)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hωC hB.le).trans_eq (mul_one B)))
  have hsum_bq : ∑ k ∈ Finset.range n, ‖μ[fun ω' ↦ clampedTrunc L (ξ k ω') | ℱ k] ω‖ ^ q ≤ B ^ q :=
    (sum_rpow_le_rpow_sum (Finset.range n) (fun _ _ ↦ norm_nonneg _) hq1).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_b hq0.le)
  refine (Finset.sum_le_sum fun k hk ↦ hω k (Finset.mem_range.mp hk)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hωC (Real.rpow_nonneg h1B.le _))
    (mul_le_mul_of_nonneg_left hsum_bq (Real.rpow_nonneg (div_nonneg h1B.le hB.le) _))).trans_eq
    (by
      rw [mul_one, Real.div_rpow h1B.le hB.le, div_mul_eq_mul_div, mul_div_assoc,
        show B ^ q / B ^ (q - 1) = B by
          rw [← Real.rpow_sub hB, show q - (q - 1) = 1 by ring, Real.rpow_one]]
      calc (1 + B) ^ (q - 1) + (1 + B) ^ (q - 1) * B = (1 + B) ^ (q - 1) * (1 + B) := by ring
        _ = (1 + B) ^ q := by
            conv_rhs => rw [show q = (q - 1) + 1 by ring]
            rw [Real.rpow_add h1B, Real.rpow_one])

end CondExpClampedTrunc

end Papers.arxiv_2512_10012
