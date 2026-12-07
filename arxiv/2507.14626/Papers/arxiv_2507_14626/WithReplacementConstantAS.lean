module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.WithReplacementAS

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Almost Sure Convergence for Fixed-Sample With-Replacement Elephant Random Walks

Formalizes Theorem 4.1 and Propositions 4.2, 4.3, and 4.4, together with the explicit
reinforcement function examples (`f(x) = c x`, `f(x) = c'(1 - x)`, and `f(x) = c'' e^x`) for the
with-replacement multiple-extraction elephant random walk of constant sample size `k`.

## Main declarations

* `Papers.arxiv_2507_14626.thm_main_1`: Theorem 4.1, unique fixed-point
  strong law of large numbers `S_n / n → x^*` a.s.
* `Papers.arxiv_2507_14626.thm_main_1_of_criteria`: second part of Theorem 4.1 under `(B1)`
  strictly decreasing `H`, `(B2)` strictly convex/concave `H`, or `(B3)` contracting `H`.
* `Papers.arxiv_2507_14626.prop_main_1`, `Papers.arxiv_2507_14626.example_anti_linear_C1`,
  `Papers.arxiv_2507_14626.example_linear_C2`: Proposition 4.2 (`(C1)`–`(C2)`) and its
  anti-linear/linear examples.
* `Papers.arxiv_2507_14626.prop_main_2`, `Papers.arxiv_2507_14626.example_exp_D1`:
  Proposition 4.3 (`(D1)`–`(D2)`) and its exponential example.
* `Papers.arxiv_2507_14626.prop_main_3`: Proposition 4.4 (`(E1)`–`(E2)`).

## Source correspondence

* `Revision_first_draft.tex`:
  - `\label{thm:main_1}`,
    `\label{contraction}`: `thm_main_1`, `thm_main_1_of_criteria`.
  - `\label{prop:main_1}`, `\label{C2}`: `prop_main_1`, `example_anti_linear_C1`,
    `example_linear_C2`.
  - `\label{prop:main_2}`,
    `\label{strict_concavity_f_cond}`: `prop_main_2`, `example_exp_D1`.
  - `\label{prop:main_3}`: `prop_main_3`.

## Formalization notes

* In `prop_main_2`, the index range in `(D1)`/`(D2)` is `j ∈ Finset.range (k - 1)` (`0 ≤ j ≤ k - 2`)
  with `2 ≤ k`, correcting the typographical `j ∈ [k] ∪ {0}` in `arXiv:2507.14626v2`.
* After Proposition 4.2, the paper swaps `f(x) = c x` and `f(x) = c'(1 - x)` between `(C1)` and
  `(C2)` (decreasing `f` satisfies `(C1)` when `p > 1/2`, and increasing `f` satisfies `(C2)` when
  `p < 1/2`); `example_anti_linear_C1` and `example_linear_C2` formalize the mathematically valid
  pairings (see `Papers/arxiv_2507_14626/README.md`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

private lemma continuous_driftPoly_local (k : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    Continuous (driftPoly k p f) := by
  have heq : driftPoly k p f =
      fun x ↦ (Polynomial.bernsteinOperator k (fun y ↦ 2 * reinforcementProb p f y - 1)).eval
        ((1 + x) / 2) := funext (driftPoly_eq_bernsteinOperator k p f)
  rw [heq]; fun_prop

private lemma finset_sum_neg_of_nonpos_of_neg {s : Finset ℕ} {g : ℕ → ℝ}
    (hle : ∀ i ∈ s, g i ≤ 0) (hex : ∃ i ∈ s, g i < 0) :
    ∑ i ∈ s, g i < 0 := by
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  obtain ⟨i₀, hi₀, hlt⟩ := hex
  exact Finset.sum_pos' (fun i hi ↦ neg_nonneg.mpr (hle i hi)) ⟨i₀, hi₀, neg_pos.mpr hlt⟩

/-! ### Theorem 4.1 -/

/-- **Theorem 4.1** (`\label{thm:main_1}`, first part): for the with-replacement elephant random
walk with constant sample size `k ≥ 1` and `p ∈ (0, 1) \ {1/2}`, if `H = driftPoly k p f` has a
unique fixed point `xStar` in `[-1, 1]`, then `S_n / n → xStar` almost surely. -/
theorem thm_main_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    {xStar : ℝ} (hxStar_mem : xStar ∈ Icc (-1 : ℝ) 1)
    (hxStar_uniq : ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  obtain ⟨hxStar_ioo, hh_attr⟩ :=
    driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq
  let clamp : ℝ → ℝ := fun y ↦ max (-1) (min 1 y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Icc (-1 : ℝ) 1 := fun y ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → clamp y = y := by
    intro y hy
    dsimp [clamp]
    rw [min_eq_right hy.2, max_eq_right hy.1]
  let F : ℝ → ℝ := fun y ↦ driftDiff k p f (clamp y) + (clamp y - y)
  have hF_eq : ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → F y = driftDiff k p f y := by
    intro y hy; dsimp [F]; rw [hclamp_eq hy, sub_self, add_zero]
  have hF_cont : Continuous F := by
    have h1 : Continuous (driftDiff k p f) := by
      rw [show driftDiff k p f = fun x ↦ driftPoly k p f x - x from funext (driftDiff_def k p f)]
      exact (continuous_driftPoly_local k p f).sub continuous_id
    dsimp [F, clamp]
    fun_prop
  have hh_neg1 : 0 < driftDiff k p f (-1) := by
    rw [driftDiff_def, driftPoly_neg_one k]
    linarith [reinforcementProb_pos hp0 hp1 (hf 0 ⟨le_rfl, zero_le_one⟩).1
      (hf 0 ⟨le_rfl, zero_le_one⟩).2]
  have hh_one : driftDiff k p f 1 < 0 := by
    rw [driftDiff_def, driftPoly_one hk]
    linarith [reinforcementProb_lt_one hp0 hp1 (hf 1 ⟨zero_le_one, le_rfl⟩).1
      (hf 1 ⟨zero_le_one, le_rfl⟩).2]
  have hF_attr : ∀ y : ℝ, y ≠ xStar → F y * (y - xStar) < 0 := by
    intro y hy
    by_cases hlt : y < -1
    · have hcl : clamp y = -1 := by
        dsimp [clamp]; rw [min_eq_right (by linarith), max_eq_left hlt.le]
      have hFy : 0 < F y := by dsimp [F]; rw [hcl]; linarith
      nlinarith [hxStar_ioo.1]
    · by_cases hgt : 1 < y
      · have hcl : clamp y = 1 := by
          dsimp [clamp]; rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        have hFy : F y < 0 := by dsimp [F]; rw [hcl]; linarith
        nlinarith [hxStar_ioo.2]
      · push Not at hlt hgt
        rw [hF_eq ⟨hlt, hgt⟩]
        exact hh_attr y ⟨hlt, hgt⟩ hy
  have hF_bdd : ∀ y : ℝ, |F y| ≤ 3 * (1 + |y|) := by
    intro y
    have hb1 : |driftDiff k p f (clamp y)| ≤ 2 := by
      have h := driftDiff_bdd_linear (k := k) hp0.le hp1.le hf (hclamp_mem y)
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      linarith
    have hb2 : |clamp y - y| ≤ 1 + |y| := by
      have hcl_abs : |clamp y| ≤ 1 := abs_le.mpr (hclamp_mem y)
      calc |clamp y - y| ≤ |clamp y| + |y| := abs_sub _ _
        _ ≤ 1 + |y| := by linarith
    calc |F y| ≤ |driftDiff k p f (clamp y)| + |clamp y - y| := abs_add_le _ _
      _ ≤ 2 + (1 + |y|) := add_le_add hb1 hb2
      _ ≤ 3 * (1 + |y|) := by linarith [abs_nonneg y]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ walkPosition X n ω / n
  let D : ℕ → Ω → ℝ := fun n ω ↦
    P[X (n + 1) | ℱ n] ω - driftPoly k p f (Y n ω)
  have hce_all : ∀ᵐ ω ∂P, ∀ n ≥ 1,
      P[X (n + 1) | ℱ n] ω = driftPoly k p f (Y n ω) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [condExp_step_withReplacement h hn] with ω hω _
      exact hω
    · exact ae_of_all P fun _ h1 ↦ absurd h1 hn
  have hD_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * D n ω) atTop (𝓝 L) := by
    filter_upwards [hce_all] with ω hω
    refine ⟨D 0 ω, tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_⟩
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, Finset.sum_range_one]
    have hzero : ∑ x ∈ Finset.range M, (((1 + x : ℕ) : ℝ) + 1)⁻¹ * D (1 + x) ω = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hDx : D (1 + x) ω = 0 := sub_eq_zero.mpr (hω (1 + x) (by omega))
      rw [hDx, mul_zero]
    rw [hzero, add_zero]
    norm_num
  have hX_bdd : ∀ n ω, |X n ω| ≤ 1 := by
    intro n ω
    rcases n with _ | n
    · simp [h.step_zero ω]
    · rcases h.step_pm_one n ω with h1 | h1 <;> simp [h1]
  have hY_rec : ∀ n ≥ 1, ∀ ω,
      Y (n + 1) ω = Y n ω + ((n : ℝ) + 1)⁻¹ *
        (F (Y n ω) + D n ω + (X (n + 1) ω - P[X (n + 1) | ℱ n] ω)) := by
    intro n hn ω
    have hmem : Y n ω ∈ Icc (-1 : ℝ) 1 := walkPosition_div_mem_Icc h.step_pm_one hn ω
    rw [hF_eq hmem, driftDiff_def]
    dsimp [Y, D]
    rw [walkPosition_succ, Nat.cast_add_one]
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1pos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hnpos, hn1pos]
    ring
  exact ae_tendsto_sa_with_martingaleNoise h.adapted_X hX_bdd hF_cont hF_attr hF_bdd
    (by norm_num) hD_conv hY_rec

/-- **Theorem 4.1** (`\label{thm:main_1}`, second part): almost sure convergence `S_n / n → xStar`
to a unique fixed point `xStar ∈ (-1, 1)` under any of `(B1)` strictly decreasing `H`,
`(B2)` strictly convex or strictly concave `H`, or `(B3)` contracting `H`. -/
theorem thm_main_1_of_criteria {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hcrit :
      StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) ∨
      (StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
        StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f)) ∨
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y|) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  have hex : ∃ xStar ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, driftPoly k p f x = x ↔ x = xStar := by
    rcases hcrit with hanti | hconv | ⟨c, hc0, hc1, hlip⟩
    · exact existsUnique_fixedPoint_driftPoly_of_strictAnti hk hp0 hp1 hf hanti
    · exact existsUnique_fixedPoint_driftPoly_of_strictConvex_or_concave hk hp0 hp1 hf hconv
    · exact existsUnique_fixedPoint_driftPoly_of_contracting hp0.le hp1.le hf hc0 hc1 hlip
  obtain ⟨xStar, hxStar_mem, hxStar_uniq⟩ := hex
  exact ⟨xStar, (driftDiff_attractor_of_unique_fixedPoint hk hp0 hp1 hf hxStar_mem hxStar_uniq).1,
    thm_main_1 hk hp0 hp1 hf h hxStar_mem hxStar_uniq⟩

/-! ### Propositions 4.2, 4.3, and 4.4 (`\label{prop:main_1}`–`\label{prop:main_3}`) -/

/-- **Proposition 4.2**: under `(C1)` (`p ∈ (1/2, 1)` and `f(i/k)`
nonincreasing with at least one strict drop) or `(C2)` (`p ∈ (0, 1/2)` and `f(i/k)` nondecreasing
with at least one strict increase), `S_n / n → xStar` a.s. for some `xStar ∈ (-1, 1)`. -/
theorem prop_main_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hC :
      (1 / 2 < p ∧
        (∀ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) ≤ f (((i - 1 : ℕ) : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f ((i : ℝ) / k) < f (((i - 1 : ℕ) : ℝ) / k))) ∨
      (p < 1 / 2 ∧
        (∀ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) ≤ f ((i : ℝ) / k)) ∧
        (∃ i ∈ Finset.Icc 1 k, f (((i - 1 : ℕ) : ℝ) / k) < f ((i : ℝ) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  have hanti : StrictAntiOn (driftPoly k p f) (Icc (-1 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (-1 : ℝ) 1)
      (continuous_driftPoly_local k p f).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_driftPoly hk p f x).deriv]
    have hcoeff_pos : 0 < (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
    have hbin_pos : ∀ i ∈ Finset.range k,
        0 < ((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hch : 0 < (k - 1).choose i := Nat.choose_pos (by omega)
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h2x : 0 < 1 - x := by linarith [hx.2]
      positivity
    have hterm_nonpos : ∀ i ∈ Finset.range k,
        (2 * p - 1) * ((f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
          (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i))) ≤ 0 := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hi1_mem : i + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hb := hbin_pos i hi
      rcases hC with ⟨hp, hle, _⟩ | ⟨hp, hle, _⟩
      · have hle' := hle (i + 1) hi1_mem
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hle'
        have hdiff : f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k) ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * p - 1)
          (mul_nonpos_of_nonpos_of_nonneg hdiff hb.le)
      · have hle' := hle (i + 1) hi1_mem
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hle'
        have hdiff : 0 ≤ f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k) := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * p - 1 ≤ 0)
          (mul_nonneg hdiff hb.le)
    have hex_neg : ∃ i ∈ Finset.range k,
        (2 * p - 1) * ((f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
          (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i))) < 0 := by
      rcases hC with ⟨hp, _, ⟨i₀, hi₀, hlt⟩⟩ | ⟨hp, _, ⟨i₀, hi₀, hlt⟩⟩
      · obtain ⟨hi₀_1, hi₀_k⟩ := Finset.mem_Icc.mp hi₀
        have hi_mem : i₀ - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hidx : ((i₀ - 1 : ℕ) : ℝ) + 1 = (i₀ : ℝ) := by
          have : i₀ - 1 + 1 = i₀ := by omega
          exact_mod_cast this
        refine ⟨i₀ - 1, hi_mem, ?_⟩
        rw [hidx]
        exact mul_neg_of_pos_of_neg (by linarith : 0 < 2 * p - 1)
          (mul_neg_of_neg_of_pos (by linarith) (hbin_pos _ hi_mem))
      · obtain ⟨hi₀_1, hi₀_k⟩ := Finset.mem_Icc.mp hi₀
        have hi_mem : i₀ - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
        have hidx : ((i₀ - 1 : ℕ) : ℝ) + 1 = (i₀ : ℝ) := by
          have : i₀ - 1 + 1 = i₀ := by omega
          exact_mod_cast this
        refine ⟨i₀ - 1, hi_mem, ?_⟩
        rw [hidx]
        exact mul_neg_of_neg_of_pos (by linarith : 2 * p - 1 < 0)
          (mul_pos (by linarith) (hbin_pos _ hi_mem))
    have hsum_neg := finset_sum_neg_of_nonpos_of_neg hterm_nonpos hex_neg
    have hrew : (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * (2 * p - 1) *
          ∑ i ∈ Finset.range k,
            (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
              (1 + x) ^ i * (1 - x) ^ (k - 1 - i) =
        ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ)) *
          ∑ i ∈ Finset.range k,
            (2 * p - 1) * ((f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) *
              (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i))) := by
      rw [mul_assoc _ (2 * p - 1), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg hcoeff_pos hsum_neg
  exact thm_main_1_of_criteria hk hp0 hp1 hf h (Or.inl hanti)

/-- Example after Proposition 4.2: `f(x) = c(1 - x)` with `0 < c ≤ 1` and `p ∈ (1/2, 1)` maps
`[0, 1]` into `[0, 1]`, automatically satisfies `c < p (2p - 1)⁻¹`, and satisfies `(C1)` of
Proposition 4.2 for `k ≥ 1`. -/
theorem example_anti_linear_C1 {k : ℕ} (hk : 1 ≤ k) {p c : ℝ}
    (hp0 : 1 / 2 < p) (hp1 : p < 1) (hc0 : 0 < c) (hc_le1 : c ≤ 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, c * (1 - x) ∈ Icc (0 : ℝ) 1) ∧
    c < p / (2 * p - 1) ∧
    (1 / 2 < p ∧
      (∀ i ∈ Finset.Icc 1 k, c * (1 - (i : ℝ) / k) ≤ c * (1 - ((i - 1 : ℕ) : ℝ) / k)) ∧
      (∃ i ∈ Finset.Icc 1 k, c * (1 - (i : ℝ) / k) < c * (1 - ((i - 1 : ℕ) : ℝ) / k))) := by
  have h2p : 0 < 2 * p - 1 := by linarith
  have hc_lt : c < p / (2 * p - 1) := by
    rw [lt_div_iff₀ h2p]
    nlinarith
  refine ⟨fun x hx ↦ ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩, hc_lt, hp0, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
    have hdiv : ((i - 1 : ℕ) : ℝ) / k ≤ (i : ℝ) / k := div_le_div_of_nonneg_right hle hkpos.le
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, sub_zero, mul_one, Nat.cast_one]
    have hpos : 0 < c * (1 / (k : ℝ)) := mul_pos hc0 (div_pos zero_lt_one hkpos)
    linarith

/-- Example after Proposition 4.2: `f(x) = c' x` with `0 < c' ≤ 1` and `p ∈ (0, 1/2)` maps
`[0, 1]` into `[0, 1]`, automatically satisfies `c' < (1 - p)(1 - 2p)⁻¹`, and satisfies `(C2)`
for `k ≥ 1`. -/
theorem example_linear_C2 {k : ℕ} (hk : 1 ≤ k) {p c' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hc0 : 0 < c') (hc_le1 : c' ≤ 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, c' * x ∈ Icc (0 : ℝ) 1) ∧
    c' < (1 - p) / (1 - 2 * p) ∧
    (p < 1 / 2 ∧
      (∀ i ∈ Finset.Icc 1 k, c' * (((i - 1 : ℕ) : ℝ) / k) ≤ c' * ((i : ℝ) / k)) ∧
      (∃ i ∈ Finset.Icc 1 k, c' * (((i - 1 : ℕ) : ℝ) / k) < c' * ((i : ℝ) / k))) := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have hc_lt : c' < (1 - p) / (1 - 2 * p) := by
    rw [lt_div_iff₀ h12p]
    nlinarith
  refine ⟨fun x hx ↦ ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, hc_lt, hp1, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
    have hdiv : ((i - 1 : ℕ) : ℝ) / k ≤ (i : ℝ) / k := div_le_div_of_nonneg_right hle hkpos.le
    exact mul_le_mul_of_nonneg_left hdiv hc0.le
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, ?_⟩
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, Nat.cast_one]
    exact mul_pos hc0 (div_pos zero_lt_one hkpos)

/-- **Proposition 4.3**: for constant `k ≥ 2` and `p ∈ (0, 1) \ {1/2}`, if
the second finite differences `f((j+2)/k) + f(j/k) - 2 f((j+1)/k)` on `0 ≤ j ≤ k - 2` are all
nonnegative with at least one strict (`(D1)`), or all nonpositive with at least one strict (`(D2)`),
then `H` is strictly convex or strictly concave on `[-1, 1]` and `S_n / n → xStar` a.s. -/
theorem prop_main_2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 2 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hD :
      ((∀ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) ≤ f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          2 * f (((j : ℝ) + 1) / k) < f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k))) ∨
      ((∀ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) ≤ 2 * f (((j : ℝ) + 1) / k)) ∧
        (∃ j ∈ Finset.range (k - 1),
          f (((j : ℝ) + 2) / k) + f ((j : ℝ) / k) < 2 * f (((j : ℝ) + 1) / k)))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  have hk1 : 1 ≤ k := by omega
  have hderiv2_sgn : (∀ x ∈ interior (Icc (-1 : ℝ) 1), 0 < deriv (deriv (driftPoly k p f)) x) ∨
      (∀ x ∈ interior (Icc (-1 : ℝ) 1), deriv (deriv (driftPoly k p f)) x < 0) := by
    have hcoeff_pos : 0 < (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) := by
      have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      positivity
    have hbin_pos : ∀ (x : ℝ), x ∈ Ioo (-1 : ℝ) 1 → ∀ j ∈ Finset.range (k - 1),
        0 < ((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j) := by
      intro x hx j hj
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hch : 0 < (k - 2).choose j := Nat.choose_pos (by omega)
      have h1x : 0 < 1 + x := by linarith [hx.1]
      have h2x : 0 < 1 - x := by linarith [hx.2]
      positivity
    have hrew_prod : ∀ x : ℝ,
        (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1) * (2 * p - 1) *
          ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              ((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j) =
        ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * ((k : ℝ) - 1)) *
          ((2 * p - 1) * ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j))) := by
      intro x
      have hinner : (2 * p - 1) * ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) =
          ∑ j ∈ Finset.range (k - 1),
            (2 * p - 1) *
              ((f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
                ((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rcases lt_or_gt_of_ne hp_half with hp_lt | hp_gt
    · rcases hD with ⟨hle, ⟨j₀, hj₀, hlt⟩⟩ | ⟨hle, ⟨j₀, hj₀, hlt⟩⟩
      · refine Or.inr fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hasDerivAt_deriv_driftPoly hk p f x).deriv, hrew_prod]
        have hsum_pos : 0 < ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) :=
          Finset.sum_pos' (fun j hj ↦ mul_nonneg (by linarith [hle j hj]) (hbin_pos x hx j hj).le)
            ⟨j₀, hj₀, mul_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
        exact mul_neg_of_pos_of_neg hcoeff_pos
          (mul_neg_of_neg_of_pos (by linarith : 2 * p - 1 < 0) hsum_pos)
      · refine Or.inl fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hasDerivAt_deriv_driftPoly hk p f x).deriv, hrew_prod]
        have hsum_neg : ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) < 0 :=
          finset_sum_neg_of_nonpos_of_neg
            (fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hle j hj])
              (hbin_pos x hx j hj).le)
            ⟨j₀, hj₀, mul_neg_of_neg_of_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
        exact mul_pos hcoeff_pos (mul_pos_of_neg_of_neg (by linarith : 2 * p - 1 < 0) hsum_neg)
    · rcases hD with ⟨hle, ⟨j₀, hj₀, hlt⟩⟩ | ⟨hle, ⟨j₀, hj₀, hlt⟩⟩
      · refine Or.inl fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hasDerivAt_deriv_driftPoly hk p f x).deriv, hrew_prod]
        have hsum_pos : 0 < ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) :=
          Finset.sum_pos' (fun j hj ↦ mul_nonneg (by linarith [hle j hj]) (hbin_pos x hx j hj).le)
            ⟨j₀, hj₀, mul_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
        exact mul_pos hcoeff_pos (mul_pos (by linarith : 0 < 2 * p - 1) hsum_pos)
      · refine Or.inr fun x hx ↦ ?_
        rw [interior_Icc] at hx
        rw [(hasDerivAt_deriv_driftPoly hk p f x).deriv, hrew_prod]
        have hsum_neg : ∑ j ∈ Finset.range (k - 1),
            (f (((j : ℝ) + 2) / k) - 2 * f (((j : ℝ) + 1) / k) + f ((j : ℝ) / k)) *
              (((k - 2).choose j : ℝ) * (1 + x) ^ j * (1 - x) ^ (k - 2 - j)) < 0 :=
          finset_sum_neg_of_nonpos_of_neg
            (fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hle j hj])
              (hbin_pos x hx j hj).le)
            ⟨j₀, hj₀, mul_neg_of_neg_of_pos (by linarith) (hbin_pos x hx j₀ hj₀)⟩
        exact mul_neg_of_pos_of_neg hcoeff_pos
          (mul_neg_of_pos_of_neg (by linarith : 0 < 2 * p - 1) hsum_neg)
  have hconv : StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) ∨
      StrictConcaveOn ℝ (Icc (-1 : ℝ) 1) (driftPoly k p f) := by
    rcases hderiv2_sgn with hpos | hneg
    · exact Or.inl (strictConvexOn_of_deriv2_pos (convex_Icc (-1 : ℝ) 1)
        (continuous_driftPoly_local k p f).continuousOn hpos)
    · exact Or.inr (strictConcaveOn_of_deriv2_neg (convex_Icc (-1 : ℝ) 1)
        (continuous_driftPoly_local k p f).continuousOn hneg)
  exact thm_main_1_of_criteria hk1 hp0 hp1 hf h (Or.inr (Or.inl hconv))

/-- Example after Proposition 4.3: `f(x) = c'' e^x` with `0 < c'' ≤ e⁻¹` and `p ∈ (0, 1) \ {1/2}`
maps `[0, 1]` into `[0, 1]`, automatically satisfies `c'' < (1 - p)(1 - 2p)⁻¹` (when `p < 1/2`)
or `c'' < p(2p - 1)⁻¹ e⁻¹` (when `p > 1/2`), and satisfies `(D1)` of Proposition 4.3 for `k ≥ 2`. -/
theorem example_exp_D1 {k : ℕ} (hk : 2 ≤ k) {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2)
    (hc0 : 0 < c) (hc_range : c ≤ Real.exp (-1)) :
    (∀ x ∈ Icc (0 : ℝ) 1, c * Real.exp x ∈ Icc (0 : ℝ) 1) ∧
    ((p < 1 / 2 ∧ c < (1 - p) / (1 - 2 * p)) ∨
      (1 / 2 < p ∧ c < p / (2 * p - 1) * Real.exp (-1))) ∧
    (∀ j ∈ Finset.range (k - 1),
      2 * (c * Real.exp (((j : ℝ) + 1) / k)) ≤
        c * Real.exp (((j : ℝ) + 2) / k) + c * Real.exp ((j : ℝ) / k)) ∧
    (∃ j ∈ Finset.range (k - 1),
      2 * (c * Real.exp (((j : ℝ) + 1) / k)) <
        c * Real.exp (((j : ℝ) + 2) / k) + c * Real.exp ((j : ℝ) / k)) := by
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hcond_out : (p < 1 / 2 ∧ c < (1 - p) / (1 - 2 * p)) ∨
      (1 / 2 < p ∧ c < p / (2 * p - 1) * Real.exp (-1)) := by
    rcases lt_or_gt_of_ne hp_half with hp_lt | hp_gt
    · refine Or.inl ⟨hp_lt, ?_⟩
      have h12p : 0 < 1 - 2 * p := by linarith
      have hratio : 1 < (1 - p) / (1 - 2 * p) := by rw [lt_div_iff₀ h12p]; linarith
      linarith
    · refine Or.inr ⟨hp_gt, ?_⟩
      have h2p : 0 < 2 * p - 1 := by linarith
      have hratio : 1 < p / (2 * p - 1) := by rw [lt_div_iff₀ h2p]; linarith
      nlinarith [Real.exp_pos (-1)]
  refine ⟨fun x hx ↦ ⟨by positivity, ?_⟩, hcond_out, ?_⟩
  · calc c * Real.exp x ≤ Real.exp (-1) * Real.exp 1 :=
          mul_le_mul hc_range (Real.exp_le_exp.mpr hx.2) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  · have hstrict : ∀ j : ℕ, 2 * (c * Real.exp (((j : ℝ) + 1) / k)) <
        c * Real.exp (((j : ℝ) + 2) / k) + c * Real.exp ((j : ℝ) / k) := by
      intro j
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have he1 : Real.exp (((j : ℝ) + 1) / k) = Real.exp ((j : ℝ) / k) * Real.exp (1 / k) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (((j : ℝ) + 2) / k) =
          Real.exp ((j : ℝ) / k) * (Real.exp (1 / k)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hne1 : Real.exp (1 / (k : ℝ)) ≠ 1 := by
        rw [ne_eq, Real.exp_eq_one_iff]
        exact (div_pos zero_lt_one hkpos).ne'
      have hsq : 0 < (Real.exp (1 / (k : ℝ)) - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
      have hexp_pos : 0 < Real.exp ((j : ℝ) / k) := Real.exp_pos _
      have hdiff_pos : 0 < c * Real.exp ((j : ℝ) / k) * (Real.exp (1 / (k : ℝ)) - 1) ^ 2 :=
        mul_pos (mul_pos hc0 hexp_pos) hsq
      rw [he1, he2]
      linarith [show c * (Real.exp ((j : ℝ) / k) * (Real.exp (1 / (k : ℝ))) ^ 2) +
          c * Real.exp ((j : ℝ) / k) - 2 * (c * (Real.exp ((j : ℝ) / k) * Real.exp (1 / (k : ℝ)))) =
        c * Real.exp ((j : ℝ) / k) * (Real.exp (1 / (k : ℝ)) - 1) ^ 2 by ring]
    exact ⟨fun j _ ↦ (hstrict j).le, ⟨0, Finset.mem_range.mpr (by omega), hstrict 0⟩⟩

/-- **Proposition 4.4**: when `|p - 1/2| < 1 / (2 k)` (with `(E1)` or
`(E2)`), `H = driftPoly k p f` is a contraction on `[-1, 1]` and `S_n / n → xStar` a.s. -/
theorem prop_main_3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    {U : (n : ℕ) → Ω → (Fin k → ℕ)} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1)
    (h : IsWithReplacementERW P ℱ X (fun _ ↦ k) U p q f)
    (hE :
      (1 / 2 < p ∧ p < 1 / 2 + 1 / (2 * (k : ℝ)) ∧ f 1 < p / (2 * p - 1)) ∨
      (1 / 2 - 1 / (2 * (k : ℝ)) < p ∧ p < 1 / 2 ∧ f 0 < (1 - p) / (1 - 2 * p))) :
    ∃ xStar ∈ Ioo (-1 : ℝ) 1,
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 xStar) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let c := (k : ℝ) * |2 * p - 1|
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := by
    dsimp [c]
    rcases hE with ⟨hp_gt, hp_lt, _⟩ | ⟨hp_gt, hp_lt, _⟩
    · rw [abs_of_pos (by linarith : 0 < 2 * p - 1)]
      have hsub : 2 * p - 1 < 1 / (k : ℝ) := by
        have h2 : p - 1 / 2 < 1 / (2 * (k : ℝ)) := by linarith
        have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp h2
        rw [lt_div_iff₀ hkpos]
        linarith
      calc (k : ℝ) * (2 * p - 1) < (k : ℝ) * (1 / (k : ℝ)) :=
            mul_lt_mul_of_pos_left hsub hkpos
        _ = 1 := mul_one_div_cancel hkpos.ne'
    · rw [abs_of_neg (by linarith : 2 * p - 1 < 0)]
      have hsub : -(2 * p - 1) < 1 / (k : ℝ) := by
        have h2 : 1 / 2 - p < 1 / (2 * (k : ℝ)) := by linarith
        have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))).mp h2
        rw [lt_div_iff₀ hkpos]
        linarith
      calc (k : ℝ) * -(2 * p - 1) < (k : ℝ) * (1 / (k : ℝ)) :=
            mul_lt_mul_of_pos_left hsub hkpos
        _ = 1 := mul_one_div_cancel hkpos.ne'
  have hderiv_bdd : ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv (driftPoly k p f) x‖ ≤ c := by
    intro x hx
    rw [(hasDerivAt_driftPoly hk p f x).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 : |(2 : ℝ) ^ ((1 : ℤ) - (k : ℤ))| = (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) :=
      abs_of_pos (by positivity)
    have h2 : |(k : ℝ)| = (k : ℝ) := abs_of_pos hkpos
    have hsum_le : |∑ i ∈ Finset.range k,
        (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
          (1 + x) ^ i * (1 - x) ^ (k - 1 - i)| ≤ (2 : ℝ) ^ (k - 1) := by
      calc |∑ i ∈ Finset.range k,
            (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
              (1 + x) ^ i * (1 - x) ^ (k - 1 - i)|
          ≤ ∑ i ∈ Finset.range k,
              |(f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
                (1 + x) ^ i * (1 - x) ^ (k - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range k,
              1 * (((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i < k := Finset.mem_range.mp hi
            have hi0 : (i : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hkpos).mpr (by exact_mod_cast hik.le)⟩
            have hi1 : ((i : ℝ) + 1) / k ∈ Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hkpos).mpr (by exact_mod_cast (Nat.succ_le_of_lt hik))⟩
            have hf_diff : |f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith [(hf _ hi0).1, (hf _ hi0).2, (hf _ hi1).1, (hf _ hi1).2]
            have h1x : 0 ≤ 1 + x := by linarith [hx.1]
            have h2x : 0 ≤ 1 - x := by linarith [hx.2]
            have hbin_nn : 0 ≤ ((k - 1).choose i : ℝ) * (1 + x) ^ i * (1 - x) ^ (k - 1 - i) := by
              positivity
            have hch_nn : (0 : ℝ) ≤ ((k - 1).choose i : ℝ) := Nat.cast_nonneg _
            simp only [abs_mul, abs_of_nonneg hch_nn,
              abs_of_nonneg (pow_nonneg h1x _), abs_of_nonneg (pow_nonneg h2x _)]
            nlinarith
        _ = ((1 + x) + (1 - x)) ^ (k - 1) := by
            have hrange : Finset.range k = Finset.range (k - 1 + 1) := by congr 1; omega
            rw [hrange, add_pow]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (2 : ℝ) ^ (k - 1) := by ring_nf
    have h2prod : (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (2 : ℝ) ^ (k - 1) = 1 := by
      have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk
      rw [← zpow_natCast (2 : ℝ) (k - 1), hk_cast, ← zpow_add₀ (by norm_num)]
      have hexp : (1 : ℤ) - (k : ℤ) + ((k : ℤ) - 1) = 0 := by ring
      rw [hexp, zpow_zero]
    rw [h1, h2]
    calc (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * |2 * p - 1| *
          |∑ i ∈ Finset.range k,
            (f (((i : ℝ) + 1) / k) - f ((i : ℝ) / k)) * ((k - 1).choose i : ℝ) *
              (1 + x) ^ i * (1 - x) ^ (k - 1 - i)|
        ≤ (2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (k : ℝ) * |2 * p - 1| * (2 : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) ^ ((1 : ℤ) - (k : ℤ)) * (2 : ℝ) ^ (k - 1)) * ((k : ℝ) * |2 * p - 1|) := by
          ring
      _ = c := by rw [h2prod, one_mul]
  have hlip : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |driftPoly k p f x - driftPoly k p f y| ≤ c * |x - y| := by
    intro x hx y hy
    have hmv := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ ((hasDerivAt_driftPoly hk p f z).congr_deriv
        (hasDerivAt_driftPoly hk p f z).deriv.symm).hasDerivWithinAt)
      hderiv_bdd hy hx
    simpa [Real.norm_eq_abs] using hmv
  exact thm_main_1_of_criteria hk hp0 hp1 hf h (Or.inr (Or.inr ⟨c, hc0, hc1, hlip⟩))

end

end Papers.arxiv_2507_14626
