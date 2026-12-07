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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03154.Defs
public import Papers.arxiv_2502_03154.Theorem2Phase
public import TauCeti.NumberTheory.Height.House

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Papers.arxiv_2502_03154.Theorem1Lower
import Papers.arxiv_2502_03154.Theorem1Upper
import Papers.arxiv_2502_03154.Theorem2Lower
import Papers.arxiv_2502_03154.Theorem2Upper

/-!
# Main Irrationality, Degree, and Transcendence Theorems for Infinite Products

This module establishes the main results, remark variants, concluding-remark exponent comparisons,
and concrete quadratic algebraic-integer non-vacuity witnesses for *Infinite products with
algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`),
verified under standard Lean axioms:

1. **Theorem 1 (`thm:main1`, `main.tex:128–144`)**:
   - `Papers.arxiv_2502_03154.thm_main1`: lower bound
     `deg_{ℚ(α_1, α_2, …)} (∏_{n=1}^∞ (1 + b_n / α_n)) > D` for `e ∈ {-1, 1}` with non-vanishing
     factor guard `α_n ≠ -b_n` when `e = -1`.
   - `Papers.arxiv_2502_03154.thm_main1_pos_sign`: specialization to `e = 1`, where `α_n ≠ -b_n`
     follows automatically from `Re(α_n / b_n) + 1/2 ≥ 0` and `1 ≤ b_n`.
   - `Papers.arxiv_2502_03154.thm_main1_transcendental`: transcendence of
     `∏_{n=1}^∞ (1 + b_n / α_n)` over `ℚ(α_1, α_2, …)` when root divergence holds for all `D ≥ 1`.
2. **Theorem 2 & Remark Variants (`thm:main2`, `main.tex:150–187`)**:
   - `Papers.arxiv_2502_03154.thm_main2_of_phaseCondition`: unified degree lower bound
     `deg_{ℚ(α_{n,m})} (∏_{m=1}^∞ (1 + ∑_{n=1}^∞ b_{n,m} / α_{n,m})) > D` under `PhaseCondition`.
   - `Papers.arxiv_2502_03154.thm_main2`: Theorem 2 as stated (`Re(α_{n,m}) ≥ 0` and
     `e Im(α_{n,m}) ≥ 0`).
   - `Papers.arxiv_2502_03154.thm_main2_remark_bullet1`,
     `Papers.arxiv_2502_03154.thm_main2_remark_bullet2`,
     `Papers.arxiv_2502_03154.thm_main2_remark_bullet3`: the three alternative phase conditions
     from the remark following Theorem 2 (`main.tex:178–187`, with `X √(1 + R^2) < 1` in Bullet 3).
   - `Papers.arxiv_2502_03154.thm_main2_transcendental`: transcendence of `doubleProd α b` over
     `ℚ(α_{n,m} : n, m ≥ 1)` when the factorial-root `limsup = ∞` condition holds for all `D ≥ 1`.
3. **Section 5 Concluding Remarks (`main.tex:1429–1446`)**:
   - `Papers.arxiv_2502_03154.concluding_remark_const_deg_lt`,
     `Papers.arxiv_2502_03154.concluding_remark_exp1_lt`,
     `Papers.arxiv_2502_03154.concluding_remark_exp2_le`,
     `Papers.arxiv_2502_03154.concluding_remark_exp2_lt`: quantitative comparisons between the
     proved root-divergence denominators and the conjectured Concluding Remark denominators.
4. **Joint-Hypothesis Non-Vacuity & Transcendence Witnesses on `ℚ(i)`**:
   - `Papers.arxiv_2502_03154.isIntegral_gaussian`,
     `Papers.arxiv_2502_03154.house_gaussian_eq_norm`,
     `Papers.arxiv_2502_03154.finrank_adjoin_I_eq_two`: Gaussian-integer integrality, exact
     house `⌈x + y i⌉ = ‖x + y i‖`, and `[ℚ(i) : ℚ] = 2`.
   - `Papers.arxiv_2502_03154.nonvacuous_thm_main1`: instantiates all hypotheses of Theorem 1 on
     quadratic imaginary Gaussian integers generating `ℚ(i)` for both `e = 1` and `e = -1` and
     every `D ≥ 1`, yielding transcendental infinite products over `ℚ(i)`.
   - `Papers.arxiv_2502_03154.nonvacuous_thm_main2` (covering both Theorem 2 and Remark Bullet 2),
     `Papers.arxiv_2502_03154.nonvacuous_thm_main2_remark_bullet1`,
     `Papers.arxiv_2502_03154.nonvacuous_thm_main2_remark_bullet3`: instantiates all hypotheses
     of Theorem 2 and all three Remark bullets on quadratic Gaussian integers generating `ℚ(i)` for
     every `D ≥ 1`, yielding transcendental infinite products of series over `ℚ(i)`.
-/

public section

namespace Papers.arxiv_2502_03154

open Filter IntermediateField Polynomial Real Set
open scoped Topology

/-! ### 1. Theorem 1 and Corollaries -/

/-- **Theorem 1 (`thm:main1`, `main.tex:128–144`)**: Let `D ≥ 1`, `ε > 0`, `a ∈ (0, 1)`,
`e ∈ {-1, 1}`, `{b_n}_{n ≥ 1}` positive integers, and `{α_n}_{n ≥ 1}` nonzero algebraic integers
with `α_n ≠ -b_n` when `e = -1` satisfying `⌈α_n⌉ b_n ≤ ‖α_n‖ 2^((log_2 ‖α_n‖)^a)`,
`‖α_n‖ ≤ ‖α_{n+1}‖`, `‖α_n‖ > n^(1 + ε)` eventually, `(Re(α_n / b_n) + 1/2) e ≥ 0` for all
`n ≥ 1` with strict inequality infinitely often, and divergence in `ℝ` of
`‖α_n‖ ^ (1 / (D^n ∏_{i=1}^{n-1} (D_i + d_i)))`. Then
`deg_{ℚ(α_1, α_2, …)} (∏_{n=1}^∞ (1 + b_n / α_n)) > D`. -/
theorem thm_main1 {D : ℕ} (hD : 1 ≤ D) {ε a e : ℝ} (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    (he : e = -1 ∨ e = 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n)
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hα_ne : ∀ n : ℕ, 1 ≤ n → α n ≠ 0)
    (hne_neg : e = -1 → ∀ n : ℕ, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hre_io : ∃ᶠ n : ℕ in Filter.atTop, 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    (D : ℕ∞) < algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) := by
  by_contra! hle
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hgrow
  have hgrow' : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) < ‖α n‖ :=
    ⟨max M₀ 1, le_max_right _ _, fun n hn ↦ hM₀ n ((le_max_left _ _).trans hn)⟩
  have hre_io' : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e := by
    intro M
    obtain ⟨n, hn, hlt⟩ := (Filter.frequently_atTop.mp hre_io) (max M 1)
    exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hlt⟩
  have htend := lemma_lower_bound_1 hD hε ha0 ha1 he hb hα_int hhouse hmono hgrow' hα_ne hne_neg
    hre hre_io' hle
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp htend 1)
  obtain ⟨N, hNM, -, hlt⟩ :=
    lemma_upper_bound_1_abs hD hε ha0 ha1 hα_int hhouse hmono hgrow' hdiv 1 zero_lt_one M
  exact hlt.not_ge (hM N hNM)

/-- Positive-sign (`e = 1`) specialization of Theorem 1: when `e = 1`, the hypothesis
`Re(α_n / b_n) + 1/2 ≥ 0` together with `1 ≤ b_n` automatically implies `α_n ≠ -b_n` for every
`n ≥ 1`, so no separate non-vanishing factor guard is needed. -/
theorem thm_main1_pos_sign {D : ℕ} (hD : 1 ≤ D) {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n)
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hα_ne : ∀ n : ℕ, 1 ≤ n → α n ≠ 0)
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ (α n / (b n : ℂ)).re + 1 / 2)
    (hre_io : ∃ᶠ n : ℕ in Filter.atTop, 0 < (α n / (b n : ℂ)).re + 1 / 2)
    (hdiv : ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    (D : ℕ∞) < algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) :=
  thm_main1 hD hε ha0 ha1 (Or.inr rfl) hb hα_int hα_ne (fun h ↦ absurd h (by norm_num))
    hhouse hmono hgrow (fun n hn ↦ by simpa using hre n hn)
    (hre_io.mono fun n hlt ↦ by simpa using hlt) hdiv

/-- Transcendence corollary of Theorem 1: if the root-divergence condition holds for every
`D ≥ 1`, then `∏_{n=1}^∞ (1 + b_n / α_n)` is transcendental over `ℚ(α_1, α_2, …)`. -/
theorem thm_main1_transcendental {ε a e : ℝ} (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    (he : e = -1 ∨ e = 1) {b : ℕ → ℕ} {α : ℕ → ℂ}
    (hb : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n)
    (hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n))
    (hα_ne : ∀ n : ℕ, 1 ≤ n → α n ≠ 0)
    (hne_neg : e = -1 → ∀ n : ℕ, 1 ≤ n → α n ≠ -(b n : ℂ))
    (hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤ ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ a))
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) < ‖α n‖)
    (hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hre_io : ∃ᶠ n : ℕ in Filter.atTop, 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e)
    (hdiv : ∀ D : ℕ, 1 ≤ D → ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L)) :
    ¬ IsIntegral (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) := by
  intro hint
  set K := IntermediateField.adjoin ℚ (α '' Set.Ici 1)
  set x := ∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))
  set D : ℕ := max 1 (minpoly K x).natDegree
  have hlt := thm_main1 (le_max_left 1 _) hε ha0 ha1 he hb hα_int hα_ne hne_neg hhouse hmono hgrow
    hre hre_io (hdiv D (le_max_left 1 _))
  rw [algDeg_of_isIntegral hint, Nat.cast_lt] at hlt
  exact hlt.not_ge (le_max_right 1 _)

/-! ### 2. Theorem 2 and Remark Variants (`main.tex:150–187`) -/

/-- Unified master version of Theorem 2 (`thm:main2` and the subsequent Remark,
`main.tex:150–187`): under the standing integrality, non-vanishing, monotonicity, polynomial
growth, antidiagonal sum/house bounds, any of the four phase conditions `PhaseCondition α b`, and
the factorial-root `limsup = ⊤` hypothesis, the infinite product of series `doubleProd α b` has
degree strictly greater than `D` over `ℚ(α_{n,m} : n, m ≥ 1)`. -/
theorem thm_main2_of_phaseCondition {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b)
    (hlimsup : Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    (D : ℕ∞) < algDeg
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) := by
  rw [← iSup_diagTower_eq_adjoin α]
  by_contra! hle
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp hgrow
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hsum_diag
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp hprod_house
  have hgrow' : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖ :=
    ⟨max M₁ 1, le_max_right _ _, fun n hn ↦ hM₁ n ((le_max_left _ _).trans hn)⟩
  have hsum_diag' : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)) :=
    ⟨max M₂ 1, le_max_right _ _, fun n hn ↦ hM₂ n ((le_max_left _ _).trans hn)⟩
  have hprod_house' : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)) :=
    ⟨max M₃ 1, le_max_right _ _, fun n hn ↦ hM₃ n ((le_max_left _ _).trans hn)⟩
  have htend :=
    lemma_lower_bound_2 hD hε hb hα_int hα_ne hmono hgrow' hsum_diag' hprod_house' hphase hle
  have hα_alg : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m) := fun n m hn hm ↦
    ((hα_int n m hn hm).tower_top (A := ℚ)).isAlgebraic
  have hD_seq : ∀ n : ℕ, 1 ≤ n → 1 ≤ diagAbsDeg α n := fun n _ ↦ one_le_diagAbsDeg hα_alg n
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp htend 1)
  obtain ⟨N, hNM, -, hlt⟩ :=
    lemma_upper_bound_2_lt hD hD_seq hε hmono hgrow' hlimsup 1 zero_lt_one M
  exact hlt.not_ge (hM N hNM)

/-- **Theorem 2 (`thm:main2`, `main.tex:150–176`)**: Degree lower bound
`deg_{ℚ(α_{n,m})} (∏_{m=1}^∞ (1 + ∑_{n=1}^∞ b_{n,m} / α_{n,m})) > D` under the quadrant phase
condition `Re(α_{n,m}) ≥ 0` and `e Im(α_{n,m}) ≥ 0` (`e ∈ {-1, 1}`). -/
theorem thm_main2 {D : ℕ} (hD : 1 ≤ D) {ε e : ℝ} (hε : 0 < ε) (he : e = -1 ∨ e = 1)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hquad : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re ∧ 0 ≤ e * (α n m).im)
    (hlimsup : Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    (D : ℕ∞) < algDeg
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) :=
  thm_main2_of_phaseCondition hD hε hb hα_int hα_ne hmono hgrow hsum_diag hprod_house
    ((PhaseCondition_def α b).mpr (Or.inl ⟨e, he, hquad⟩)) hlimsup

/-- **Remark after Theorem 2, Bullet 1 (`main.tex:183`)**: Degree lower bound `> D` when
`Re(α_{n,m} / b_{n,m}) ≥ -1/2` for sufficiently large `n + m` with strict inequality infinitely
often and `|Re(α_{n,m})| ≤ e Im(α_{n,m})` for all `n, m ≥ 1` (`e ∈ {-1, 1}`). -/
theorem thm_main2_remark_bullet1 {D : ℕ} (hD : 1 ≤ D) {ε e : ℝ} (hε : 0 < ε)
    (he : e = -1 ∨ e = 1) {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hre_ev : ∀ᶠ k : ℕ in Filter.atTop, ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → k ≤ n + m →
      -(1 / 2 : ℝ) ≤ (α n m / (b n m : ℂ)).re)
    (hre_io : ∃ᶠ k : ℕ in Filter.atTop, ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ k ≤ n + m ∧
      -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re)
    (hsector : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).re| ≤ e * (α n m).im)
    (hlimsup : Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    (D : ℕ∞) < algDeg
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hre_ev
  have hre_io' : ∀ M : ℕ, ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ M ≤ n + m ∧
      -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re := fun M ↦ by
    obtain ⟨k, hMk, n, m, hn, hm, hknm, hlt⟩ := (Filter.frequently_atTop.mp hre_io) M
    exact ⟨n, m, hn, hm, hMk.trans hknm, hlt⟩
  exact thm_main2_of_phaseCondition hD hε hb hα_int hα_ne hmono hgrow hsum_diag hprod_house
    ((PhaseCondition_def α b).mpr
      (Or.inr (Or.inl ⟨e, he, ⟨M₀, fun n m hn hm hM ↦ hM₀ M₀ le_rfl n m hn hm hM⟩,
        hre_io', hsector⟩)))
    hlimsup

/-- **Remark after Theorem 2, Bullet 2 (`main.tex:184`)**: Degree lower bound `> D` when
`|Im(α_{n,m})| ≤ Re(α_{n,m})` for all `n, m ≥ 1`. -/
theorem thm_main2_remark_bullet2 {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hcone : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).im| ≤ (α n m).re)
    (hlimsup : Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    (D : ℕ∞) < algDeg
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) :=
  thm_main2_of_phaseCondition hD hε hb hα_int hα_ne hmono hgrow hsum_diag hprod_house
    ((PhaseCondition_def α b).mpr (Or.inr (Or.inr (Or.inl hcone)))) hlimsup

/-- **Remark after Theorem 2, Bullet 3 (`main.tex:185`)**: Degree lower bound `> D` in the left
half-plane cone `Re(α_{n,m}) ≤ 0`, `|Im(α_{n,m})| ≤ R |Re(α_{n,m})|` under row-sum bound `X < 1`
and the sharp Cauchy–Schwarz condition `X √(1 + R^2) < 1`. -/
theorem thm_main2_remark_bullet3 {D : ℕ} (hD : 1 ≤ D) {ε X R : ℝ} (hε : 0 < ε)
    (hX0 : 0 ≤ X) (hX1 : X < 1) (hR0 : 0 ≤ R) (hXR : X * Real.sqrt (1 + R ^ 2) < 1)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hXsum : ∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X)
    (hleft : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|)
    (hlimsup : Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    (D : ℕ∞) < algDeg
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) :=
  thm_main2_of_phaseCondition hD hε hb hα_int hα_ne hmono hgrow hsum_diag hprod_house
    ((PhaseCondition_def α b).mpr
      (Or.inr (Or.inr (Or.inr ⟨X, R, hX0, hX1, hR0, hXR, hXsum, hleft⟩)))) hlimsup

/-- Transcendence corollary of Theorem 2: if the factorial-root `limsup = ⊤` condition holds for
every `D ≥ 1`, then `doubleProd α b` is transcendental over `ℚ(α_{n,m} : n, m ≥ 1)`. -/
theorem thm_main2_transcendental {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ → ℕ} {α : ℕ → ℕ → ℂ}
    (hb : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m)
    (hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m))
    (hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0)
    (hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖)
    (hgrow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (1 + ε) ≤ ‖α n 1‖)
    (hsum_diag : ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hprod_house : ∀ᶠ n : ℕ in Filter.atTop,
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + ε)))
    (hphase : PhaseCondition α b)
    (hlimsup : ∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) :
    ¬ IsIntegral
      (IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m})
      (doubleProd α b) := by
  intro hint
  set K := IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m}
  set D : ℕ := max 1 (minpoly K (doubleProd α b)).natDegree
  have hlt := thm_main2_of_phaseCondition (le_max_left 1 _) hε hb hα_int hα_ne hmono hgrow
    hsum_diag hprod_house hphase (hlimsup D (le_max_left 1 _))
  rw [algDeg_of_isIntegral hint, Nat.cast_lt] at hlt
  exact hlt.not_ge (le_max_right 1 _)

/-! ### 3. Section 5 Concluding Remarks (`main.tex:1429–1446`) -/

/-- Constant-degree exponent comparison (`main.tex:1431–1437`): when `D > 1` and `n ≥ 1`,
`(1 + d * D) ^ n < (D * (1 + d)) ^ n`. -/
theorem concluding_remark_const_deg_lt {D d n : ℕ} (hD : 1 < D) (hn : 1 ≤ n) :
    (1 + d * D) ^ n < (D * (1 + d)) ^ n := by
  refine Nat.pow_lt_pow_left ?_ (by omega)
  calc 1 + d * D < D + d * D := by omega
    _ = D * (1 + d) := by ring

/-- First Concluding Remark denominator comparison (`main.tex:1438–1442`): when `D > 1`, `n ≥ 1`,
and `1 ≤ d_i` for `1 ≤ i ≤ n - 1`, the conjectured root-divergence denominator
`∏_{i=1}^{n-1} (d_i + D D_i)` is strictly smaller than the Theorem 1 denominator
`D ^ n * ∏_{i=1}^{n-1} (D_i + d_i)`. -/
theorem concluding_remark_exp1_lt {D n : ℕ} (hD : 1 < D) (hn : 1 ≤ n) {d D_seq : ℕ → ℕ}
    (hd : ∀ i ∈ Finset.Icc 1 (n - 1), 1 ≤ d i) :
    ∏ i ∈ Finset.Icc 1 (n - 1), (d i + D * D_seq i) <
      D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i + d i) := by
  have hfactor : ∀ i ∈ Finset.Icc 1 (n - 1), d i + D * D_seq i ≤ D * (D_seq i + d i) := by
    intro i hi
    have hdi : 1 ≤ d i := hd i hi
    have h1 : 1 * d i ≤ D * d i := Nat.mul_le_mul_right (d i) (by omega)
    linarith
  have hprod_pos : 1 ≤ ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i + d i) :=
    Finset.one_le_prod fun i hi ↦ le_trans (hd i hi) (Nat.le_add_left _ _)
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; omega
  have hpow_lt : D ^ (n - 1) < D ^ n :=
    Nat.pow_lt_pow_right hD (by omega : n - 1 < n)
  calc ∏ i ∈ Finset.Icc 1 (n - 1), (d i + D * D_seq i)
      ≤ ∏ i ∈ Finset.Icc 1 (n - 1), (D * (D_seq i + d i)) := Finset.prod_le_prod hfactor
    _ = D ^ (n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i + d i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    _ < D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (D_seq i + d i) :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hprod_pos

private lemma prod_Icc_succ_eq_factorial (N : ℕ) (hN : 1 ≤ N) :
    ∏ i ∈ Finset.Icc 1 (N - 1), (i + 1) = N.factorial := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, Finset.prod_Icc_succ_top (by omega), ih, show m - 1 + 1 + 1 = m + 1 by omega,
      Nat.factorial_succ, mul_comm]

/-- Second Concluding Remark denominator comparison, non-strict form (`main.tex:1442–1446`): for
all `D ≥ 1`, `N : ℕ`, and `d_i ≤ D_i`,
`∏_{i=1}^{N-1} (d_i + i D D_i) ≤ D ^ N * N! * ∏_{i=1}^{N-1} D_i`. -/
theorem concluding_remark_exp2_le {D N : ℕ} (hD : 1 ≤ D) {d D_seq : ℕ → ℕ}
    (hd : ∀ i ∈ Finset.Icc 1 (N - 1), d i ≤ D_seq i) :
    ∏ i ∈ Finset.Icc 1 (N - 1), (d i + i * D * D_seq i) ≤
      D ^ N * N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i := by
  cases N with
  | zero =>
    simp
  | succ m =>
    have hN1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hfactor : ∀ i ∈ Finset.Icc 1 m,
        d i + i * D * D_seq i ≤ D * ((i + 1) * D_seq i) := by
      intro i hi
      have hdi : d i ≤ D_seq i := hd i hi
      have hDD : 1 * D_seq i ≤ D * D_seq i := Nat.mul_le_mul_right (D_seq i) hD
      calc d i + i * D * D_seq i ≤ D * D_seq i + i * (D * D_seq i) := by
            rw [one_mul] at hDD
            linarith [show i * D * D_seq i = i * (D * D_seq i) by ring]
        _ = D * ((i + 1) * D_seq i) := by ring
    have hfac := prod_Icc_succ_eq_factorial (m + 1) hN1
    simp only [Nat.add_sub_cancel] at hfac ⊢
    calc ∏ i ∈ Finset.Icc 1 m, (d i + i * D * D_seq i)
        ≤ ∏ i ∈ Finset.Icc 1 m, (D * ((i + 1) * D_seq i)) := Finset.prod_le_prod hfactor
      _ = D ^ m * (∏ i ∈ Finset.Icc 1 m, (i + 1)) * ∏ i ∈ Finset.Icc 1 m, D_seq i := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
            Nat.add_sub_cancel, mul_assoc]
      _ = D ^ m * (m + 1).factorial * ∏ i ∈ Finset.Icc 1 m, D_seq i := by rw [hfac]
      _ ≤ D ^ (m + 1) * (m + 1).factorial * ∏ i ∈ Finset.Icc 1 m, D_seq i :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD (Nat.le_succ m)))

/-- Second Concluding Remark denominator comparison, strict form (`main.tex:1442–1446`): when
`1 ≤ N`, `1 ≤ D_i` and `d_i ≤ D_i` for `1 ≤ i ≤ N - 1`, and either `1 < D` or there exists
`i ∈ [1, N - 1]` with `d_i < D D_i` (in particular, in any tower `D_{i+1} = D_i d_{i+1}` once
`D_{i} > 1` and `N ≥ i + 2`), the conjectured denominator is strictly smaller than
`D ^ N * N! * ∏_{i=1}^{N-1} D_i`. -/
theorem concluding_remark_exp2_lt {D N : ℕ} (hD : 1 ≤ D) (hN : 1 ≤ N) {d D_seq : ℕ → ℕ}
    (hD_pos : ∀ i ∈ Finset.Icc 1 (N - 1), 1 ≤ D_seq i)
    (hd : ∀ i ∈ Finset.Icc 1 (N - 1), d i ≤ D_seq i)
    (hstrict : 1 < D ∨ ∃ i ∈ Finset.Icc 1 (N - 1), d i < D * D_seq i) :
    ∏ i ∈ Finset.Icc 1 (N - 1), (d i + i * D * D_seq i) <
      D ^ N * N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i := by
  have hfactor : ∀ i ∈ Finset.Icc 1 (N - 1),
      d i + i * D * D_seq i ≤ D * ((i + 1) * D_seq i) := by
    intro i hi
    have hdi : d i ≤ D_seq i := hd i hi
    have hDD : D_seq i ≤ D * D_seq i := by simpa using Nat.mul_le_mul_right (D_seq i) hD
    calc d i + i * D * D_seq i ≤ D * D_seq i + i * (D * D_seq i) := by
          linarith [show i * D * D_seq i = i * (D * D_seq i) by ring]
      _ = D * ((i + 1) * D_seq i) := by ring
  have hcard : (Finset.Icc 1 (N - 1)).card = N - 1 := by rw [Nat.card_Icc]; omega
  have hrhs_eq : ∏ i ∈ Finset.Icc 1 (N - 1), (D * ((i + 1) * D_seq i)) =
      D ^ (N - 1) * N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      prod_Icc_succ_eq_factorial N hN, mul_assoc]
  rcases hstrict with hD_gt1 | ⟨i₀, hi₀, hlt₀⟩
  · have hprod_pos : 0 < N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i :=
      Nat.mul_pos (Nat.factorial_pos N) (Finset.one_le_prod hD_pos)
    calc ∏ i ∈ Finset.Icc 1 (N - 1), (d i + i * D * D_seq i)
        ≤ ∏ i ∈ Finset.Icc 1 (N - 1), (D * ((i + 1) * D_seq i)) := Finset.prod_le_prod hfactor
      _ = D ^ (N - 1) * (N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i) := by
          rw [hrhs_eq, mul_assoc]
      _ < D ^ N * (N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i) :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hD_gt1 (by omega)) hprod_pos
      _ = D ^ N * N.factorial * ∏ i ∈ Finset.Icc 1 (N - 1), D_seq i := (mul_assoc _ _ _).symm
  · have hlt_i₀ : d i₀ + i₀ * D * D_seq i₀ < D * ((i₀ + 1) * D_seq i₀) := by
      calc d i₀ + i₀ * D * D_seq i₀ < D * D_seq i₀ + i₀ * (D * D_seq i₀) := by
            linarith [show i₀ * D * D_seq i₀ = i₀ * (D * D_seq i₀) by ring]
        _ = D * ((i₀ + 1) * D_seq i₀) := by ring
    have herase_le :
        ∏ i ∈ (Finset.Icc 1 (N - 1)).erase i₀, (d i + i * D * D_seq i) ≤
          ∏ i ∈ (Finset.Icc 1 (N - 1)).erase i₀, (D * ((i + 1) * D_seq i)) :=
      Finset.prod_le_prod fun i hi ↦ hfactor i (Finset.mem_of_mem_erase hi)
    have herase_pos : 1 ≤ ∏ i ∈ (Finset.Icc 1 (N - 1)).erase i₀, (D * ((i + 1) * D_seq i)) :=
      Finset.one_le_prod fun i hi ↦
        Nat.mul_pos hD (Nat.mul_pos (Nat.succ_pos i) (hD_pos i (Finset.mem_of_mem_erase hi)))
    have hlt_prod : ∏ i ∈ Finset.Icc 1 (N - 1), (d i + i * D * D_seq i) <
        ∏ i ∈ Finset.Icc 1 (N - 1), (D * ((i + 1) * D_seq i)) := by
      rw [← Finset.mul_prod_erase _ _ hi₀,
        ← Finset.mul_prod_erase _ (fun i ↦ D * ((i + 1) * D_seq i)) hi₀]
      exact (Nat.mul_le_mul_left _ herase_le).trans_lt
        (Nat.mul_lt_mul_of_pos_right hlt_i₀ herase_pos)
    exact hlt_prod.trans_le (by
      rw [hrhs_eq]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD (Nat.sub_le N 1))))

/-! ### 4. Gaussian-Integer Algebra & Joint-Hypothesis Non-Vacuity Witnesses (`ℚ(i)`) -/

/-- Every Gaussian integer `x + y i` (`x, y : ℤ`) is integral over `ℤ`. -/
theorem isIntegral_gaussian (x y : ℤ) : IsIntegral ℤ ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hI : IsIntegral ℤ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num),
      by simp [Complex.I_sq]⟩
  exact (isIntegral_intCast (R := ℤ) (B := ℂ) x).add
    ((isIntegral_intCast (R := ℤ) (B := ℂ) y).mul hI)

/-- Every Gaussian integer `x + y i` has house equal to its complex modulus, since its only
algebraic conjugates over `ℚ` lie in `{x + y i, x - y i}`. -/
theorem house_gaussian_eq_norm (x y : ℤ) :
    TauCeti.house ((x : ℂ) + (y : ℂ) * Complex.I) = ‖(x : ℂ) + (y : ℂ) * Complex.I‖ := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  set zbar : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
  have hz_alg : IsAlgebraic ℚ z := ((isIntegral_gaussian x y).tower_top (A := ℚ)).isAlgebraic
  refine le_antisymm ?_ (TauCeti.norm_le_house hz_alg)
  refine (TauCeti.house_le_iff (norm_nonneg z)).2 fun w hw ↦ ?_
  have hw_min : Polynomial.aeval w (minpoly ℚ z) = 0 := (Polynomial.mem_rootSet.mp hw).2
  let P : Polynomial ℚ :=
    (Polynomial.X - Polynomial.C (x : ℚ)) ^ 2 + Polynomial.C ((y : ℚ) ^ 2)
  have hP_z : Polynomial.aeval z P = 0 := by
    simp only [P, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    dsimp only [z]
    calc ((x : ℂ) + (y : ℂ) * Complex.I - (x : ℂ)) ^ 2 + (y : ℂ) ^ 2
        = (y : ℂ) ^ 2 * Complex.I ^ 2 + (y : ℂ) ^ 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  obtain ⟨Q, hPQ⟩ := minpoly.dvd ℚ z hP_z
  have hP_w : Polynomial.aeval w P = 0 := by rw [hPQ, map_mul, hw_min, zero_mul]
  have hfac : (w - z) * (w - zbar) = 0 := by
    have heq : (w - z) * (w - zbar) = Polynomial.aeval w P := by
      simp only [P, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      dsimp only [z, zbar]
      calc (w - ((x : ℂ) + (y : ℂ) * Complex.I)) * (w - ((x : ℂ) - (y : ℂ) * Complex.I))
          = (w - (x : ℂ)) ^ 2 - (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (w - (x : ℂ)) ^ 2 + (y : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [heq, hP_w]
  rcases mul_eq_zero.mp hfac with hwz | hwzbar
  · rw [sub_eq_zero.mp hwz]
  · rw [sub_eq_zero.mp hwzbar, Complex.norm_def, Complex.norm_def]
    simp [z, zbar, Complex.normSq_apply]

/-- The Gaussian field `ℚ(i)` inside `ℂ` has degree `2` over `ℚ`. -/
theorem finrank_adjoin_I_eq_two :
    Module.finrank ℚ (ℚ⟮Complex.I⟯ : IntermediateField ℚ ℂ) = 2 := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C 1
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
  have hP_I : Polynomial.aeval Complex.I P = 0 := by simp [P, Complex.I_sq]
  have hI_Q : IsIntegral ℚ Complex.I := ⟨P, hP_monic, hP_I⟩
  rw [IntermediateField.adjoin.finrank hI_Q]
  have hle2 : (minpoly ℚ Complex.I).natDegree ≤ 2 := by
    have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ Complex.I hP_I) hP_monic.ne_zero
    dsimp only [P] at h
    rwa [Polynomial.natDegree_X_pow_add_C] at h
  by_contra! hne2
  obtain ⟨c1, c0, hp_eq⟩ :=
    Polynomial.exists_eq_X_add_C_of_natDegree_le_one (p := minpoly ℚ Complex.I) (by omega)
  have haev := minpoly.aeval ℚ Complex.I
  rw [hp_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C] at haev
  have him : (c1 : ℝ) = 0 := by simpa using congrArg Complex.im haev
  have hre : (c0 : ℝ) = 0 := by simpa using congrArg Complex.re haev
  have hc1 : c1 = 0 := by exact_mod_cast him
  have hc0 : c0 = 0 := by exact_mod_cast hre
  refine minpoly.ne_zero hI_Q ?_
  rw [hp_eq, hc1, hc0]
  simp

private lemma gaussian_mem_adjoin_I (x y : ℤ) :
    ((x : ℂ) + (y : ℂ) * Complex.I) ∈ (ℚ⟮Complex.I⟯ : IntermediateField ℚ ℂ) :=
  (ℚ⟮Complex.I⟯).add_mem ((ℚ⟮Complex.I⟯).intCast_mem x)
    ((ℚ⟮Complex.I⟯).mul_mem ((ℚ⟮Complex.I⟯).intCast_mem y) (mem_adjoin_simple_self ℚ Complex.I))

private lemma four_pow_gt_sq_mr {n : ℕ} (hn : 1 ≤ n) : n ^ 2 < 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm := ih (Nat.succ_pos m)
      have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      calc (m + 2) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
        _ < 4 ^ (m + 1) + 3 * 4 ^ (m + 1) := by nlinarith
        _ = 4 ^ (m + 2) := by ring

private lemma norm_gaussian_sqrt_five {u v : ℤ} (huv : u ^ 2 + v ^ 2 = 5) (s : ℕ) :
    ‖(((s : ℤ) * u : ℤ) : ℂ) + (((s : ℤ) * v : ℤ) : ℂ) * Complex.I‖ =
      (s : ℝ) * Real.sqrt 5 := by
  have huvR : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = 5 := by exact_mod_cast huv
  have hfac : (((s : ℤ) * u : ℤ) : ℂ) + (((s : ℤ) * v : ℤ) : ℂ) * Complex.I =
      (s : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) := by push_cast; ring
  rw [hfac, norm_mul, Complex.norm_natCast]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  congr 1
  linarith [sq (u : ℝ), sq (v : ℝ)]

/-- **Joint-hypothesis non-vacuity and transcendence witness for Theorem 1**:
for either sign `e ∈ {-1, 1}`, there exist concrete positive integers `b_n` and non-rational
quadratic algebraic integers `α_n ∈ ℤ[i]` generating `ℚ(i)` (`seqAbsDeg α n = 2` for all `n ≥ 1`)
that simultaneously satisfy all hypotheses of `thm_main1` for every `D ≥ 1` (with `ε = 1` and
`a = 1/2`), and whose infinite product `∏_{n=1}^∞ (1 + b_n / α_n)` is transcendental over `ℚ(i)`.
-/
theorem nonvacuous_thm_main1 (e : ℝ) (he : e = -1 ∨ e = 1) :
    ∃ (b : ℕ → ℕ) (α : ℕ → ℂ),
      (∀ n : ℕ, 1 ≤ n → 1 ≤ b n) ∧
      (∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n)) ∧
      (∀ n : ℕ, 1 ≤ n → α n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → α n ≠ -(b n : ℂ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        TauCeti.house (α n) * (b n : ℝ) ≤
          ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖) ∧
      (∀ n : ℕ, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e) ∧
      (∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e) ∧
      (∀ n : ℕ, 1 ≤ n → seqAbsDeg α n = 2) ∧
      IntermediateField.adjoin ℚ (α '' Set.Ici 1) = ℚ⟮Complex.I⟯ ∧
      (∀ D : ℕ, 1 ≤ D → ¬ ∃ L : ℝ, Filter.Tendsto
        (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
          ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
        Filter.atTop (𝓝 L)) ∧
      ¬ IsIntegral ℚ⟮Complex.I⟯ (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) := by
  let sgn : ℤ := if e = 1 then 1 else -1
  have hsgn_e : (sgn : ℝ) = e := by
    rcases he with rfl | rfl
    · norm_num [sgn]
    · norm_num [sgn]
  have hsgn_sq : sgn ^ 2 = 1 := by
    rcases he with rfl | rfl
    · norm_num [sgn]
    · norm_num [sgn]
  let S₁ : ℕ → ℕ := fun n ↦ 2 ^ ((8 * n) ^ n)
  let b : ℕ → ℕ := fun _ ↦ 1
  let α : ℕ → ℂ := fun n ↦
    (((S₁ n : ℤ) * (2 * sgn) : ℤ) : ℂ) + (((S₁ n : ℤ) * sgn : ℤ) : ℂ) * Complex.I
  have hS₁_pos (n : ℕ) : 1 ≤ S₁ n := Nat.one_le_pow _ _ zero_lt_two
  have huv : (2 * sgn) ^ 2 + sgn ^ 2 = 5 := by linear_combination 5 * hsgn_sq
  have hnorm (n : ℕ) : ‖α n‖ = (S₁ n : ℝ) * Real.sqrt 5 := norm_gaussian_sqrt_five huv (S₁ n)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnorm_gt1 (n : ℕ) : 1 < ‖α n‖ := by
    rw [hnorm]
    have h1 : (1 : ℝ) ≤ S₁ n := by exact_mod_cast hS₁_pos n
    nlinarith
  have hb1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n := fun _ _ ↦ le_rfl
  have hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n) := fun n _ ↦ isIntegral_gaussian _ _
  have him_ne (n : ℕ) : (α n).im ≠ 0 := by
    have him_eq : (α n).im = (S₁ n : ℝ) * e := by
      simp [α, hsgn_e]
    rw [him_eq]
    have hS : (0 : ℝ) < S₁ n := by exact_mod_cast hS₁_pos n
    rcases he with rfl | rfl
    · linarith
    · linarith
  have hα_ne : ∀ n : ℕ, 1 ≤ n → α n ≠ 0 := fun n _ h0 ↦
    him_ne n (by rw [h0, Complex.zero_im])
  have hne_neg : ∀ n : ℕ, 1 ≤ n → α n ≠ -(b n : ℂ) := fun n _ h0 ↦
    him_ne n (by rw [h0]; simp [b])
  have hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤
        ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ)) := by
    intro n _
    rw [house_gaussian_eq_norm, show (b n : ℝ) = 1 from Nat.cast_one, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_rpow one_le_two
        (Real.rpow_nonneg (Real.logb_nonneg one_lt_two (hnorm_gt1 n).le) _))
  have hmono : ∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ ‖α (n + 1)‖ := by
    intro n hn
    rw [hnorm, hnorm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg 5)
    have hpow : (8 * n) ^ n ≤ (8 * (n + 1)) ^ (n + 1) :=
      (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    exact_mod_cast Nat.pow_le_pow_right zero_lt_two hpow
  have hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖ := by
    refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
    rw [hnorm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have h1 : (n : ℝ) ^ 2 < (4 : ℝ) ^ n := by exact_mod_cast four_pow_gt_sq_mr hn
    have h2 : 2 * n ≤ (8 * n) ^ n := by
      have h8 : 8 ^ n ≤ (8 * n) ^ n := Nat.pow_le_pow_left (by omega) n
      have h2n : 2 * n ≤ 4 ^ n := by
        calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
          _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right zero_lt_two (by omega)
          _ = 4 ^ n := by rw [pow_mul]; rfl
      exact h2n.trans ((Nat.pow_le_pow_left (by omega) n).trans h8)
    calc (n : ℝ) ^ 2 < (4 : ℝ) ^ n := h1
      _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ (S₁ n : ℝ) := by dsimp [S₁]; push_cast; exact pow_le_pow_right₀ one_le_two h2
      _ ≤ (S₁ n : ℝ) * Real.sqrt 5 := le_mul_of_one_le_right (by positivity) (by linarith)
  have hre_pos : ∀ n : ℕ, 1 ≤ n → 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e := by
    intro n _
    have hre_eq : (α n / (b n : ℂ)).re = 2 * (S₁ n : ℝ) * e := by
      simp [α, b, hsgn_e]
      ring
    rw [hre_eq]
    have hS : (1 : ℝ) ≤ S₁ n := by exact_mod_cast hS₁_pos n
    rcases he with rfl | rfl
    · nlinarith
    · nlinarith
  have hre : ∀ n : ℕ, 1 ≤ n → 0 ≤ ((α n / (b n : ℂ)).re + 1 / 2) * e :=
    fun n hn ↦ (hre_pos n hn).le
  have hre_io : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ 0 < ((α n / (b n : ℂ)).re + 1 / 2) * e :=
    fun M ↦ ⟨max M 1, le_max_left _ _, le_max_right _ _, hre_pos _ (le_max_right _ _)⟩
  have hI_mem_1 : Complex.I ∈ seqTower α 1 := by
    have hα1 : α 1 ∈ seqTower α 1 := mem_seqTower le_rfl le_rfl
    have hc_ne : (((S₁ 1 : ℤ) * sgn : ℤ) : ℂ) ≠ 0 := by
      have hS : (S₁ 1 : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (hS₁_pos 1))
      have hs : sgn ≠ 0 := by
        rcases he with rfl | rfl
        · norm_num [sgn]
        · norm_num [sgn]
      exact Int.cast_ne_zero.mpr (mul_ne_zero hS hs)
    have hI_eq : Complex.I =
        (α 1 - (((S₁ 1 : ℤ) * (2 * sgn) : ℤ) : ℂ)) / (((S₁ 1 : ℤ) * sgn : ℤ) : ℂ) := by
      dsimp only [α]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc_ne]
    rw [hI_eq]
    exact (seqTower α 1).div_mem
      ((seqTower α 1).sub_mem hα1 ((seqTower α 1).intCast_mem _))
      ((seqTower α 1).intCast_mem _)
  have htower_eq (n : ℕ) (hn : 1 ≤ n) : seqTower α n = ℚ⟮Complex.I⟯ := by
    refine le_antisymm ?_ (adjoin_simple_le_iff.mpr (seqTower_mono α hn hI_mem_1))
    rw [seqTower_def, adjoin_le_iff]
    rintro _ ⟨i, -, rfl⟩
    exact gaussian_mem_adjoin_I _ _
  have hadjoin_eq : IntermediateField.adjoin ℚ (α '' Set.Ici 1) = ℚ⟮Complex.I⟯ := by
    rw [← iSup_seqTower_eq_adjoin]
    refine le_antisymm (iSup_le fun n ↦ ?_)
      ((adjoin_simple_le_iff.mpr hI_mem_1).trans (le_iSup (seqTower α) 1))
    rw [seqTower_def, adjoin_le_iff]
    rintro _ ⟨i, -, rfl⟩
    exact gaussian_mem_adjoin_I _ _
  have hα_alg : ∀ n : ℕ, 1 ≤ n → IsAlgebraic ℚ (α n) := fun n hn ↦
    ((hα_int n hn).tower_top (A := ℚ)).isAlgebraic
  have habs_two : ∀ n : ℕ, 1 ≤ n → seqAbsDeg α n = 2 := by
    intro n hn
    rw [← finrank_seqTower_eq_seqAbsDeg hα_alg n, htower_eq n hn, finrank_adjoin_I_eq_two]
  have hdiv : ∀ D : ℕ, 1 ≤ D → ¬ ∃ L : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      Filter.atTop (𝓝 L) := by
    intro D hD ⟨L, hL⟩
    have hatTop : Filter.Tendsto
        (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
          ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
        Filter.atTop Filter.atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      refine eventually_atTop.mpr ⟨max D 2, fun n hn ↦ ?_⟩
      have hnD : D ≤ n := (le_max_left _ _).trans hn
      have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
      set E_n : ℕ := D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i)
      have hEn_pos : 1 ≤ E_n := Nat.mul_pos (Nat.one_le_pow n D hD)
        (Finset.one_le_prod fun i _ ↦
          le_trans (one_le_seqAbsDeg hα_alg i) (Nat.le_add_right _ _))
      have hEn_le : E_n ≤ (4 * n) ^ n := by
        have hfac_le : ∀ i ∈ Finset.Icc 1 (n - 1), seqAbsDeg α i + seqRelDeg α i ≤ 4 := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hrel_le := seqRelDeg_le_seqAbsDeg hα_alg hi1
          rw [habs_two i hi1] at hrel_le ⊢
          omega
        calc E_n ≤ D ^ n * ∏ _i ∈ Finset.Icc 1 (n - 1), 4 :=
              Nat.mul_le_mul_left _ (Finset.prod_le_prod hfac_le)
          _ = D ^ n * 4 ^ (n - 1) := by
              rw [Finset.prod_const, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega]
          _ ≤ n ^ n * 4 ^ n :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hnD n)
                (Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1))
          _ = (4 * n) ^ n := by rw [mul_pow, mul_comm]
      have hratio : n * E_n ≤ (8 * n) ^ n := by
        have h2n : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        calc n * E_n ≤ 2 ^ n * (4 * n) ^ n := Nat.mul_le_mul h2n hEn_le
          _ = (8 * n) ^ n := by rw [← mul_pow]; ring
      have hexp_ge : (n : ℝ) ≤ ((8 * n) ^ n : ℕ) / (E_n : ℝ) := by
        have hER : (0 : ℝ) < E_n := by exact_mod_cast hEn_pos
        rw [le_div_iff₀ hER]
        exact_mod_cast hratio
      have hS_le : (2 : ℝ) ^ ((8 * n) ^ n) ≤ ‖α n‖ := by
        rw [hnorm]
        dsimp only [S₁]
        push_cast
        exact le_mul_of_one_le_right (by positivity) (by linarith)
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
        _ ≤ (2 : ℝ) ^ (((8 * n) ^ n : ℕ) / (E_n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
        _ = ((2 : ℝ) ^ ((8 * n) ^ n)) ^ (1 / (E_n : ℝ)) := by
            rw [← Real.rpow_natCast 2 ((8 * n) ^ n), ← Real.rpow_mul zero_le_two, mul_one_div]
        _ ≤ ‖α n‖ ^ (1 / (E_n : ℝ)) := Real.rpow_le_rpow (by positivity) hS_le (by positivity)
    exact not_tendsto_nhds_of_tendsto_atTop hatTop L hL
  have htrans : ¬ IsIntegral ℚ⟮Complex.I⟯ (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) := by
    rw [← hadjoin_eq]
    obtain ⟨n₀, -, hgrow_fn⟩ := hgrow
    exact thm_main1_transcendental zero_lt_one (by norm_num) (by norm_num) he hb1 hα_int hα_ne
      (fun _ ↦ hne_neg) hhouse hmono (eventually_atTop.mpr ⟨n₀, hgrow_fn⟩) hre
      (Filter.frequently_atTop.mpr fun M ↦
        ⟨max M 1, le_max_left _ _, hre_pos _ (le_max_right _ _)⟩)
      hdiv
  refine ⟨b, α, hb1, hα_int, hα_ne, hne_neg, hhouse, hmono, hgrow, hre, hre_io, habs_two,
    hadjoin_eq, hdiv, htrans⟩

/-! ### 5. Unified Gaussian-Integer Array Generator & Non-Vacuity Witnesses for Theorem 2 -/

private def diagWitnessScale (k : ℕ) : ℕ :=
  2 ^ ((8 * k) ^ k * k.factorial)

private lemma diagWitnessScale_pos (k : ℕ) : 1 ≤ diagWitnessScale k :=
  Nat.one_le_pow _ _ zero_lt_two

private lemma diagWitnessScale_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    diagWitnessScale k₁ ≤ diagWitnessScale k₂ := by
  dsimp only [diagWitnessScale]
  refine Nat.pow_le_pow_right zero_lt_two (Nat.mul_le_mul ?_ (Nat.factorial_le hk))
  by_cases hk₁0 : k₁ = 0
  · subst hk₁0
    by_cases hk₂0 : k₂ = 0
    · subst hk₂0; simp
    · simp only [pow_zero]; exact Nat.one_le_pow k₂ (8 * k₂) (by omega)
  · exact (Nat.pow_le_pow_left (by omega) k₁).trans (Nat.pow_le_pow_right (by omega) hk)

private lemma pow9_le_eight_pow {k : ℕ} (hk : 16 ≤ k) :
    2600 * (k : ℝ) ^ 9 ≤ (8 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep1 : ((m + 1 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * (m : ℝ) := by push_cast; linarith
    have hstep9 : ((m + 1 : ℕ) : ℝ) ^ 9 ≤ 8 * (m : ℝ) ^ 9 := by
      calc ((m + 1 : ℕ) : ℝ) ^ 9
          ≤ ((17 / 16 : ℝ) * (m : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hstep1 9
        _ = (17 / 16 : ℝ) ^ 9 * (m : ℝ) ^ 9 := mul_pow _ _ 9
        _ ≤ 8 * (m : ℝ) ^ 9 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 2600 * ((m + 1 : ℕ) : ℝ) ^ 9
        ≤ 2600 * (8 * (m : ℝ) ^ 9) := mul_le_mul_of_nonneg_left hstep9 (by norm_num)
      _ = 8 * (2600 * (m : ℝ) ^ 9) := by ring
      _ ≤ 8 * (8 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (8 : ℝ) ^ (m + 1) := (pow_succ' 8 m).symm

private lemma gaussian_diag_common {u v : ℤ} (huv : u ^ 2 + v ^ 2 = 5) (hv : v ≠ 0) :
    let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
    let α : ℕ → ℕ → ℂ := fun n m ↦
      (((diagWitnessScale (n + m) : ℤ) * u : ℤ) : ℂ) +
        (((diagWitnessScale (n + m) : ℤ) * v : ℤ) : ℂ) * Complex.I
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2) ∧
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} = ℚ⟮Complex.I⟯ ∧
      (PhaseCondition α b → ¬ IsIntegral ℚ⟮Complex.I⟯ (doubleProd α b)) := by
  intro b α
  have hnorm (n m : ℕ) : ‖α n m‖ = (diagWitnessScale (n + m) : ℝ) * Real.sqrt 5 :=
    norm_gaussian_sqrt_five huv (diagWitnessScale (n + m))
  have hsq5_gt2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_lt4 : Real.sqrt 5 < 4 := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb1 : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m := fun _ _ _ _ ↦ le_rfl
  have hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m) :=
    fun _ _ _ _ ↦ isIntegral_gaussian _ _
  have hnorm_gt1 (n m : ℕ) : 1 < ‖α n m‖ := by
    rw [hnorm]
    have h1 : (1 : ℝ) ≤ diagWitnessScale (n + m) := by exact_mod_cast diagWitnessScale_pos (n + m)
    nlinarith
  have hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0 := fun n m _ _ h0 ↦ by
    have h := hnorm_gt1 n m
    rw [h0, norm_zero] at h
    linarith
  have hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖ := fun n _ ↦ by
    rw [hnorm, hnorm]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast diagWitnessScale_mono (by omega : n + 1 ≤ n + 1 + 1)) (Real.sqrt_nonneg 5)
  have hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖ := by
    refine ⟨1, le_rfl, fun n hn ↦ ?_⟩
    rw [hnorm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have h1 : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by exact_mod_cast (four_pow_gt_sq_mr hn).le
    have h2 : 2 * n ≤ (8 * (n + 1)) ^ (n + 1) * (n + 1).factorial := by
      have h2n : 2 * n ≤ 4 ^ (n + 1) := by
        calc 2 * n ≤ 2 * 2 ^ (n + 1) :=
              Nat.mul_le_mul_left 2 (le_trans (Nat.le_succ n) Nat.lt_two_pow_self.le)
          _ = 2 ^ (n + 2) := (pow_succ' 2 (n + 1)).symm
          _ ≤ 2 ^ (2 * (n + 1)) := Nat.pow_le_pow_right zero_lt_two (by omega)
          _ = 4 ^ (n + 1) := by rw [pow_mul]; rfl
      have h4_8 : 4 ^ (n + 1) ≤ (8 * (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left (by omega) (n + 1)
      exact h2n.trans (h4_8.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)))
    calc (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := h1
      _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ (diagWitnessScale (n + 1) : ℝ) := by
          dsimp [diagWitnessScale]; push_cast; exact pow_le_pow_right₀ one_le_two h2
      _ ≤ (diagWitnessScale (n + 1) : ℝ) * Real.sqrt 5 :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  have hsum_diag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨16, by omega, fun n hn ↦ ?_⟩
    set k : ℕ := n + 1
    have hk_ge : 16 ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    have hE_ge_8 : 8 ^ k ≤ (8 * k) ^ k * k.factorial := by
      have h8 : 8 ^ k ≤ (8 * k) ^ k := Nat.pow_le_pow_left (by omega) k
      exact h8.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
    have hE_le_2 : (8 * k) ^ k * k.factorial ≤ 2 ^ (5 * k ^ 2) := by
      have hfac : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      have hk_sq : k ^ 2 ≤ 2 ^ (2 * k) := by
        have h4 : k ^ 2 ≤ 4 ^ k := (four_pow_gt_sq_mr (by omega)).le
        rwa [show 4 ^ k = (2 ^ 2) ^ k by rfl, ← pow_mul] at h4
      have h3k : (3 + 2 * k) * k ≤ 5 * k ^ 2 := by
        have h3le : 3 ≤ 3 * k := by omega
        calc (3 + 2 * k) * k ≤ (3 * k + 2 * k) * k := Nat.mul_le_mul_right k (by omega)
          _ = 5 * k ^ 2 := by ring
      calc (8 * k) ^ k * k.factorial ≤ (8 * k) ^ k * k ^ k := Nat.mul_le_mul_left _ hfac
        _ = (8 * k ^ 2) ^ k := by rw [← mul_pow]; ring
        _ ≤ (2 ^ 3 * 2 ^ (2 * k)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hk_sq) k
        _ = 2 ^ ((3 + 2 * k) * k) := by rw [← pow_add, ← pow_mul]
        _ ≤ 2 ^ (5 * k ^ 2) := Nat.pow_le_pow_right zero_lt_two h3k
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h
      linarith
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hnorm_n1 : ‖α n 1‖ = ((2 ^ ((8 * k) ^ k * k.factorial) : ℕ) : ℝ) * Real.sqrt 5 :=
      hnorm n 1
    generalize (8 * k) ^ k * k.factorial = E at hE_ge_8 hE_le_2 hnorm_n1
    have hlogα_ge : (8 : ℝ) ^ k / 2 ≤ Real.log ‖α n 1‖ := by
      rw [hnorm_n1]
      have hE_R : (8 : ℝ) ^ k ≤ (E : ℝ) := by exact_mod_cast hE_ge_8
      have hpos1 : (0 : ℝ) < ((2 ^ E : ℕ) : ℝ) := by positivity
      rw [Real.log_mul hpos1.ne' (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      have hlog_sq5 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (by linarith)
      have hmul : (8 : ℝ) ^ k * (1 / 2) ≤ (E : ℝ) * Real.log 2 :=
        mul_le_mul hE_R hlog2_ge (by norm_num) (Nat.cast_nonneg E)
      linarith
    have h8k_ge : (64 : ℝ) ≤ (8 : ℝ) ^ k := by
      have : 8 ^ 2 ≤ 8 ^ k := Nat.pow_le_pow_right (by omega) hk2
      exact_mod_cast this
    have hllog_gt1 : 1 < Real.log (Real.log ‖α n 1‖) := by
      have hexp1 : Real.exp 1 < Real.log ‖α n 1‖ := by
        have h1_log4 : 1 ≤ Real.log 4 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith
        have hle4 : Real.exp 1 ≤ 4 :=
          (Real.exp_le_exp.mpr h1_log4).trans_eq (Real.exp_log (by norm_num))
        linarith
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1
    have hllog_le : Real.log (Real.log ‖α n 1‖) ≤ 6 * (k : ℝ) ^ 2 := by
      have hlogα_le : Real.log ‖α n 1‖ ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
        rw [hnorm_n1]
        have hpos1 : (0 : ℝ) < ((2 ^ E : ℕ) : ℝ) := by positivity
        rw [Real.log_mul hpos1.ne' (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        have hER : (E : ℝ) ≤ (2 : ℝ) ^ (5 * k ^ 2) := by exact_mod_cast hE_le_2
        have hlog5 : Real.log (Real.sqrt 5) ≤ 3 :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have h2_exp : (2 : ℝ) ^ (5 * k ^ 2) ≤ Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ (5 * k ^ 2) ≤ (Real.exp 1) ^ (5 * k ^ 2) :=
                pow_le_pow_left₀ zero_le_two h2e _
            _ = Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have hexp_step : Real.exp ((5 * k ^ 2 : ℕ) : ℝ) + 3 ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have hk_sq4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ zero_le_two hkR 2)
          have h5cast : ((5 * k ^ 2 : ℕ) : ℝ) = 5 * (k : ℝ) ^ 2 := by push_cast; ring
          have hdiff : 1 ≤ 6 * (k : ℝ) ^ 2 - ((5 * k ^ 2 : ℕ) : ℝ) := by
            rw [h5cast]; linarith
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he_ge : 2 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ) ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
            calc 2 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ)
                ≤ Real.exp 1 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
              _ = Real.exp (1 + ((5 * k ^ 2 : ℕ) : ℝ)) := (Real.exp_add _ _).symm
              _ ≤ Real.exp (6 * (k : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
          have he_gt3 : (3 : ℝ) ≤ Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by
            have h1 : (3 : ℝ) ≤ ((5 * k ^ 2 : ℕ) : ℝ) := by rw [h5cast]; linarith
            linarith [Real.add_one_le_exp ((5 * k ^ 2 : ℕ) : ℝ)]
          linarith
        have hElog_le : (E : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (5 * k ^ 2) :=
          (mul_le_of_le_one_right (Nat.cast_nonneg E) hlog2_le).trans hER
        linarith
      calc Real.log (Real.log ‖α n 1‖)
          ≤ Real.log (Real.exp (6 * (k : ℝ) ^ 2)) := Real.log_le_log (by linarith) hlogα_le
        _ = 6 * (k : ℝ) ^ 2 := Real.log_exp _
    have hpow9_le : 2600 * (k : ℝ) ^ 9 ≤ (8 : ℝ) ^ k := pow9_le_eight_pow hk_ge
    have hn_le_rpow : (n : ℝ) ≤
        ‖α n 1‖ ^ (1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : Real.log (n : ℝ) ≤ (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hn_pos
        have hk_eq : (k : ℝ) = (n : ℝ) + 1 := by dsimp [k]; push_cast; rfl
        linarith
      have hpow4 : (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) ≤ 1296 * (k : ℝ) ^ 8 := by
        rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
        calc (Real.log (Real.log ‖α n 1‖)) ^ 4 ≤ (6 * (k : ℝ) ^ 2) ^ 4 :=
              pow_le_pow_left₀ (by linarith) hllog_le 4
          _ = 1296 * (k : ℝ) ^ 8 := by ring
      have hmul_le : Real.log (n : ℝ) * (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) ≤
          Real.log ‖α n 1‖ := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc Real.log (n : ℝ) * (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))
            ≤ (k : ℝ) * (1296 * (k : ℝ) ^ 8) :=
              mul_le_mul hlogn hpow4 (by positivity) (Nat.cast_nonneg k)
          _ = 1296 * (k : ℝ) ^ 9 := by ring
          _ ≤ (8 : ℝ) ^ k / 2 := by linarith
          _ ≤ Real.log ‖α n 1‖ := hlogα_ge
      have hdiv_le : Real.log (n : ℝ) ≤
          Real.log ‖α n 1‖ / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hllog_gt1) _)).mpr hmul_le
      have hα_pos : 0 < ‖α n 1‖ := zero_lt_one.trans (hnorm_gt1 n 1)
      rw [← Real.exp_log hn_pos, Real.rpow_def_of_pos hα_pos, mul_one_div]
      exact Real.exp_le_exp.mpr hdiv_le
    have hsum_eq : (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) =
        (n : ℝ) * ‖α n 1‖ ^ (-1 : ℝ) := by
      have hterm : ∀ j ∈ Finset.Icc 1 n,
          ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖ = ‖α n 1‖ ^ (-1 : ℝ) := by
        intro j hj
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        have hidx : n - j + 1 + j = n + 1 := by omega
        rw [norm_div, Complex.norm_natCast, show (b (n - j + 1) j : ℝ) = 1 from Nat.cast_one,
          hnorm, hidx, ← hnorm n 1, one_div, Real.rpow_neg_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    rw [hsum_eq, add_comm (-1 : ℝ), Real.rpow_add (zero_lt_one.trans (hnorm_gt1 n 1))]
    exact mul_le_mul_of_nonneg_right hn_le_rpow (by positivity)
  have hprod_house : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨1, le_rfl, fun n _ ↦ ?_⟩
    have hterm : ∀ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j) = ‖α n 1‖ := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      have hidx : n - j + 1 + j = n + 1 := by omega
      rw [house_gaussian_eq_norm, hnorm, hidx, ← hnorm n 1]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (hnorm_gt1 n 1).le ?_
    have hnn : 0 ≤ 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) := by
      rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
      exact one_div_nonneg.mpr (Even.pow_nonneg (by decide) _)
    linarith
  have hI_mem_1 : Complex.I ∈ diagTower α 1 := by
    have hα11 : α 1 1 ∈ diagTower α 1 := mem_diagTower le_rfl le_rfl (by omega)
    have hc_ne : (((diagWitnessScale (1 + 1) : ℤ) * v : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero
        (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (diagWitnessScale_pos 2))) hv)
    have hI_eq : Complex.I =
        (α 1 1 - (((diagWitnessScale (1 + 1) : ℤ) * u : ℤ) : ℂ)) /
          (((diagWitnessScale (1 + 1) : ℤ) * v : ℤ) : ℂ) := by
      dsimp only [α]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc_ne]
    rw [hI_eq]
    exact (diagTower α 1).div_mem
      ((diagTower α 1).sub_mem hα11 ((diagTower α 1).intCast_mem _))
      ((diagTower α 1).intCast_mem _)
  have htower_eq (n : ℕ) (hn : 1 ≤ n) : diagTower α n = ℚ⟮Complex.I⟯ := by
    refine le_antisymm ?_ (adjoin_simple_le_iff.mpr (diagTower_mono α hn hI_mem_1))
    rw [diagTower_def, adjoin_le_iff]
    rintro _ ⟨i, j, -, -, -, rfl⟩
    exact gaussian_mem_adjoin_I _ _
  have hadjoin_eq :
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} = ℚ⟮Complex.I⟯ := by
    rw [← iSup_diagTower_eq_adjoin]
    refine le_antisymm (iSup_le fun n ↦ ?_)
      ((adjoin_simple_le_iff.mpr hI_mem_1).trans (le_iSup (diagTower α) 1))
    rw [diagTower_def, adjoin_le_iff]
    rintro _ ⟨i, j, -, -, -, rfl⟩
    exact gaussian_mem_adjoin_I _ _
  have habs_two : ∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2 := by
    intro n hn
    rw [diagAbsDeg_def, htower_eq n hn, finrank_adjoin_I_eq_two]
  have hlimsup : ∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤ := by
    intro D hD
    refine (EReal.tendsto_coe_atTop.comp ?_).limsup_eq
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine eventually_atTop.mpr ⟨max D 1, fun N hN ↦ ?_⟩
    have hND : D ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    set W_N : ℕ := D ^ N * N.factorial * 2 ^ (N - 1)
    have hprod_eq : (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ)) = (2 : ℝ) ^ (N - 1) := by
      have hterm : ∀ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ) = 2 := fun n hn ↦ by
        exact_mod_cast habs_two n (Finset.mem_Icc.mp hn).1
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc,
        show N - 1 + 1 - 1 = N - 1 by omega]
    have hW_cast : (D : ℝ) ^ N * (N.factorial : ℝ) *
        (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ)) = (W_N : ℝ) := by
      rw [hprod_eq]; dsimp [W_N]; push_cast; rfl
    dsimp only
    rw [hW_cast]
    have hW_pos : 1 ≤ W_N := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow N D hD) (Nat.factorial_pos N))
      (Nat.one_le_pow _ _ zero_lt_two)
    have hW_le : W_N ≤ (2 * N) ^ N * (N + 1).factorial := by
      calc D ^ N * N.factorial * 2 ^ (N - 1)
          ≤ N ^ N * (N + 1).factorial * 2 ^ N :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.pow_le_pow_left hND N) (Nat.factorial_le (Nat.le_succ N)))
              (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1))
        _ = (2 * N) ^ N * (N + 1).factorial := by rw [mul_pow]; ring
    have hratio : N * W_N ≤ (8 * (N + 1)) ^ (N + 1) * (N + 1).factorial := by
      have hN4 : N ≤ 4 ^ N := (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4) N)).le
      calc N * W_N ≤ 4 ^ N * ((2 * N) ^ N * (N + 1).factorial) := Nat.mul_le_mul hN4 hW_le
        _ = (8 * N) ^ N * (N + 1).factorial := by
            rw [← mul_assoc, ← mul_pow, show 4 * (2 * N) = 8 * N by ring]
        _ ≤ (8 * (N + 1)) ^ (N + 1) * (N + 1).factorial :=
            Nat.mul_le_mul_right _
              ((Nat.pow_le_pow_left (by omega) N).trans
                (Nat.pow_le_pow_right (by omega) (Nat.le_succ N)))
    have hexp_ge : (N : ℝ) ≤
        (((8 * (N + 1)) ^ (N + 1) * (N + 1).factorial : ℕ) : ℝ) / (W_N : ℝ) := by
      have hWR : (0 : ℝ) < W_N := by exact_mod_cast hW_pos
      rw [le_div_iff₀ hWR]
      exact_mod_cast hratio
    have hS_le : (2 : ℝ) ^ ((8 * (N + 1)) ^ (N + 1) * (N + 1).factorial) ≤ ‖α N 1‖ := by
      rw [hnorm]; dsimp only [diagWitnessScale]; push_cast
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ ((((8 * (N + 1)) ^ (N + 1) * (N + 1).factorial : ℕ) : ℝ) / (W_N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
      _ = ((2 : ℝ) ^ ((8 * (N + 1)) ^ (N + 1) * (N + 1).factorial)) ^ (1 / (W_N : ℝ)) := by
          rw [← Real.rpow_natCast 2 ((8 * (N + 1)) ^ (N + 1) * (N + 1).factorial),
            ← Real.rpow_mul zero_le_two, mul_one_div]
      _ ≤ ‖α N 1‖ ^ (1 / (W_N : ℝ)) := Real.rpow_le_rpow (by positivity) hS_le (by positivity)
  have htrans : PhaseCondition α b → ¬ IsIntegral ℚ⟮Complex.I⟯ (doubleProd α b) := fun hph ↦ by
    rw [← hadjoin_eq]
    obtain ⟨n₁, -, hg₁⟩ := hgrow
    obtain ⟨n₂, -, hg₂⟩ := hsum_diag
    obtain ⟨n₃, -, hg₃⟩ := hprod_house
    exact thm_main2_transcendental zero_lt_one hb1 hα_int hα_ne hmono
      (eventually_atTop.mpr ⟨n₁, hg₁⟩) (eventually_atTop.mpr ⟨n₂, hg₂⟩)
      (eventually_atTop.mpr ⟨n₃, hg₃⟩) hph hlimsup
  exact ⟨hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, habs_two, hadjoin_eq, htrans⟩

/-- **Joint-hypothesis non-vacuity and transcendence witness for Theorem 2
and Remark Bullet 2 (`main.tex:184`)**: concrete Gaussian integers `α_{n,m} = S_{n+m} (2 + i)` and
`b_{n,m} = 1` generate `ℚ(i)` (`diagAbsDeg α n = 2` for all `n ≥ 1`), satisfy both the quadrant
condition `Re(α_{n,m}) ≥ 0, Im(α_{n,m}) ≥ 0` of Theorem 2 and the cone condition
`|Im(α_{n,m})| ≤ Re(α_{n,m})` of Remark Bullet 2 together with all standing hypotheses for every
`D ≥ 1`, and yield a `doubleProd α b` transcendental over `ℚ(i)`. -/
theorem nonvacuous_thm_main2 :
    ∃ (b : ℕ → ℕ → ℕ) (α : ℕ → ℕ → ℂ),
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re ∧ 0 ≤ (1 : ℝ) * (α n m).im) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).im| ≤ (α n m).re) ∧
      (∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2) ∧
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} = ℚ⟮Complex.I⟯ ∧
      ¬ IsIntegral ℚ⟮Complex.I⟯ (doubleProd α b) := by
  have huv : (2 : ℤ) ^ 2 + (1 : ℤ) ^ 2 = 5 := by decide
  obtain ⟨hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, habs_two, hadjoin_eq,
    htrans⟩ := gaussian_diag_common huv one_ne_zero
  let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let α : ℕ → ℕ → ℂ := fun n m ↦
    (((diagWitnessScale (n + m) : ℤ) * 2 : ℤ) : ℂ) +
      (((diagWitnessScale (n + m) : ℤ) * 1 : ℤ) : ℂ) * Complex.I
  have hquad : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 0 ≤ (α n m).re ∧ 0 ≤ (1 : ℝ) * (α n m).im := by
    intro n m _ _
    simp [α]
  have hcone : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).im| ≤ (α n m).re := by
    intro n m _ _
    have hre_eq : (α n m).re = 2 * (diagWitnessScale (n + m) : ℝ) := by simp [α]; ring
    have him_eq : (α n m).im = (diagWitnessScale (n + m) : ℝ) := by simp [α]
    rw [hre_eq, him_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) (diagWitnessScale (n + m))]
  exact ⟨b, α, hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, hquad, hcone, habs_two,
    hadjoin_eq, htrans ((PhaseCondition_def α b).mpr (Or.inl ⟨1, Or.inr rfl, hquad⟩))⟩

/-- **Joint-hypothesis non-vacuity and transcendence witness for Remark Bullet 1 (`main.tex:183`)**:
concrete Gaussian integers `α_{n,m} = S_{n+m} (1 + 2 i)` and `b_{n,m} = 1` generate `ℚ(i)`
(`diagAbsDeg α n = 2` for all `n ≥ 1`), satisfy `|Re(α_{n,m})| ≤ Im(α_{n,m})` and
`Re(α_{n,m} / b_{n,m}) > -1/2` alongside all standing hypotheses for every `D ≥ 1`, and yield a
`doubleProd α b` transcendental over `ℚ(i)`. -/
theorem nonvacuous_thm_main2_remark_bullet1 :
    ∃ (b : ℕ → ℕ → ℕ) (α : ℕ → ℕ → ℂ),
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).re| ≤ (1 : ℝ) * (α n m).im) ∧
      (∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2) ∧
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} = ℚ⟮Complex.I⟯ ∧
      ¬ IsIntegral ℚ⟮Complex.I⟯ (doubleProd α b) := by
  have huv : (1 : ℤ) ^ 2 + (2 : ℤ) ^ 2 = 5 := by decide
  obtain ⟨hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, habs_two, hadjoin_eq,
    htrans⟩ := gaussian_diag_common huv (by decide : (2 : ℤ) ≠ 0)
  let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let α : ℕ → ℕ → ℂ := fun n m ↦
    (((diagWitnessScale (n + m) : ℤ) * 1 : ℤ) : ℂ) +
      (((diagWitnessScale (n + m) : ℤ) * 2 : ℤ) : ℂ) * Complex.I
  have hre_gt : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → -(1 / 2 : ℝ) < (α n m / (b n m : ℂ)).re := by
    intro n m _ _
    have hre_eq : (α n m / (b n m : ℂ)).re = (diagWitnessScale (n + m) : ℝ) := by simp [α, b]
    rw [hre_eq]
    have h1 : (1 : ℝ) ≤ diagWitnessScale (n + m) := by
      exact_mod_cast diagWitnessScale_pos (n + m)
    linarith
  have hsector : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → |(α n m).re| ≤ (1 : ℝ) * (α n m).im := by
    intro n m _ _
    have hre_eq : (α n m).re = (diagWitnessScale (n + m) : ℝ) := by simp [α]
    have him_eq : (α n m).im = 2 * (diagWitnessScale (n + m) : ℝ) := by simp [α]; ring
    rw [hre_eq, him_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [Nat.cast_nonneg (α := ℝ) (diagWitnessScale (n + m))]
  have hphase : PhaseCondition α b := (PhaseCondition_def α b).mpr (Or.inr (Or.inl ⟨1, Or.inr rfl,
    ⟨0, fun n m hn hm _ ↦ (hre_gt n m hn hm).le⟩,
    fun M ↦ ⟨M + 1, 1, Nat.succ_pos M, le_rfl, by omega, hre_gt (M + 1) 1 (Nat.succ_pos M) le_rfl⟩,
    hsector⟩))
  exact ⟨b, α, hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, hre_gt, hsector,
    habs_two, hadjoin_eq, htrans hphase⟩

/-- **Joint-hypothesis non-vacuity and transcendence witness for Remark Bullet 3 (`main.tex:185`)**:
concrete left-half-plane Gaussian integers `α_{n,m} = S_{n+m} (-2 - i)` and `b_{n,m} = 1` with
`X = 1/4` and `R = 1/2` (`X √(1 + R^2) = √5 / 8 < 1`) generate `ℚ(i)` (`diagAbsDeg α n = 2` for
all `n ≥ 1`), satisfy all standing and Bullet 3 hypotheses for every `D ≥ 1`, and yield a
`doubleProd α b` transcendental over `ℚ(i)`. -/
theorem nonvacuous_thm_main2_remark_bullet3 :
    ∃ (X R : ℝ) (b : ℕ → ℕ → ℕ) (α : ℕ → ℕ → ℂ),
      0 ≤ X ∧ X < 1 ∧ 0 ≤ R ∧ X * Real.sqrt (1 + R ^ 2) < 1 ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) ≤ ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ X) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (α n m).re ≤ 0 ∧ |(α n m).im| ≤ R * |(α n m).re|) ∧
      (∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2) ∧
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} = ℚ⟮Complex.I⟯ ∧
      ¬ IsIntegral ℚ⟮Complex.I⟯ (doubleProd α b) := by
  have huv : (-2 : ℤ) ^ 2 + (-1 : ℤ) ^ 2 = 5 := by decide
  obtain ⟨hb1, hα_int, hα_ne, hmono, hgrow, hsum_diag, hprod_house, habs_two, hadjoin_eq,
    htrans⟩ := gaussian_diag_common huv (by decide : (-1 : ℤ) ≠ 0)
  let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let α : ℕ → ℕ → ℂ := fun n m ↦
    (((diagWitnessScale (n + m) : ℤ) * (-2) : ℤ) : ℂ) +
      (((diagWitnessScale (n + m) : ℤ) * (-1) : ℤ) : ℂ) * Complex.I
  have hnorm (n m : ℕ) : ‖α n m‖ = (diagWitnessScale (n + m) : ℝ) * Real.sqrt 5 :=
    norm_gaussian_sqrt_five huv (diagWitnessScale (n + m))
  have hXR : (1 / 4 : ℝ) * Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) < 1 := by
    have hsq : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hXsum : ∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) ≤ 1 / 4 := by
    intro m hm
    have hsq5_ge1 : 1 ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hterm_le : ∀ k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      intro k
      rw [hnorm, show (b (k + 1) m : ℝ) = 1 from Nat.cast_one]
      have hexp : k + 3 ≤ (8 * (k + 1 + m)) ^ (k + 1 + m) * (k + 1 + m).factorial := by
        have h1 : k + 3 ≤ 8 * (k + 1 + m) := by omega
        have h2 : 8 * (k + 1 + m) ≤ (8 * (k + 1 + m)) ^ (k + 1 + m) :=
          Nat.le_self_pow (by omega) _
        exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
      have hpow_ge : (2 : ℝ) ^ (k + 3) ≤ ‖α (k + 1) m‖ := by
        rw [hnorm]
        have hS : (2 : ℝ) ^ (k + 3) ≤ (diagWitnessScale (k + 1 + m) : ℝ) := by
          dsimp [diagWitnessScale]; push_cast; exact pow_le_pow_right₀ one_le_two hexp
        exact hS.trans (le_mul_of_one_le_right (by positivity) hsq5_ge1)
      rw [← hnorm (k + 1) m]
      calc 1 / ‖α (k + 1) m‖ ≤ 1 / (2 : ℝ) ^ (k + 3) :=
            one_div_le_one_div_of_le (by positivity) hpow_ge
        _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [pow_add, one_div, mul_inv, ← inv_pow]; norm_num; ring
    have hgeom : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8)
    have hsum_row : Summable (fun k : ℕ ↦ (b (k + 1) m : ℝ) / ‖α (k + 1) m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hgeom
    calc (∑' k : ℕ, (b (k + 1) m : ℝ) / ‖α (k + 1) m‖)
        ≤ ∑' k : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum hterm_le hsum_row hgeom
      _ = (1 / 8 : ℝ) * (1 - 1 / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / 4 := by norm_num
  have hleft : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (α n m).re ≤ 0 ∧ |(α n m).im| ≤ (1 / 2 : ℝ) * |(α n m).re| := by
    intro n m _ _
    have hre_eq : (α n m).re = -2 * (diagWitnessScale (n + m) : ℝ) := by simp [α]; ring
    have him_eq : (α n m).im = -(diagWitnessScale (n + m) : ℝ) := by simp [α]
    rw [hre_eq, him_eq]
    have hnn : (0 : ℝ) ≤ diagWitnessScale (n + m) := Nat.cast_nonneg _
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have hphase : PhaseCondition α b := (PhaseCondition_def α b).mpr
    (Or.inr (Or.inr (Or.inr ⟨1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, hXR,
      hXsum, hleft⟩)))
  exact ⟨1 / 4, 1 / 2, b, α, by norm_num, by norm_num, by norm_num, hXR, hb1, hα_int, hα_ne,
    hmono, hgrow, hsum_diag, hprod_house, hXsum, hleft, habs_two, hadjoin_eq, htrans hphase⟩

end Papers.arxiv_2502_03154
