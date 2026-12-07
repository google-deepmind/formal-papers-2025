module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018, https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2505_08018.ConvexCombination

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Combinations of Uniform $q$-Matroids

Formalization of Section 6 of Gianira N. Alfarano and Sebastian Degen, *The polytope of all
$q$-rank functions* (`arXiv:2505.08018`), studying rational convex combinations of two uniform
$q$-matroids, convex combinations of $n - 2$ uniform $q$-matroids of ranks $2, \dots, n - 1$,
their $\mu$-independent spaces, and cyclic flats of strict combinations of two uniform $q$-matroids.

## Main declarations

- `Papers.arxiv_2505_08018.uniformPairComb`, `Papers.arxiv_2505_08018.uniformPairComb_rk_cases`,
  `Papers.arxiv_2505_08018.uniformPairComb_isDenominator`,
  `Papers.arxiv_2505_08018.uniformPairComb_isMuIndep_of_ceil_le`,
  `Papers.arxiv_2505_08018.uniformPairComb_isMuIndep_of_finrank_le_add`,
  `Papers.arxiv_2505_08018.example_unif_sum_isMuIndep`,
  `Papers.arxiv_2505_08018.uniformPairComb_free_isMuIndep`.
- `Papers.arxiv_2505_08018.uniformFlagComb`, `Papers.arxiv_2505_08018.uniformFlagComb_rk_cases`,
  `Papers.arxiv_2505_08018.three_le_lcm_den`,
  `Papers.arxiv_2505_08018.uniformFlagComb_isDenominator`,
  `Papers.arxiv_2505_08018.uniformFlagComb_isMuIndep_of_finrank_le`,
  `Papers.arxiv_2505_08018.uniformFlagComb_isMuIndep_of_ceil_le`.
- `Papers.arxiv_2505_08018.uniform_isCyclic_iff`,
  `Papers.arxiv_2505_08018.isFlat_iff_uniform_right`,
  `Papers.arxiv_2505_08018.isCyclic_iff_uniform_left`,
  `Papers.arxiv_2505_08018.isCyclicFlat_iff_uniform_pair`.
- `Papers.arxiv_2505_08018.witness_thm61_zmod2`, `Papers.arxiv_2505_08018.witness_thm62_zmod2`,
  `Papers.arxiv_2505_08018.witness_thm65_zmod2`, `Papers.arxiv_2505_08018.witness_prop68_zmod2`.

## Source correspondence

In `main.tex` (`\label{sec: uniform_conv_comb}`, lines 943–1116):
- Subsection 6.1 (lines 955–1021): `\label{thm:mu-indep_uniform}`, Remark 6.4.
- Subsection 6.2 (lines 1025–1079): `\label{thm:mu_indep_flag_uniform}`.
- Subsection 6.3 (lines 1081–1116): `\label{lem:flats_uniform}`,
  `\label{prop:cyc_flats_uniform}`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

/-! ### 1. Convex Combination of Two Uniform $q$-Matroids -/

section UniformPair

/-- Binary rational convex combination `(1 - l) • U_{k₁, n} + l • U_{k₂, n}`. -/
noncomputable def uniformPairComb (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (k₁ k₂ : ℕ) (l : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    QPolymatroid F E :=
  qMatroidRatConvComb (QMatroid.uniform F E k₂) (QMatroid.uniform F E k₁) l hl0 hl1

theorem uniformPairComb_def (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (k₁ k₂ : ℕ) (l : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    uniformPairComb F E k₁ k₂ l hl0 hl1 =
      qMatroidRatConvComb (QMatroid.uniform F E k₂) (QMatroid.uniform F E k₁) l hl0 hl1 := by rfl

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

@[simp] theorem uniformPairComb_rk_apply (k₁ k₂ : ℕ) (l : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (X : Submodule F E) :
    (uniformPairComb F E k₁ k₂ l hl0 hl1).rk X =
      (1 - (l : ℝ)) * ((min k₁ (Module.finrank F X) : ℕ) : ℝ) +
        (l : ℝ) * ((min k₂ (Module.finrank F X) : ℕ) : ℝ) := by
  simp only [uniformPairComb_def, qMatroidRatConvComb_rk_apply, QMatroid.uniform_rk_apply]; ring

@[simp] theorem uniformPairComb_rank (k₁ k₂ : ℕ) (l : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (uniformPairComb F E k₁ k₂ l hl0 hl1).rank =
      (1 - (l : ℝ)) * ((min k₁ (Module.finrank F E) : ℕ) : ℝ) +
        (l : ℝ) * ((min k₂ (Module.finrank F E) : ℕ) : ℝ) := by
  rw [QPolymatroid.rank_def, uniformPairComb_rk_apply, finrank_top]

/-- For `0 < l < 1`, `uniformPairComb F E k₁ k₂ l` is a strict convex combination of
`U_{k₁, n}` and `U_{k₂, n}`. -/
theorem isStrictConvCombOf_uniformPairComb (k₁ k₂ : ℕ) {l : ℚ} (hl0 : 0 < l) (hl1 : l < 1)
    {hl0' : 0 ≤ l} {hl1' : l ≤ 1} :
    IsStrictConvCombOf (uniformPairComb F E k₁ k₂ l hl0' hl1')
      (QMatroid.uniform F E k₁).toQPolymatroid (QMatroid.uniform F E k₂).toQPolymatroid :=
  (isStrictConvCombOf_qMatroidRatConvComb (QMatroid.uniform F E k₂) (QMatroid.uniform F E k₁)
    hl0 hl1 (hq0' := hl0') (hq1' := hl1')).symm

/-- Explicit three-branch piecewise rank formula for `(1 - l) • U_{k₁, n} + l • U_{k₂, n}`
when `k₁ ≤ k₂`. -/
theorem uniformPairComb_rk_cases {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (l : ℚ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (X : Submodule F E) :
    (Module.finrank F X ≤ k₁ →
        (uniformPairComb F E k₁ k₂ l hl0 hl1).rk X = (Module.finrank F X : ℝ)) ∧
      (k₁ < Module.finrank F X ∧ Module.finrank F X ≤ k₂ →
        (uniformPairComb F E k₁ k₂ l hl0 hl1).rk X =
          (k₁ : ℝ) + (l : ℝ) * ((Module.finrank F X : ℝ) - (k₁ : ℝ))) ∧
      (k₂ < Module.finrank F X →
        (uniformPairComb F E k₁ k₂ l hl0 hl1).rk X =
          (1 - (l : ℝ)) * (k₁ : ℝ) + (l : ℝ) * (k₂ : ℝ)) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · rw [uniformPairComb_rk_apply, min_eq_right h1, min_eq_right (h1.trans hk)]; ring
  · rw [uniformPairComb_rk_apply, min_eq_left h1.le, min_eq_right h2]; ring
  · rw [uniformPairComb_rk_apply, min_eq_left (hk.trans h2.le), min_eq_left h2.le]

/-- Any integer `μ` representing `l = a / μ` with `1 ≤ a < μ` is a denominator for
`uniformPairComb F E k₁ k₂ l`. -/
theorem uniformPairComb_isDenominator (k₁ k₂ : ℕ) {l : ℚ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ) (hl : l = (a : ℚ) / (μ : ℚ)) :
    (uniformPairComb F E k₁ k₂ l hl0 hl1).IsDenominator (μ : ℚ) :=
  qMatroidRatConvComb_isDenominator_of_eq_div (QMatroid.uniform F E k₂) (QMatroid.uniform F E k₁)
    l hl0 hl1 (by omega) haμ.le hl

private lemma uniformPairComb_muIndep_of_gt {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    {l : ℚ} {hl0 : 0 ≤ l} {hl1 : l ≤ 1} {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ)
    (hl : l = (a : ℚ) / (μ : ℚ))
    (hbound : ∀ J : Submodule F E, k₂ < Module.finrank F J →
      (Module.finrank F J : ℝ) ≤ ((μ : ℝ) - (a : ℝ)) * (k₁ : ℝ) + (a : ℝ) * (k₂ : ℝ)) :
    ∀ X : Submodule F E, (uniformPairComb F E k₁ k₂ l hl0 hl1).IsMuIndep (μ : ℚ) X := by
  intro X; rw [QPolymatroid.isMuIndep_def]; intro J _
  by_cases hJ : Module.finrank F J ≤ k₂
  · exact (QPolymatroid.isMuIndep_def _ _ _).mp (qMatroidRatConvComb_isMuIndep_of_eq_div
      ha haμ hl (Or.inl ((QMatroid.uniform_isIndep_iff k₂ J).mpr hJ))) J le_rfl
  · push Not at hJ
    have hrk := (uniformPairComb_rk_cases hk₁₂ l hl0 hl1 J).2.2 hJ
    have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
    have hlR : (l : ℝ) = (a : ℝ) / (μ : ℝ) := by
      rw [hl, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rw [Rat.cast_natCast, hrk, hlR, div_le_iff₀ hμpos]
    have hmul : ((1 - (a : ℝ) / (μ : ℝ)) * (k₁ : ℝ) + (a : ℝ) / (μ : ℝ) * (k₂ : ℝ)) *
        (μ : ℝ) = ((μ : ℝ) - (a : ℝ)) * (k₁ : ℝ) + (a : ℝ) * (k₂ : ℝ) := by
      field_simp [hμpos.ne']
    rw [hmul]; exact hbound J hJ

/-- Theorem 6.1: If `0 < k₁ ≤ k₂`, `l = a / μ` with `1 ≤ a < μ`, and `⌈finrank F E / k₁⌉ ≤ μ`,
then every subspace of `E` is `μ`-independent in `(1 - l) • U_{k₁, n} + l • U_{k₂, n}`. -/
theorem uniformPairComb_isMuIndep_of_ceil_le {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂)
    {l : ℚ} {hl0 : 0 ≤ l} {hl1 : l ≤ 1} {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ)
    (hl : l = (a : ℚ) / (μ : ℚ))
    (hμ : Nat.ceil ((Module.finrank F E : ℚ) / (k₁ : ℚ)) ≤ μ) :
    ∀ X : Submodule F E, (uniformPairComb F E k₁ k₂ l hl0 hl1).IsMuIndep (μ : ℚ) X :=
  uniformPairComb_muIndep_of_gt hk₁₂ ha haμ hl fun J _ ↦ by
    have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
    have hdivR : (Module.finrank F E : ℝ) / (k₁ : ℝ) ≤ (μ : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr (Nat.ceil_le.mp hμ)
    have hnle := (div_le_iff₀ hk₁pos).mp hdivR
    have hJle : (Module.finrank F J : ℝ) ≤ (Module.finrank F E : ℝ) := by
      exact_mod_cast Submodule.finrank_le J
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁₂
    nlinarith

/-- Theorem 6.2: If `k₁ ≤ k₂`, `finrank F E ≤ k₁ + k₂`, and `l = a / μ` with `1 ≤ a < μ`, then
every subspace of `E` is `μ`-independent in `(1 - l) • U_{k₁, n} + l • U_{k₂, n}`. -/
theorem uniformPairComb_isMuIndep_of_finrank_le_add {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hn : Module.finrank F E ≤ k₁ + k₂) {l : ℚ} {hl0 : 0 ≤ l} {hl1 : l ≤ 1}
    {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ) (hl : l = (a : ℚ) / (μ : ℚ)) :
    ∀ X : Submodule F E, (uniformPairComb F E k₁ k₂ l hl0 hl1).IsMuIndep (μ : ℚ) X :=
  uniformPairComb_muIndep_of_gt hk₁₂ ha haμ hl fun J _ ↦ by
    have hJle : (Module.finrank F J : ℝ) ≤ (k₁ : ℝ) + (k₂ : ℝ) := by
      exact_mod_cast (Submodule.finrank_le J).trans hn
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hμ2 : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast (by omega : 2 ≤ μ)
    have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁₂
    nlinarith

/-- Example 6.3: On `Fin 8 → F` with `k₁ = 2`, `k₂ = 3`, and `l = 2 / 3`, `μ = 3` is a
denominator and every subspace is `3`-independent, even though `3 < ⌈8 / 2⌉` and `2 + 3 < 8`. -/
theorem example_unif_sum_isMuIndep :
    let M := uniformPairComb F (Fin 8 → F) 2 3 (2 / 3) (by norm_num) (by norm_num)
    M.IsDenominator 3 ∧ (∀ X : Submodule F (Fin 8 → F), M.IsMuIndep 3 X) ∧
      (3 : ℚ) < (Module.finrank F (Fin 8 → F) : ℚ) / 2 ∧
      3 < Nat.ceil ((Module.finrank F (Fin 8 → F) : ℚ) / 2) ∧
      2 + 3 < Module.finrank F (Fin 8 → F) := by
  intro M
  refine ⟨uniformPairComb_isDenominator 2 3 (by norm_num) (by norm_num) (a := 2) (μ := 3)
      (by omega) (by omega) (by norm_num),
    fun X ↦ (QPolymatroid.isMuIndep_def _ _ _).mpr fun J _ ↦ ?_, ?_, ?_, ?_⟩
  · have hle : Module.finrank F J ≤ 8 := by
      have h := Submodule.finrank_le J; rwa [Module.finrank_fin_fun] at h
    simp only [M, uniformPairComb_rk_apply]
    interval_cases Module.finrank F J <;> norm_num
  · rw [Module.finrank_fin_fun]; norm_num
  · rw [Module.finrank_fin_fun]; exact Nat.lt_ceil.mpr (by norm_num)
  · rw [Module.finrank_fin_fun]; omega

/-- Remark 6.4: When the second summand is `U_{n, n}`, every subspace of `E` is `μ`-independent
in `(1 - l) • U_{k₁, n} + l • U_{n, n}` for any `l = a / μ` with `1 ≤ a < μ`. -/
theorem uniformPairComb_free_isMuIndep (k₁ : ℕ) {l : ℚ} {hl0 : 0 ≤ l} {hl1 : l ≤ 1}
    {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ) (hl : l = (a : ℚ) / (μ : ℚ)) :
    ∀ X : Submodule F E,
      (uniformPairComb F E k₁ (Module.finrank F E) l hl0 hl1).IsMuIndep (μ : ℚ) X :=
  fun X ↦ qMatroidRatConvComb_isMuIndep_of_eq_div ha haμ hl
    (Or.inl ((QMatroid.uniform_isIndep_iff (Module.finrank F E) X).mpr (Submodule.finrank_le X)))

end UniformPair

/-! ### 2. Convex Combination of $n - 2$ Uniform $q$-Matroids -/

section UniformFlag

private lemma sum_weights_real {m : ℕ} (a b : Fin m → ℕ)
    (hsum : ∑ i : Fin m, (a i : ℚ) / (b i : ℚ) = 1) :
    ∑ i : Fin m, ((a i : ℚ) / (b i : ℚ) : ℝ) = 1 := by
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
    congrArg (Rat.cast : ℚ → ℝ) hsum

private lemma lcm_pos_of_forall_pos {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (hb : ∀ i, 0 < b i) : 0 < Finset.univ.lcm b :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨i, _, hi0⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (hb i).ne' hi0

private lemma inv_lcm_le_weight {ι : Type*} [Fintype ι] {a b : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i : ι) :
    (1 : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ) ≤ ((a i : ℚ) / (b i : ℚ) : ℝ) := by
  have hble : (b i : ℝ) ≤ ((Finset.univ.lcm b : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (lcm_pos_of_forall_pos hb) (Finset.dvd_lcm (Finset.mem_univ i))
  have hbpos : (0 : ℝ) < (b i : ℝ) := by exact_mod_cast hb i
  have ha1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha i
  rw [Rat.cast_natCast, Rat.cast_natCast]
  exact (one_div_le_one_div_of_le hbpos hble).trans (div_le_div_of_nonneg_right ha1 hbpos.le)

/-- Convex combination `∑ i : Fin (finrank F E - 2), (a i / b i) • U_{i + 2, n}` of `n - 2`
uniform $q$-matroids of ranks `2, 3, ..., n - 1`. -/
noncomputable def uniformFlagComb (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    QPolymatroid F E :=
  qMatroidFinConvComb Finset.univ (fun i ↦ ((a i : ℚ) / (b i : ℚ) : ℝ))
    (fun i ↦ QMatroid.uniform F E (i.1 + 2))
    (fun i _ ↦ by positivity) (sum_weights_real a b hsum)

theorem uniformFlagComb_def (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    uniformFlagComb F E a b hsum =
      qMatroidFinConvComb Finset.univ (fun i ↦ ((a i : ℚ) / (b i : ℚ) : ℝ))
        (fun i ↦ QMatroid.uniform F E (i.1 + 2)) (fun i _ ↦ by positivity)
        (by simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
          congrArg (Rat.cast : ℚ → ℝ) hsum) := by rfl

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]

/-- When `5 ≤ finrank F E` and weights `a i / b i ∈ (0, 1)` sum to `1`, `3 ≤ Finset.univ.lcm b`. -/
theorem three_le_lcm_den (hn : 5 ≤ Module.finrank F E)
    (a b : Fin (Module.finrank F E - 2) → ℕ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    3 ≤ Finset.univ.lcm b := by
  have hb : ∀ i, 0 < b i := fun i ↦ (ha i).trans (hab i)
  have hμpos : (0 : ℝ) < ((Finset.univ.lcm b : ℕ) : ℝ) := by
    exact_mod_cast lcm_pos_of_forall_pos hb
  have hle : ((Module.finrank F E - 2 : ℕ) : ℝ) *
      ((1 : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ)) ≤ 1 := by
    calc ((Module.finrank F E - 2 : ℕ) : ℝ) * ((1 : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ))
        = ∑ _i : Fin (Module.finrank F E - 2),
            (1 : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ) := by simp
      _ ≤ ∑ i : Fin (Module.finrank F E - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ inv_lcm_le_weight ha hb i
      _ = 1 := sum_weights_real a b hsum
  have hnat : Module.finrank F E - 2 ≤ Finset.univ.lcm b := by
    have h' := mul_le_mul_of_nonneg_right hle hμpos.le
    rw [mul_assoc, one_div_mul_cancel hμpos.ne', mul_one, one_mul] at h'; exact_mod_cast h'
  omega

variable [FiniteDimensional F E]

@[simp] theorem uniformFlagComb_rk_apply (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1)
    (X : Submodule F E) :
    (uniformFlagComb F E a b hsum).rk X =
      ∑ i : Fin (Module.finrank F E - 2),
        ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) (Module.finrank F X) : ℕ) : ℝ) := by
  simp only [uniformFlagComb_def, qMatroidFinConvComb_rk_apply, QMatroid.uniform_rk_apply]

@[simp] theorem uniformFlagComb_rank (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    (uniformFlagComb F E a b hsum).rank =
      ∑ i : Fin (Module.finrank F E - 2),
        ((a i : ℚ) / (b i : ℚ) : ℝ) * ((i.1 + 2 : ℕ) : ℝ) := by
  rw [QPolymatroid.rank_def, uniformFlagComb_rk_apply, finrank_top]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_left (by omega)]

/-- Explicit three-branch piecewise rank formula for `uniformFlagComb F E a b hsum`. -/
theorem uniformFlagComb_rk_cases (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1)
    (X : Submodule F E) :
    (Module.finrank F X ≤ 2 →
        (uniformFlagComb F E a b hsum).rk X = (Module.finrank F X : ℝ)) ∧
      (3 ≤ Module.finrank F X ∧ Module.finrank F X ≤ Module.finrank F E - 1 →
        (uniformFlagComb F E a b hsum).rk X =
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank F E - 2) ↦
              i.1 + 2 < Module.finrank F X),
            ((i.1 + 2 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ)) +
          (Module.finrank F X : ℝ) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank F E - 2) ↦
              Module.finrank F X ≤ i.1 + 2),
              ((a i : ℚ) / (b i : ℚ) : ℝ)) ∧
      (Module.finrank F X = Module.finrank F E →
        (uniformFlagComb F E a b hsum).rk X =
          ∑ i : Fin (Module.finrank F E - 2),
            ((i.1 + 2 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ)) := by
  refine ⟨fun h2 ↦ ?_, fun _ ↦ ?_, fun hn ↦ ?_⟩
  · rw [uniformFlagComb_rk_apply]
    have hcongr : ∑ i : Fin (Module.finrank F E - 2),
        ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) (Module.finrank F X) : ℕ) : ℝ) =
      ∑ i : Fin (Module.finrank F E - 2),
        ((a i : ℚ) / (b i : ℚ) : ℝ) * (Module.finrank F X : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_right (by omega)]
    rw [hcongr, ← Finset.sum_mul, sum_weights_real a b hsum, one_mul]
  · rw [uniformFlagComb_rk_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Module.finrank F E - 2) ↦ i.1 + 2 < Module.finrank F X)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [min_eq_left (Finset.mem_filter.mp hi).2.le, mul_comm]
    · have hflt : Finset.univ.filter (fun i : Fin (Module.finrank F E - 2) ↦
          ¬ i.1 + 2 < Module.finrank F X) =
        Finset.univ.filter (fun i : Fin (Module.finrank F E - 2) ↦
          Module.finrank F X ≤ i.1 + 2) := by ext i; simp [not_lt]
      rw [hflt, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [min_eq_right (Finset.mem_filter.mp hi).2, mul_comm]
  · rw [uniformFlagComb_rk_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_left (by omega), mul_comm]

/-- `μ = Finset.univ.lcm b` is a denominator for `uniformFlagComb F E a b hsum`. -/
theorem uniformFlagComb_isDenominator (a b : Fin (Module.finrank F E - 2) → ℕ)
    (hb : ∀ i, 0 < b i)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    (uniformFlagComb F E a b hsum).IsDenominator ((Finset.univ.lcm b : ℕ) : ℚ) := by
  set μ : ℕ := Finset.univ.lcm b
  rw [QPolymatroid.isDenominator_def]
  refine ⟨by exact_mod_cast lcm_pos_of_forall_pos hb, fun X ↦
    ⟨∑ i : Fin (Module.finrank F E - 2),
      a i * (μ / b i) * min (i.1 + 2) (Module.finrank F X), ?_⟩⟩
  rw [uniformFlagComb_rk_apply, Rat.cast_natCast, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbiR : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
  have hq : (μ : ℝ) = (b i : ℝ) * ((μ / b i : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))).symm
  rw [Rat.cast_natCast, Rat.cast_natCast, Nat.cast_mul, Nat.cast_mul, hq]; field_simp [hbiR]

private lemma uniformFlagComb_dim_bound {n : ℕ} (hn : 5 ≤ n) (a b : Fin (n - 2) → ℕ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hsum : ∑ i : Fin (n - 2), (a i : ℚ) / (b i : ℚ) = 1)
    (hμ3 : 3 ≤ Finset.univ.lcm b) :
    ∀ d : ℕ, d ≤ n - 1 → (d : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ) ≤
      ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) d : ℕ) : ℝ) := by
  set μ : ℕ := Finset.univ.lcm b
  have hb : ∀ i, 0 < b i := fun i ↦ (ha i).trans (hab i)
  have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hw0 : ∀ i : Fin (n - 2), 0 ≤ ((a i : ℚ) / (b i : ℚ) : ℝ) := fun i ↦ by positivity
  intro d; induction d with
  | zero =>
    intro _; simp only [Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (Nat.cast_nonneg _)
  | succ d ih =>
    intro hd
    by_cases h2 : d + 1 ≤ 2
    · have hcongr : ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) *
          ((min (i.1 + 2) (d + 1) : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
        calc ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) (d + 1) : ℕ) : ℝ)
            = ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) * ((d + 1 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_right (by omega)]
          _ = ((d + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul, sum_weights_real a b hsum, one_mul]
      rw [hcongr]; exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ μ))
    · by_cases h3 : d + 1 = 3
      · rw [h3]; let i0 : Fin (n - 2) := ⟨0, by omega⟩
        have hsub : ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) *
            ((3 : ℝ) - ((min (i.1 + 2) 3 : ℕ) : ℝ)) = ((a i0 : ℚ) / (b i0 : ℚ) : ℝ) := by
          rw [Finset.sum_eq_single i0]
          · norm_num [i0]
          · intro i _ hne
            have hi1 : 1 ≤ i.1 := by by_contra hlt; exact hne (Fin.ext (show i.1 = 0 by omega))
            rw [min_eq_right (by omega : 3 ≤ i.1 + 2)]; norm_num
          · intro hnot; exact absurd (Finset.mem_univ i0) hnot
        have hexp : ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) *
            ((3 : ℝ) - ((min (i.1 + 2) 3 : ℕ) : ℝ)) =
            3 - ∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) 3 : ℕ) : ℝ) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            sum_weights_real a b hsum, one_mul]
        have hw0_lt : ((a i0 : ℚ) / (b i0 : ℚ) : ℝ) < 1 := by
          rw [Rat.cast_natCast, Rat.cast_natCast, div_lt_one (by exact_mod_cast hb i0)]
          exact_mod_cast hab i0
        have hdiv1 : ((3 : ℕ) : ℝ) / (μ : ℝ) ≤ 1 := by
          rw [div_le_one hμpos]; exact_mod_cast hμ3
        linarith
      · have ihd := ih (by omega)
        have hdiff : (∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) *
              ((min (i.1 + 2) (d + 1) : ℕ) : ℝ)) -
            (∑ i : Fin (n - 2), ((a i : ℚ) / (b i : ℚ) : ℝ) * ((min (i.1 + 2) d : ℕ) : ℝ)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 2) ↦ d + 1 ≤ i.1 + 2),
              ((a i : ℚ) / (b i : ℚ) : ℝ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hle : d + 1 ≤ i.1 + 2
          · simp only [hle, ↓reduceIte, min_eq_right hle, min_eq_right (by omega : d ≤ i.1 + 2),
              Nat.cast_add, Nat.cast_one]; ring
          · simp only [hle, ↓reduceIte, min_eq_left (by omega : i.1 + 2 ≤ d + 1),
              min_eq_left (by omega : i.1 + 2 ≤ d)]; ring
        let i1 : Fin (n - 2) := ⟨d - 1, by omega⟩
        have hi1 : i1 ∈ Finset.univ.filter (fun i : Fin (n - 2) ↦ d + 1 ≤ i.1 + 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i1, by change d + 1 ≤ (d - 1) + 2; omega⟩
        have hsum_ge : (1 : ℝ) / (μ : ℝ) ≤ ∑ i ∈ Finset.univ.filter
            (fun i : Fin (n - 2) ↦ d + 1 ≤ i.1 + 2), ((a i : ℚ) / (b i : ℚ) : ℝ) :=
          (inv_lcm_le_weight ha hb i1).trans (Finset.single_le_sum (fun i _ ↦ hw0 i) hi1)
        have hadd : ((d + 1 : ℕ) : ℝ) / (μ : ℝ) = (d : ℝ) / (μ : ℝ) + (1 : ℝ) / (μ : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, add_div]
        linarith

private lemma uniformFlagComb_top_bound {n : ℕ} (hn : 5 ≤ n) (a b : Fin (n - 2) → ℕ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hsum : ∑ i : Fin (n - 2), (a i : ℚ) / (b i : ℚ) = 1)
    (hμ : Nat.ceil ((n : ℚ) / 2) ≤ Finset.univ.lcm b) :
    (n : ℝ) / ((Finset.univ.lcm b : ℕ) : ℝ) ≤
      ∑ i : Fin (n - 2), ((i.1 + 2 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) := by
  set μ : ℕ := Finset.univ.lcm b
  have hb : ∀ i, 0 < b i := fun i ↦ (ha i).trans (hab i)
  have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast lcm_pos_of_forall_pos hb
  have hsplit : ∑ i : Fin (n - 2), ((i.1 + 2 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) =
      (∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ)) + 1 := by
    have hterm : ∑ i : Fin (n - 2), ((i.1 + 2 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) =
        ∑ i : Fin (n - 2), (((i.1 + 1 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) +
          ((a i : ℚ) / (b i : ℚ) : ℝ)) := Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [hterm, Finset.sum_add_distrib, sum_weights_real a b hsum]
  have htri_nat : 2 * (∑ i : Fin (n - 2), (i.1 + 1)) = (n - 2) * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]
    have h := Finset.sum_range_id_mul_two (n - 1)
    have hshift : ∑ k ∈ Finset.range (n - 1), k = ∑ k ∈ Finset.range (n - 2), (k + 1) := by
      rw [(by omega : n - 1 = (n - 2) + 1), Finset.sum_range_succ', add_zero]
    rw [hshift, (by omega : n - 1 - 1 = n - 2)] at h; linarith
  have htri_ge : n ≤ 2 * (∑ i : Fin (n - 2), (i.1 + 1)) := by
    rw [htri_nat]
    have : 3 ≤ n - 2 := by omega
    have : n = (n - 2) + 2 := by omega
    have : n - 1 = (n - 2) + 1 := by omega
    nlinarith
  have hsum_lb : (n : ℝ) / (2 * (μ : ℝ)) ≤
      ∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) := by
    calc (n : ℝ) / (2 * (μ : ℝ))
        ≤ (∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (μ : ℝ)) := by
          have htriR : (n : ℝ) ≤ 2 * (∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ)) := by
            exact_mod_cast htri_ge
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (μ : ℝ))]
          have hmul : (∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ)) * ((1 : ℝ) / (μ : ℝ)) *
              (2 * (μ : ℝ)) = 2 * (∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ)) := by
            field_simp [hμpos.ne']
          linarith
      _ = ∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ) * ((1 : ℝ) / (μ : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin (n - 2), ((i.1 + 1 : ℕ) : ℝ) * ((a i : ℚ) / (b i : ℚ) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (inv_lcm_le_weight ha hb i) (Nat.cast_nonneg _)
  have hceilR : (n : ℝ) / 2 ≤ (μ : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (Nat.ceil_le.mp hμ)
  have hhalf : (n : ℝ) / (2 * (μ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 * (μ : ℝ))]; linarith
  have hdiv : (n : ℝ) / (μ : ℝ) = (n : ℝ) / (2 * (μ : ℝ)) + (n : ℝ) / (2 * (μ : ℝ)) := by
    field_simp [hμpos.ne']; ring
  linarith

/-- Theorem 6.5 (Part 1): For `5 ≤ finrank F E`, weights `a i / b i ∈ (0, 1)` summing to `1`,
and `μ = lcm b`, every subspace `X` with `finrank F X ≤ finrank F E - 1` is `μ`-independent in
`uniformFlagComb F E a b hsum`. -/
theorem uniformFlagComb_isMuIndep_of_finrank_le (hn : 5 ≤ Module.finrank F E)
    (a b : Fin (Module.finrank F E - 2) → ℕ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1) :
    ∀ X : Submodule F E, Module.finrank F X ≤ Module.finrank F E - 1 →
      (uniformFlagComb F E a b hsum).IsMuIndep ((Finset.univ.lcm b : ℕ) : ℚ) X := by
  intro X hX; rw [QPolymatroid.isMuIndep_def]; intro J hJX
  rw [Rat.cast_natCast, uniformFlagComb_rk_apply]
  exact uniformFlagComb_dim_bound hn a b ha hab hsum (three_le_lcm_den hn a b ha hab hsum)
    (Module.finrank F J) ((Submodule.finrank_mono hJX).trans hX)

/-- Theorem 6.5 (Part 2): Under the hypotheses of Part 1, if `⌈finrank F E / 2⌉ ≤ lcm b`, then
every subspace of `E` is `μ`-independent in `uniformFlagComb F E a b hsum`. -/
theorem uniformFlagComb_isMuIndep_of_ceil_le (hn : 5 ≤ Module.finrank F E)
    (a b : Fin (Module.finrank F E - 2) → ℕ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hsum : ∑ i : Fin (Module.finrank F E - 2), (a i : ℚ) / (b i : ℚ) = 1)
    (hμ : Nat.ceil ((Module.finrank F E : ℚ) / 2) ≤ Finset.univ.lcm b) :
    ∀ X : Submodule F E,
      (uniformFlagComb F E a b hsum).IsMuIndep ((Finset.univ.lcm b : ℕ) : ℚ) X := by
  intro X; rw [QPolymatroid.isMuIndep_def]; intro J _
  by_cases hJ : Module.finrank F J ≤ Module.finrank F E - 1
  · exact (QPolymatroid.isMuIndep_def _ _ _).mp
      (uniformFlagComb_isMuIndep_of_finrank_le hn a b ha hab hsum J hJ) J le_rfl
  · have hJeq : Module.finrank F J = Module.finrank F E := by
      have := Submodule.finrank_le J; omega
    rw [Rat.cast_natCast, hJeq, (uniformFlagComb_rk_cases a b hsum J).2.2 hJeq]
    exact uniformFlagComb_top_bound hn a b ha hab hsum hμ

end UniformFlag

/-! ### 3. Flats, Cyclic Spaces, and Cyclic Flats of Two Uniform $q$-Matroids -/

section CyclicFlats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A subspace `X` is cyclic in `QMatroid.uniform F E k` iff `X = ⊥` or `k < finrank F X`. -/
theorem uniform_isCyclic_iff (k : ℕ) (X : Submodule F E) :
    (QMatroid.uniform F E k).IsCyclic X ↔ X = ⊥ ∨ k < Module.finrank F X := by
  rw [QMatroid.isCyclic_iff_forall_codim_one]
  refine ⟨fun h ↦ ?_, fun h H _ hdim ↦ ?_⟩
  · by_cases hbot : X = ⊥
    · exact Or.inl hbot
    · right
      have hpos : 0 < Module.finrank F X :=
        Nat.pos_of_ne_zero fun h0 ↦ hbot (finrank_eq_zero.mp h0)
      obtain ⟨H, hHX, hdimH⟩ := Submodule.exists_le_and_finrank_eq X
        (by omega : Module.finrank F X - 1 ≤ Module.finrank F X)
      have heq := h H hHX (by omega); simp only [QMatroid.uniform_rk_apply] at heq; omega
  · rcases h with rfl | hlt
    · rw [finrank_bot] at hdim; omega
    · simp only [QMatroid.uniform_rk_apply]; omega

/-- Lemma 6.6: For `k₁ ≤ k₂`, the flats of any strict convex combination of `U_{k₁, n}` and
`U_{k₂, n}` coincide with the flats of `U_{k₂, n}`. -/
theorem isFlat_iff_uniform_right {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) {M : QPolymatroid F E}
    (hM : IsStrictConvCombOf M (QMatroid.uniform F E k₁).toQPolymatroid
      (QMatroid.uniform F E k₂).toQPolymatroid) (X : Submodule F E) :
    M.IsFlat X ↔ (QMatroid.uniform F E k₂).IsFlat X := by
  refine ⟨fun hflat ↦ ?_, fun h₂ ↦ hM.isFlat_of_qMatroid_or (Or.inr h₂)⟩
  by_contra hnot
  rw [QMatroid.uniform_isFlat_iff, not_or, not_lt] at hnot
  obtain ⟨hne, hge⟩ := hnot
  obtain ⟨v, hvX⟩ : ∃ v : E, v ∉ X := by
    by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun v _ ↦ hall v)
  have hv0 : v ≠ 0 := fun h0 ↦ hvX (h0 ▸ X.zero_mem)
  let x : Submodule F E := F ∙ v
  have hx1 : Module.finrank F x = 1 := finrank_span_singleton hv0
  have hdim_le := Submodule.finrank_mono (le_sup_left : X ≤ X ⊔ x)
  have hxcl₁ : x ∈ (QMatroid.uniform F E k₁).toQPolymatroid.clLines X := by
    rw [toQPolymatroid_clLines]; exact ⟨hx1, by simp only [QMatroid.uniform_rk_apply]; omega⟩
  have hxcl₂ : x ∈ (QMatroid.uniform F E k₂).toQPolymatroid.clLines X := by
    rw [toQPolymatroid_clLines]; exact ⟨hx1, by simp only [QMatroid.uniform_rk_apply]; omega⟩
  have hxmem : x ∈ {y : Submodule F E | Module.finrank F y = 1 ∧ y ≤ X} :=
    (hM.isFlat_iff X).mp hflat ▸ ⟨hxcl₁, hxcl₂⟩
  exact hvX (hxmem.2 (mem_span_singleton_self v))

/-- Explicit dimension characterization of Lemma 6.6: `M.IsFlat X ↔ X = ⊤ ∨ finrank F X < k₂`. -/
theorem isFlat_iff_eq_top_or_finrank_lt {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) {M : QPolymatroid F E}
    (hM : IsStrictConvCombOf M (QMatroid.uniform F E k₁).toQPolymatroid
      (QMatroid.uniform F E k₂).toQPolymatroid) (X : Submodule F E) :
    M.IsFlat X ↔ X = ⊤ ∨ Module.finrank F X < k₂ :=
  (isFlat_iff_uniform_right hk₁₂ hM X).trans (QMatroid.uniform_isFlat_iff k₂ X)

/-- Specialization of Lemma 6.6 to `uniformPairComb F E k₁ k₂ l` with `0 < l < 1`. -/
theorem uniformPairComb_isFlat_iff {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) {l : ℚ} (hl0 : 0 < l)
    (hl1 : l < 1) {hl0' : 0 ≤ l} {hl1' : l ≤ 1} (X : Submodule F E) :
    (uniformPairComb F E k₁ k₂ l hl0' hl1').IsFlat X ↔ X = ⊤ ∨ Module.finrank F X < k₂ :=
  isFlat_iff_eq_top_or_finrank_lt hk₁₂ (isStrictConvCombOf_uniformPairComb k₁ k₂ hl0 hl1) X

/-- Lemma 6.7: For `1 ≤ k₁ ≤ k₂`, the cyclic spaces of any strict convex combination of `U_{k₁, n}`
and `U_{k₂, n}` coincide with the cyclic spaces of `U_{k₁, n}`. -/
theorem isCyclic_iff_uniform_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    {M : QPolymatroid F E}
    (hM : IsStrictConvCombOf M (QMatroid.uniform F E k₁).toQPolymatroid
      (QMatroid.uniform F E k₂).toQPolymatroid) (X : Submodule F E) :
    M.IsCyclic X ↔ (QMatroid.uniform F E k₁).IsCyclic X := by
  have hnl₁ := hasNoLoops_uniform (F := F) (E := E) hk₁
  have hnl₂ := hasNoLoops_uniform (F := F) (E := E) (hk₁.trans hk₁₂)
  refine ⟨fun hcyc ↦ ?_, fun h₁ ↦ hM.isCyclic_of_hasNoLoops_of_or hnl₁ hnl₂ (Or.inl h₁)⟩
  by_contra hnot
  rw [uniform_isCyclic_iff, not_or, not_lt] at hnot
  obtain ⟨hne, hle⟩ := hnot
  have hpos : 0 < Module.finrank F X := Nat.pos_of_ne_zero fun h0 ↦ hne (finrank_eq_zero.mp h0)
  obtain ⟨H, hHX, hdimH⟩ := Submodule.exists_le_and_finrank_eq X
    (by omega : Module.finrank F X - 1 ≤ Module.finrank F X)
  have hmem₁ : H ∈ strictHypers (QMatroid.uniform F E k₁) X := by
    rw [mem_strictHypers_iff]
    exact ⟨hHX, by omega, by simp only [QMatroid.uniform_rk_apply]; omega⟩
  have hmem₂ : H ∈ strictHypers (QMatroid.uniform F E k₂) X := by
    rw [mem_strictHypers_iff]
    exact ⟨hHX, by omega, by simp only [QMatroid.uniform_rk_apply]; omega⟩
  have hempty := (hM.isCyclic_iff_of_hasNoLoops hnl₁ hnl₂ X).mp hcyc
  exact (hempty ▸ ⟨hmem₁, hmem₂⟩ : H ∈ (∅ : Set (Submodule F E)))

/-- Explicit dimension characterization of Lemma 6.7:
`M.IsCyclic X ↔ X = ⊥ ∨ k₁ < finrank F X`. -/
theorem isCyclic_iff_eq_bot_or_finrank_gt {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    {M : QPolymatroid F E}
    (hM : IsStrictConvCombOf M (QMatroid.uniform F E k₁).toQPolymatroid
      (QMatroid.uniform F E k₂).toQPolymatroid) (X : Submodule F E) :
    M.IsCyclic X ↔ X = ⊥ ∨ k₁ < Module.finrank F X :=
  (isCyclic_iff_uniform_left hk₁ hk₁₂ hM X).trans (uniform_isCyclic_iff k₁ X)

/-- Specialization of Lemma 6.7 to `uniformPairComb F E k₁ k₂ l` with `0 < l < 1`. -/
theorem uniformPairComb_isCyclic_iff {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) {l : ℚ}
    (hl0 : 0 < l) (hl1 : l < 1) {hl0' : 0 ≤ l} {hl1' : l ≤ 1} (X : Submodule F E) :
    (uniformPairComb F E k₁ k₂ l hl0' hl1').IsCyclic X ↔ X = ⊥ ∨ k₁ < Module.finrank F X :=
  isCyclic_iff_eq_bot_or_finrank_gt hk₁ hk₁₂ (isStrictConvCombOf_uniformPairComb k₁ k₂ hl0 hl1) X

/-- Proposition 6.8: For `1 ≤ k₁ ≤ k₂` and `k₁ < finrank F E`, the cyclic flats of any strict
convex combination of `U_{k₁, n}` and `U_{k₂, n}` are `⊥`, `⊤`, and all subspaces `A` with
`k₁ < finrank F A < k₂`. -/
theorem isCyclicFlat_iff_uniform_pair {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₁n : k₁ < Module.finrank F E) {M : QPolymatroid F E}
    (hM : IsStrictConvCombOf M (QMatroid.uniform F E k₁).toQPolymatroid
      (QMatroid.uniform F E k₂).toQPolymatroid) (X : Submodule F E) :
    M.IsCyclicFlat X ↔ X = ⊥ ∨ X = ⊤ ∨ (k₁ < Module.finrank F X ∧ Module.finrank F X < k₂) := by
  rw [QPolymatroid.isCyclicFlat_def, isFlat_iff_eq_top_or_finrank_lt hk₁₂ hM X,
    isCyclic_iff_eq_bot_or_finrank_gt hk₁ hk₁₂ hM X]
  constructor
  · rintro ⟨htop | hlt, hbot | hgt⟩
    · exact Or.inl hbot
    · exact Or.inr (Or.inl htop)
    · exact Or.inl hbot
    · exact Or.inr (Or.inr ⟨hgt, hlt⟩)
  · rintro (rfl | rfl | ⟨hgt, hlt⟩)
    · exact ⟨Or.inr (by rw [finrank_bot]; omega), Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (by rw [finrank_top]; exact hk₁n)⟩
    · exact ⟨Or.inr hlt, Or.inr hgt⟩

/-- Specialization of Proposition 6.8 to `uniformPairComb F E k₁ k₂ l` with `0 < l < 1`. -/
theorem uniformPairComb_isCyclicFlat_iff {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₁n : k₁ < Module.finrank F E) {l : ℚ} (hl0 : 0 < l) (hl1 : l < 1)
    {hl0' : 0 ≤ l} {hl1' : l ≤ 1} (X : Submodule F E) :
    (uniformPairComb F E k₁ k₂ l hl0' hl1').IsCyclicFlat X ↔
      X = ⊥ ∨ X = ⊤ ∨ (k₁ < Module.finrank F X ∧ Module.finrank F X < k₂) :=
  isCyclicFlat_iff_uniform_pair hk₁ hk₁₂ hk₁n (isStrictConvCombOf_uniformPairComb k₁ k₂ hl0 hl1) X

end CyclicFlats

/-! ### 4. Concrete Binary Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for Theorem 6.1 on `Fin 6 → ZMod 2` (`k₁ = 2`, `k₂ = 3`, `l = 1/3`,
`μ = 3 = ⌈6/2⌉`, with `k₁ + k₂ = 5 < 6`). -/
theorem witness_thm61_zmod2 :
    let M := uniformPairComb (ZMod 2) (Fin 6 → ZMod 2) 2 3 (1 / 3) (by norm_num) (by norm_num)
    M.IsDenominator 3 ∧ (∀ X : Submodule (ZMod 2) (Fin 6 → ZMod 2), M.IsMuIndep 3 X) ∧
      2 + 3 < Module.finrank (ZMod 2) (Fin 6 → ZMod 2) := by
  intro M
  have hceil : Nat.ceil ((Module.finrank (ZMod 2) (Fin 6 → ZMod 2) : ℚ) / (2 : ℚ)) ≤ 3 := by
    rw [Module.finrank_fin_fun]; exact Nat.ceil_le.mpr (by norm_num)
  refine ⟨uniformPairComb_isDenominator 2 3 (by norm_num) (by norm_num) (a := 1) (μ := 3)
      (by omega) (by omega) (by norm_num),
    uniformPairComb_isMuIndep_of_ceil_le (k₁ := 2) (k₂ := 3) (by omega) (by omega) (a := 1)
      (μ := 3) (by omega) (by omega) (by norm_num) hceil,
    by rw [Module.finrank_fin_fun]; omega⟩

/-- Non-vacuity witness for Theorem 6.2 on `Fin 5 → ZMod 2` (`k₁ = 2`, `k₂ = 3`, `l = 1/2`,
`μ = 2 < ⌈5/2⌉`, with `5 ≤ 2 + 3`). -/
theorem witness_thm62_zmod2 :
    let M := uniformPairComb (ZMod 2) (Fin 5 → ZMod 2) 2 3 (1 / 2) (by norm_num) (by norm_num)
    M.IsDenominator 2 ∧ (∀ X : Submodule (ZMod 2) (Fin 5 → ZMod 2), M.IsMuIndep 2 X) ∧
      2 < Nat.ceil ((Module.finrank (ZMod 2) (Fin 5 → ZMod 2) : ℚ) / 2) := by
  intro M
  refine ⟨uniformPairComb_isDenominator 2 3 (by norm_num) (by norm_num) (a := 1) (μ := 2)
      (by omega) (by omega) (by norm_num),
    uniformPairComb_isMuIndep_of_finrank_le_add (k₁ := 2) (k₂ := 3) (by omega)
      (by rw [Module.finrank_fin_fun]) (a := 1) (μ := 2) (by omega) (by omega) (by norm_num), ?_⟩
  rw [Module.finrank_fin_fun]; exact Nat.lt_ceil.mpr (by norm_num)

/-- Non-vacuity witness for Theorem 6.5 on `Fin 5 → ZMod 2` with equal weights `1/3, 1/3, 1/3`
and `μ = lcm(3, 3, 3) = 3 ≥ ⌈5/2⌉`. -/
theorem witness_thm65_zmod2 :
    let a : Fin (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 2) → ℕ := fun _ ↦ 1
    let b : Fin (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 2) → ℕ := fun _ ↦ 3
    ∃ hsum : ∑ i : Fin (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 2),
        (a i : ℚ) / (b i : ℚ) = 1,
      let M := uniformFlagComb (ZMod 2) (Fin 5 → ZMod 2) a b hsum
      Finset.univ.lcm b = 3 ∧ M.IsDenominator 3 ∧
        ∀ X : Submodule (ZMod 2) (Fin 5 → ZMod 2), M.IsMuIndep 3 X := by
  intro a b
  have hsum : ∑ _i : Fin (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 2),
      ((1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Module.finrank_fin_fun]
    norm_num
  have hlcm : Finset.univ.lcm b = 3 := Nat.dvd_antisymm (Finset.lcm_dvd fun _ _ ↦ dvd_rfl)
    (Finset.dvd_lcm (Finset.mem_univ ⟨0, by rw [Module.finrank_fin_fun]; omega⟩))
  have hden := uniformFlagComb_isDenominator a b (fun _ ↦ by dsimp [b]; omega) hsum
  have hceil : Nat.ceil ((Module.finrank (ZMod 2) (Fin 5 → ZMod 2) : ℚ) / 2) ≤
      Finset.univ.lcm b := by
    rw [hlcm, Module.finrank_fin_fun]; exact Nat.ceil_le.mpr (by norm_num)
  have hind := uniformFlagComb_isMuIndep_of_ceil_le (by rw [Module.finrank_fin_fun])
    a b (fun _ ↦ by dsimp [a]; omega) (fun _ ↦ by dsimp [a, b]; omega) hsum hceil
  rw [hlcm] at hden hind; exact ⟨hsum, hlcm, by simpa using hden, by simpa using hind⟩

/-- Non-vacuity witness for Proposition 6.8 on `Fin 5 → ZMod 2` (`k₁ = 2`, `k₂ = 4`, `l = 1/2`),
exhibiting an explicit `3`-dimensional cyclic flat `A` that is a cyclic flat of neither `U_{2,5}`
nor `U_{4,5}`. -/
theorem witness_prop68_zmod2 :
    let M := uniformPairComb (ZMod 2) (Fin 5 → ZMod 2) 2 4 (1 / 2) (by norm_num) (by norm_num)
    let f : Fin 3 → (Fin 5 → ZMod 2) :=
      fun i ↦ Pi.basisFun (ZMod 2) (Fin 5) (Fin.castLE (by omega) i)
    let A : Submodule (ZMod 2) (Fin 5 → ZMod 2) := Submodule.span (ZMod 2) (Set.range f)
    Module.finrank (ZMod 2) A = 3 ∧ M.IsCyclicFlat A ∧
      ¬ (QMatroid.uniform (ZMod 2) (Fin 5 → ZMod 2) 2).IsCyclicFlat A ∧
      ¬ (QMatroid.uniform (ZMod 2) (Fin 5 → ZMod 2) 4).IsCyclicFlat A := by
  intro M f A
  have hli : LinearIndependent (ZMod 2) f :=
    (Pi.basisFun (ZMod 2) (Fin 5)).linearIndependent.comp _ (Fin.castLE_injective _)
  have hdimA : Module.finrank (ZMod 2) A = 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hneBot : A ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdimA; omega
  have hneTop : A ≠ ⊤ := fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun] at hdimA; omega
  refine ⟨hdimA, ?_, ?_, ?_⟩
  · rw [uniformPairComb_isCyclicFlat_iff (k₁ := 2) (k₂ := 4) (by omega) (by omega)
      (by rw [Module.finrank_fin_fun]; omega) (by norm_num) (by norm_num)]
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rw [QMatroid.uniform_isCyclicFlat_iff 2 (by omega) (by rw [Module.finrank_fin_fun]; omega)]
    rintro (h | h) <;> [exact hneBot h; exact hneTop h]
  · rw [QMatroid.uniform_isCyclicFlat_iff 4 (by omega) (by rw [Module.finrank_fin_fun]; omega)]
    rintro (h | h) <;> [exact hneBot h; exact hneTop h]

end Witnesses

end Papers.arxiv_2505_08018
