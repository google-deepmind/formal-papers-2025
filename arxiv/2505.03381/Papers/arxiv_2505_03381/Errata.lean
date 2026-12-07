/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.BoxCutoff
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.CubePoincare
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.TroisiEmbedding
public import PaperLib.Analysis.Sobolev.AnisotropicW1p.TroisiSharpness

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compiled Source Discrepancies, Counterexamples, and Repaired Statements

This module collects compiling genuine-carrier disproofs and repaired theorems for the three
compiled-source discrepancies in `main.tex` (`arXiv:2505.03381`):

1. **Lemma 2.1 (`\label{lem2.1}`, lines 224--230)**:
   Claims a `q`-independent constant `c(N, p)` for the critical-borderline Troisi embedding
   (`∑ i, (p i)⁻¹ = 1`, `q > 1`). Already for `N = 2`, `p = (2, 2)` on any nonempty bounded open
   `E ⊆ ℝ²`, no `q`-uniform constant exists even on test functions
   (`lem2_1_uniform_const_false_ofTestFunction`), and a single function `u ∈ W^{1,(2,2)}_0(E)` has
   diverging normalized `L^q` norms as `q → ∞` (`lem2_1_single_fun_diverges`). Repaired via the
   explicit `q`-dependent constant `Sobolev.troisiConst N p q` (`lem2_1_repaired`).
2. **Lemma 2.2 (`\label{lem2.2}`, lines 234--239)**:
   Omits the positive-measure guard `|{u = 0} ∩ B_ρ(y)| > 0` in the quotient inequality. On any
   open cube `Q = openCube y ρ` (`2 ≤ N`, `1 ≤ q < ⊤`, `0 < ρ`), `u = W1p.const 1` satisfies
   `volume Z = 0`, `‖W1p.gradient u‖ = 0`, and `‖W1p.value u‖ > 0`, refuting the unguarded quotient
   for every `γ : ℝ` (`lem2_2_unguarded_quotient_false`). Repaired via the cleared-denominator form
   (`lem2_2_repaired_cleared`) and the `0 < volume Z` guarded quotient (`lem2_2_repaired_of_pos`).
3. **Sections 3.1 and 3.6 (`main.tex`, lines 293 and 559)**:
   Line 293 omits `f` and prints `(ρ / ω)^{p_N}` instead of `ρ^{p_N} / ω^{p_N - 1}`; line 559
   writes `ω^{-N} ∫_{B_{ρ/2^{j-1}}} |f|` instead of `ω^{1 - N} ∫_{\Phi '' B_{r_{j-1}}} |f|`.
   An explicit bounded weak solution `u(x) = (x₀ + 5)³ / 100` on `openCube 0 4 ⊆ ℝ²` with
   `p = (3/2, 3)` and `f ≡ -√(3 / 100)` witnesses both failures alongside the valid rescaled
   identity for `anisotropicRescaleSource` (`sec3_rescaling_erratum`).

## Main declarations

* `lem2_1_uniform_const_false_ofTestFunction`, `lem2_1_uniform_const_false`,
  `lem2_1_single_fun_diverges`, `lem2_1_forall_eLpNorm_false`, `lem2_1_forall_toReal_false`,
  `lem2_1_dep_const_toReal_false`, `lem2_1_repaired`, `lem2_1_repaired_toReal`.
* `lem2_2_unguarded_quotient_false`, `lem2_2_unguarded_quotient_false_forall`,
  `lem2_2_repaired_cleared`, `lem2_2_repaired_of_pos`.
* `sec3Exponents`, `sec3Domain`, `sec3Coeff`, `sec3Source`, `sec3SolFun`, `sec3Sol`,
  `sec3TestBump`, `sec3TestFun`, `isAnisotropicExponents_sec3`,
  `isAnisotropicEllipticCoeff_sec3`, `isBoundedWeakSolution_sec3`, `anisotropicBox_sec3_le`,
  `essOscOn_sec3_le`, `sec3_rescaling_erratum`.

## Source correspondence

* `main.tex` (`arXiv:2505.03381`):
  * Lemma 2.1 (`\label{lem2.1}`, lines 224--230): Erratum 1 declarations.
  * Lemma 2.2 (`\label{lem2.2}`, lines 234--239): Erratum 2 declarations.
  * Section 3.1 (`\label{eq3.4}`--`\label{eq3.6}`, line 293) & Section 3.6 (line 559):
    Erratum 3 declarations.

## Formalization notes

See the three compiled-source discrepancies summarized above and formalized below.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

/-! ### Erratum 1: Lemma 2.1 (`q`-Uniformity Failure and Repaired Embedding) -/

section Erratum1

private lemma isAnisotropicExponents_two_two :
    IsAnisotropicExponents (![2, 2] : Fin 2 → ℝ) := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · simp [Fin.sum_univ_two]; norm_num

private lemma finTwo_two_two_eq : (![2, 2] : Fin 2 → ℝ) = fun _ ↦ (2 : ℝ) := by
  ext i; fin_cases i <;> rfl

private lemma unitCubeFinTwo_nonempty_bounded :
    (openCube (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (openCube (0 : Fin 2 → ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨⟨0, (mem_openCube_iff_forall one_pos).2 fun _ ↦ by norm_num⟩, isBounded_openCube 0 1⟩

/-- Disproof of a `q`-uniform Troisi embedding constant on test functions for `N = 2`,
`p = ![2, 2]`, and every nonempty bounded open subset `E ⊆ ℝ²`. -/
theorem lem2_1_uniform_const_false_ofTestFunction
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    let p : Fin 2 → ℝ := ![2, 2]
    IsAnisotropicExponents p ∧
    ¬ ∃ c : ℝ, ∀ (q : ℝ), 1 < q → ∀ φ : 𝓓(E, ℝ),
      let u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1 :=
        W1p.ofTestFunctionₗ volume E 1 φ
      eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
        ENNReal.ofReal c * (volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / q) *
          ∏ i : Fin 2, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            (volume.restrict E) ^ ((2 : ℝ)⁻¹) := by
  refine ⟨isAnisotropicExponents_two_two, fun ⟨c, hc⟩ ↦ ?_⟩
  exact Sobolev.not_exists_uniform_troisi_const_ofTestFunctionₗ hEne hEb
    ⟨c, fun q hq φ ↦ by simpa [Fin.prod_univ_two] using hc q hq φ⟩

/-- Disproof of a `q`-uniform Troisi embedding constant on `W^{1,p}_0(E)` for `N = 2`,
`p = ![2, 2]`, and every nonempty bounded open subset `E ⊆ ℝ²`. -/
theorem lem2_1_uniform_const_false
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    let p : Fin 2 → ℝ := ![2, 2]
    IsAnisotropicExponents p ∧
    ¬ ∃ c : ℝ, ∀ (q : ℝ), 1 < q →
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1,
        MemAnisotropicW1p0 E p u →
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
            ENNReal.ofReal c * (volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / q) *
              ∏ i : Fin 2, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
                (volume.restrict E) ^ ((2 : ℝ)⁻¹) := by
  refine ⟨isAnisotropicExponents_two_two, fun ⟨c, hc⟩ ↦ ?_⟩
  apply Sobolev.not_exists_uniform_troisi_const hEne hEb
  refine ⟨c, fun q hq u hu ↦ ?_⟩
  rw [← finTwo_two_two_eq] at hu
  simpa [Fin.prod_univ_two] using hc q hq u hu

/-- Single-function `L^q`-divergence witness in `W^{1,(2,2)}_0(E)` on any nonempty bounded open
subset `E ⊆ ℝ²`. -/
theorem lem2_1_single_fun_diverges
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    let p : Fin 2 → ℝ := ![2, 2]
    IsAnisotropicExponents p ∧
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1,
      MemAnisotropicW1p0 E p u ∧
      Tendsto (fun q : ℝ ↦
        ((volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (-(1 / q)) *
          eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal)
        atTop atTop := by
  refine ⟨isAnisotropicExponents_two_two, ?_⟩
  obtain ⟨u, hu, ht⟩ := Sobolev.exists_anisotropicW1p0_tendsto_atTop hEne hEb
  rw [← finTwo_two_two_eq] at hu
  exact ⟨u, hu, ht⟩

private lemma not_uniform_toReal_finTwo
    {E : Opens (EuclideanSpace ℝ (Fin 2))}
    (hEne : (E : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin 2)))) :
    ¬ ∃ c : ℝ, ∀ (q : ℝ), 1 < q →
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) E 1,
        MemAnisotropicW1p0 E (![2, 2] : Fin 2 → ℝ) u →
          (eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal ≤
            c * volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ^ (1 / q) *
              ∏ i : Fin 2, (eLpNorm (partialDeriv i u) (ENNReal.ofReal ((![2, 2] : Fin 2 → ℝ) i))
                (volume.restrict E)).toReal ^ ((2 : ℝ)⁻¹) := by
  rintro ⟨c, hc⟩
  have hp := isAnisotropicExponents_two_two
  apply (lem2_1_uniform_const_false hEne hEb).2
  refine ⟨max c 0, fun q hq u hu ↦ ?_⟩
  have hval_top : eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≠ ⊤ :=
    (hu.memLp_value_of_critical (by norm_num) hEb hp.one_lt hp.sum_inv_eq_one
      hq.le).eLpNorm_lt_top.ne
  have hbound :
      (eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal ≤
        max c 0 * volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ^ (1 / q) *
          ∏ i : Fin 2, (eLpNorm (partialDeriv i u) (ENNReal.ofReal ((![2, 2] : Fin 2 → ℝ) i))
            (volume.restrict E)).toReal ^ ((2 : ℝ)⁻¹) :=
    (hc q hq u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
  have hof := ENNReal.ofReal_le_ofReal hbound
  rw [ENNReal.ofReal_toReal hval_top] at hof
  refine hof.trans_eq ?_
  have hvol_eq : ENNReal.ofReal (volume.real (E : Set (EuclideanSpace ℝ (Fin 2))) ^ (1 / q)) =
      (volume (E : Set (EuclideanSpace ℝ (Fin 2)))) ^ (1 / q) := by
    rw [measureReal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hEb.measure_lt_top.ne]
  have hprod_eq :
      ENNReal.ofReal (∏ i : Fin 2,
        (eLpNorm (partialDeriv i u) (ENNReal.ofReal ((![2, 2] : Fin 2 → ℝ) i))
          (volume.restrict E)).toReal ^ ((2 : ℝ)⁻¹)) =
        ∏ i : Fin 2, eLpNorm (partialDeriv i u) (ENNReal.ofReal ((![2, 2] : Fin 2 → ℝ) i))
          (volume.restrict E) ^ ((2 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (hu.memLp_partialDeriv i).eLpNorm_lt_top.ne]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (le_max_right c 0),
    hvol_eq, hprod_eq]

/-- Universal quantifier negation of the `q`-uniform Troisi inequality in `ℝ≥0∞` form. -/
theorem lem2_1_forall_eLpNorm_false :
    ¬ ∃ c : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (E : Opens (EuclideanSpace ℝ (Fin N))),
      (E : Set (EuclideanSpace ℝ (Fin N))).Nonempty →
      Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ p : Fin N → ℝ, IsAnisotropicExponents p → ∀ q : ℝ, 1 < q →
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1, MemAnisotropicW1p0 E p u →
        eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
          ENNReal.ofReal c * (volume (E : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / q) *
            ∏ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
              (volume.restrict E) ^ ((N : ℝ)⁻¹) := by
  rintro ⟨c, hc⟩
  have ⟨hQne, hQb⟩ := unitCubeFinTwo_nonempty_bounded
  exact (lem2_1_uniform_const_false hQne hQb).2
    ⟨c, fun q hq u hu ↦ hc 2 (le_refl 2) _ hQne hQb _ isAnisotropicExponents_two_two q hq u hu⟩

/-- Universal quantifier negation of the `q`-uniform Troisi inequality in `.toReal` norm form. -/
theorem lem2_1_forall_toReal_false :
    ¬ ∃ c : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ (E : Opens (EuclideanSpace ℝ (Fin N))),
      (E : Set (EuclideanSpace ℝ (Fin N))).Nonempty →
      Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))) →
      ∀ p : Fin N → ℝ, IsAnisotropicExponents p → ∀ q : ℝ, 1 < q →
      ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1, MemAnisotropicW1p0 E p u →
        (eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal ≤
          c * volume.real (E : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / q) *
            ∏ i : Fin N, (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
              (volume.restrict E)).toReal ^ ((N : ℝ)⁻¹) := by
  rintro ⟨c, hc⟩
  have ⟨hQne, hQb⟩ := unitCubeFinTwo_nonempty_bounded
  exact not_uniform_toReal_finTwo hQne hQb
    ⟨c, fun q hq u hu ↦ hc 2 (le_refl 2) _ hQne hQb _ isAnisotropicExponents_two_two q hq u hu⟩

/-- Even allowing the constant `c` to depend on `(N, p)`, no `q`-uniform constant exists for the
critical Troisi embedding in `.toReal` norm form. -/
theorem lem2_1_dep_const_toReal_false :
    ¬ ∀ (N : ℕ), 2 ≤ N → ∀ p : Fin N → ℝ, IsAnisotropicExponents p →
      ∃ c : ℝ, ∀ (E : Opens (EuclideanSpace ℝ (Fin N))),
        (E : Set (EuclideanSpace ℝ (Fin N))).Nonempty →
        Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ q : ℝ, 1 < q → ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1,
          MemAnisotropicW1p0 E p u →
            (eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal ≤
              c * volume.real (E : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / q) *
                ∏ i : Fin N, (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
                  (volume.restrict E)).toReal ^ ((N : ℝ)⁻¹) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 (le_refl 2) (![2, 2] : Fin 2 → ℝ) isAnisotropicExponents_two_two
  have ⟨hQne, hQb⟩ := unitCubeFinTwo_nonempty_bounded
  exact not_uniform_toReal_finTwo hQne hQb ⟨c, hc _ hQne hQb⟩

/-- Repaired Troisi–Ven-Tuan anisotropic Sobolev embedding in `ℝ≥0∞` form with explicit
`q`-dependent constant `Sobolev.troisiConst N p q > 0`. -/
theorem lem2_1_repaired {N : ℕ} {E : Opens (EuclideanSpace ℝ (Fin N))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {q : ℝ} (hq : 1 ≤ q)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1}
    (hu : MemAnisotropicW1p0 E p u) :
    0 < Sobolev.troisiConst N p q ∧
    MemLp (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ∧
    eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E) ≤
      ENNReal.ofReal (Sobolev.troisiConst N p q) *
        (volume (E : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / q) *
        ∏ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
          (volume.restrict E) ^ ((N : ℝ)⁻¹) :=
  ⟨Sobolev.troisiConst_pos hp.two_le_dim hp.one_lt q,
    hu.memLp_and_eLpNorm_le hp.two_le_dim hEb hp.one_lt hp.sum_inv_eq_one hq⟩

/-- Repaired Troisi–Ven-Tuan anisotropic Sobolev embedding in `.toReal` norm form with explicit
`q`-dependent constant `Sobolev.troisiConst N p q`. -/
theorem lem2_1_repaired_toReal {N : ℕ} {E : Opens (EuclideanSpace ℝ (Fin N))}
    (hEb : Bornology.IsBounded (E : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} (hp : IsAnisotropicExponents p) {q : ℝ} (hq : 1 ≤ q)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) E 1}
    (hu : MemAnisotropicW1p0 E p u) :
    (eLpNorm (W1p.value u) (ENNReal.ofReal q) (volume.restrict E)).toReal ≤
      Sobolev.troisiConst N p q *
        volume.real (E : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / q) *
        ∏ i : Fin N, (eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
          (volume.restrict E)).toReal ^ ((N : ℝ)⁻¹) := by
  have hc_pos := Sobolev.troisiConst_pos hp.two_le_dim hp.one_lt q
  have hle := (lem2_1_repaired hEb hp hq hu).2.2
  have hrhs_top :
      ENNReal.ofReal (Sobolev.troisiConst N p q) *
          (volume (E : Set (EuclideanSpace ℝ (Fin N)))) ^ (1 / q) *
          ∏ i : Fin N, eLpNorm (partialDeriv i u) (ENNReal.ofReal (p i))
            (volume.restrict E) ^ ((N : ℝ)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEb.measure_lt_top.ne))
      (ENNReal.prod_ne_top fun i _ ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (hu.memLp_partialDeriv i).eLpNorm_lt_top.ne)
  have h := ENNReal.toReal_mono hrhs_top hle
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hc_pos.le, ENNReal.toReal_prod, ← measureReal_def] using h

end Erratum1

/-! ### Erratum 2: Lemma 2.2 (Null Zero Sets and Repaired Cube Poincaré Inequalities) -/

section Erratum2

/-- Explicit counterexample `u = W1p.const 1` on `openCube y ρ` (`2 ≤ N`, `1 ≤ q < ⊤`, `0 < ρ`)
exhibiting `volume Z = 0`, `‖W1p.gradient u‖ = 0`, `‖W1p.value u‖ > 0`, refutation of the
unguarded quotient inequality in both `ℝ` and `ℝ≥0∞` for every `γ : ℝ`, cleared-denominator
satisfaction, and membership of `W1p.ofExponentLE _ u` (and `W1p.const 1`) in
`MemAnisotropicW1p Q p`. -/
theorem lem2_2_unguarded_quotient_false
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    let Q : Opens (EuclideanSpace ℝ (Fin N)) := openCube y ρ
    let Qs : Set (EuclideanSpace ℝ (Fin N)) := Q
    let _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin N))).restrict Qs) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube y ρ).measure_lt_top.ne
    let u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) Q q := W1p.const 1
    let Z : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ Qs | W1p.value u x = 0}
    volume Z = 0 ∧ eLpNorm (W1p.gradient u) q (volume.restrict Qs) = 0 ∧
    ‖W1p.gradient u‖ = 0 ∧ 0 < eLpNorm (W1p.value u) q (volume.restrict Qs) ∧
    0 < ‖W1p.value u‖ ∧
    (∀ γ : ℝ, ¬ (‖W1p.value u‖ ≤
      γ * (volume.real Qs / volume.real Z ^ (1 - (N : ℝ)⁻¹)) * ‖W1p.gradient u‖)) ∧
    (∀ γ : ℝ, ¬ (eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
      ENNReal.ofReal γ * (volume Qs / volume Z ^ (1 - (N : ℝ)⁻¹)) *
        eLpNorm (W1p.gradient u) q (volume.restrict Qs))) ∧
    volume Z ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
      ENNReal.ofReal (Sobolev.cubePoincareConst N) * volume Qs *
        eLpNorm (W1p.gradient u) q (volume.restrict Qs) ∧
    (∀ p : Fin N → ℝ, (∀ i, 1 ≤ p i) →
      MemAnisotropicW1p Q p (W1p.ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ q) u) ∧
      MemAnisotropicW1p Q p (W1p.const 1)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin N)
  let Q : Opens E := openCube y ρ
  let _ : IsFiniteMeasure ((volume : Measure E).restrict (Q : Set E)) :=
    isFiniteMeasure_restrict.2 (isBounded_openCube y ρ).measure_lt_top.ne
  let u : W1p (volume : Measure E) Q q := W1p.const 1
  have hQ0 : volume (Q : Set E) ≠ 0 := by
    rw [volume_openCube y hρ, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hQtop : volume (Q : Set E) ≠ ⊤ := (isBounded_openCube y ρ).measure_lt_top.ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hrest0 : (volume : Measure E).restrict (Q : Set E) ≠ 0 := fun h ↦
    hQ0 (by simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply]
      using congrArg (fun ν : Measure E ↦ ν Set.univ) h)
  have hu_ae : ∀ᵐ x ∂volume.restrict (Q : Set E), W1p.value u x = 1 := by
    rw [W1p.value_const]; exact Lp.coeFn_const q (volume.restrict (Q : Set E)) 1
  have hZ0 : volume {x ∈ (Q : Set E) | W1p.value u x = 0} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (ae_iff.1 ((ae_restrict_iff' Q.isOpen.measurableSet).1 hu_ae))
    simp only [Set.mem_ofPred_eq]; intro h; exact one_ne_zero ((h hx.1).symm.trans hx.2)
  have hgrad0 : eLpNorm (W1p.gradient u) q (volume.restrict (Q : Set E)) = 0 := by
    rw [← Lp.eNorm_def, W1p.gradient_const, eNorm_zero]
  have hgrad_norm0 : ‖W1p.gradient u‖ = 0 := by rw [W1p.gradient_const, norm_zero]
  have hval_pos : 0 < eLpNorm (W1p.value u) q (volume.restrict (Q : Set E)) := by
    rw [eLpNorm_congr_ae hu_ae, eLpNorm_const (1 : ℝ) hq0 hrest0]
    simp only [eNorm_one, one_mul, Measure.restrict_apply_univ]
    exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQtop
  have hval_norm_pos : 0 < ‖W1p.value u‖ := by
    rw [Lp.norm_def]; exact ENNReal.toReal_pos hval_pos.ne' (Lp.eLpNorm_lt_top (W1p.value u)).ne
  refine ⟨hZ0, hgrad0, hgrad_norm0, hval_pos, hval_norm_pos,
    fun γ hle ↦ hval_norm_pos.not_ge (by rwa [hgrad_norm0, mul_zero] at hle),
    fun γ hle ↦ hval_pos.not_ge (by rwa [hgrad0, mul_zero] at hle),
    Sobolev.measure_rpow_mul_eLpNorm_value_le_openCube hN hq y hρ u, fun p hp ↦ ⟨?_, ?_⟩⟩
  · refine memAnisotropicW1p_iff.2 ⟨hp, fun i ↦ (MemLp.zero : MemLp (0 : E → ℝ)
      (ENNReal.ofReal (p i)) (volume.restrict (Q : Set E))).ae_eq ?_⟩
    exact ((partialDeriv_ofExponentLE_ae (Fact.out : (1 : ℝ≥0∞) ≤ q) i u).trans
      (by rw [partialDeriv_const]; exact Lp.coeFn_zero ℝ q _)).symm
  · refine memAnisotropicW1p_iff.2 ⟨hp, fun i ↦ (MemLp.zero : MemLp (0 : E → ℝ)
      (ENNReal.ofReal (p i)) (volume.restrict (Q : Set E))).ae_eq ?_⟩
    exact (by rw [partialDeriv_const]; exact Lp.coeFn_zero ℝ 1 _ :
      (partialDeriv i (W1p.const 1 : W1p (volume : Measure E) Q 1) : E → ℝ) =ᵐ[
        volume.restrict (Q : Set E)] (0 : E → ℝ)).symm

/-- Existential negation of the unguarded quotient inequality on `openCube y ρ` via
`Sobolev.exists_cube_poincare_null_zero_set_counterexample`. -/
theorem lem2_2_unguarded_quotient_false_forall
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ γ : ℝ, ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (openCube y ρ) q,
      let Qs : Set (EuclideanSpace ℝ (Fin N)) := openCube y ρ
      let Z := {x ∈ Qs | W1p.value u x = 0}
      ‖W1p.value u‖ ≤
        γ * (volume.real Qs / volume.real Z ^ (1 - (N : ℝ)⁻¹)) * ‖W1p.gradient u‖ := by
  rintro ⟨γ, hγ⟩
  obtain ⟨u, _, _, _, _, _, _, hnot, _, _⟩ :=
    Sobolev.exists_cube_poincare_null_zero_set_counterexample hN hq y hρ
  exact hnot γ (hγ u)

/-- Repaired DiBenedetto cube Poincaré inequality in cleared-denominator form (valid unconditionally
even when `volume Z = 0`). -/
theorem lem2_2_repaired_cleared
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (openCube y ρ) q) :
    let Qs : Set (EuclideanSpace ℝ (Fin N)) := openCube y ρ
    let Z := {x ∈ Qs | W1p.value u x = 0}
    0 < Sobolev.cubePoincareConst N ∧
    volume.real Z ^ (1 - (N : ℝ)⁻¹) * ‖W1p.value u‖ ≤
      Sobolev.cubePoincareConst N * volume.real Qs * ‖W1p.gradient u‖ ∧
    volume Z ^ (1 - (N : ℝ)⁻¹) * eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
      ENNReal.ofReal (Sobolev.cubePoincareConst N) * volume Qs *
        eLpNorm (W1p.gradient u) q (volume.restrict Qs) :=
  ⟨Sobolev.cubePoincareConst_pos hN,
    Sobolev.measureReal_rpow_mul_norm_value_le_openCube hN hq y hρ u,
    Sobolev.measure_rpow_mul_eLpNorm_value_le_openCube hN hq y hρ u⟩

/-- Repaired DiBenedetto cube Poincaré inequality in guarded quotient form under `0 < volume Z`.
-/
theorem lem2_2_repaired_of_pos
    {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (y : Fin N → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : W1p (volume : Measure (EuclideanSpace ℝ (Fin N))) (openCube y ρ) q)
    (hZ : 0 < volume {x ∈ (openCube y ρ : Set (EuclideanSpace ℝ (Fin N))) |
      W1p.value u x = 0}) :
    let Qs : Set (EuclideanSpace ℝ (Fin N)) := openCube y ρ
    let Z := {x ∈ Qs | W1p.value u x = 0}
    0 < Sobolev.cubePoincareConst N ∧
    ‖W1p.value u‖ ≤
      Sobolev.cubePoincareConst N * (volume.real Qs / volume.real Z ^ (1 - (N : ℝ)⁻¹)) *
        ‖W1p.gradient u‖ ∧
    eLpNorm (W1p.value u) q (volume.restrict Qs) ≤
      ENNReal.ofReal (Sobolev.cubePoincareConst N) * (volume Qs / volume Z ^ (1 - (N : ℝ)⁻¹)) *
        eLpNorm (W1p.gradient u) q (volume.restrict Qs) :=
  ⟨Sobolev.cubePoincareConst_pos hN,
    Sobolev.norm_value_le_openCube_of_pos hN hq y hρ u hZ,
    Sobolev.eLpNorm_value_le_openCube_of_pos hN hq y hρ u hZ⟩

end Erratum2

/-! ### Erratum 3: Sections 3.1 & 3.6 (Rescaled Source Scaling Discrepancy) -/

section Erratum3

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Critical two-dimensional anisotropic exponents `p = ![3 / 2, 3]`. -/
@[expose] def sec3Exponents : Fin 2 → ℝ := ![3 / 2, 3]

/-- Definitional formula for `sec3Exponents`. -/
theorem sec3Exponents_def : sec3Exponents = ![3 / 2, 3] := rfl

/-- Ambient open cube `Ω = openCube 0 4 ⊆ ℝ²` for the Section 3 counterexample. -/
@[expose] def sec3Domain : Opens E₂ := openCube (0 : Fin 2 → ℝ) 4

/-- Definitional formula for `sec3Domain`. -/
theorem sec3Domain_def : sec3Domain = openCube (0 : Fin 2 → ℝ) 4 := rfl

/-- Anisotropic `p`-Laplacian coefficients `aᵢ(x, ξ) = |ξᵢ|^{pᵢ - 2} ξᵢ` (`0` if `ξᵢ = 0`). -/
@[expose] def sec3Coeff (i : Fin 2) (_x ξ : E₂) : ℝ :=
  if ξ i = 0 then 0 else |ξ i| ^ (sec3Exponents i - 2) * ξ i

/-- Constant nonzero source `f(x) = -√(3 / 100)` for the Section 3 bounded weak solution. -/
@[expose] def sec3Source (_x : E₂) : ℝ := -Real.sqrt (3 / 100)

/-- Definitional formula for `sec3Source`. -/
theorem sec3Source_def (x : E₂) : sec3Source x = -Real.sqrt (3 / 100) := rfl

/-- Smooth function `uFun(x) = (x₀ + 5)³ / 100` solving `-div(a(x, ∇u)) = -√(3 / 100)` on
`sec3Domain`. -/
@[expose] def sec3SolFun (x : E₂) : ℝ := (1 / 100 : ℝ) * (x 0 + 5) ^ 3

/-- Definitional formula for `sec3SolFun`. -/
theorem sec3SolFun_def (x : E₂) : sec3SolFun x = (1 / 100 : ℝ) * (x 0 + 5) ^ 3 := rfl

/-- Critical exponent conditions `1 < pᵢ`, monotonicity, and `∑ pᵢ⁻¹ = 1` for `sec3Exponents`. -/
theorem isAnisotropicExponents_sec3 : IsAnisotropicExponents sec3Exponents := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [sec3Exponents], fun i j hij ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [sec3Exponents]
  · simp [sec3Exponents, Fin.sum_univ_two]; norm_num

private lemma pMax_sec3 : pMax (by norm_num : 1 ≤ 2) sec3Exponents = 3 := rfl

/-- Elliptic structure verification `IsAnisotropicEllipticCoeff` with constants `K₁ = K₂ = 1`. -/
theorem isAnisotropicEllipticCoeff_sec3 :
    IsAnisotropicEllipticCoeff sec3Domain sec3Coeff sec3Exponents 1 1 where
  measurable i := by
    have hcoord : Continuous fun q : E₂ × E₂ ↦ q.2 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).continuous.comp continuous_snd
    have hfun : Measurable fun q : E₂ × E₂ ↦ sec3Coeff i q.1 q.2 :=
      Measurable.ite (isClosed_singleton.preimage hcoord).measurableSet measurable_const
        ((hcoord.abs.measurable.pow_const _).mul hcoord.measurable)
    exact Measurable.ite (sec3Domain.isOpen.measurableSet.preimage measurable_fst)
      hfun measurable_const
  k1_pos := zero_lt_one
  k2_pos := zero_lt_one
  exponents := isAnisotropicExponents_sec3
  coercive x _ ξ := by
    rw [one_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [sec3Coeff]; split_ifs with hξ
    · rw [hξ, zero_mul, abs_zero, Real.zero_rpow (isAnisotropicExponents_sec3.pos i).ne']
    · have hsq : ξ i * ξ i = |ξ i| ^ (2 : ℝ) := by rw [← sq, ← sq_abs, Real.rpow_two]
      rw [mul_assoc, hsq, ← Real.rpow_add (abs_pos.2 hξ), sub_add_cancel]
  growth x _ ξ i := by
    rw [one_mul]; dsimp only [sec3Coeff]; split_ifs with hξ
    · rw [abs_zero]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    · have hexp1 : 0 ≤ 1 - (sec3Exponents i)⁻¹ :=
        sub_nonneg.2 (isAnisotropicExponents_sec3.inv_lt_one i).le
      have hexp2 : sec3Exponents i - 2 + 1 = sec3Exponents i * (1 - (sec3Exponents i)⁻¹) := by
        field_simp [(isAnisotropicExponents_sec3.pos i).ne']; ring
      calc |(|ξ i| ^ (sec3Exponents i - 2) * ξ i)|
          = |ξ i| ^ (sec3Exponents i - 2) * |ξ i| ^ (1 : ℝ) := by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_one]
        _ = |ξ i| ^ (sec3Exponents i - 2 + 1) := (Real.rpow_add (abs_pos.2 hξ) _ _).symm
        _ = (|ξ i| ^ sec3Exponents i) ^ (1 - (sec3Exponents i)⁻¹) := by
            rw [hexp2, ← Real.rpow_mul (abs_nonneg _)]
        _ ≤ (∑ j : Fin 2, |ξ j| ^ sec3Exponents j) ^ (1 - (sec3Exponents i)⁻¹) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Finset.single_le_sum
              (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)) hexp1

private lemma contDiff_sec3SolFun : ContDiff ℝ 1 sec3SolFun := by
  unfold sec3SolFun
  exact contDiff_const.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).add contDiff_const).pow 3)

private lemma gradient_sec3SolFun (x : E₂) :
    ∇ sec3SolFun x =
      (3 / 100 * (x 0 + 5) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let ℓ₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  have h2 : HasFDerivAt sec3SolFun ((3 / 100 * (x 0 + 5) ^ 2) • ℓ₀) x := by
    have hpow := (((ℓ₀.hasFDerivAt (x := x)).add_const 5).pow 3).const_mul (1 / 100 : ℝ)
    refine hpow.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, ℓ₀, EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hℓ : ℓ₀ = innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    ext v
    simp [ℓ₀, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      EuclideanSpace.single]
  rw [hℓ, ← map_smul] at h2
  exact (hasGradientAt_iff_hasFDerivAt.2 h2).gradient

private lemma exists_sec3Sol :
    ∃ v : W1p (volume : Measure E₂) sec3Domain 1,
      W1p.value v =ᵐ[volume.restrict (sec3Domain : Set E₂)] sec3SolFun ∧
      W1p.gradient v =ᵐ[volume.restrict (sec3Domain : Set E₂)] ∇ sec3SolFun :=
  W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
    contDiff_sec3SolFun.contDiffOn (isBounded_openCube (0 : Fin 2 → ℝ) 4).isCompact_closure
    subset_closure (Set.subset_univ _)

/-- Sobolev representative `u ∈ W^{1,1}(Ω)` of `sec3SolFun` on `sec3Domain`. -/
def sec3Sol : W1p (volume : Measure E₂) sec3Domain 1 :=
  exists_sec3Sol.choose

/-- `sec3Sol` agrees almost everywhere on `sec3Domain` with `sec3SolFun`. -/
theorem value_sec3Sol_ae :
    (W1p.value sec3Sol : E₂ → ℝ) =ᵐ[volume.restrict (sec3Domain : Set E₂)] sec3SolFun :=
  exists_sec3Sol.choose_spec.1

/-- `W1p.gradient sec3Sol` agrees almost everywhere on `sec3Domain` with `∇ sec3SolFun`. -/
theorem gradient_sec3Sol_ae :
    (W1p.gradient sec3Sol : E₂ → E₂) =ᵐ[volume.restrict (sec3Domain : Set E₂)] ∇ sec3SolFun :=
  exists_sec3Sol.choose_spec.2

private lemma sec3Flux_ae_eq (i : Fin 2) :
    (fun x : E₂ ↦ sec3Coeff i x (W1p.gradient sec3Sol x)) =ᵐ[
        volume.restrict (sec3Domain : Set E₂)]
      fun x : E₂ ↦ if i = 0 then Real.sqrt (3 / 100) * (x 0 + 5) else 0 := by
  filter_upwards [gradient_sec3Sol_ae,
    ae_restrict_mem sec3Domain.isOpen.measurableSet] with x hgrad hx
  have hx0 : -4 < x 0 := by
    have h1 := (abs_lt.1 ((mem_openCube_iff_forall (by norm_num)).1 hx 0)).1
    change -4 < x 0 - 0 at h1; linarith
  have hx_pos : 0 < x 0 + 5 := by linarith
  rw [hgrad, gradient_sec3SolFun]
  fin_cases i
  · have ht_pos : 0 < (3 / 100 : ℝ) * (x 0 + 5) ^ 2 := by positivity
    have hcoord :
        ((3 / 100 * (x 0 + 5) ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 =
          (3 / 100 : ℝ) * (x 0 + 5) ^ 2 := by
      simp [EuclideanSpace.single]
    have hexp0 : sec3Exponents 0 = 3 / 2 := rfl
    simp only [Fin.zero_eta, ↓reduceIte, sec3Coeff, hcoord, ht_pos.ne', abs_of_pos ht_pos, hexp0]
    have hpow :
        ((3 / 100 : ℝ) * (x 0 + 5) ^ 2) ^ (3 / 2 - 2 : ℝ) * ((3 / 100 : ℝ) * (x 0 + 5) ^ 2) =
          Real.sqrt ((3 / 100 : ℝ) * (x 0 + 5) ^ 2) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((3 / 100 : ℝ) * (x 0 + 5) ^ 2)]
      rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; norm_num
    rw [hpow, Real.sqrt_mul (by norm_num), Real.sqrt_sq hx_pos.le]
  · simp [sec3Coeff, EuclideanSpace.single, Fin.isValue]

/-- `sec3Sol` is a bounded weak solution to `-div(sec3Coeff(x, ∇u)) = -√(3 / 100)` on
`sec3Domain` with `L^∞` bound `M = 8`. -/
theorem isBoundedWeakSolution_sec3 :
    IsBoundedWeakSolution sec3Domain sec3Coeff sec3Exponents 8 sec3Source sec3Sol := by
  refine ⟨by norm_num, ?_, memAnisotropicW1p_iff.2 ⟨isAnisotropicExponents_sec3.one_le, ?_⟩,
    fun φ hφ _ _ ↦ ?_⟩
  · filter_upwards [value_sec3Sol_ae,
      ae_restrict_mem sec3Domain.isOpen.measurableSet] with x hx hxΩ
    have hx0 : |x.ofLp 0 - 0| < 4 := (mem_openCube_iff_forall (by norm_num)).1 hxΩ 0
    have hlt := abs_lt.1 hx0
    have hx0_lo : -4 < x 0 - 0 := hlt.1
    have hx0_hi : x 0 - 0 < 4 := hlt.2
    have hx_nn : 0 ≤ x 0 + 5 := by linarith
    have hx_hi : x 0 + 5 ≤ 9 := by linarith
    rw [hx, sec3SolFun, abs_of_nonneg (by positivity)]
    linarith [pow_le_pow_left₀ hx_nn hx_hi 3]
  · intro i
    have hcont : Continuous fun x : E₂ ↦ (∇ sec3SolFun x) i := by
      simp_rw [gradient_sec3SolFun, PiLp.smul_apply, smul_eq_mul]
      exact (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.add
        continuous_const).pow 2)).mul continuous_const
    have hmem : MemLp (fun x : E₂ ↦ (∇ sec3SolFun x) i) (ENNReal.ofReal (sec3Exponents i))
        (volume.restrict (sec3Domain : Set E₂)) :=
      hcont.continuousOn.memLp_restrict_of_subset_isCompact
        (isBounded_openCube (0 : Fin 2 → ℝ) 4).isCompact_closure sec3Domain.isOpen.measurableSet
        subset_closure _
    refine hmem.ae_eq ?_
    filter_upwards [partialDeriv_ae i sec3Sol, gradient_sec3Sol_ae] with x h1 h2
    rw [h1, h2]
  · let g : E₂ → ℝ := fun x ↦ Real.sqrt (3 / 100) * (x 0 + 5)
    let e₀ : E₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let ℓ₀ : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    have _ : IsFiniteMeasure (volume.restrict (sec3Domain : Set E₂)) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube (0 : Fin 2 → ℝ) 4).measure_lt_top.ne
    have hg_cont : Continuous g := continuous_const.mul (ℓ₀.continuous.add continuous_const)
    have hg_top : MemLp g ⊤ (volume.restrict (sec3Domain : Set E₂)) := by
      refine MemLp.of_bound hg_cont.aestronglyMeasurable (9 * Real.sqrt (3 / 100)) ?_
      filter_upwards [ae_restrict_mem sec3Domain.isOpen.measurableSet] with x hxΩ
      have hx0 : |x.ofLp 0 - 0| < 4 := (mem_openCube_iff_forall (by norm_num)).1 hxΩ 0
      have hlt := abs_lt.1 hx0
      have hx0_lo : -4 < x 0 - 0 := hlt.1
      have hx0_hi : x 0 - 0 < 4 := hlt.2
      have hx_bnd : |x 0 + 5| ≤ 9 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right hx_bnd (Real.sqrt_nonneg _)
    have hf_top : MemLp sec3Source ⊤ (volume.restrict (sec3Domain : Set E₂)) :=
      memLp_top_const (-Real.sqrt (3 / 100))
    let Φ : W1p (volume : Measure E₂) sec3Domain 1 →L[ℝ] ℝ :=
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (sec3Domain : Set E₂)) ⊤ 1
          (hg_top.toLp g)).comp (partialDerivL 0) -
        ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (sec3Domain : Set E₂)) ⊤ 1
          (hf_top.toLp sec3Source)).comp W1p.valueL
    have hΦ_apply : ∀ w : W1p (volume : Measure E₂) sec3Domain 1,
        Φ w = (∫ x in (sec3Domain : Set E₂), g x * partialDeriv 0 w x ∂volume) -
          ∫ x in (sec3Domain : Set E₂), sec3Source x * W1p.value w x ∂volume := fun w ↦ by
      simp only [Φ, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.lpPairing_eq_integral, partialDerivL_apply, W1p.valueL_apply]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hg_top.coeFn_toLp] with x hx; rw [ContinuousLinearMap.mul_apply', hx]
      · refine integral_congr_ae ?_
        filter_upwards [hf_top.coeFn_toLp] with x hx; rw [ContinuousLinearMap.mul_apply', hx]
    have hweak_g : HasWeakLineDerivOn volume sec3Domain g (fun _ ↦ Real.sqrt (3 / 100)) e₀ := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (hg_cont.continuousOn.locallyIntegrableOn sec3Domain.isOpen.measurableSet)
        (locallyIntegrableOn_const _) fun x _ ↦ ?_
      have hfd : HasFDerivAt g (Real.sqrt (3 / 100) • ℓ₀) x :=
        ((ℓ₀.hasFDerivAt (x := x)).add_const 5).const_mul (Real.sqrt (3 / 100))
      have hval : (Real.sqrt (3 / 100) • ℓ₀) e₀ = Real.sqrt (3 / 100) := by
        simp [ℓ₀, e₀, EuclideanSpace.single]
      exact hval ▸ hfd.hasLineDerivAt e₀
    have hker : (w1p0Submodule (volume : Measure E₂) sec3Domain 1 : Set _) ⊆
        (LinearMap.ker Φ.toLinearMap : Set (W1p (volume : Measure E₂) sec3Domain 1)) := by
      refine w1p0Submodule_subset_of_isClosed (ContinuousLinearMap.isClosed_ker Φ) fun ψ ↦ ?_
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hΦ_apply]
      have hibp := hweak_g.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul ψ e₀,
        ← setIntegral_smul_eq_integral_smul ψ] at hibp
      have hlhs : ∫ x in (sec3Domain : Set E₂),
          g x * partialDeriv 0 (W1p.ofTestFunctionₗ volume sec3Domain 1 ψ) x =
          ∫ x in (sec3Domain : Set E₂), lineDeriv ℝ (ψ : E₂ → ℝ) x e₀ • g x := by
        refine integral_congr_ae ?_
        filter_upwards [ofTestFunctionₗ_partialDeriv_ae (q := 1) ψ 0] with x hx
        rw [hx, smul_eq_mul, mul_comm,
          (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      have hrhs : ∫ x in (sec3Domain : Set E₂),
          sec3Source x * W1p.value (W1p.ofTestFunctionₗ volume sec3Domain 1 ψ) x =
          -∫ x in (sec3Domain : Set E₂), (ψ : E₂ → ℝ) x • Real.sqrt (3 / 100) := by
        rw [← integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 1) ψ] with x hx
        rw [hx, smul_eq_mul, sec3Source]; ring
      rw [hlhs, hrhs, hibp]; norm_num
    have hΦ0 : Φ φ = 0 := by
      have hmem := hker hφ.mem_w1p0Submodule
      rwa [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    have hΦ_eq : (∫ x in (sec3Domain : Set E₂), g x * partialDeriv 0 φ x ∂volume) =
        ∫ x in (sec3Domain : Set E₂), sec3Source x * W1p.value φ x ∂volume := by
      rw [hΦ_apply φ] at hΦ0
      exact sub_eq_zero.1 hΦ0
    rw [← hΦ_eq]
    refine integral_congr_ae ?_
    filter_upwards [sec3Flux_ae_eq 0, sec3Flux_ae_eq 1] with x h0 h1
    rw [Fin.sum_univ_two, h0, h1]; simp [g]

/-- Inclusion of the intrinsic rescaled box `B^{(2)}_1(0)` inside `sec3Domain`. -/
theorem anisotropicBox_sec3_le :
    anisotropicBox (by norm_num : 1 ≤ 2) sec3Exponents 2 (0 : E₂) 1 ≤ sec3Domain := by
  refine (anisotropicBox_subset_openCube (by norm_num : 1 ≤ 2) isAnisotropicExponents_sec3 0
    one_pos (by norm_num)).trans ?_
  rw [← openBox_eq_openCube _ one_pos, sec3Domain, ← openBox_eq_openCube _ (by norm_num)]
  exact openBox_mono fun _ ↦ by norm_num

/-- Essential oscillation bound `essOscOn B^{(2)}_1(0) u ≤ 2` (`ω = 2`). -/
theorem essOscOn_sec3_le :
    essOscOn (anisotropicBox (by norm_num : 1 ≤ 2) sec3Exponents 2 (0 : E₂) 1 : Set E₂)
      (W1p.value sec3Sol) ≤ 2 := by
  have hV_ne : volume (anisotropicBox (by norm_num : 1 ≤ 2) sec3Exponents 2 (0 : E₂) 1 :
      Set E₂) ≠ 0 :=
    (volume_anisotropicBox_pos (by norm_num) sec3Exponents two_pos 0 one_pos).ne'
  refine (essOscOn_le_of_ae_mem_Icc hV_ne (a := 64 / 100) (b := 216 / 100) ?_).trans
    (by norm_num)
  have hval := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 anisotropicBox_sec3_le) value_sec3Sol_ae
  filter_upwards [hval,
    ae_restrict_mem (anisotropicBox (by norm_num) sec3Exponents 2 (0 : E₂) 1).isOpen.measurableSet]
    with x hx hxV
  have hx' := anisotropicBox_subset_openCube (by norm_num) isAnisotropicExponents_sec3 0
    one_pos (by norm_num) hxV
  have hx0 : |x.ofLp 0 - 0| < 1 := (mem_openCube_iff_forall one_pos).1 hx' 0
  have hlt := abs_lt.1 hx0
  have hx0_lo : -1 < x 0 - 0 := hlt.1
  have hx0_hi : x 0 - 0 < 1 := hlt.2
  have hlo : (4 : ℝ) ≤ x 0 + 5 := by linarith
  have hhi : x 0 + 5 ≤ 6 := by linarith
  rw [hx, sec3SolFun]
  exact ⟨by linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hlo 3],
    by linarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ x 0 + 5) hhi 3]⟩

/-- Nonnegative test function `φ ∈ C^∞_c(openCube 0 1)` with `0 < ∫_{B₁} φ`. -/
@[expose] def sec3TestBump : 𝓓(openCube (0 : Fin 2 → ℝ) 1, ℝ) :=
  let b : ContDiffBump (0 : E₂) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  ⟨b, b.contDiff, b.hasCompactSupport, by
    rw [b.tsupport_eq]
    intro x hx
    exact ball_subset_openCube (0 : Fin 2 → ℝ) 1 (Metric.closedBall_subset_ball (by norm_num) hx)⟩

/-- Embedded Sobolev test function `sec3TestFun ∈ W^{1,p}_0(openCube 0 1)`. -/
@[expose] def sec3TestFun : W1p (volume : Measure E₂) (openCube (0 : Fin 2 → ℝ) 1) 1 :=
  W1p.ofTestFunctionₗ volume (openCube (0 : Fin 2 → ℝ) 1) 1 sec3TestBump

private lemma setIntegral_abs_const_openCube (r : ℝ) (hr : 0 < r) (c : ℝ) :
    ∫ _x in (openCube (0 : Fin 2 → ℝ) r : Set E₂), |c| = (2 * r) ^ 2 * |c| := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_openCube 0 hr,
    ENNReal.toReal_ofReal (by positivity)]

private lemma sec3RescaleSource_eq (ρ : ℝ) (z : E₂) :
    anisotropicRescaleSource (by norm_num : 1 ≤ 2) sec3Exponents 2 (0 : E₂) ρ 1 sec3Source z =
      -(ρ ^ (3 : ℝ) / 4) * Real.sqrt (3 / 100) := by
  rw [anisotropicRescaleSource_def, pMax_sec3, sec3Source]
  norm_num

private lemma sec3TestFun_admissible :
    MemAnisotropicW1p0 (openCube (0 : Fin 2 → ℝ) 1) sec3Exponents sec3TestFun ∧
    (∀ᵐ x ∂volume.restrict (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), 0 ≤ W1p.value sec3TestFun x) ∧
    (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
      |W1p.value sec3TestFun x| ≤ C) ∧
    0 < ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), W1p.value sec3TestFun x := by
  let b : ContDiffBump (0 : E₂) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_eq : (sec3TestBump : E₂ → ℝ) = b := rfl
  have hmem : MemAnisotropicW1p0 (openCube (0 : Fin 2 → ℝ) 1) sec3Exponents sec3TestFun :=
    MemAnisotropicW1p0.ofTestFunctionₗ isAnisotropicExponents_sec3.one_le sec3TestBump
  have hnonneg : ∀ᵐ x ∂volume.restrict (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
      0 ≤ W1p.value sec3TestFun x := by
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 1) sec3TestBump] with x hx
    dsimp only [sec3TestFun]; rw [hx, hb_eq]; exact b.nonneg' x
  have hbdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
      |W1p.value sec3TestFun x| ≤ C := by
    refine ⟨1, ?_⟩
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 1) sec3TestBump] with x hx
    dsimp only [sec3TestFun]; rw [hx, hb_eq, abs_of_nonneg (b.nonneg' x)]; exact b.le_one
  have hint_pos : 0 < ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), W1p.value sec3TestFun x := by
    have hcongr : ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), W1p.value sec3TestFun x =
        ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), (b : E₂ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 1) sec3TestBump] with x hx
      dsimp only [sec3TestFun]; rw [hx, hb_eq]
    have hball_sub : Metric.ball (0 : E₂) (1 / 4) ⊆
        (openCube (0 : Fin 2 → ℝ) 1 : Set E₂) := fun _ hx ↦
      ball_subset_openCube (0 : Fin 2 → ℝ) 1 (Metric.ball_subset_ball (by norm_num) hx)
    have hint_b : IntegrableOn (b : E₂ → ℝ) (openCube (0 : Fin 2 → ℝ) 1 : Set E₂) volume :=
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).integrableOn
    have hmono := setIntegral_mono_set hint_b (Eventually.of_forall fun _ ↦ b.nonneg' _)
      (Eventually.of_forall hball_sub)
    have hball_eq : ∫ x in Metric.ball (0 : E₂) (1 / 4), (b : E₂ → ℝ) x =
        volume.real (Metric.ball (0 : E₂) (1 / 4)) := by
      have hc : Set.EqOn (b : E₂ → ℝ) (fun _ ↦ 1) (Metric.ball (0 : E₂) (1 / 4)) :=
        fun _ hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      rw [setIntegral_congr_fun measurableSet_ball hc, setIntegral_const, smul_eq_mul, mul_one]
    have hvol_pos : 0 < volume.real (Metric.ball (0 : E₂) (1 / 4)) :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E₂) (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  exact ⟨hmem, hnonneg, hbdd, hint_pos⟩

/-- Concrete witness for the Sections 3.1 & 3.6 scaling errata (`main.tex:293,559`) on
`sec3Sol`:
1. With the corrected prefactor `κ = ρ^{p_N} / ω^{p_N - 1}` (`anisotropicRescaleSource`),
   `anisotropicRescaleMinus` satisfies `IsBoundedWeakSolution` on `B₁ = openCube 0 1` and
   `∫_{B₁} |f̃| = ω^{1 - N} ∫_{B^{(ω)}_ρ} |f|` (`setIntegral_abs_anisotropicRescaleSource`),
   while `∫_{B₁} |f̃| ≠ ω^{-N} ∫_{B^{(ω)}_ρ} |f|`.
2. With the source's printed prefactor `(ρ / ω)^{p_N}` (`main.tex:293`), the weak identity
   `\label{eq3.6}` fails on `sec3TestFun`, and `∫_{B₁} |f̃_src| ≠ ω^{-N} ∫_{B₁} |f|`.
3. For the corrected `f̃`, the `main.tex:559` formula `∫_S |f̃| = ω^{-N} ∫_{B_ρ} |f|` also
   fails both on `S = B_{1/2}` at `ρ = 1` (`j = 1`) and on `S = B₁` at `ρ = 1 / 2`. -/
theorem sec3_rescaling_erratum :
    let hN2 : 1 ≤ 2 := by norm_num
    let B₁ : Opens E₂ := openCube (0 : Fin 2 → ℝ) 1
    let B_half : Opens E₂ := openCube (0 : Fin 2 → ℝ) (1 / 2)
    let V₁ : Opens E₂ := anisotropicBox hN2 sec3Exponents 2 (0 : E₂) 1
    let fTilde : E₂ → ℝ := anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source
    let fTildeSrc : E₂ → ℝ := fun x ↦
      (1 / 2 : ℝ) ^ (3 : ℝ) * sec3Source (anisotropicRescaleMap hN2 sec3Exponents 2 (0 : E₂) 1 x)
    let uTilde : W1p (volume : Measure E₂) B₁ 1 :=
      anisotropicRescaleMinus hN2 sec3Exponents 2 (by norm_num) (0 : E₂) 1 (by norm_num)
        anisotropicBox_sec3_le sec3Sol
    let aTilde := anisotropicRescaleCoeff hN2 sec3Coeff sec3Exponents 2 (0 : E₂) 1 1
    MemAnisotropicW1p0 B₁ sec3Exponents sec3TestFun ∧
    (∀ᵐ x ∂volume.restrict (B₁ : Set E₂), 0 ≤ W1p.value sec3TestFun x) ∧
    (∃ C : ℝ, ∀ᵐ x ∂volume.restrict (B₁ : Set E₂), |W1p.value sec3TestFun x| ≤ C) ∧
    0 < ∫ x in (B₁ : Set E₂), W1p.value sec3TestFun x ∧
    IsBoundedWeakSolution B₁ aTilde sec3Exponents 1 fTilde uTilde ∧
    ∫ x in (B₁ : Set E₂), |fTilde x| =
      (2 : ℝ) ^ (1 - (2 : ℝ)) * ∫ y in (V₁ : Set E₂), |sec3Source y| ∧
    ∫ x in (B₁ : Set E₂), |fTilde x| ≠
      (2 : ℝ) ^ (-(2 : ℝ)) * ∫ y in (V₁ : Set E₂), |sec3Source y| ∧
    ∫ x in (B₁ : Set E₂),
        ∑ i : Fin 2, aTilde i x (W1p.gradient uTilde x) * partialDeriv i sec3TestFun x ≠
      ∫ x in (B₁ : Set E₂), fTildeSrc x * W1p.value sec3TestFun x ∧
    ∫ x in (B₁ : Set E₂), |fTildeSrc x| ≠
      (2 : ℝ) ^ (-(2 : ℝ)) * ∫ y in (B₁ : Set E₂), |sec3Source y| ∧
    ∫ x in (B_half : Set E₂), |fTilde x| ≠
      (2 : ℝ) ^ (-(2 : ℝ)) * ∫ y in (B₁ : Set E₂), |sec3Source y| ∧
    ∫ x in (B₁ : Set E₂),
        |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) (1 / 2) 1 sec3Source x| ≠
      (2 : ℝ) ^ (-(2 : ℝ)) * ∫ y in (B_half : Set E₂), |sec3Source y| := by
  dsimp only
  let hN2 : 1 ≤ 2 := by norm_num
  obtain ⟨hmem, hnonneg, hbdd, hint_pos⟩ := sec3TestFun_admissible
  have hsol := isBoundedWeakSolution_anisotropicRescaleMinus hN2 isBoundedWeakSolution_sec3
    two_pos (0 : E₂) one_pos anisotropicBox_sec3_le essOscOn_sec3_le
  have hL1_eq :
      ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
          |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source x| =
        (2 : ℝ) ^ (1 - (2 : ℝ)) *
          ∫ y in (anisotropicBox hN2 sec3Exponents 2 (0 : E₂) 1 : Set E₂), |sec3Source y| := by
    have h := setIntegral_abs_anisotropicRescaleSource (hN := hN2) isAnisotropicExponents_sec3
      two_pos (0 : E₂) one_pos (Or.inl rfl) sec3Source
      (openCube (0 : Fin 2 → ℝ) 1).isOpen.measurableSet
    rwa [image_openCube_zero_one_anisotropicRescaleMap hN2 sec3Exponents two_pos 0 one_pos] at h
  have hrt : 0 < Real.sqrt (3 / 100) := Real.sqrt_pos.2 (by norm_num)
  have hf_abs : ∀ x : E₂,
      |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source x| =
        |(1 / 4 : ℝ) * Real.sqrt (3 / 100)| := fun x ↦ by
    rw [sec3RescaleSource_eq 1 x, Real.one_rpow, show -(1 / 4 : ℝ) * Real.sqrt (3 / 100) =
      -((1 / 4 : ℝ) * Real.sqrt (3 / 100)) by ring, abs_neg]
  have hf_B1 : ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
      |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source x| =
      Real.sqrt (3 / 100) := by
    simp_rw [hf_abs]; rw [setIntegral_abs_const_openCube 1 one_pos,
      abs_of_nonneg (mul_nonneg (by norm_num) hrt.le)]; ring
  have hV1_int : ∫ y in (anisotropicBox hN2 sec3Exponents 2 (0 : E₂) 1 : Set E₂), |sec3Source y| =
      2 * Real.sqrt (3 / 100) := by
    simp only [sec3Source]
    rw [setIntegral_const, smul_eq_mul, measureReal_def,
      volume_anisotropicBox hN2 isAnisotropicExponents_sec3 two_pos 0 one_pos, pMax_sec3,
      ENNReal.toReal_ofReal (by norm_num), abs_neg, abs_of_nonneg hrt.le]
    ring
  have hB1_int : ∫ y in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), |sec3Source y| =
      4 * Real.sqrt (3 / 100) := by
    simp only [sec3Source]
    rw [setIntegral_abs_const_openCube 1 one_pos, abs_neg, abs_of_nonneg hrt.le]
    ring
  have hBh_int : ∫ y in (openCube (0 : Fin 2 → ℝ) (1 / 2) : Set E₂), |sec3Source y| =
      Real.sqrt (3 / 100) := by
    simp only [sec3Source]
    rw [setIntegral_abs_const_openCube (1 / 2) (by norm_num), abs_neg, abs_of_nonneg hrt.le]
    ring
  have h2neg : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
  refine ⟨hmem, hnonneg, hbdd, hint_pos, hsol, hL1_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_B1, hV1_int, h2neg]; linarith
  · rw [hsol.test_eq hmem hnonneg hbdd]
    have hL : ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
        anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source x *
          W1p.value sec3TestFun x =
        (-(1 / 4 : ℝ) * Real.sqrt (3 / 100)) *
          ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), W1p.value sec3TestFun x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [sec3RescaleSource_eq 1 x, Real.one_rpow])
    have hR : ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
        ((1 / 2 : ℝ) ^ (3 : ℝ) *
            sec3Source (anisotropicRescaleMap hN2 sec3Exponents 2 (0 : E₂) 1 x)) *
          W1p.value sec3TestFun x =
        (-(1 / 8 : ℝ) * Real.sqrt (3 / 100)) *
          ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂), W1p.value sec3TestFun x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; simp only [sec3Source]; norm_num)
    rw [hL, hR]
    intro heq
    have hmul := mul_pos hrt hint_pos
    linarith
  · have h_src : ∫ x in (openCube (0 : Fin 2 → ℝ) 1 : Set E₂),
        |(1 / 2 : ℝ) ^ (3 : ℝ) *
          sec3Source (anisotropicRescaleMap hN2 sec3Exponents 2 (0 : E₂) 1 x)| =
        (1 / 2 : ℝ) * Real.sqrt (3 / 100) := by
      have hpt : ∀ x : E₂, |(1 / 2 : ℝ) ^ (3 : ℝ) *
          sec3Source (anisotropicRescaleMap hN2 sec3Exponents 2 (0 : E₂) 1 x)| =
          |(1 / 8 : ℝ) * Real.sqrt (3 / 100)| := fun _ ↦ by simp only [sec3Source]; norm_num
      simp_rw [hpt]; rw [setIntegral_abs_const_openCube 1 one_pos,
        abs_of_nonneg (mul_nonneg (by norm_num) hrt.le)]; ring
    rw [h_src, hB1_int, h2neg]; linarith
  · have hf_half : ∫ x in (openCube (0 : Fin 2 → ℝ) (1 / 2) : Set E₂),
        |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) 1 1 sec3Source x| =
        (1 / 4 : ℝ) * Real.sqrt (3 / 100) := by
      simp_rw [hf_abs]; rw [setIntegral_abs_const_openCube (1 / 2) (by norm_num),
        abs_of_nonneg (mul_nonneg (by norm_num) hrt.le)]; ring
    rw [hf_half, hB1_int, h2neg]; linarith
  · have hpt : ∀ x : E₂,
        |anisotropicRescaleSource hN2 sec3Exponents 2 (0 : E₂) (1 / 2) 1 sec3Source x| =
          |(1 / 32 : ℝ) * Real.sqrt (3 / 100)| := fun x ↦ by
      rw [sec3RescaleSource_eq (1 / 2) x]; norm_num
    simp_rw [hpt]; rw [setIntegral_abs_const_openCube 1 one_pos,
      abs_of_nonneg (mul_nonneg (by norm_num) hrt.le), hBh_int, h2neg]; linarith

end Erratum3

end Papers.arxiv_2505_03381

end
