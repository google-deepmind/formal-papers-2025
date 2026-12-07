module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.V3LimitRefutations
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Appendix A Formalization: Lemma 8 (`lem:eq1`) and Proposition 1 (`prop:bneq1`)

Formalizes Appendix `\section{Decomposition of the expansion}` (`rhbridge.tex:2676–2800`) of
Pierre Nicodème, *Bounded Discrete Bridges* (`arXiv:2506.02982v3`), using standard Lean axioms
only:

1. Scalar-support projections `polySeriesProjOne` and `scalarSeriesProjOne` (`\stackrel{1}{=}`,
   `rhbridge.tex:2685–2699`).
2. Lemma 8 (`lem:eq1`, `rhbridge.tex:2709–2725`):
   - Literal `z`-derivative caveat for Part (a) (`eq:1uv`, `lemma_eq1_part_a_false_dyckProb`) on
     `dyckProbWalk` when evaluating `dv₁/dz` at `z = 1 - X²` without `dz/dX = -2X` (positive
     proof under `d/dX [v₁(1 - X²)]` is in `Section7Lemma8Positive.lean` as
     `lemma_eq1_part_a_dyckProb`).
   - Refutation of Part (b) (`eq:ShX`, `lemma_eq1_part_b_false`).
   - Positive proof of Part (c) (`eq:eqT`, `lemma_eq1_part_c`) on formal power series over `ℝ[t]`.
   - Literal-equality caveat for Part (d) (`lemma_eq1_part_d_false`, recording the missing `1/2`
     before `\stackrel{1}{=}` in `rhbridge.tex:2723, 2782`; positive proof under `\stackrel{1}{=}`
     at `rhbridge.tex:2769` is in `Section7Lemma8Positive.lean` as `lemma_eq1_part_d`).
3. Proposition 1 (`prop:bneq1`, `rhbridge.tex:2783–2800`):
   - Standard-axiom refutations of the literal LHS limit on `dyckProbWalk`
     (`prop_bneq1_lhs_false_dyckProb`) and `probMotzkinWalk` (`prop_bneq1_lhs_false_probMotzkin`).
   - Exact algebraic mismatch (`prop_bneq1_formula_mismatch`) between `eq:Xfin`, the
     substitution `s^i ↦ He_{k+i-1}`, and the order-2 displayed polynomials (`rhbridge.tex:2797`).
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset Filter

/-! ### Section 1: Scalar-Support Projection `\stackrel{1}{=}` (`rhbridge.tex:2685–2699`) -/

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- Formal scalar-support projection `\stackrel{1}{=}` on `ℝ[t]⟦X⟧`: replaces every nonzero
coefficient of `X^n t^d` by `1` while discarding zero coefficients. -/
noncomputable def polySeriesProjOne (F : PowerSeries (Polynomial ℝ)) :
    PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n => Polynomial.sum (F.coeff n) fun d _ => Polynomial.monomial d (1 : ℝ)

lemma polySeriesProjOne_def (F : PowerSeries (Polynomial ℝ)) :
    polySeriesProjOne F =
      PowerSeries.mk fun n => Polynomial.sum (F.coeff n) fun d _ => Polynomial.monomial d (1 : ℝ)
        := by
  unfold polySeriesProjOne; rfl

@[simp]
lemma polySeriesProjOne_coeff (F : PowerSeries (Polynomial ℝ)) (n : ℕ) :
    (polySeriesProjOne F).coeff n =
      Polynomial.sum (F.coeff n) fun d _ => Polynomial.monomial d (1 : ℝ) := by
  rw [polySeriesProjOne_def, PowerSeries.coeff_mk]

lemma polySeriesProjOne_coeff_eq_sum (F : PowerSeries (Polynomial ℝ)) (n : ℕ) :
    (polySeriesProjOne F).coeff n =
      ∑ d ∈ (F.coeff n).support, Polynomial.monomial d (1 : ℝ) := by
  rw [polySeriesProjOne_coeff, Polynomial.sum_def]

lemma polySeriesProjOne_coeff_coeff (F : PowerSeries (Polynomial ℝ)) (n d : ℕ) :
    ((polySeriesProjOne F).coeff n).coeff d = if (F.coeff n).coeff d ≠ 0 then (1 : ℝ) else 0 := by
  rw [polySeriesProjOne_coeff_eq_sum, coeff_finset_sum]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp only [Polynomial.mem_support_iff]

/-- Formal scalar-support projection `\stackrel{1}{=}` on `ℝ⟦X⟧`: replaces every nonzero
coefficient of `X^n` by `1` while keeping zero coefficients `0`. -/
noncomputable def scalarSeriesProjOne (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if f.coeff n ≠ 0 then (1 : ℝ) else 0

lemma scalarSeriesProjOne_def (f : PowerSeries ℝ) :
    scalarSeriesProjOne f = PowerSeries.mk fun n => if f.coeff n ≠ 0 then (1 : ℝ) else 0 := by
  unfold scalarSeriesProjOne; rfl

@[simp]
lemma scalarSeriesProjOne_coeff (f : PowerSeries ℝ) (n : ℕ) :
    (scalarSeriesProjOne f).coeff n = if f.coeff n ≠ 0 then (1 : ℝ) else 0 := by
  rw [scalarSeriesProjOne_def, PowerSeries.coeff_mk]

lemma polySeriesProjOne_map_C (f : PowerSeries ℝ) :
    polySeriesProjOne (f.map (Polynomial.C : ℝ →+* Polynomial ℝ)) =
      (scalarSeriesProjOne f).map (Polynomial.C : ℝ →+* Polynomial ℝ) := by
  ext n d
  rw [polySeriesProjOne_coeff_coeff]
  simp only [PowerSeries.coeff_map, Polynomial.coeff_C]
  rcases eq_or_ne d 0 with rfl | hd
  · simp [scalarSeriesProjOne_coeff]
  · simp [hd]

lemma geomOneSub_mul_eq_one :
    (1 - PowerSeries.X : PowerSeries ℝ) * PowerSeries.mk (fun _ => (1 : ℝ)) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

lemma scalarSeriesProjOne_eq_geom_of_coeff_ne_zero {f : PowerSeries ℝ}
    (hf : ∀ n : ℕ, f.coeff n ≠ 0) :
    scalarSeriesProjOne f = PowerSeries.mk (fun _ => (1 : ℝ)) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) * scalarSeriesProjOne f = 1 := by
  have heq : scalarSeriesProjOne f = PowerSeries.mk (fun _ => (1 : ℝ)) := by
    ext n
    simp [scalarSeriesProjOne_coeff, hf n]
  exact ⟨heq, heq ▸ geomOneSub_mul_eq_one⟩

/-! ### Section 2: Lemma 8 (`lem:eq1`) Part (c) (`eq:eqT`, `rhbridge.tex:2720–2722`) -/

/-- The argument `-(t / X^2) log(1 - X^2) - t = ∑_{k ≥ 1} t X^{2k} / (k + 1)` inside
`exp(-(t / X^2) log(1 - X^2) - t)` for `eq:eqT`. -/
noncomputable def eqTArg : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n =>
    if Even n ∧ 2 ≤ n then Polynomial.C (1 / ((n / 2 : ℕ) + 1 : ℝ)) * Polynomial.X else 0

lemma eqTArg_def :
    eqTArg = PowerSeries.mk fun n =>
      if Even n ∧ 2 ≤ n then Polynomial.C (1 / ((n / 2 : ℕ) + 1 : ℝ)) * Polynomial.X else 0 := by
  unfold eqTArg; rfl

@[simp]
lemma eqTArg_coeff (n : ℕ) :
    eqTArg.coeff n =
      if Even n ∧ 2 ≤ n then Polynomial.C (1 / ((n / 2 : ℕ) + 1 : ℝ)) * Polynomial.X else 0 := by
  rw [eqTArg_def, PowerSeries.coeff_mk]

/-- The formal series `e^{-t} (1 - X^2)^{-t / X^2} = exp(eqTArg)` in `ℝ[t]⟦X⟧`. -/
noncomputable def eqTSeries : PowerSeries (Polynomial ℝ) :=
  (PowerSeries.exp (Polynomial ℝ)).subst eqTArg

lemma eqTSeries_def :
    eqTSeries = (PowerSeries.exp (Polynomial ℝ)).subst eqTArg := by
  unfold eqTSeries; rfl

private lemma eqTArg_constantCoeff : eqTArg.constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eqTArg_coeff]
  simp

lemma eqTSeries_coeff (n : ℕ) :
    eqTSeries.coeff n =
      ∑ m ∈ Finset.range (n + 1), Polynomial.C ((m.factorial : ℝ)⁻¹) * (eqTArg ^ m).coeff n := by
  have hsub : PowerSeries.HasSubst eqTArg :=
    PowerSeries.HasSubst.of_constantCoeff_zero' eqTArg_constantCoeff
  rw [eqTSeries_def, PowerSeries.coeff_subst' hsub]
  have hdvd : PowerSeries.X ∣ eqTArg := PowerSeries.X_dvd_iff.mpr eqTArg_constantCoeff
  have hsupp : Function.support
      (fun m : ℕ => (PowerSeries.exp (Polynomial ℝ)).coeff m • (eqTArg ^ m).coeff n) ⊆
      Finset.range (n + 1) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have hlt : n < m := Nat.lt_of_not_ge (fun h => hle (Nat.lt_succ_of_le h))
    have hpow : (PowerSeries.X : PowerSeries (Polynomial ℝ)) ^ m ∣ eqTArg ^ m :=
      pow_dvd_pow_of_dvd hdvd m
    have h0 : (eqTArg ^ m).coeff n = 0 := (PowerSeries.X_pow_dvd_iff.mp hpow) n hlt
    exact hm (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [PowerSeries.coeff_exp, smul_eq_mul, IsScalarTower.algebraMap_apply ℚ ℝ (Polynomial ℝ),
    Polynomial.algebraMap_eq]
  simp

private lemma eqTArg_pow_coeff (m : ℕ) :
    ∀ n : ℕ,
      (Even n → ∃ c : ℝ, 0 ≤ c ∧ (eqTArg ^ m).coeff n = Polynomial.C c * Polynomial.X ^ m) ∧
      (¬ Even n → (eqTArg ^ m).coeff n = 0) ∧
      (1 ≤ m → m ≤ n / 2 → Even n →
        ∃ c : ℝ, 0 < c ∧ (eqTArg ^ m).coeff n = Polynomial.C c * Polynomial.X ^ m) ∧
      (n < 2 * m → (eqTArg ^ m).coeff n = 0) := by
  induction m with
  | zero =>
    intro n
    refine ⟨fun _ => ?_, fun hn => ?_, fun hm => by omega, fun hn => by omega⟩
    · by_cases h0 : n = 0
      · subst h0; exact ⟨1, zero_le_one, by simp⟩
      · exact ⟨0, le_rfl, by simp [PowerSeries.coeff_one, h0]⟩
    · have h0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
      simp [PowerSeries.coeff_one, h0]
  | succ m ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    have hodd : ¬ Even n →
        ∑ p ∈ Finset.antidiagonal n, (eqTArg ^ m).coeff p.1 * eqTArg.coeff p.2 = 0 := by
      intro hn
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : Even p.1
      · have hp2 : ¬ Even p.2 := fun h2 => hn (hsum ▸ hp1.add h2)
        rw [eqTArg_coeff]; simp [hp2]
      · rw [(ih p.1).2.1 hp1, zero_mul]
    have hvan : n < 2 * (m + 1) →
        ∑ p ∈ Finset.antidiagonal n, (eqTArg ^ m).coeff p.1 * eqTArg.coeff p.2 = 0 := by
      intro hn
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      by_cases h2 : Even p.2 ∧ 2 ≤ p.2
      · have hp1 : p.1 < 2 * m := by omega
        rw [(ih p.1).2.2.2 hp1, zero_mul]
      · rw [eqTArg_coeff]; simp [h2]
    have hev_nonneg : Even n →
        ∃ c : ℝ, 0 ≤ c ∧
          ∑ p ∈ Finset.antidiagonal n, (eqTArg ^ m).coeff p.1 * eqTArg.coeff p.2 =
            Polynomial.C c * Polynomial.X ^ (m + 1) := by
      intro _
      have hterm (p : ℕ × ℕ) :
          ∃ c : ℝ, 0 ≤ c ∧
            (eqTArg ^ m).coeff p.1 * eqTArg.coeff p.2 =
              Polynomial.C c * Polynomial.X ^ (m + 1) := by
        by_cases h1 : Even p.1
        · by_cases h2 : Even p.2 ∧ 2 ≤ p.2
          · obtain ⟨ca, hca, ha⟩ := (ih p.1).1 h1
            refine ⟨ca * (1 / ((p.2 / 2 : ℕ) + 1 : ℝ)), mul_nonneg hca (by positivity), ?_⟩
            rw [ha, eqTArg_coeff, ite_eq_left_iff.mpr (fun h => absurd h2 h), pow_succ]
            simp only [Polynomial.C_mul]
            ring
          · refine ⟨0, le_rfl, ?_⟩
            rw [eqTArg_coeff, ite_eq_right_iff.mpr (fun h => absurd h h2),
              mul_zero, Polynomial.C_0, zero_mul]
        · refine ⟨0, le_rfl, ?_⟩
          rw [(ih p.1).2.1 h1, zero_mul, Polynomial.C_0, zero_mul]
      choose cf hcf_nn hcf_eq using hterm
      refine ⟨∑ p ∈ Finset.antidiagonal n, cf p,
        Finset.sum_nonneg fun p _ => hcf_nn p, ?_⟩
      rw [Finset.sum_congr rfl fun p _ => hcf_eq p, ← Finset.sum_mul, ← map_sum Polynomial.C]
    refine ⟨hev_nonneg, hodd, fun _ hm hn => ?_, hvan⟩
    rcases hn with ⟨i, rfl⟩
    let p₀ : ℕ × ℕ := (2 * m, 2 * (i - m))
    have hp₀_mem : p₀ ∈ Finset.antidiagonal (i + i) := by
      rw [Finset.mem_antidiagonal]
      dsimp [p₀]
      omega
    have hterm_all (p : ℕ × ℕ) :
        ∃ c : ℝ, 0 ≤ c ∧
          (eqTArg ^ m).coeff p.1 * eqTArg.coeff p.2 =
            Polynomial.C c * Polynomial.X ^ (m + 1) := by
      by_cases h1 : Even p.1
      · by_cases h2 : Even p.2 ∧ 2 ≤ p.2
        · obtain ⟨ca, hca, ha⟩ := (ih p.1).1 h1
          refine ⟨ca * (1 / ((p.2 / 2 : ℕ) + 1 : ℝ)), mul_nonneg hca (by positivity), ?_⟩
          rw [ha, eqTArg_coeff, ite_eq_left_iff.mpr (fun h => absurd h2 h),
            pow_succ, Polynomial.C_mul]
          ring
        · exact ⟨0, le_rfl, by
            rw [eqTArg_coeff, ite_eq_right_iff.mpr (fun h => absurd h h2),
              mul_zero, Polynomial.C_0, zero_mul]⟩
      · exact ⟨0, le_rfl, by rw [(ih p.1).2.1 h1, zero_mul, Polynomial.C_0, zero_mul]⟩
    choose cf hcf_nn hcf_eq using hterm_all
    have hp₀_pos : 0 < cf p₀ := by
      have hp0_1 : ∃ ca : ℝ, 0 < ca ∧
          (eqTArg ^ m).coeff p₀.1 = Polynomial.C ca * Polynomial.X ^ m := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
        · subst hm0; exact ⟨1, zero_lt_one, by simp [p₀]⟩
        · exact (ih p₀.1).2.2.1 hm_pos (by dsimp [p₀]; omega) ⟨m, by dsimp [p₀]; ring⟩
      obtain ⟨ca, hca_pos, hca_eq⟩ := hp0_1
      have hp0_2 : Even p₀.2 ∧ 2 ≤ p₀.2 := ⟨⟨i - m, by dsimp [p₀]; ring⟩, by dsimp [p₀]; omega⟩
      have hprod_eq : Polynomial.C (cf p₀) * Polynomial.X ^ (m + 1) =
          Polynomial.C (ca * (1 / ((p₀.2 / 2 : ℕ) + 1 : ℝ))) * Polynomial.X ^ (m + 1) := by
        rw [← hcf_eq p₀, hca_eq, eqTArg_coeff,
          ite_eq_left_iff.mpr (fun h => absurd hp0_2 h), pow_succ, Polynomial.C_mul]
        ring
      have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (m + 1)) hprod_eq
      simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
      rw [hcoeff]
      exact mul_pos hca_pos (by positivity)
    have hsum_pos : 0 < ∑ p ∈ Finset.antidiagonal (i + i), cf p :=
      lt_of_lt_of_le hp₀_pos
        (Finset.single_le_sum (fun p _ => hcf_nn p) hp₀_mem)
    refine ⟨∑ p ∈ Finset.antidiagonal (i + i), cf p, hsum_pos, ?_⟩
    rw [Finset.sum_congr rfl fun p _ => hcf_eq p, ← Finset.sum_mul, ← map_sum Polynomial.C]

/-- Positive formalization of Lemma 8(c) (`lem:eq1`, `eq:eqT`, `rhbridge.tex:2720–2722`):
under the scalar-support projection `\stackrel{1}{=}` (`polySeriesProjOne`),
`e^{-t} (1 - X^2)^{-t/X^2} ≍₁ 1 + ∑_{i ≥ 1} T_i(t) X^{2i}` with `T_i(t) = t ∑_{0 ≤ j ≤ i-1} t^j`. -/
theorem lemma_eq1_part_c :
    (polySeriesProjOne eqTSeries).coeff 0 = 1 ∧
    (∀ i : ℕ, (polySeriesProjOne eqTSeries).coeff (2 * i + 1) = 0) ∧
    ∀ i : ℕ, 1 ≤ i →
      (polySeriesProjOne eqTSeries).coeff (2 * i) =
        Polynomial.X * ∑ j ∈ Finset.range i, Polynomial.X ^ j := by
  refine ⟨?_, ?_, ?_⟩
  · ext d
    rw [polySeriesProjOne_coeff_coeff, eqTSeries_coeff, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero,
      PowerSeries.coeff_zero_one, mul_one, Polynomial.coeff_one]
    by_cases hd : d = 0 <;> simp [hd]
  · intro i
    have h0 : eqTSeries.coeff (2 * i + 1) = 0 := by
      rw [eqTSeries_coeff]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [(eqTArg_pow_coeff m (2 * i + 1)).2.1 (by simp), mul_zero]
    rw [polySeriesProjOne_coeff_eq_sum, h0, Polynomial.support_zero, Finset.sum_empty]
  · intro i hi
    ext d
    rw [polySeriesProjOne_coeff_coeff, Finset.mul_sum, coeff_finset_sum]
    simp_rw [← pow_succ']
    have hrhs : (∑ j ∈ Finset.range i, (Polynomial.X ^ (j + 1) : Polynomial ℝ).coeff d) =
        if 1 ≤ d ∧ d ≤ i then (1 : ℝ) else 0 := by
      simp_rw [Polynomial.coeff_X_pow]
      by_cases hd : 1 ≤ d ∧ d ≤ i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hd h), Finset.sum_eq_single (d - 1)]
        · simp [Nat.sub_add_cancel hd.1]
        · intro j _ hj
          have hne : d ≠ j + 1 := by omega
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < i := Finset.mem_range.mp hj
        have hne : d ≠ j + 1 := by omega
        simp [hne]
    rw [hrhs]
    have hev : Even (2 * i) := ⟨i, by ring⟩
    have hcoeff_sum : (eqTSeries.coeff (2 * i)).coeff d =
        ∑ m ∈ Finset.range (2 * i + 1),
          ((m.factorial : ℝ)⁻¹) * ((eqTArg ^ m).coeff (2 * i)).coeff d := by
      rw [eqTSeries_coeff, coeff_finset_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.coeff_C_mul]
    by_cases hd : 1 ≤ d ∧ d ≤ i
    · have hne : (eqTSeries.coeff (2 * i)).coeff d ≠ 0 := by
        have hd_le : d ≤ (2 * i) / 2 := by omega
        obtain ⟨c, hc_pos, hc_eq⟩ := (eqTArg_pow_coeff d (2 * i)).2.2.1 hd.1 hd_le hev
        rw [hcoeff_sum, Finset.sum_eq_single d]
        · rw [hc_eq, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          exact mul_ne_zero (inv_ne_zero (by positivity)) hc_pos.ne'
        · intro m _ hmd
          obtain ⟨cm, _, hcm_eq⟩ := (eqTArg_pow_coeff m (2 * i)).1 hev
          rw [hcm_eq, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr (fun h => absurd h.symm hmd), mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
      simp only [hd, and_self, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h => absurd hne h
    · have hzero : (eqTSeries.coeff (2 * i)).coeff d = 0 := by
        rw [hcoeff_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm0 : m = 0
        · subst hm0
          have hne0 : 2 * i ≠ 0 := by omega
          simp [PowerSeries.coeff_one, hne0]
        · by_cases hm_le : m ≤ i
          · have hmd : m ≠ d := by omega
            obtain ⟨cm, _, hcm_eq⟩ := (eqTArg_pow_coeff m (2 * i)).1 hev
            rw [hcm_eq, Polynomial.coeff_C_mul_X_pow,
              ite_eq_right_iff.mpr (fun h => absurd h.symm hmd), mul_zero]
          · have hlt : 2 * i < 2 * m := by omega
            rw [(eqTArg_pow_coeff m (2 * i)).2.2.2 hlt, Polynomial.coeff_zero, mul_zero]
      simp only [hd, ↓reduceIte, hzero, ne_eq, not_true_eq_false]

/-! ### Section 3: Lemma 8 (`lem:eq1`) Parts (a), (b), and (d) -/

lemma dyckProbWalk_data_aux :
    dyckProbWalk.c = 1 ∧ dyckProbWalk.d = 1 ∧ dyckProbWalk.jumpRange = {-1, 0, 1} ∧
      ∀ j : ℤ, dyckProbWalk.weight j = if j = -1 ∨ j = 1 then (1 : ℚ) / 2 else 0 := by
  have ⟨_, hper, hred, hprob, hder1, hder2⟩ := dyckProbWalk_standing_hypotheses
  have hw0 : dyckProbWalk.weight 0 = 0 := by
    by_contra hne
    have hadm := dyckProbWalk.admitsPeriod_fundamentalPeriod
    rw [hper, dyckProbWalk.admitsPeriod_iff] at hadm
    have h2c : (2 : ℤ) ∣ (dyckProbWalk.c : ℤ) := by
      simpa using hadm.2 0 (dyckProbWalk.mem_jumpSet_iff.mpr
        (lt_of_le_of_ne (dyckProbWalk.weight_nonneg 0) (Ne.symm hne)))
    have hdvd : 2 ∣ dyckProbWalk.jumpSet.gcd Int.natAbs := Finset.dvd_gcd fun j hj =>
      Int.ofNat_dvd_left.mp (by simpa using dvd_sub (hadm.2 j hj) h2c)
    rw [dyckProbWalk.isReduced_iff.mp hred] at hdvd
    omega
  have hsq : ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) * (j : ℝ) ^ 2 = 1 := by
    rw [← hder2, ← add_zero (dyckProbWalk.deriv2PReal 1), ← hder1, dyckProbWalk.deriv2PReal_def,
      dyckProbWalk.derivPReal_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [one_zpow, mul_one]; ring
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (s := dyckProbWalk.jumpRange.erase 0)
    (f := fun j : ℤ => (dyckProbWalk.weight j : ℝ) * ((j : ℝ) ^ 2 - 1)) fun j hj => mul_nonneg
    (Rat.cast_nonneg.mpr (dyckProbWalk.weight_nonneg j)) (sub_nonneg.mpr (by
      have : (1 : ℝ) ≤ |(j : ℝ)| := by
        exact_mod_cast Int.one_le_abs (Finset.mem_erase.mp hj).1
      rw [← sq_abs (j : ℝ)]
      nlinarith))).mp (by
    have h0m : (0 : ℤ) ∈ dyckProbWalk.jumpRange := by
      rw [dyckProbWalk.mem_jumpRange_iff]
      have := dyckProbWalk.hc
      have := dyckProbWalk.hd
      omega
    have hf : ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) * ((j : ℝ) ^ 2 - 1) =
        0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsq, (by
        exact_mod_cast dyckProbWalk.isProbabilityWalk_iff.mp hprob :
        ∑ j ∈ dyckProbWalk.jumpRange, (dyckProbWalk.weight j : ℝ) = 1), sub_self]
    rw [← Finset.add_sum_erase dyckProbWalk.jumpRange _ h0m] at hf
    simpa [hw0] using hf)
  have hw_only (j : ℤ) (h1 : j ≠ -1) (h2 : j ≠ 1) : dyckProbWalk.weight j = 0 := by
    by_cases hj0 : j = 0
    · exact hj0 ▸ hw0
    · by_cases hmem : j ∈ dyckProbWalk.jumpRange
      · have hpos : (0 : ℝ) < (j : ℝ) ^ 2 - 1 := sub_pos.mpr (by
          rcases (by omega : j ≤ -2 ∨ 2 ≤ j) with hj | hj <;>
            exact_mod_cast (by nlinarith : (1 : ℤ) < j ^ 2))
        exact_mod_cast (mul_eq_zero.mp (hterm0 j (Finset.mem_erase.mpr ⟨hj0, hmem⟩))).resolve_right
          hpos.ne'
      · rw [dyckProbWalk.mem_jumpRange_iff] at hmem
        push Not at hmem
        exact if hlt : j < -(dyckProbWalk.c : ℤ) then dyckProbWalk.weight_eq_zero_of_lt j hlt
          else dyckProbWalk.weight_eq_zero_of_gt j (hmem (not_lt.mp hlt))
  have hc1 : dyckProbWalk.c = 1 := by
    have := dyckProbWalk.weight_neg_c_pos
    have := dyckProbWalk.hc
    by_contra hne
    linarith [hw_only (-(dyckProbWalk.c : ℤ)) (by omega) (by omega)]
  have hd1 : dyckProbWalk.d = 1 := by
    have := dyckProbWalk.weight_d_pos
    have := dyckProbWalk.hd
    by_contra hne
    linarith [hw_only (dyckProbWalk.d : ℤ) (by omega) (by omega)]
  have hjr : dyckProbWalk.jumpRange = {-1, 0, 1} := by
    rw [dyckProbWalk.jumpRange_def, hc1, hd1]
    decide
  have hp : (dyckProbWalk.weight (-1) : ℝ) + (dyckProbWalk.weight 1 : ℝ) = 1 := by
    have h := dyckProbWalk.isProbabilityWalk_iff.mp hprob
    rw [hjr, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hw0, zero_add] at h
    exact_mod_cast h
  have hd : -(dyckProbWalk.weight (-1) : ℝ) + (dyckProbWalk.weight 1 : ℝ) = 0 := by
    have h := hder1
    rw [dyckProbWalk.derivPReal_def, hjr, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h
    simpa [hw0] using h
  refine ⟨hc1, hd1, hjr, fun j => ?_⟩
  split_ifs with h
  · rcases h with rfl | rfl <;> exact Rat.cast_injective (α := ℝ) (by push_cast; linarith)
  · push Not at h
    exact hw_only j h.1 h.2

lemma dyckProbWalk_evalPReal_eq (u : ℝ) :
    dyckProbWalk.evalPReal u = (u⁻¹ + u) / 2 := by
  have ⟨_, _, hjr, hwt⟩ := dyckProbWalk_data_aux
  rw [dyckProbWalk.evalPReal_def, hjr, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [hwt]
  ring

lemma dyckProbWalk_ratio_eq {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) :
    let u₁ : ℝ → ℝ := fun z => (1 - Real.sqrt (1 - z ^ 2)) / z
    let v₁ : ℝ → ℝ := fun z => (1 + Real.sqrt (1 - z ^ 2)) / z
    u₁ (1 - X ^ 2) / v₁ (1 - X ^ 2) =
      (1 - X * Real.sqrt (2 - X ^ 2)) / (1 + X * Real.sqrt (2 - X ^ 2)) := by
  intro u₁ v₁
  have hz : 0 < 1 - X ^ 2 := sub_pos.mpr (by nlinarith)
  have hsq : Real.sqrt (1 - (1 - X ^ 2) ^ 2) = X * Real.sqrt (2 - X ^ 2) := by
    rw [show 1 - (1 - X ^ 2) ^ 2 = X ^ 2 * (2 - X ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX0.le]
  dsimp [u₁, v₁]
  rw [hsq]
  field_simp [hz.ne']

/-- Literal `z`-derivative caveat for Lemma 8(a) (`lem:eq1`, `eq:1uv`, `rhbridge.tex:2706–2714`) on
`dyckProbWalk` (`P(1) = 1, P'(1) = 0, σ = 1`): along `z = 1 - X^2`, `u₁(z), v₁(z)` solve the
kernel equation `1 - z P(u) = 0`, and `v₁'(z) = dv₁/dz` is the `z`-derivative of `v₁`. If one
evaluates `R(X) = u₁(1 - X^2) v₁'(1 - X^2) / v₁(1 - X^2)^2` using the literal `z`-derivative
`dv₁/dz` (omitting the chain-rule factor `dz/dX = -2X`), then `‖R(X)‖ → +∞` as `X → 0^+` and
`R` admits no power-series expansion at `X = 0`. Under the paper's intended `X`-derivative
`d/dX [v₁(1 - X^2)]`, Lemma 8(a) holds on `dyckProbWalk` (see `lemma_eq1_part_a_dyckProb`). -/
theorem lemma_eq1_part_a_false_dyckProb :
    let u₁ : ℝ → ℝ := fun z => (1 - Real.sqrt (1 - z ^ 2)) / z
    let v₁ : ℝ → ℝ := fun z => (1 + Real.sqrt (1 - z ^ 2)) / z
    let v₁' : ℝ → ℝ := fun z => -(1 + Real.sqrt (1 - z ^ 2)) / (z ^ 2 * Real.sqrt (1 - z ^ 2))
    let R : ℝ → ℝ := fun X => u₁ (1 - X ^ 2) * v₁' (1 - X ^ 2) / (v₁ (1 - X ^ 2)) ^ 2
    (dyckProbWalk.IsLukasiewicz ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 < u₁ z ∧ u₁ z < 1 ∧ 1 < v₁ z ∧
      1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 ∧
      1 - z * dyckProbWalk.evalPReal (v₁ z) = 0 ∧
      HasDerivAt v₁ (v₁' z) z) ∧
    Filter.Tendsto (fun X : ℝ => ‖R X‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    ¬ Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - (0 : ℝ))⁻¹)) ∧
    (¬ ∃ L : ℝ, Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) ∧
    (¬ ∃ (c : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ X ∈ Set.Ioo (0 : ℝ) δ, HasSum (fun n => c n * X ^ n) (R X)) := by
  intro u₁ v₁ v₁' R
  have ⟨_, _, _, hprob, hd1, hd2⟩ := dyckProbWalk_standing_hypotheses
  have hstanding : dyckProbWalk.IsLukasiewicz ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1 :=
    ⟨by rw [dyckProbWalk.isLukasiewicz_iff]; exact dyckProbWalk_data_aux.1, hprob, hd1, hd2⟩
  have hroots : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      0 < u₁ z ∧ u₁ z < 1 ∧ 1 < v₁ z ∧
      1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 ∧
      1 - z * dyckProbWalk.evalPReal (v₁ z) = 0 ∧
      HasDerivAt v₁ (v₁' z) z := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hz1 : z < 1 := hz.2
    have h1z2_pos : 0 < 1 - z ^ 2 := sub_pos.mpr (by nlinarith)
    have h1z2_lt : 1 - z ^ 2 < 1 := by nlinarith [sq_pos_of_pos hz0]
    have hs_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr h1z2_pos
    have hs_sq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z2_pos.le
    have hs_lt_1 : Real.sqrt (1 - z ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; simpa using h1z2_lt
    have hs_gt_sub : 1 - z < Real.sqrt (1 - z ^ 2) := by
      have hsq : (1 - z) ^ 2 < 1 - z ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - z - Real.sqrt (1 - z ^ 2)), hs_sq]
    have hu_pos : 0 < u₁ z := div_pos (sub_pos.mpr hs_lt_1) hz0
    have hu_lt : u₁ z < 1 := (div_lt_one hz0).mpr (by linarith)
    have huv : u₁ z * v₁ z = 1 := by
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      nlinarith [hs_sq]
    have hv_gt : 1 < v₁ z :=
      lt_of_mul_lt_mul_left (show u₁ z * 1 < u₁ z * v₁ z by linarith) hu_pos.le
    have hu_inv : (u₁ z)⁻¹ = v₁ z := inv_eq_of_mul_eq_one_right huv
    have hv_inv : (v₁ z)⁻¹ = u₁ z := inv_eq_of_mul_eq_one_left huv
    have hk_u : 1 - z * dyckProbWalk.evalPReal (u₁ z) = 0 := by
      rw [dyckProbWalk_evalPReal_eq, hu_inv]
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      ring
    have hk_v : 1 - z * dyckProbWalk.evalPReal (v₁ z) = 0 := by
      rw [dyckProbWalk_evalPReal_eq, hv_inv]
      dsimp [u₁, v₁]
      field_simp [hz0.ne']
      ring
    have hderiv : HasDerivAt v₁ (v₁' z) z := by
      have hinner : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-(2 * z)) z := by
        simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hsq_d : HasDerivAt (fun w : ℝ => Real.sqrt (1 - w ^ 2))
          (-(2 * z) / (2 * Real.sqrt (1 - z ^ 2))) z :=
        hinner.sqrt h1z2_pos.ne'
      have hnum : HasDerivAt (fun w : ℝ => 1 + Real.sqrt (1 - w ^ 2))
          (-(2 * z) / (2 * Real.sqrt (1 - z ^ 2))) z :=
        hsq_d.const_add 1
      have hdiv := hnum.div (hasDerivAt_id' z) hz0.ne'
      refine hdiv.congr_deriv ?_
      dsimp [v₁']
      field_simp [hz0.ne', hs_pos.ne']
      nlinarith [hs_sq]
    exact ⟨hu_pos, hu_lt, hv_gt, hk_u, hk_v, hderiv⟩
  have hblow : Filter.Tendsto (fun X : ℝ => ‖R X‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hinv : Filter.Tendsto (fun X : ℝ => (16 * X)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      (tendsto_inv_nhdsGT_zero).comp (by
        have hmul : Filter.Tendsto (fun X : ℝ => 16 * X)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (16 * 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds
            ((continuous_const.mul continuous_id).tendsto 0)
        rw [mul_zero] at hmul
        refine tendsto_nhdsWithin_iff.mpr ⟨hmul, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
        exact mul_pos (by norm_num) hX)
    refine Filter.tendsto_atTop_mono' _ ?_ hinv
    have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with X hX
    have hX0 : 0 < X := hX.1
    have hX14 : X < 1 / 4 := hX.2
    set z : ℝ := 1 - X ^ 2
    have hz0 : 0 < z := by dsimp [z]; nlinarith
    have hz1 : z ≤ 1 := by dsimp [z]; nlinarith [sq_nonneg X]
    have hsq_eq : Real.sqrt (1 - z ^ 2) = X * Real.sqrt (2 - X ^ 2) := by
      dsimp [z]
      rw [show 1 - (1 - X ^ 2) ^ 2 = X ^ 2 * (2 - X ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX0.le]
    have hrt_pos : 0 < Real.sqrt (2 - X ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hrt_le : Real.sqrt (2 - X ^ 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg X]⟩
    set s : ℝ := Real.sqrt (1 - z ^ 2)
    have hs_eq : s = X * Real.sqrt (2 - X ^ 2) := hsq_eq
    have hs_pos : 0 < s := by rw [hs_eq]; positivity
    have hs_le_2X : s ≤ 2 * X := by rw [hs_eq]; nlinarith
    have hs_lt_1 : s < 1 := by linarith
    have hs_le_1 : 1 - s ≥ 1 / 4 := by linarith
    have hs_1p_pos : 0 < 1 + s := by linarith
    have hR_eq : R X = -(1 - s) / (z * s * (1 + s)) := by
      dsimp [R, u₁, v₁, v₁', z, s]
      field_simp [hz0.ne', hs_pos.ne', hs_1p_pos.ne']
    rw [Real.norm_eq_abs, hR_eq, abs_div, abs_neg, abs_of_pos (sub_pos.mpr hs_lt_1),
      abs_of_pos (mul_pos (mul_pos hz0 hs_pos) hs_1p_pos)]
    have hden_le : z * s * (1 + s) ≤ 4 * X := by
      have h1 : z * s ≤ 1 * (2 * X) := mul_le_mul hz1 hs_le_2X hs_pos.le zero_le_one
      have h2 : 1 + s ≤ 2 := by linarith
      nlinarith
    calc
      (16 * X)⁻¹ = (1 / 4 : ℝ) / (4 * X) := by ring
      _ ≤ (1 - s) / (z * s * (1 + s)) :=
          div_le_div₀ (by positivity) hs_le_1 (by positivity) hden_le
  have hno_lim : ¬ ∃ L : ℝ, Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    rintro ⟨L, hL⟩
    have hnorm : Filter.Tendsto (fun X : ℝ => ‖R X‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖L‖) :=
      hL.norm
    have hbad := (hblow.eventually (eventually_gt_atTop (‖L‖ + 1))).and
      (hnorm.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
    obtain ⟨X, h1, h2⟩ := hbad.exists
    linarith
  have hno_inv : ¬ Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - (0 : ℝ))⁻¹)) :=
    fun h => hno_lim ⟨_, h⟩
  have hno_ps : ¬ ∃ (c : ℕ → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ X ∈ Set.Ioo (0 : ℝ) δ, HasSum (fun n => c n * X ^ n) (R X) := by
    rintro ⟨c, δ, hδ, hsum⟩
    set X₀ : ℝ := min (δ / 2) (1 / 2)
    have hX₀_pos : 0 < X₀ := lt_min (half_pos hδ) (by norm_num)
    have hX₀_mem : X₀ ∈ Set.Ioo (0 : ℝ) δ :=
      ⟨hX₀_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have h0 : Filter.Tendsto (fun n => c n * X₀ ^ n) Filter.atTop (nhds 0) := by
      have hlim := (hsum X₀ hX₀_mem).tendsto_sum_nat
      have hsub := ((hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim)
      rw [sub_self] at hsub
      refine hsub.congr fun n => ?_
      rw [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (Metric.ball_mem_nhds 0 one_pos))
    let M : ℝ := 1 + ∑ n ∈ Finset.range N, |c n * X₀ ^ n|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ n ∈ Finset.range N, |c n * X₀ ^ n| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hM_bd : ∀ n : ℕ, |c n * X₀ ^ n| ≤ M := by
      intro n
      by_cases hn : n < N
      · have hle : |c n * X₀ ^ n| ≤ ∑ k ∈ Finset.range N, |c k * X₀ ^ k| :=
          Finset.single_le_sum (f := fun k => |c k * X₀ ^ k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.mpr hn)
        linarith
      · have hball := hN n (Nat.le_of_not_lt hn)
        rw [Real.dist_eq, sub_zero] at hball
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |c k * X₀ ^ k| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [hball.le]
    have hbd_R : ∀ X ∈ Set.Ioo (0 : ℝ) (X₀ / 2), ‖R X‖ ≤ 2 * M := by
      intro X hX
      have hX_mem : X ∈ Set.Ioo (0 : ℝ) δ := ⟨hX.1, lt_trans hX.2 (by linarith [hX₀_mem.2])⟩
      have hterm_bd (n : ℕ) : ‖c n * X ^ n‖ ≤ M * ((1 : ℝ) / 2) ^ n := by
        rw [Real.norm_eq_abs]
        have hrew : c n * X ^ n = (c n * X₀ ^ n) * (X / X₀) ^ n := by
          rw [div_pow]; field_simp [hX₀_pos.ne']
        rw [hrew, abs_mul, abs_pow, abs_of_pos (div_pos hX.1 hX₀_pos)]
        have hrat : X / X₀ ≤ 1 / 2 := (div_le_iff₀ hX₀_pos).mpr (by linarith [hX.2])
        exact mul_le_mul (hM_bd n) (pow_le_pow_left₀ (div_pos hX.1 hX₀_pos).le hrat n)
          (pow_nonneg (div_pos hX.1 hX₀_pos).le n) hM_pos.le
      have hsumm_norm : Summable (fun n => ‖c n * X ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
          ((summable_geometric_two).mul_left M)
      rw [← (hsum X hX_mem).tsum_eq]
      calc
        ‖∑' n, c n * X ^ n‖ ≤ ∑' n, ‖c n * X ^ n‖ := norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' n, M * ((1 : ℝ) / 2) ^ n :=
            hsumm_norm.tsum_le_tsum hterm_bd ((summable_geometric_two).mul_left M)
        _ = 2 * M := by rw [tsum_mul_left, tsum_geometric_two]; ring
    have hmem_half : ∀ᶠ X : ℝ in nhdsWithin 0 (Set.Ioi 0), X ∈ Set.Ioo (0 : ℝ) (X₀ / 2) :=
      Ioo_mem_nhdsGT (half_pos hX₀_pos)
    obtain ⟨X, hX_mem, hX_gt⟩ :=
      (hmem_half.and (hblow.eventually (eventually_gt_atTop (2 * M)))).exists
    linarith [hbd_R X hX_mem]
  exact ⟨hstanding, hroots, hblow, hno_inv, hno_lim, hno_ps⟩

/-- Standard-axiom refutation of Lemma 8(b) (`lem:eq1`, `eq:ShX`, `rhbridge.tex:2715–2717`) and
`rhbridge.tex:2740`:
1. `S_0(W) = 0 ≠ 1`, contradicting `S_h(0) = 1` and `rhbridge.tex:2739`;
2. `∑_{i ≥ 0} S_i(W) X^i` (`eq:ShX`) differs at `[X^1]` from `∑_{i ≥ 0} S_i(W) X^{2i}`
   (`rhbridge.tex:2740`) whenever `W ≠ 0`;
3. On `dyckProbWalk` (`G(X) = u₁(1 - X^2)/v₁(1 - X^2)`), for every `W > 0`,
   `S_h(X) = e^{-W} G(X)^{W/X} → exp(-(1 + 2 √2) W) ≠ 1` as `X → 0^+`. -/
theorem lemma_eq1_part_b_false :
    let S : ℕ → ℝ → ℝ := fun i W => ∑ j ∈ Finset.Icc 1 i, W ^ j
    (∀ W : ℝ, S 0 W = 0 ∧ S 0 W ≠ 1) ∧
    (∀ W : ℝ, W ≠ 0 →
      (PowerSeries.mk fun i => S i W) ≠
        PowerSeries.mk (fun n => if Even n then S (n / 2) W else 0)) ∧
    (∀ X ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - Real.sqrt (1 - (1 - X ^ 2) ^ 2)) / (1 - X ^ 2)) /
        ((1 + Real.sqrt (1 - (1 - X ^ 2) ^ 2)) / (1 - X ^ 2)) =
        (1 - X * Real.sqrt (2 - X ^ 2)) / (1 + X * Real.sqrt (2 - X ^ 2))) ∧
    (∀ W : ℝ, 0 < W →
      Filter.Tendsto
        (fun X : ℝ => Real.exp (-W) *
          ((1 - X * Real.sqrt (2 - X ^ 2)) / (1 + X * Real.sqrt (2 - X ^ 2))) ^ (W / X))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-(1 + 2 * Real.sqrt 2) * W))) ∧
      Real.exp (-(1 + 2 * Real.sqrt 2) * W) ≠ 1 ∧
      Real.exp (-(1 + 2 * Real.sqrt 2) * W) ≠ S 0 W ∧
      ¬ Filter.Tendsto
        (fun X : ℝ => Real.exp (-W) *
          ((1 - X * Real.sqrt (2 - X ^ 2)) / (1 + X * Real.sqrt (2 - X ^ 2))) ^ (W / X))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ))) := by
  intro S
  refine ⟨fun W => ⟨by simp [S], by simp [S]⟩, fun W hW heq => ?_,
    fun X hX => dyckProbWalk_ratio_eq hX.1 hX.2, fun W hW => ?_⟩
  · have h1 := congrArg (PowerSeries.coeff 1) heq
    simp only [PowerSeries.coeff_mk, S, show ¬ Even 1 by decide, ↓reduceIte] at h1
    have hS1 : ∑ j ∈ Finset.Icc 1 1, W ^ j = W := by simp
    rw [hS1] at h1
    exact hW h1
  · let a : ℝ → ℝ := fun X => X * Real.sqrt (2 - X ^ 2)
    let f : ℝ → ℝ := fun X => Real.log (1 - a X) - Real.log (1 + a X)
    have ha0 : a 0 = 0 := by simp [a]
    have hf0 : f 0 = 0 := by simp [f, ha0]
    have ha_deriv : HasDerivAt a (Real.sqrt 2) 0 := by
      have hsub : HasDerivAt (fun X : ℝ => (2 : ℝ) - X ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub (2 : ℝ)).congr_deriv (by ring)
      have hrt : HasDerivAt (fun X : ℝ => Real.sqrt (2 - X ^ 2)) 0 0 := by
        simpa using hsub.sqrt (by norm_num : (2 : ℝ) - 0 ^ 2 ≠ 0)
      simpa [a] using (hasDerivAt_id' (0 : ℝ)).fun_mul hrt
    have hf_deriv : HasDerivAt f (-(2 * Real.sqrt 2)) 0 := by
      have hm : HasDerivAt (fun X : ℝ => Real.log (1 - a X)) (-Real.sqrt 2) 0 := by
        have := (ha_deriv.const_sub 1).log (by simp [ha0])
        simpa [ha0] using this
      have hp : HasDerivAt (fun X : ℝ => Real.log (1 + a X)) (Real.sqrt 2) 0 := by
        have := (ha_deriv.const_add 1).log (by simp [ha0])
        simpa [ha0] using this
      exact (hm.sub hp).congr_deriv (by ring)
    have hslope : Filter.Tendsto (fun X : ℝ => f X / X)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 * Real.sqrt 2))) := by
      have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hf_deriv).2
      refine hs.congr fun X => ?_
      simp only [slope_def_field, hf0, sub_zero]
    have hexp_lim : Filter.Tendsto (fun X : ℝ => Real.exp (-W + W * (f X / X)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-(1 + 2 * Real.sqrt 2) * W))) := by
      have harg : Filter.Tendsto (fun X : ℝ => -W + W * (f X / X))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-W + W * (-(2 * Real.sqrt 2)))) :=
        (hslope.const_mul W).const_add (-W)
      have harg' : -W + W * (-(2 * Real.sqrt 2)) = -(1 + 2 * Real.sqrt 2) * W := by ring
      rw [harg'] at harg
      exact (Real.continuous_exp.tendsto _).comp harg
    have htend : Filter.Tendsto
        (fun X : ℝ => Real.exp (-W) *
          ((1 - X * Real.sqrt (2 - X ^ 2)) / (1 + X * Real.sqrt (2 - X ^ 2))) ^ (W / X))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-(1 + 2 * Real.sqrt 2) * W))) := by
      refine hexp_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with X hX
      have hX0 : 0 < X := hX.1
      have hX12 : X < 1 / 2 := hX.2
      have hrt_pos : 0 < Real.sqrt (2 - X ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hrt_le : Real.sqrt (2 - X ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by nlinarith [sq_nonneg X]⟩
      have ha_pos : 0 < a X := mul_pos hX0 hrt_pos
      have ha_lt1 : a X < 1 := by dsimp [a]; nlinarith
      have h1ma : 0 < 1 - a X := by linarith
      have h1pa : 0 < 1 + a X := by linarith
      have hfrac_pos : 0 < (1 - a X) / (1 + a X) := div_pos h1ma h1pa
      change Real.exp (-W + W * (f X / X)) =
        Real.exp (-W) * ((1 - a X) / (1 + a X)) ^ (W / X)
      rw [Real.rpow_def_of_pos hfrac_pos, Real.log_div h1ma.ne' h1pa.ne',
        ← Real.exp_add]
      congr 1
      dsimp [f]
      ring
    have hne1 : Real.exp (-(1 + 2 * Real.sqrt 2) * W) ≠ 1 := by
      have hneg : -(1 + 2 * Real.sqrt 2) * W < 0 := by
        have : 0 < 1 + 2 * Real.sqrt 2 := by positivity
        nlinarith
      exact (Real.exp_lt_one_iff.mpr hneg).ne
    have hne0 : Real.exp (-(1 + 2 * Real.sqrt 2) * W) ≠ S 0 W := by
      simp only [S, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
      exact (Real.exp_pos _).ne'
    exact ⟨htend, hne1, hne0, fun hbad => hne1 (tendsto_nhds_unique htend hbad)⟩

/-- Literal-equality caveat for Lemma 8(d) (`lem:eq1`, `rhbridge.tex:2723, 2782`): since
`X(t) = √t / √n`, its derivative with respect to `t` is `1 / (2 √t √n)`, differing from
`1 / (√t √n)` by the missing factor `1 / 2` in the literal `=` display prior to applying
`\stackrel{1}{=}` (`rhbridge.tex:2769`, proved positively in `lemma_eq1_part_d`). -/
theorem lemma_eq1_part_d_false {n t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => Real.sqrt u / Real.sqrt n)
      (1 / (2 * Real.sqrt t * Real.sqrt n)) t ∧
    1 / (2 * Real.sqrt t * Real.sqrt n) ≠ 1 / (Real.sqrt t * Real.sqrt n) := by
  refine ⟨?_, ?_⟩
  · have hd := (Real.hasDerivAt_sqrt ht.ne').div_const (Real.sqrt n)
    refine hd.congr_deriv ?_
    ring
  · have hden : Real.sqrt t * Real.sqrt n ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr ht).ne' (Real.sqrt_pos.mpr hn).ne'
    intro heq
    have hmul := congrArg (fun z => z * (2 * Real.sqrt t * Real.sqrt n)) heq
    field_simp [hden] at hmul
    norm_num at hmul

/-! ### Section 4: Proposition 1 (`prop:bneq1`, `rhbridge.tex:2783–2800`) Refutations -/

private lemma unboundedBridgeCount_le_one_of_isProbabilityWalk (W : DirectedWalk)
    (hprob : W.IsProbabilityWalk) (n : ℕ) : (W.unboundedBridgeCount n : ℝ) ≤ 1 := by
  classical
  have h1 : (∑ j : W.jumpRange, (W.weight j.1 : ℝ)) = 1 := by
    rw [Finset.sum_coe_sort W.jumpRange (fun j => (W.weight j : ℝ))]
    exact_mod_cast W.isProbabilityWalk_iff.mp hprob
  have htot : (∑ s : Fin n → W.jumpRange, (W.walkWeight s : ℝ)) = 1 := by
    simp_rw [W.walkWeight_def, Rat.cast_prod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : W.jumpRange) => (W.weight x.1 : ℝ)),
      h1, Finset.prod_const_one]
  rw [W.unboundedBridgeCount_def, Rat.cast_sum, ← htot]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs
  · exact le_rfl
  · exact_mod_cast W.walkWeight_nonneg s

private lemma bridgeExceeding_exp_div_sqrt_tendsto_zero (W : DirectedWalk)
    (hprob : W.IsProbabilityWalk) (h : ℕ → ℝ) (x : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => (W.bridgeExceedingCount (h n) n : ℝ) * Real.exp (2 * x ^ 2) /
        Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds 0) := by
  have hbd_lim : Filter.Tendsto
      (fun n : ℕ => Real.exp (2 * x ^ 2) / Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n : ℕ => Real.sqrt (2 * Real.pi * (n : ℝ)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop
        (by positivity : (0 : ℝ) < 2 * Real.pi) tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (Real.exp (2 * x ^ 2))
  refine squeeze_zero (fun n => by
    have hnn : 0 ≤ (W.bridgeExceedingCount (h n) n : ℝ) :=
      Rat.cast_nonneg.mpr (W.bridgeExceedingCount_nonneg (h n) n)
    positivity) (fun n => ?_) hbd_lim
  have hle1 : (W.bridgeExceedingCount (h n) n : ℝ) ≤ 1 :=
    le_trans (by exact_mod_cast W.bridgeExceedingCount_le_unbounded (h n) n)
      (unboundedBridgeCount_le_one_of_isProbabilityWalk W hprob n)
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (Real.exp_pos _).le hle1) (Real.sqrt_nonneg _)

/-- Standard-axiom refutation of Proposition 1 (`prop:bneq1`, `rhbridge.tex:2783–2800`) on
`dyckProbWalk` (`P(1) = 1, P'(1) = 0, σ = 1, IsLukasiewicz, IsProbabilityWalk`): at `x = 1`,
`(b_n^{>x σ √n} · e^{2 x^2}) / √(2π n)` vanishes at odd `n`, converges to `0` (both along all
`n` and along `n = 2 m`), and hence fails to converge to `He_0 = 1`. -/
theorem prop_bneq1_lhs_false_dyckProb :
    (dyckProbWalk.IsLukasiewicz ∧ dyckProbWalk.IsProbabilityWalk ∧
      dyckProbWalk.derivPReal 1 = 0 ∧ dyckProbWalk.deriv2PReal 1 = 1) ∧
    (∀ m : ℕ, dyckProbWalk.bridgeExceedingCount
      (1 * 1 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) (2 * m + 1) = 0) ∧
    (Filter.Tendsto (fun n : ℕ =>
      (dyckProbWalk.bridgeExceedingCount (1 * 1 * Real.sqrt (n : ℝ)) n : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (fun n : ℕ =>
      (dyckProbWalk.bridgeExceedingCount (1 * 1 * Real.sqrt (n : ℝ)) n : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds (Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0)))) ∧
    (Filter.Tendsto (fun m : ℕ =>
      (dyckProbWalk.bridgeExceedingCount (1 * 1 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m) : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (fun m : ℕ =>
      (dyckProbWalk.bridgeExceedingCount (1 * 1 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m) : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)))
      Filter.atTop (nhds (Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0)))) := by
  have ⟨_, _, _, hprob, hd1, hd2⟩ := dyckProbWalk_standing_hypotheses
  have hodd : ∀ m : ℕ, dyckProbWalk.bridgeExceedingCount
      (1 * 1 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) (2 * m + 1) = 0 := by
    intro m
    have h0 := dyck_unbounded_sqrt2pin_expansion_false.1 m
    have hle := dyckProbWalk.bridgeExceedingCount_le_unbounded
      (1 * 1 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) (2 * m + 1)
    have hnn := dyckProbWalk.bridgeExceedingCount_nonneg
      (1 * 1 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) (2 * m + 1)
    linarith
  have hlim_all := bridgeExceeding_exp_div_sqrt_tendsto_zero dyckProbWalk hprob
    (fun n : ℕ => 1 * 1 * Real.sqrt (n : ℝ)) 1
  have hlim_even : Filter.Tendsto (fun m : ℕ =>
      (dyckProbWalk.bridgeExceedingCount (1 * 1 * Real.sqrt ((2 * m : ℕ) : ℝ)) (2 * m) : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)))
      Filter.atTop (nhds 0) :=
    hlim_all.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hm => by omega⟩)
  have hHe0 : Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0) = 1 := by
    simp [Polynomial.hermite_zero]
  refine ⟨⟨by rw [dyckProbWalk.isLukasiewicz_iff]; exact dyckProbWalk_data_aux.1,
    hprob, hd1, hd2⟩, hodd, ⟨hlim_all, fun hbad => ?_⟩, ⟨hlim_even, fun hbad => ?_⟩⟩
  · have h := tendsto_nhds_unique hlim_all hbad
    rw [hHe0] at h
    norm_num at h
  · have h := tendsto_nhds_unique hlim_even hbad
    rw [hHe0] at h
    norm_num at h

/-- Standard-axiom refutation of Proposition 1 (`prop:bneq1`, `rhbridge.tex:2783–2800`) on
`probMotzkinWalk` (`P(1) = 1, P'(1) = 0, σ = √(2/3), IsLukasiewicz, IsProbabilityWalk`):
at `x = 1`, `(b_n^{>x σ √n} · e^{2 x^2}) / √(2π n) → 0 ≠ 1 = He_0`. -/
theorem prop_bneq1_lhs_false_probMotzkin :
    (probMotzkinWalk.IsLukasiewicz ∧ probMotzkinWalk.SatisfiesAssumption1 ∧
      probMotzkinWalk.IsAperiodic ∧ probMotzkinWalk.IsReduced ∧
      probMotzkinWalk.IsProbabilityWalk ∧ probMotzkinWalk.evalPReal 1 = 1 ∧
      probMotzkinWalk.derivPReal 1 = 0 ∧ probMotzkinWalk.deriv2PReal 1 = 2 / 3) ∧
    Filter.Tendsto (fun n : ℕ =>
      (probMotzkinWalk.bridgeExceedingCount (1 * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (fun n : ℕ =>
      (probMotzkinWalk.bridgeExceedingCount (1 * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) n : ℝ) *
        Real.exp (2 * (1 : ℝ) ^ 2) / Real.sqrt (2 * Real.pi * (n : ℝ)))
      Filter.atTop (nhds (Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0))) := by
  have ⟨hsat, haper, hred, hprob⟩ := probMotzkinWalk_standing_hypotheses
  have ⟨he1, hd1, hd2, _⟩ := eq_ucond_order_false_probMotzkin.1
  have hlim := bridgeExceeding_exp_div_sqrt_tendsto_zero probMotzkinWalk hprob
    (fun n : ℕ => 1 * Real.sqrt (2 / 3) * Real.sqrt (n : ℝ)) 1
  have hHe0 : Polynomial.aeval (4 : ℝ) (Polynomial.hermite 0) = 1 := by
    simp [Polynomial.hermite_zero]
  refine ⟨⟨by rw [probMotzkinWalk.isLukasiewicz_iff]; exact probMotzkinWalk_c,
    hsat, haper, hred, hprob, he1, hd1, hd2⟩, hlim, fun hbad => ?_⟩
  have h := tendsto_nhds_unique hlim hbad
  rw [hHe0] at h
  norm_num at h

/-- Exact formula `eq:Xfin` (`rhbridge.tex:2776–2779`) for `C_k(s)` as a polynomial in `s`. -/
noncomputable def eqXfinPoly (k : ℕ) (x : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ (k % 2) *
    ((∑ i ∈ Finset.range (k / 2 + 1),
        Polynomial.C (x ^ (i % 2) * ∑ j ∈ Finset.range (i / 2 + 1), x ^ (2 * j)) *
          Polynomial.X ^ i) +
      ∑ i ∈ Finset.Icc (k / 2 + 1) (k + 1),
        if (i + 1) / 2 ≤ k / 2 then
          Polynomial.C (x ^ (i % 2) *
            ∑ j ∈ Finset.range (k / 2 - (i + 1) / 2 + 1), x ^ (2 * j)) * Polynomial.X ^ i
        else 0)

lemma eqXfinPoly_def (k : ℕ) (x : ℝ) :
    eqXfinPoly k x =
      Polynomial.X ^ (k % 2) *
        ((∑ i ∈ Finset.range (k / 2 + 1),
            Polynomial.C (x ^ (i % 2) * ∑ j ∈ Finset.range (i / 2 + 1), x ^ (2 * j)) *
              Polynomial.X ^ i) +
          ∑ i ∈ Finset.Icc (k / 2 + 1) (k + 1),
            if (i + 1) / 2 ≤ k / 2 then
              Polynomial.C (x ^ (i % 2) *
                ∑ j ∈ Finset.range (k / 2 - (i + 1) / 2 + 1), x ^ (2 * j)) * Polynomial.X ^ i
            else 0) := by
  unfold eqXfinPoly; rfl

/-- Hermite-substituted term `(C_k(s) / s)|_{s^i = He_{k+i-1}(y)}` from `prop:bneq1`
(`rhbridge.tex:2788`) for `k ≥ 1` (each monomial `s^m` in `C_k(s)` yields exponent `i = m - 1`
in `C_k(s) / s`, mapped to `He_{k + m - 2}(y)` when `2 ≤ k + m`). -/
noncomputable def propBneq1Subst (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ m ∈ (eqXfinPoly k x).support,
    if 2 ≤ k + m then
      (eqXfinPoly k x).coeff m * Polynomial.aeval y (Polynomial.hermite (k + m - 2))
    else 0

lemma propBneq1Subst_def (k : ℕ) (x y : ℝ) :
    propBneq1Subst k x y =
      ∑ m ∈ (eqXfinPoly k x).support,
        if 2 ≤ k + m then
          (eqXfinPoly k x).coeff m * Polynomial.aeval y (Polynomial.hermite (k + m - 2))
        else 0 := by
  unfold propBneq1Subst; rfl

/-- Exact algebraic mismatch in Proposition 1 (`prop:bneq1`, `rhbridge.tex:2776–2800`):
computing `eqXfinPoly` (`eq:Xfin`) at `k = 0, 1, 2, 3` and applying `s^i ↦ He_{k+i-1}` to
`C_k(s) / s` (`propBneq1Subst`) produces `He_0` at `k = 1`, `He_0 + x He_1 + He_2` at `k = 2`,
and `He_2 + x He_3 + He_4` at `k = 3`, disagreeing with the order-2 display (`rhbridge.tex:2797`)
`He_0 + He_1 / √n + (He_2 + x He_3 + He_4) / n + (He_3 + x He_4 + He_5) / n^{3/2}` at `k = 1, 2, 3`
(both for `He_r(4x)` and `He_r(x)`). -/
theorem prop_bneq1_formula_mismatch :
    let He : ℕ → ℝ → ℝ := fun r y => Polynomial.aeval y (Polynomial.hermite r)
    (∀ x : ℝ,
      eqXfinPoly 0 x = 1 ∧
      eqXfinPoly 1 x = Polynomial.X ∧
      eqXfinPoly 2 x = 1 + Polynomial.C x * Polynomial.X + Polynomial.X ^ 2 ∧
      eqXfinPoly 3 x = Polynomial.X + Polynomial.C x * Polynomial.X ^ 2 + Polynomial.X ^ 3) ∧
    (∀ x y : ℝ,
      propBneq1Subst 1 x y = He 0 y ∧
      propBneq1Subst 2 x y = He 0 y + x * He 1 y + He 2 y ∧
      propBneq1Subst 3 x y = He 2 y + x * He 3 y + He 4 y) ∧
    (propBneq1Subst 1 1 4 ≠ He 1 4) ∧
    (propBneq1Subst 2 0 0 ≠ He 2 0 + 0 * He 3 0 + He 4 0) ∧
    (propBneq1Subst 2 1 4 ≠ He 2 4 + 1 * He 3 4 + He 4 4) ∧
    (propBneq1Subst 3 0 0 ≠ He 3 0 + 0 * He 4 0 + He 5 0) ∧
    (propBneq1Subst 3 1 4 ≠ He 3 4 + 1 * He 4 4 + He 5 4) ∧
    (propBneq1Subst 3 1 1 ≠ He 3 1 + 1 * He 4 1 + He 5 1) := by
  intro He
  have h0_eq : ∀ x : ℝ, eqXfinPoly 0 x = 1 := fun x => by
    rw [eqXfinPoly_def]
    simp [Finset.sum_range_succ, Finset.Icc_self]
  have h1_eq : ∀ x : ℝ, eqXfinPoly 1 x = Polynomial.X := fun x => by
    rw [eqXfinPoly_def]
    simp [Finset.sum_range_succ, show Finset.Icc 1 2 = {1, 2} by decide]
  have h2_eq : ∀ x : ℝ,
      eqXfinPoly 2 x = 1 + Polynomial.C x * Polynomial.X + Polynomial.X ^ 2 := fun x => by
    rw [eqXfinPoly_def]
    simp [Finset.sum_range_succ, show Finset.Icc 2 3 = {2, 3} by decide]
  have h3_eq : ∀ x : ℝ,
      eqXfinPoly 3 x = Polynomial.X + Polynomial.C x * Polynomial.X ^ 2 + Polynomial.X ^ 3 :=
    fun x => by
      rw [eqXfinPoly_def]
      simp [Finset.sum_range_succ, show Finset.Icc 2 4 = {2, 3, 4} by decide]
      ring
  have hsubst : ∀ x y : ℝ,
      propBneq1Subst 1 x y = He 0 y ∧
      propBneq1Subst 2 x y = He 0 y + x * He 1 y + He 2 y ∧
      propBneq1Subst 3 x y = He 2 y + x * He 3 y + He 4 y := by
    intro x y
    refine ⟨?_, ?_, ?_⟩
    · rw [propBneq1Subst_def, h1_eq x, Polynomial.support_X, Finset.sum_singleton]
      simp [He]
    · rw [propBneq1Subst_def, h2_eq x]
      have hsub : (1 + Polynomial.C x * Polynomial.X + Polynomial.X ^ 2).support ⊆ {0, 1, 2} := by
        intro m hm
        rw [Polynomial.mem_support_iff] at hm
        by_contra hmem
        have hm3 : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 2 := by simpa using hmem
        apply hm
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_X_pow]
        split_ifs <;> first | omega | norm_num
      rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [Polynomial.notMem_support_iff.mp hm, zero_mul, ite_self])]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [He, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      norm_num
      ring
    · rw [propBneq1Subst_def, h3_eq x]
      have hsub : (Polynomial.X + Polynomial.C x * Polynomial.X ^ 2 + Polynomial.X ^ 3).support ⊆
          {1, 2, 3} := by
        intro m hm
        rw [Polynomial.mem_support_iff] at hm
        by_contra hmem
        have hm3 : m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 3 := by simpa using hmem
        apply hm
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_X_pow]
        split_ifs <;> first | omega | norm_num
      rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [Polynomial.notMem_support_iff.mp hm, zero_mul, ite_self])]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [He, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]
      norm_num
      ring
  have hHe0 : Polynomial.hermite 0 = 1 := Polynomial.hermite_zero
  have hHe1 : Polynomial.hermite 1 = Polynomial.X := Polynomial.hermite_one
  have hHe2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, hHe1, Polynomial.derivative_X]; ring
  have hHe3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [Polynomial.hermite_succ 2, hHe2, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, map_natCast]; norm_num; ring
  have hHe4 : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    rw [Polynomial.hermite_succ 3, hHe3, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_ofNat,
      map_natCast]; norm_num; ring
  have hHe5 : Polynomial.hermite 5 =
    Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
    rw [Polynomial.hermite_succ 4, hHe4, Polynomial.derivative_add, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_ofNat, map_natCast]; norm_num; ring
  refine ⟨fun x => ⟨h0_eq x, h1_eq x, h2_eq x, h3_eq x⟩, hsubst, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [(hsubst _ _).1]; dsimp [He]; simp [hHe0]
  all_goals
    simp only [(hsubst _ _).2.1, (hsubst _ _).2.2]
    dsimp [He]
    simp only [hHe1, hHe2, hHe3, hHe4, hHe5, map_add, map_sub, map_mul, map_pow, map_one,
      map_ofNat, Polynomial.aeval_X]
    norm_num

end

end Papers.arxiv_2506_02982
