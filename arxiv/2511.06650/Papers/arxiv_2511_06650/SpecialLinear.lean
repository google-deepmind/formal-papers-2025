module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvari, Janos Pach, Thang Pham,
   "Polynomial extensions of Raimi's theorem", arXiv:2511.06650,
   https://arxiv.org/abs/2511.06650v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Quantitative Raimi Partitions for $\mathrm{SL}_2(\mathbb{F}_q)$

This module formalizes Section 5 (`Special linear groups -- Proof of Theorem \ref{thm3.2}`) and
the statement of `Theorem \ref{thm3.2}` from Section 1 of Norbert Hegyvari, Janos Pach, and
Thang Pham, *"Polynomial extensions of Raimi's theorem"* (`arXiv:2511.06650v3`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06650.chebyshev_le_sq_div_sq`,
  `Papers.arxiv_2511_06650.chebyshev_le_threshold`,
  `Papers.arxiv_2511_06650.chebyshev_lt_threshold`,
  `Papers.arxiv_2511_06650.chebyshev_real_le_threshold`,
  `Papers.arxiv_2511_06650.chebyshev_real_lt_threshold`: two-sided and one-sided Chebyshev
  concentration inequalities derived from `ProbabilityTheory.meas_ge_le_variance_div_sq`.
- `Papers.arxiv_2511_06650.sum_line_incidence_sq`: double-counting identity for squared
  point-line incidences across nonzero directions in $\mathbb{F}_q^2$.
- `Papers.arxiv_2511_06650.exists_dir_many_heavy_lines`,
  `Papers.arxiv_2511_06650.exists_dir_many_heavy_lines_eq`,
  `Papers.arxiv_2511_06650.exists_dir_many_heavy_lines_set`: existence of a nonzero direction
  whose parallel lines mostly intersect a large subset $U \subseteq \mathbb{F}_q^2$ in at least
  $q / (2t)$ points, proved via Chebyshev's inequality on `uniformOn Set.univ`.
- `Papers.arxiv_2511_06650.slAlpha`, `Papers.arxiv_2511_06650.slQ0`: explicit density
  constant $\alpha(r, t) = (128 r t^2)^{-1}$ and field-size threshold $q_0(r, t) = 32 r t$.
- `Papers.arxiv_2511_06650.card_specialLinearGroup_fin_two`: cardinality formula
  $|\mathrm{SL}_2(\mathbb{F}_q)| = q (q^2 - 1)$ over a finite field.
- `Papers.arxiv_2511_06650.theorem_3_2_explicit`, `Papers.arxiv_2511_06650.theorem_3_2`:
  quantitative Raimi partition theorem for $\mathrm{SL}_2(\mathbb{F}_q)$ (proved for all finite
  fields of order $q > q_0(r, t)$, hence in particular for all odd prime powers $q > q_0(r, t)$).
- `Papers.arxiv_2511_06650.nonvacuity_thm3_2_nonabelian`: non-vacuity witness on the genuinely
  non-abelian finite group $\mathrm{SL}_2(\mathbb{Z}/131\mathbb{Z})$ for $r = t = 2$.

## Source correspondence (`arXiv:2511.06650v3`)

- Section 5, `Lemma \ref{lm3.22}` (Chebyshev's inequality, lines 931--945):
  `chebyshev_le_sq_div_sq`, `chebyshev_le_threshold`, `chebyshev_lt_threshold`,
  `chebyshev_real_le_threshold`, `chebyshev_real_lt_threshold`.
- Section 5, `Lemma \ref{lm5.22}` (lines 947--1012): `sum_line_incidence_sq`,
  `exists_dir_many_heavy_lines` (generalized to `q ^ 2 / t ≤ U.card`),
  `exists_dir_many_heavy_lines_eq` (exact `=`), `exists_dir_many_heavy_lines_set`.
- Section 1, `Theorem \ref{thm3.2}` (lines 290--302) and Section 5 proof (lines 1013--1058):
  `slAlpha`, `slQ0`, `card_specialLinearGroup_fin_two`, `theorem_3_2_explicit`, `theorem_3_2`.
  Note: the proof handles the $v_2 = 0$ case of the direction vector $\mathbf{v} = (v_1, v_2)$
  explicitly via $\mathrm{diag}(v_1, v_1^{-1})$ and uses $\alpha = (128 r t^2)^{-1}$ to absorb
  integer-division remainders in $\lfloor q / r \rfloor$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2511_06650

/-! ### Chebyshev's inequality -/

private lemma chebyshev_measure_le_sq_div_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {t : ℝ} (ht : 0 < t) :
    μ {ω | t ≤ |X ω - μ[X]|} ≤ ENNReal.ofReal (Var[X; μ] / t ^ 2) :=
  meas_ge_le_variance_div_sq hX ht

private lemma chebyshev_measure_le_threshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {θ : ℝ} (hθ : θ < μ[X]) :
    μ {ω | X ω ≤ θ} ≤ ENNReal.ofReal (Var[X; μ] / (μ[X] - θ) ^ 2) := by
  have hpos : 0 < μ[X] - θ := sub_pos.mpr hθ
  refine (measure_mono ?_).trans (meas_ge_le_variance_div_sq hX hpos)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc
    μ[X] - θ ≤ μ[X] - X ω := sub_le_sub_left hω _
    _ ≤ |μ[X] - X ω| := le_abs_self _
    _ = |X ω - μ[X]| := abs_sub_comm _ _

private lemma chebyshev_measure_lt_threshold {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {θ : ℝ} (hθ : θ < μ[X]) :
    μ {ω | X ω < θ} ≤ ENNReal.ofReal (Var[X; μ] / (μ[X] - θ) ^ 2) := by
  refine (measure_mono ?_).trans (chebyshev_measure_le_threshold μ hX hθ)
  intro ω (hω : X ω < θ)
  exact le_of_lt hω

/-- Two-sided Chebyshev inequality on a probability space: for a square-integrable real random
variable `X` and `0 < t`, `ℙ {ω | t ≤ |X ω - ℙ[X]|} ≤ ENNReal.ofReal (Var[X; ℙ] / t ^ 2)`. -/
theorem chebyshev_le_sq_div_sq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : Ω → ℝ} (hX : MemLp X 2 ℙ)
    {t : ℝ} (ht : 0 < t) :
    ℙ {ω | t ≤ |X ω - ℙ[X]|} ≤ ENNReal.ofReal (Var[X; ℙ] / t ^ 2) :=
  chebyshev_measure_le_sq_div_sq ℙ hX ht

/-- One-sided lower-tail Chebyshev inequality on a probability space: if `θ < ℙ[X]`, then
`ℙ {ω | X ω ≤ θ} ≤ ENNReal.ofReal (Var[X; ℙ] / (ℙ[X] - θ) ^ 2)`. -/
theorem chebyshev_le_threshold {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : Ω → ℝ} (hX : MemLp X 2 ℙ)
    {θ : ℝ} (hθ : θ < ℙ[X]) :
    ℙ {ω | X ω ≤ θ} ≤ ENNReal.ofReal (Var[X; ℙ] / (ℙ[X] - θ) ^ 2) :=
  chebyshev_measure_le_threshold ℙ hX hθ

/-- Strict lower-tail Chebyshev inequality on a probability space: if `θ < ℙ[X]`, then
`ℙ {ω | X ω < θ} ≤ ENNReal.ofReal (Var[X; ℙ] / (ℙ[X] - θ) ^ 2)`. -/
theorem chebyshev_lt_threshold {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : Ω → ℝ} (hX : MemLp X 2 ℙ)
    {θ : ℝ} (hθ : θ < ℙ[X]) :
    ℙ {ω | X ω < θ} ≤ ENNReal.ofReal (Var[X; ℙ] / (ℙ[X] - θ) ^ 2) :=
  chebyshev_measure_lt_threshold ℙ hX hθ

/-- Real-valued one-sided lower-tail Chebyshev inequality on a probability space: if `θ < ℙ[X]`,
then `ℙ.real {ω | X ω ≤ θ} ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2`. -/
theorem chebyshev_real_le_threshold {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : Ω → ℝ} (hX : MemLp X 2 ℙ)
    {θ : ℝ} (hθ : θ < ℙ[X]) :
    (ℙ : Measure Ω).real {ω | X ω ≤ θ} ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2 := by
  have hle := chebyshev_le_threshold hX hθ
  have hnonneg : 0 ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg hle

/-- Real-valued strict lower-tail Chebyshev inequality on a probability space: if `θ < ℙ[X]`,
then `ℙ.real {ω | X ω < θ} ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2`. -/
theorem chebyshev_real_lt_threshold {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {X : Ω → ℝ} (hX : MemLp X 2 ℙ)
    {θ : ℝ} (hθ : θ < ℙ[X]) :
    (ℙ : Measure Ω).real {ω | X ω < θ} ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2 := by
  have hle := chebyshev_lt_threshold hX hθ
  have hnonneg : 0 ≤ Var[X; ℙ] / (ℙ[X] - θ) ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hnonneg hle

/-! ### Point-line incidences in $\mathbb{F}_q^2$ -/

private lemma card_ortho_nonzero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : F × F} (hd : d ≠ 0) :
    (Finset.univ.filter fun v : F × F ↦ d.1 * v.1 + d.2 * v.2 = 0).card =
      Fintype.card F := by
  by_cases hd1 : d.1 = 0
  · have hd2 : d.2 ≠ 0 := by
      intro hd2
      apply hd
      exact Prod.ext hd1 hd2
    have hEq : (Finset.univ.filter fun v : F × F ↦ d.1 * v.1 + d.2 * v.2 = 0) =
        Finset.univ.image (fun x : F ↦ (x, (0 : F))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, hd1, zero_mul, zero_add, mul_eq_zero, hd2, false_or]
      constructor
      · intro hy
        exact ⟨x, rfl, hy.symm⟩
      · rintro ⟨x', hx', hy⟩
        exact hy.symm
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.1),
      Finset.card_univ]
  · have hEq : (Finset.univ.filter fun v : F × F ↦ d.1 * v.1 + d.2 * v.2 = 0) =
        Finset.univ.image (fun y : F ↦ (-(d.1⁻¹ * d.2 * y), y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨y, ?_, rfl⟩
        have hx : d.1 * x = -(d.2 * y) := eq_neg_of_add_eq_zero_left h
        calc
          -(d.1⁻¹ * d.2 * y) = d.1⁻¹ * (-(d.2 * y)) := by ring
          _ = d.1⁻¹ * (d.1 * x) := by rw [hx]
          _ = (d.1⁻¹ * d.1) * x := by ring
          _ = x := by rw [inv_mul_cancel₀ hd1, one_mul]
      · rintro ⟨y, hx, rfl⟩
        rw [← hx]
        calc
          d.1 * (-(d.1⁻¹ * d.2 * y)) + d.2 * y
            = -(d.1 * d.1⁻¹) * (d.2 * y) + d.2 * y := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hd1]; ring
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.2),
      Finset.card_univ]

private lemma card_erase_zero_ortho {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : F × F) :
    ((Finset.univ.erase (0 : F × F)).filter fun v : F × F ↦
        d.1 * v.1 + d.2 * v.2 = 0).card =
      if d = 0 then Fintype.card F ^ 2 - 1 else Fintype.card F - 1 := by
  split_ifs with hd
  · subst hd
    have hEq : ((Finset.univ.erase (0 : F × F)).filter fun v : F × F ↦
        (0 : F × F).1 * v.1 + (0 : F × F).2 * v.2 = 0) =
        Finset.univ.erase (0 : F × F) := by
      ext v
      simp
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      sq]
  · rw [Finset.filter_erase, Finset.card_erase_of_mem, card_ortho_nonzero hd]
    simp

/-- Double-counting identity for the sum of squared line incidences over all nonzero directions
in `F × F`:
`∑ v ≠ 0, ∑ λ, |U ∩ ℓ_{v, λ}|^2 = (q - 1) * |U| * (|U| + q)`. -/
theorem sum_line_incidence_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U : Finset (F × F)) :
    ∑ v ∈ Finset.univ.erase (0 : F × F), ∑ lam : F,
        ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) ^ 2 =
      ((Fintype.card F : ℝ) - 1) * (U.card : ℝ) *
        ((U.card : ℝ) + (Fintype.card F : ℝ)) := by
  have hInner (v : F × F) :
      ∑ lam : F, ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) ^ 2 =
        ∑ p ∈ U, ∑ p' ∈ U,
          (if (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0 then (1 : ℝ) else 0) := by
    have hterm (lam : F) :
        ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) ^ 2 =
          ∑ p ∈ U, ∑ p' ∈ U,
            (if p.1 * v.1 + p.2 * v.2 = lam ∧ p'.1 * v.1 + p'.2 * v.2 = lam
             then (1 : ℝ) else 0) := by
      rw [sq, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
      split_ifs <;> simp_all
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    have hlin : (p.1 * v.1 + p.2 * v.2 = p'.1 * v.1 + p'.2 * v.2) ↔
        (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0 := by
      rw [← sub_eq_zero]
      constructor <;> intro h <;> linear_combination h
    by_cases hp : p.1 * v.1 + p.2 * v.2 = p'.1 * v.1 + p'.2 * v.2
    · have hp0 : (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0 := hlin.mp hp
      have huniq : ∀ lam : F,
          (if p.1 * v.1 + p.2 * v.2 = lam ∧ p'.1 * v.1 + p'.2 * v.2 = lam
           then (1 : ℝ) else 0) =
            (if lam = p.1 * v.1 + p.2 * v.2 then 1 else 0) := by
        intro lam
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.1.symm h2
        · subst h2
          exact absurd ⟨rfl, hp.symm⟩ h1
        · rfl
      simp [hp0, huniq]
    · have hp0 : (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 ≠ 0 := mt hlin.mpr hp
      simp only [hp0, ↓reduceIte]
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      have hneg : ¬(p.1 * v.1 + p.2 * v.2 = lam ∧ p'.1 * v.1 + p'.2 * v.2 = lam) := by
        rintro ⟨h1, h2⟩
        exact hp (h1.trans h2.symm)
      simp [hneg]
  simp_rw [hInner]
  rw [Finset.sum_comm]
  have hswap :
      (∑ p ∈ U, ∑ v ∈ Finset.univ.erase (0 : F × F), ∑ p' ∈ U,
          (if (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0 then (1 : ℝ) else 0)) =
        ∑ p ∈ U, ∑ p' ∈ U,
          (((Finset.univ.erase (0 : F × F)).filter fun v : F × F ↦
              (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0).card : ℝ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hswap]
  have h1q : 1 ≤ Fintype.card F := Fintype.card_pos
  have h1q2 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  have hpair (p p' : F × F) :
      (((Finset.univ.erase (0 : F × F)).filter fun v : F × F ↦
          (p.1 - p'.1) * v.1 + (p.2 - p'.2) * v.2 = 0).card : ℝ) =
        if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1 := by
    have hc := card_erase_zero_ortho (p - p')
    have hzero : p - p' = 0 ↔ p' = p := by rw [sub_eq_zero, eq_comm]
    change (((Finset.univ.erase (0 : F × F)).filter fun v : F × F ↦
        (p - p').1 * v.1 + (p - p').2 * v.2 = 0).card : ℝ) = _
    rw [hc]
    by_cases hp' : p' = p
    · have hp0 : p - p' = 0 := hzero.mpr hp'
      have hite1 : (if p - p' = 0 then Fintype.card F ^ 2 - 1 else Fintype.card F - 1) =
          Fintype.card F ^ 2 - 1 := by simp [hp0]
      have hite2 : (if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1) =
          (Fintype.card F : ℝ) ^ 2 - 1 := by simp [hp']
      rw [hite1, hite2]
      push_cast [h1q2]
      rfl
    · have hp0 : p - p' ≠ 0 := mt hzero.mp hp'
      have hite1 : (if p - p' = 0 then Fintype.card F ^ 2 - 1 else Fintype.card F - 1) =
          Fintype.card F - 1 := by simp [hp0]
      have hite2 : (if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1) =
          (Fintype.card F : ℝ) - 1 := by simp [hp']
      rw [hite1, hite2]
      push_cast [h1q]
      rfl
  simp_rw [hpair]
  have hdiag (p : F × F) (hp : p ∈ U) :
      (∑ p' ∈ U,
          (if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1)) =
        ((Fintype.card F : ℝ) ^ 2 - 1) +
          ((U.card : ℝ) - 1) * ((Fintype.card F : ℝ) - 1) := by
    rw [← Finset.add_sum_erase U _ hp]
    simp only [↓reduceIte]
    have hrest :
        ∑ p' ∈ U.erase p,
            (if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1) =
          ∑ _p' ∈ U.erase p, ((Fintype.card F : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun p' hp' ↦ ?_
      simp [Finset.ne_of_mem_erase hp']
    rw [hrest, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp]
    have h1u : 1 ≤ U.card := Finset.card_pos.mpr ⟨p, hp⟩
    push_cast [h1u]
    ring
  calc
    ∑ p ∈ U, ∑ p' ∈ U,
        (if p' = p then (Fintype.card F : ℝ) ^ 2 - 1 else (Fintype.card F : ℝ) - 1)
      = ∑ _p ∈ U, (((Fintype.card F : ℝ) ^ 2 - 1) +
          ((U.card : ℝ) - 1) * ((Fintype.card F : ℝ) - 1)) :=
        Finset.sum_congr rfl fun p hp ↦ hdiag p hp
    _ = (U.card : ℝ) * (((Fintype.card F : ℝ) ^ 2 - 1) +
          ((U.card : ℝ) - 1) * ((Fintype.card F : ℝ) - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card F : ℝ) - 1) * (U.card : ℝ) *
          ((U.card : ℝ) + (Fintype.card F : ℝ)) := by ring

private lemma sum_line_incidence {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (U : Finset (F × F)) (v : F × F) :
    ∑ lam : F, (U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card = U.card := by
  simpa using (Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ)
    (f := fun p ↦ p.1 * v.1 + p.2 * v.2) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Point-line incidence lemma in `F × F`: for `1 ≤ t`, `0 < c < 1`, `4 * t / c < |F|`, and
any `U : Finset (F × F)` with `|F| ^ 2 / t ≤ |U|`, there exists a nonzero vector `v : F × F`
such that at least `(1 - c) * |F|` lines `{(x, y) | x * v.1 + y * v.2 = λ}` meet `U` in at
least `|F| / (2 * t)` points. Proved via Chebyshev's inequality on `uniformOn Set.univ`. -/
theorem exists_dir_many_heavy_lines {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t c : ℝ} (ht : 1 ≤ t) (hc0 : 0 < c) (hc1 : c < 1)
    (hq : 4 * t / c < (Fintype.card F : ℝ)) (U : Finset (F × F))
    (hU : (Fintype.card F : ℝ) ^ 2 / t ≤ (U.card : ℝ)) :
    ∃ v : F × F, v ≠ 0 ∧
      ((Finset.univ.filter fun lam : F ↦
        (Fintype.card F : ℝ) / (2 * t) ≤
          ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ)).card : ℝ) ≥
        (1 - c) * (Fintype.card F : ℝ) := by
  have ht0 : 0 < t := by linarith
  have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2leR : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast h2le
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  let q : ℝ := (Fintype.card F : ℝ)
  let u : ℝ := (U.card : ℝ)
  have hq2_sub_pos : 0 < q ^ 2 - 1 := by
    have : (2 : ℝ) ≤ q := h2leR
    nlinarith
  let dirs : Finset (F × F) := Finset.univ.erase (0 : F × F)
  have hdirs_nonempty : dirs.Nonempty := by
    refine ⟨((1 : F), (0 : F)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    simp
  have hdirs_card : (dirs.card : ℝ) = q ^ 2 - 1 := by
    have h1q2 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ← sq]
    push_cast [h1q2]
    rfl
  let f : F × F → ℝ := fun v ↦
    ∑ lam : F, ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) ^ 2
  have hsum_eq : ∑ v ∈ dirs, f v = (q - 1) * u * (u + q) :=
    sum_line_incidence_sq U
  have hexists_v : ∃ v ∈ dirs, (dirs.card : ℝ) * f v ≤ ∑ w ∈ dirs, f w := by
    by_contra! hgt
    have hlt_all : ∀ v ∈ dirs, (dirs.card : ℝ)⁻¹ * ∑ w ∈ dirs, f w < f v := by
      intro v hv
      rw [inv_mul_lt_iff₀ (hdirs_card.symm ▸ hq2_sub_pos)]
      exact hgt v hv
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hdirs_nonempty hlt_all
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (hdirs_card.symm ▸ hq2_sub_pos.ne'), one_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨v, hv_mem, hv_bound⟩ := hexists_v
  have hv_ne : v ≠ 0 := Finset.ne_of_mem_erase hv_mem
  rw [hdirs_card, hsum_eq] at hv_bound
  have hq_ne : q ≠ 0 := hq0.ne'
  have hv_sq_le : f v ≤ u ^ 2 / q + u := by
    have hq1_pos : 0 < q + 1 := by linarith
    have hqm1_pos : 0 < q - 1 := by
      have : (2 : ℝ) ≤ q := h2leR
      linarith
    have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    have hv1 : (q + 1) * f v ≤ u * (u + q) := by
      have : (q - 1) * ((q + 1) * f v) ≤ (q - 1) * (u * (u + q)) := by
        calc
          (q - 1) * ((q + 1) * f v) = (q ^ 2 - 1) * f v := by rw [hfact]; ring
          _ ≤ (q - 1) * u * (u + q) := hv_bound
          _ = (q - 1) * (u * (u + q)) := by ring
      exact le_of_mul_le_mul_left this hqm1_pos
    have hv2 : f v ≤ u * (u + q) / (q + 1) := (le_div_iff₀' hq1_pos).mpr hv1
    have hdiv_le : u * (u + q) / (q + 1) ≤ u * (u + q) / q :=
      div_le_div_of_nonneg_left (by positivity) hq0 (by linarith)
    calc
      f v ≤ u * (u + q) / (q + 1) := hv2
      _ ≤ u * (u + q) / q := hdiv_le
      _ = u ^ 2 / q + u := by field_simp [hq_ne]
  let X : F → ℝ := fun lam ↦ ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ)
  have hsum_X : ∑ lam : F, X lam = u := by
    change ∑ lam : F, ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) = (U.card : ℝ)
    exact_mod_cast sum_line_incidence U v
  -- Set up uniform probability space on F and apply Chebyshev's inequality.
  let mF : MeasurableSpace F := ⊤
  let _ : MeasureSpace F :=
    { volume := @uniformOn F mF (Set.univ : Set F)
      toMeasurableSpace := mF }
  have hmsc : MeasurableSingletonClass F := ⟨fun _ ↦ trivial⟩
  have hprob : IsProbabilityMeasure (ℙ : Measure F) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hX_meas : Measurable X := fun _ _ ↦ trivial
  have hX_mem : MemLp X 2 ℙ := by
    rw [memLp_two_iff_integrable_sq hX_meas.aestronglyMeasurable]
    change Integrable (fun lam ↦ X lam ^ 2) (uniformOn (Set.univ : Set F))
    simpa only [Finset.coe_univ] using
      Finset.integrable_uniformOn_finset Finset.univ (fun lam ↦ X lam ^ 2)
  have hmean : ℙ[X] = u / q := by
    change ∫ lam, X lam ∂(uniformOn (Set.univ : Set F)) = u / q
    rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, hsum_X,
      inv_mul_eq_div]
  have hsecond : ℙ[X ^ 2] = q⁻¹ * f v := by
    change ∫ lam, (X ^ 2) lam ∂(uniformOn (Set.univ : Set F)) = q⁻¹ * f v
    rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    rfl
  have hvar : Var[X; ℙ] ≤ u / q := by
    rw [variance_eq_sub hX_mem, hsecond, hmean]
    have hle1 : q⁻¹ * f v ≤ q⁻¹ * (u ^ 2 / q + u) :=
      mul_le_mul_of_nonneg_left hv_sq_le (inv_nonneg.mpr hq0.le)
    calc
      q⁻¹ * f v - (u / q) ^ 2 ≤ q⁻¹ * (u ^ 2 / q + u) - (u / q) ^ 2 :=
        sub_le_sub_right hle1 _
      _ = u / q := by field_simp [hq_ne]; ring
  have hqt_le_mean : q / t ≤ u / q := by
    rw [le_div_iff₀ hq0]
    calc
      q / t * q = q ^ 2 / t := by ring
      _ ≤ u := hU
  let θ : ℝ := q / (2 * t)
  have hθ_lt : θ < u / q := by
    have h1 : θ < q / t := by
      dsimp [θ]
      have : q / (2 * t) < q / t ↔ q * t < q * (2 * t) := by
        rw [div_lt_div_iff₀ (by positivity) ht0]
      rw [this]
      nlinarith
    exact h1.trans_le hqt_le_mean
  have hθ_lt' : θ < ℙ[X] := hθ_lt.trans_eq hmean.symm
  have hhalf_mean : (u / q) / 2 ≤ u / q - θ := by
    have : θ ≤ (u / q) / 2 := by
      dsimp [θ]
      calc
        q / (2 * t) = (q / t) / 2 := by ring
        _ ≤ (u / q) / 2 := div_le_div_of_nonneg_right hqt_le_mean (by norm_num)
    linarith
  have hmean_pos : 0 < u / q := (div_pos hq0 ht0).trans_le hqt_le_mean
  have hcheb : (ℙ : Measure F).real {lam | X lam < θ} ≤ Var[X; ℙ] / (u / q - θ) ^ 2 := by
    simpa only [hmean] using chebyshev_real_lt_threshold hX_mem hθ_lt'
  have hprob_lt : (ℙ : Measure F).real {lam | X lam < θ} ≤ 4 * t / q := by
    have hden_pos : 0 < ((u / q) / 2) ^ 2 := by positivity
    have hsq_le : ((u / q) / 2) ^ 2 ≤ (u / q - θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf_mean 2
    calc
      (ℙ : Measure F).real {lam | X lam < θ} ≤ Var[X; ℙ] / (u / q - θ) ^ 2 := hcheb
      _ ≤ (u / q) / (u / q - θ) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ ≤ (u / q) / ((u / q) / 2) ^ 2 :=
        div_le_div_of_nonneg_left hmean_pos.le hden_pos hsq_le
      _ = 4 / (u / q) := by field_simp [hmean_pos.ne']; ring
      _ ≤ 4 / (q / t) :=
        div_le_div_of_nonneg_left (by norm_num) (div_pos hq0 ht0) hqt_le_mean
      _ = 4 * t / q := by field_simp [hq_ne, ht0.ne']
  let bad : Finset F := Finset.univ.filter fun lam ↦ X lam < θ
  have hbad_set : {lam : F | X lam < θ} = (bad : Set F) := by
    ext lam
    simp [bad]
  have hbad_real : (ℙ : Measure F).real {lam | X lam < θ} = (bad.card : ℝ) / q := by
    rw [hbad_set]
    change (uniformOn (Set.univ : Set F)).real (bad : Set F) = (bad.card : ℝ) / q
    exact Finset.uniformOn_univ_real_finset bad
  have hbad_lt_c : (bad.card : ℝ) / q < c := by
    rw [← hbad_real]
    have h4tc : 4 * t / q < c := by
      rw [div_lt_iff₀ hq0]
      have : 4 * t < c * q := by
        rw [← div_lt_iff₀' hc0]
        exact hq
      exact this
    exact hprob_lt.trans_lt h4tc
  have hbad_lt_cq : (bad.card : ℝ) < c * q := (div_lt_iff₀ hq0).mp hbad_lt_c
  let good : Finset F := Finset.univ.filter fun lam ↦ θ ≤ X lam
  have hpart : good.card + bad.card = Fintype.card F := by
    have hcompl : bad = Finset.univ.filter (fun lam ↦ ¬(θ ≤ X lam)) := by
      ext lam
      simp [bad, not_le]
    rw [hcompl]
    simpa [good] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset F)) (p := fun lam ↦ θ ≤ X lam)
  have hgood_real : (good.card : ℝ) = q - (bad.card : ℝ) := by
    have hsumR : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card F : ℝ) := by exact_mod_cast hpart
    change (good.card : ℝ) + (bad.card : ℝ) = q at hsumR
    linarith
  refine ⟨v, hv_ne, ?_⟩
  change (1 - c) * q ≤ (good.card : ℝ)
  rw [hgood_real]
  linarith

/-- Exact-equality form of `exists_dir_many_heavy_lines` matching `|U| = q ^ 2 / t`. -/
theorem exists_dir_many_heavy_lines_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t c : ℝ} (ht : 1 ≤ t) (hc0 : 0 < c) (hc1 : c < 1)
    (hq : 4 * t / c < (Fintype.card F : ℝ)) (U : Finset (F × F))
    (hU : (U.card : ℝ) = (Fintype.card F : ℝ) ^ 2 / t) :
    ∃ v : F × F, v ≠ 0 ∧
      ((Finset.univ.filter fun lam : F ↦
        (Fintype.card F : ℝ) / (2 * t) ≤
          ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ)).card : ℝ) ≥
        (1 - c) * (Fintype.card F : ℝ) :=
  exists_dir_many_heavy_lines ht hc0 hc1 hq U hU.ge

/-- Set-cardinality form of `exists_dir_many_heavy_lines` requiring no `DecidableEq`
typeclass on `F`. -/
theorem exists_dir_many_heavy_lines_set {F : Type*} [Field F] [Fintype F]
    {t c : ℝ} (ht : 1 ≤ t) (hc0 : 0 < c) (hc1 : c < 1)
    (hq : 4 * t / c < (Fintype.card F : ℝ)) (U : Set (F × F))
    (hU : (Fintype.card F : ℝ) ^ 2 / t ≤ (U.ncard : ℝ)) :
    ∃ v : F × F, v ≠ 0 ∧
      ({lam : F | (Fintype.card F : ℝ) / (2 * t) ≤
          ({p ∈ U | p.1 * v.1 + p.2 * v.2 = lam}.ncard : ℝ)}.ncard : ℝ) ≥
        (1 - c) * (Fintype.card F : ℝ) := by
  classical
  let Ufin : Finset (F × F) := U.toFinset
  have hUfin : (Fintype.card F : ℝ) ^ 2 / t ≤ (Ufin.card : ℝ) := by
    simpa [Ufin, Set.ncard_eq_toFinset_card'] using hU
  obtain ⟨v, hv_ne, hv_card⟩ := exists_dir_many_heavy_lines ht hc0 hc1 hq Ufin hUfin
  refine ⟨v, hv_ne, ?_⟩
  have hset_eq :
      {lam : F | (Fintype.card F : ℝ) / (2 * t) ≤
          ({p ∈ U | p.1 * v.1 + p.2 * v.2 = lam}.ncard : ℝ)} =
        (Finset.univ.filter fun lam : F ↦
          (Fintype.card F : ℝ) / (2 * t) ≤
            ((Ufin.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ) : Set F) := by
    ext lam
    have hinner : {p ∈ U | p.1 * v.1 + p.2 * v.2 = lam} =
        (Ufin.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam : Set (F × F)) := by
      ext p
      simp [Ufin]
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hinner, Set.ncard_coe_finset]
  rw [hset_eq, Set.ncard_coe_finset]
  exact hv_card

/-! ### Quantitative Raimi theorem for $\mathrm{SL}_2(\mathbb{F}_q)$ -/

/-- Explicit density constant $\alpha(r, t) = (128 r t^2)^{-1}$ for the
$\mathrm{SL}_2(\mathbb{F}_q)$ Raimi partition theorem. -/
def slAlpha (r t : ℕ) : ℝ :=
  (1 : ℝ) / (128 * (r : ℝ) * (t : ℝ) ^ 2)

/-- Definitional unfolding of `slAlpha`. -/
theorem slAlpha_def (r t : ℕ) :
    slAlpha r t = (1 : ℝ) / (128 * (r : ℝ) * (t : ℝ) ^ 2) :=
  rfl

/-- Strict positivity of `slAlpha r t` for `1 ≤ r` and `1 ≤ t`. -/
theorem slAlpha_pos {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) : 0 < slAlpha r t := by
  rw [slAlpha_def]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  positivity

/-- Explicit field-order threshold $q_0(r, t) = 32 r t$ for the
$\mathrm{SL}_2(\mathbb{F}_q)$ Raimi partition theorem. -/
def slQ0 (r t : ℕ) : ℕ :=
  32 * r * t

/-- Definitional unfolding of `slQ0`. -/
theorem slQ0_def (r t : ℕ) : slQ0 r t = 32 * r * t := rfl

/-- Exact cardinality formula `Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1)`
over any finite field `F` of cardinality `q`. -/
theorem card_specialLinearGroup_fin_two (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [Matrix.card_SL_field]
  set q := Fintype.card F
  have h2q : 2 ≤ q := Fintype.one_lt_card
  have hqm1_pos : 0 < q - 1 := by omega
  rw [Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have hprod : (q ^ 2 - 1) * (q ^ 2 - q) = (q * (q ^ 2 - 1)) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith,
      show q ≤ q ^ 2 by nlinarith]
    ring
  rw [hprod, Nat.mul_div_cancel _ hqm1_pos]

private def mat2 {F : Type*} (a b c d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

private lemma det_mat2 {F : Type*} [CommRing F] (a b c d : F) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

private lemma card_topRow_fiber_eq {F : Type*} [Field F] [Fintype F]
    {x y : F} (hxy : (x, y) ≠ 0) :
    Nat.card {M : Matrix.SpecialLinearGroup (Fin 2) F // M.1 0 0 = x ∧ M.1 0 1 = y} =
      Fintype.card F := by
  classical
  have hequiv :
      {M : Matrix.SpecialLinearGroup (Fin 2) F // M.1 0 0 = x ∧ M.1 0 1 = y} ≃ F := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply hxy
        exact Prod.ext hx hy
      refine
        { toFun := fun M ↦ M.1.1 1 1
          invFun := fun w ↦ ⟨⟨mat2 0 y (-y⁻¹) w, by
            rw [det_mat2, zero_mul, zero_sub, mul_neg, neg_neg,
              mul_inv_cancel₀ hy]⟩, hx.symm, rfl⟩
          left_inv := fun M ↦ by
            apply Subtype.ext
            apply Subtype.ext
            ext i j
            have hdet := M.1.2
            rw [Matrix.det_fin_two] at hdet
            have h00 : M.1.1 0 0 = 0 := M.2.1.trans hx
            have h01 : M.1.1 0 1 = y := M.2.2
            rw [h00, h01, zero_mul, zero_sub] at hdet
            have h10 : M.1.1 1 0 = -y⁻¹ := by
              have hmul : y * M.1.1 1 0 = -1 := by linear_combination -hdet
              calc
                M.1.1 1 0 = (y⁻¹ * y) * M.1.1 1 0 := by rw [inv_mul_cancel₀ hy, one_mul]
                _ = y⁻¹ * (y * M.1.1 1 0) := by ring
                _ = y⁻¹ * (-1) := by rw [hmul]
                _ = -y⁻¹ := by ring
            fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, mat2]
          right_inv := fun w ↦ by simp [mat2] }
    · refine
        { toFun := fun M ↦ M.1.1 1 0
          invFun := fun z ↦ ⟨⟨mat2 x y z (x⁻¹ * (1 + y * z)), by
            rw [det_mat2]
            calc
              x * (x⁻¹ * (1 + y * z)) - y * z = (x * x⁻¹) * (1 + y * z) - y * z := by ring
              _ = 1 := by rw [mul_inv_cancel₀ hx]; ring⟩, rfl, rfl⟩
          left_inv := fun M ↦ by
            apply Subtype.ext
            apply Subtype.ext
            ext i j
            have hdet := M.1.2
            rw [Matrix.det_fin_two] at hdet
            have h00 : M.1.1 0 0 = x := M.2.1
            have h01 : M.1.1 0 1 = y := M.2.2
            rw [h00, h01] at hdet
            have h11 : M.1.1 1 1 = x⁻¹ * (1 + y * M.1.1 1 0) := by
              calc
                M.1.1 1 1 = (x⁻¹ * x) * M.1.1 1 1 := by rw [inv_mul_cancel₀ hx, one_mul]
                _ = x⁻¹ * (x * M.1.1 1 1 - y * M.1.1 1 0 + y * M.1.1 1 0) := by ring
                _ = x⁻¹ * (1 + y * M.1.1 1 0) := by rw [hdet]
            fin_cases i <;> fin_cases j <;> simp [h00, h01, h11, mat2]
          right_inv := fun z ↦ by simp [mat2] }
  exact (Nat.card_congr hequiv).trans (Nat.card_eq_fintype_card)

private lemma card_topRow_fiber_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset (Matrix.SpecialLinearGroup (Fin 2) F)) (p : F × F) :
    (A.filter fun M ↦ (M.1 0 0, M.1 0 1) = p).card ≤ Fintype.card F := by
  classical
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin 2) F) := Fintype.ofFinite _
  by_cases hp : p = 0
  · have hemp : A.filter (fun M ↦ (M.1 0 0, M.1 0 1) = p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro M _ hM
      have h00 : M.1 0 0 = 0 := by rw [hp] at hM; exact (Prod.mk.injEq ..).mp hM |>.1
      have h01 : M.1 0 1 = 0 := by rw [hp] at hM; exact (Prod.mk.injEq ..).mp hM |>.2
      have hdet := M.2
      rw [Matrix.det_fin_two, h00, h01, zero_mul, zero_mul, sub_zero] at hdet
      exact zero_ne_one hdet
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · let S : Set (Matrix.SpecialLinearGroup (Fin 2) F) :=
      {M | M.1 0 0 = p.1 ∧ M.1 0 1 = p.2}
    have hsub : ((A.filter fun M ↦ (M.1 0 0, M.1 0 1) = p : Finset _) : Set _) ⊆ S := by
      intro M hM
      rw [Finset.mem_coe, Finset.mem_filter] at hM
      exact ⟨(Prod.mk.injEq ..).mp hM.2 |>.1, (Prod.mk.injEq ..).mp hM.2 |>.2⟩
    calc
      (A.filter fun M ↦ (M.1 0 0, M.1 0 1) = p).card
        = ((A.filter fun M ↦ (M.1 0 0, M.1 0 1) = p : Finset _) : Set _).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card {M : Matrix.SpecialLinearGroup (Fin 2) F //
            M.1 0 0 = p.1 ∧ M.1 0 1 = p.2} := by
          rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1
          ext M
          simp [S]
      _ = Fintype.card F := card_topRow_fiber_eq hp

/-- Quantitative Raimi partition theorem for `Matrix.SpecialLinearGroup (Fin 2) F` with explicit
constants `slAlpha r t` and `slQ0 r t`, holding for every finite field `F` of cardinality
strictly greater than `slQ0 r t`. -/
theorem theorem_3_2_explicit {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (F : Type*) [Field F] [Fintype F] (hq : slQ0 r t < Fintype.card F) :
    ∃ E : Fin r → Set (Matrix.SpecialLinearGroup (Fin 2) F),
      Set.PairwiseDisjoint Set.univ E ∧ (⋃ i : Fin r, E i) = Set.univ ∧
      ∀ G : Fin t → Set (Matrix.SpecialLinearGroup (Fin 2) F),
        (⋃ j : Fin t, G j) = Set.univ →
        ∃ (m : Fin t) (h : Matrix.SpecialLinearGroup (Fin 2) F),
          ∀ i : Fin r,
            (((fun x ↦ x * h) '' G m ∩ E i).ncard : ℝ) ≥
              slAlpha r t * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) := by
  classical
  let _ : Fintype (Matrix.SpecialLinearGroup (Fin 2) F) := Fintype.ofFinite _
  let q : ℕ := Fintype.card F
  let k : ℕ := q / r
  have hq0_def : slQ0 r t = 32 * r * t := slQ0_def r t
  have hr_pos : 0 < r := by omega
  have ht_pos : 0 < t := by omega
  have hk_pos : 0 < k := Nat.div_pos (by nlinarith) hr_pos
  have h2q : 2 ≤ q := Fintype.one_lt_card
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  let e : F ≃ Fin q := Fintype.equivFin F
  let partIdx : F → Fin r := fun x ↦ ⟨min ((e x).1 / k) (r - 1), by omega⟩
  let I : Fin r → Finset F := fun i ↦ Finset.univ.filter fun x ↦ partIdx x = i
  have hI_card : ∀ i : Fin r, k ≤ (I i).card := by
    intro i
    let f : Fin k → F := fun j ↦ e.symm ⟨i.1 * k + j.1, by
      have hi : i.1 + 1 ≤ r := i.2
      have hj : j.1 < k := j.2
      have hrk : r * k ≤ q := Nat.mul_div_le q r
      nlinarith⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      have h1 := e.symm.injective hj
      have h2 := congrArg Fin.val h1
      dsimp at h2
      exact Fin.ext (by omega)
    have hf_mem : ∀ j : Fin k, f j ∈ I i := by
      intro j
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext
      dsimp [partIdx, f]
      rw [Equiv.apply_symm_apply]
      have hdiv : (i.1 * k + j.1) / k = i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk_pos, Nat.div_eq_of_lt j.2, zero_add]
      rw [hdiv]
      exact min_eq_left (by omega)
    calc
      k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = ((Finset.univ : Finset (Fin k)).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (I i).card := Finset.card_le_card (by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hf_mem j)
  let E : Fin r → Set (Matrix.SpecialLinearGroup (Fin 2) F) :=
    fun i ↦ {M | partIdx (M.1 0 0) = i}
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro M hMi hMj
    exact hij (hMi.symm.trans hMj)
  · ext M
    simp [E]
  · intro G hG
    let Gfin : Fin t → Finset (Matrix.SpecialLinearGroup (Fin 2) F) := fun j ↦ (G j).toFinset
    have hcov : Finset.univ ⊆ Finset.univ.biUnion Gfin := by
      intro M _
      have hM : M ∈ ⋃ j : Fin t, G j := by rw [hG]; trivial
      rcases Set.mem_iUnion.mp hM with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (Set.mem_toFinset).2 hj⟩
    have hsum_ge :
        Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) ≤ ∑ j : Fin t, (Gfin j).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hexists_m : ∃ m : Fin t,
        Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) ≤ t * (Gfin m).card := by
      by_contra! hlt
      have hsum_lt : ∑ j : Fin t, t * (Gfin j).card <
          ∑ _j : Fin t, Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht_pos⟩⟩)
          (fun j _ ↦ hlt j)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hsum_lt
      exact Nat.not_le_of_gt hsum_lt (Nat.mul_le_mul_left t hsum_ge)
    obtain ⟨m, hm_card⟩ := hexists_m
    let Fm : Finset (Matrix.SpecialLinearGroup (Fin 2) F) := Gfin m
    have hSL_card : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1) := by
      rw [← Nat.card_eq_fintype_card]
      exact card_specialLinearGroup_fin_two F
    have hSL_ge_real :
        (q : ℝ) ^ 3 / 2 ≤ (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) := by
      rw [hSL_card]
      have h1q2 : 1 ≤ q ^ 2 := by nlinarith
      push_cast [h1q2]
      have h2qR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2q
      nlinarith
    have hSL_le_real :
        (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) ≤ (q : ℝ) ^ 3 := by
      have hcard_eq : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1) :=
        card_specialLinearGroup_fin_two F
      rw [hcard_eq]
      have h1q2 : 1 ≤ q ^ 2 := by nlinarith
      push_cast [h1q2]
      nlinarith
    have hFm_ge : (q : ℝ) ^ 3 / (2 * (t : ℝ)) ≤ (Fm.card : ℝ) := by
      have hmR : (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) ≤
          (t : ℝ) * (Fm.card : ℝ) := by exact_mod_cast hm_card
      rw [div_le_iff₀ (by positivity)]
      calc
        (q : ℝ) ^ 3 = 2 * ((q : ℝ) ^ 3 / 2) := by ring
        _ ≤ 2 * (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) := by linarith
        _ ≤ 2 * ((t : ℝ) * (Fm.card : ℝ)) := by linarith
        _ = (Fm.card : ℝ) * (2 * (t : ℝ)) := by ring
    let π : Matrix.SpecialLinearGroup (Fin 2) F → F × F := fun M ↦ (M.1 0 0, M.1 0 1)
    let U : Finset (F × F) :=
      Finset.univ.filter fun p ↦ (q : ℝ) / (4 * (t : ℝ)) ≤ ((Fm.filter fun M ↦ π M = p).card : ℝ)
    have hFm_fiber : Fm.card = ∑ p : F × F, (Fm.filter fun M ↦ π M = p).card :=
      Finset.card_eq_sum_card_fiberwise (f := π) (fun _ _ ↦ Finset.mem_univ _)
    have hFm_le : (Fm.card : ℝ) ≤
        (U.card : ℝ) * (q : ℝ) + (q : ℝ) ^ 3 / (4 * (t : ℝ)) := by
      have hFmR : (Fm.card : ℝ) = ∑ p : F × F, ((Fm.filter fun M ↦ π M = p).card : ℝ) := by
        exact_mod_cast hFm_fiber
      rw [hFmR, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p ↦ (q : ℝ) / (4 * (t : ℝ)) ≤ ((Fm.filter fun M ↦ π M = p).card : ℝ))]
      have h1 :
          ∑ p ∈ U, ((Fm.filter fun M ↦ π M = p).card : ℝ) ≤ (U.card : ℝ) * (q : ℝ) := by
        calc
          ∑ p ∈ U, ((Fm.filter fun M ↦ π M = p).card : ℝ) ≤ ∑ _p ∈ U, (q : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ by exact_mod_cast card_topRow_fiber_le Fm p
          _ = (U.card : ℝ) * (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      let Ucompl : Finset (F × F) :=
        Finset.univ.filter fun p ↦ ¬((q : ℝ) / (4 * (t : ℝ)) ≤
          ((Fm.filter fun M ↦ π M = p).card : ℝ))
      have h2 :
          ∑ p ∈ Ucompl, ((Fm.filter fun M ↦ π M = p).card : ℝ) ≤
            (q : ℝ) ^ 3 / (4 * (t : ℝ)) := by
        have hsum_le : ∑ p ∈ Ucompl, ((Fm.filter fun M ↦ π M = p).card : ℝ) ≤
            ∑ _p ∈ Ucompl, (q : ℝ) / (4 * (t : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_filter] at hp
          exact le_of_lt (lt_of_not_ge hp.2)
        have hcard_le : (Ucompl.card : ℝ) ≤ (q : ℝ) ^ 2 := by
          have : Ucompl.card ≤ Fintype.card (F × F) := Finset.card_filter_le _ _ |>.trans_eq
            (Finset.card_univ)
          rw [Fintype.card_prod, ← sq] at this
          exact_mod_cast this
        calc
          ∑ p ∈ Ucompl, ((Fm.filter fun M ↦ π M = p).card : ℝ) ≤
              (Ucompl.card : ℝ) * ((q : ℝ) / (4 * (t : ℝ))) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hsum_le
          _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) / (4 * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (q : ℝ) ^ 3 / (4 * (t : ℝ)) := by ring
      exact add_le_add h1 h2
    have hU_ge : (q : ℝ) ^ 2 / (4 * (t : ℝ)) ≤ (U.card : ℝ) := by
      have hhalf : (q : ℝ) ^ 3 / (2 * (t : ℝ)) - (q : ℝ) ^ 3 / (4 * (t : ℝ)) =
          (q : ℝ) ^ 3 / (4 * (t : ℝ)) := by ring
      have h1 : (q : ℝ) ^ 3 / (4 * (t : ℝ)) ≤ (U.card : ℝ) * (q : ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc
        (q : ℝ) ^ 2 = ((q : ℝ) ^ 3 / (4 * (t : ℝ))) * ((4 * (t : ℝ)) / (q : ℝ)) := by
          field_simp
        _ ≤ ((U.card : ℝ) * (q : ℝ)) * ((4 * (t : ℝ)) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (U.card : ℝ) * (4 * (t : ℝ)) := by field_simp
    have ht'_ge : (1 : ℝ) ≤ 4 * (t : ℝ) := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hc_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
    have hc_lt1 : 1 / (2 * (r : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hq_lem : 4 * (4 * (t : ℝ)) / (1 / (2 * (r : ℝ))) < (q : ℝ) := by
      have hlt : 32 * (r : ℝ) * (t : ℝ) < (q : ℝ) := by
        rw [hq0_def] at hq
        exact_mod_cast hq
      calc
        4 * (4 * (t : ℝ)) / (1 / (2 * (r : ℝ))) = 32 * (r : ℝ) * (t : ℝ) := by field_simp; ring
        _ < (q : ℝ) := hlt
    obtain ⟨v, hv_ne, hv_lines⟩ :=
      exists_dir_many_heavy_lines ht'_ge hc_pos hc_lt1 hq_lem U hU_ge
    let B : Finset F := Finset.univ.filter fun lam : F ↦
      (q : ℝ) / (8 * (t : ℝ)) ≤ ((U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam).card : ℝ)
    have hB_card : (1 - 1 / (2 * (r : ℝ))) * (q : ℝ) ≤ (B.card : ℝ) := by
      simpa [B, show 2 * (4 * (t : ℝ)) = 8 * (t : ℝ) by ring] using hv_lines
    let h : Matrix.SpecialLinearGroup (Fin 2) F :=
      if hv2 : v.2 = 0 then
        ⟨mat2 v.1 0 0 v.1⁻¹, by
          have hv1 : v.1 ≠ 0 := fun h1 ↦ hv_ne (Prod.ext h1 hv2)
          rw [det_mat2, mul_inv_cancel₀ hv1, mul_zero, sub_zero]⟩
      else
        ⟨mat2 v.1 (-v.2⁻¹) v.2 0, by
          rw [det_mat2, mul_zero, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hv2]⟩
    have hh_col : h.1 0 0 = v.1 ∧ h.1 1 0 = v.2 := by
      by_cases hv2 : v.2 = 0 <;> simp [h, hv2, mat2]
    refine ⟨m, h, fun i ↦ ?_⟩
    have hIB_ge : (q : ℝ) / (4 * (r : ℝ)) ≤ ((I i ∩ B).card : ℝ) := by
      have hI_real : (q : ℝ) / (r : ℝ) - 1 < ((I i).card : ℝ) := by
        have hq_div : q < (k + 1) * r := by
          have hrem : q % r < r := Nat.mod_lt q hr_pos
          have hdecomp := Nat.div_add_mod q r
          dsimp [k]
          nlinarith
        have hq_divR : (q : ℝ) < ((k : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hq_div
        have hk_leR : (k : ℝ) ≤ ((I i).card : ℝ) := by exact_mod_cast hI_card i
        have : (q : ℝ) / (r : ℝ) < (k : ℝ) + 1 := (div_lt_iff₀ hrR_pos).mpr hq_divR
        linarith
      have hBc_le : ((Finset.univ \ B).card : ℝ) ≤ (q : ℝ) / (2 * (r : ℝ)) := by
        have hsub : B ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
        have hBq : B.card ≤ Fintype.card F := Finset.card_le_univ B
        have hBqR : (B.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hBq
        have hdiff_eq : (q : ℝ) - (1 - 1 / (2 * (r : ℝ))) * (q : ℝ) = (q : ℝ) / (2 * (r : ℝ)) := by
          ring
        rw [Nat.cast_sub hBq]
        change (q : ℝ) - (B.card : ℝ) ≤ (q : ℝ) / (2 * (r : ℝ))
        linarith
      have hcov_I : I i ⊆ (I i ∩ B) ∪ (Finset.univ \ B) := by
        intro lam hlam
        by_cases hB : lam ∈ B
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hlam, hB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hB⟩)
      have hcard_cov : (I i).card ≤ (I i ∩ B).card + (Finset.univ \ B).card :=
        (Finset.card_le_card hcov_I).trans (Finset.card_union_le _ _)
      have hcard_covR : ((I i).card : ℝ) ≤
          ((I i ∩ B).card : ℝ) + ((Finset.univ \ B).card : ℝ) := by exact_mod_cast hcard_cov
      have hq_gt_4r : 1 < (q : ℝ) / (4 * (r : ℝ)) := by
        rw [one_lt_div (by positivity)]
        have h4r : 4 * r < q := by
          rw [hq0_def] at hq
          nlinarith
        exact_mod_cast h4r
      have hsplit : (q : ℝ) / (r : ℝ) - (q : ℝ) / (2 * (r : ℝ)) =
          (q : ℝ) / (4 * (r : ℝ)) + (q : ℝ) / (4 * (r : ℝ)) := by ring
      linarith
    let L : F → Finset (F × F) := fun lam ↦ U.filter fun p ↦ p.1 * v.1 + p.2 * v.2 = lam
    let Fib : F × F → Finset (Matrix.SpecialLinearGroup (Fin 2) F) :=
      fun p ↦ Fm.filter fun M ↦ π M = p
    let Ai : Finset (Matrix.SpecialLinearGroup (Fin 2) F) :=
      ((I i ∩ B).biUnion L).biUnion Fib
    have hL_disj : Set.PairwiseDisjoint ((I i ∩ B : Finset F) : Set F) L := by
      intro lam₁ _ lam₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
    have hFib_disj : Set.PairwiseDisjoint (((I i ∩ B).biUnion L : Finset (F × F)) : Set (F × F))
        Fib := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro M hM₁ hM₂
      rw [Finset.mem_filter] at hM₁ hM₂
      exact hne (hM₁.2.symm.trans hM₂.2)
    have hAi_card : (Ai.card : ℝ) =
        ∑ lam ∈ I i ∩ B, ∑ p ∈ L lam, ((Fib p).card : ℝ) := by
      have h1 : Ai.card = ∑ p ∈ (I i ∩ B).biUnion L, (Fib p).card :=
        Finset.card_biUnion hFib_disj
      have h2 : ∑ p ∈ (I i ∩ B).biUnion L, (Fib p).card =
          ∑ lam ∈ I i ∩ B, ∑ p ∈ L lam, (Fib p).card :=
        Finset.sum_biUnion hL_disj
      rw [h1, h2]
      push_cast
      rfl
    have hAi_ge :
        (q : ℝ) ^ 3 / (128 * (r : ℝ) * (t : ℝ) ^ 2) ≤ (Ai.card : ℝ) := by
      rw [hAi_card]
      have hinner_ge : ∀ lam ∈ I i ∩ B,
          (q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2) ≤ ∑ p ∈ L lam, ((Fib p).card : ℝ) := by
        intro lam hlam
        have hlamB : lam ∈ B := (Finset.mem_inter.mp hlam).2
        have hLlam_ge : (q : ℝ) / (8 * (t : ℝ)) ≤ ((L lam).card : ℝ) := by
          rw [Finset.mem_filter] at hlamB
          exact hlamB.2
        have hFib_ge : ∀ p ∈ L lam, (q : ℝ) / (4 * (t : ℝ)) ≤ ((Fib p).card : ℝ) := by
          intro p hp
          have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
          exact (Finset.mem_filter.mp hpU).2
        have hsum_ge1 :
            ((L lam).card : ℝ) * ((q : ℝ) / (4 * (t : ℝ))) ≤
              ∑ p ∈ L lam, ((Fib p).card : ℝ) := by
          calc
            ((L lam).card : ℝ) * ((q : ℝ) / (4 * (t : ℝ))) =
                ∑ _p ∈ L lam, ((q : ℝ) / (4 * (t : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ L lam, ((Fib p).card : ℝ) := Finset.sum_le_sum hFib_ge
        calc
          (q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2) =
              ((q : ℝ) / (8 * (t : ℝ))) * ((q : ℝ) / (4 * (t : ℝ))) := by ring
          _ ≤ ((L lam).card : ℝ) * ((q : ℝ) / (4 * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hLlam_ge (by positivity)
          _ ≤ ∑ p ∈ L lam, ((Fib p).card : ℝ) := hsum_ge1
      have houter_ge :
          ((I i ∩ B).card : ℝ) * ((q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2)) ≤
            ∑ lam ∈ I i ∩ B, ∑ p ∈ L lam, ((Fib p).card : ℝ) := by
        calc
          ((I i ∩ B).card : ℝ) * ((q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2)) =
              ∑ _lam ∈ I i ∩ B, ((q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ lam ∈ I i ∩ B, ∑ p ∈ L lam, ((Fib p).card : ℝ) := Finset.sum_le_sum hinner_ge
      calc
        (q : ℝ) ^ 3 / (128 * (r : ℝ) * (t : ℝ) ^ 2) =
            ((q : ℝ) / (4 * (r : ℝ))) * ((q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2)) := by ring
        _ ≤ ((I i ∩ B).card : ℝ) * ((q : ℝ) ^ 2 / (32 * (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hIB_ge (by positivity)
        _ ≤ ∑ lam ∈ I i ∩ B, ∑ p ∈ L lam, ((Fib p).card : ℝ) := houter_ge
    have hAi_sub : ((Ai.image (fun M ↦ M * h) : Finset _) : Set _) ⊆
        (fun x ↦ x * h) '' G m ∩ E i := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨M, hMAi, rfl⟩
      rw [Finset.mem_biUnion] at hMAi
      rcases hMAi with ⟨p, hpU, hMFib⟩
      rw [Finset.mem_biUnion] at hpU
      rcases hpU with ⟨lam, hlamIB, hpL⟩
      rw [Finset.mem_filter] at hMFib hpL
      have hMG : M ∈ G m := (Set.mem_toFinset).1 hMFib.1
      have hlamI : lam ∈ I i := (Finset.mem_inter.mp hlamIB).1
      have hM_mul00 : (M * h).1 0 0 = lam := by
        change (M.1 * h.1) 0 0 = lam
        rw [Matrix.mul_apply, Fin.sum_univ_two, hh_col.1, hh_col.2]
        have hp_eq : (π M).1 = M.1 0 0 ∧ (π M).2 = M.1 0 1 := ⟨rfl, rfl⟩
        rw [hMFib.2] at hp_eq
        rw [← hp_eq.1, ← hp_eq.2]
        exact hpL.2
      refine ⟨⟨M, hMG, rfl⟩, ?_⟩
      change partIdx ((M * h).1 0 0) = i
      rw [hM_mul00]
      exact (Finset.mem_filter.mp hlamI).2
    have hncard_ge : (Ai.card : ℝ) ≤ (((fun x ↦ x * h) '' G m ∩ E i).ncard : ℝ) := by
      have hle_ncard : (Ai.image (fun M ↦ M * h)).card ≤
          ((fun x ↦ x * h) '' G m ∩ E i).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hAi_sub (Set.toFinite _)
      rw [Finset.card_image_of_injective _ (mul_left_injective h)] at hle_ncard
      exact_mod_cast hle_ncard
    calc
      slAlpha r t * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ)
        ≤ slAlpha r t * (q : ℝ) ^ 3 := by
          refine mul_le_mul_of_nonneg_left hSL_le_real (slAlpha_pos hr ht).le
      _ = (q : ℝ) ^ 3 / (128 * (r : ℝ) * (t : ℝ) ^ 2) := by
          rw [slAlpha_def]; ring
      _ ≤ (Ai.card : ℝ) := hAi_ge
      _ ≤ (((fun x ↦ x * h) '' G m ∩ E i).ncard : ℝ) := hncard_ge

/-- Quantitative Raimi partition theorem for $\mathrm{SL}_2(\mathbb{F}_q)$: for every $r, t \ge 1$,
there exist $\alpha > 0$ and $q_0 \in \mathbb{N}$ such that for every finite field $F$ of
cardinality $q > q_0$ (in particular every odd prime power $q > q_0$), $\mathrm{SL}_2(F)$ admits
an $r$-partition $\{E_i\}$ whose every $t$-coloring has a color class $G_m$ and a right shift
$h \in \mathrm{SL}_2(F)$ meeting every $E_i$ in at least $\alpha |\mathrm{SL}_2(F)|$ elements. -/
theorem theorem_3_2.{u} {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ (α : ℝ) (q₀ : ℕ), 0 < α ∧
      ∀ (F : Type u) [Field F] [Fintype F], q₀ < Fintype.card F →
        ∃ E : Fin r → Set (Matrix.SpecialLinearGroup (Fin 2) F),
          Set.PairwiseDisjoint Set.univ E ∧ (⋃ i : Fin r, E i) = Set.univ ∧
          ∀ G : Fin t → Set (Matrix.SpecialLinearGroup (Fin 2) F),
            (⋃ j : Fin t, G j) = Set.univ →
            ∃ (m : Fin t) (h : Matrix.SpecialLinearGroup (Fin 2) F),
              ∀ i : Fin r,
                (((fun x ↦ x * h) '' G m ∩ E i).ncard : ℝ) ≥
                  α * (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) :=
  ⟨slAlpha r t, slQ0 r t, slAlpha_pos hr ht,
    fun F _ _ hq ↦ theorem_3_2_explicit hr ht F hq⟩

/-! ### Intended-domain non-vacuity witness -/

/-- Non-vacuity witness on the genuinely non-abelian finite special linear group
$\mathrm{SL}_2(\mathbb{Z}/131\mathbb{Z})$ for $r = 2, t = 2$:
`ZMod 131` has odd prime order `131 > slQ0 2 2 = 128`, `SL(2, ZMod 131)` is non-abelian, and
its 2-partition satisfies the quantitative intersection lower bound with constant
`slAlpha 2 2 = 1 / 1024 > 0`. -/
theorem nonvacuity_thm3_2_nonabelian :
    (∃ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 131), a * b ≠ b * a) ∧
      Odd (Fintype.card (ZMod 131)) ∧
      slQ0 2 2 < Fintype.card (ZMod 131) ∧
      slAlpha 2 2 = (1 : ℝ) / 1024 ∧
      ∃ E : Fin 2 → Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 131)),
        Set.PairwiseDisjoint Set.univ E ∧ (⋃ i : Fin 2, E i) = Set.univ ∧
        ∀ G : Fin 2 → Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 131)),
          (⋃ j : Fin 2, G j) = Set.univ →
          ∃ (m : Fin 2) (h : Matrix.SpecialLinearGroup (Fin 2) (ZMod 131)),
            ∀ i : Fin 2,
              (((fun x ↦ x * h) '' G m ∩ E i).ncard : ℝ) ≥
                slAlpha 2 2 *
                  (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 131)) : ℝ) := by
  have hp : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  let a : Matrix.SpecialLinearGroup (Fin 2) (ZMod 131) :=
    ⟨mat2 1 1 0 1, by simp [det_mat2]⟩
  let b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 131) :=
    ⟨mat2 1 0 1 1, by simp [det_mat2]⟩
  have hnonab : a * b ≠ b * a := by
    intro heq
    have h00 : (a * b).1 0 0 = (b * a).1 0 0 := congrArg (fun M ↦ M.1 0 0) heq
    have h21 : (a * b).1 0 0 = (2 : ZMod 131) := by
      change (a.1 * b.1) 0 0 = 2
      simp [a, b, mat2, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have h12 : (b * a).1 0 0 = (1 : ZMod 131) := by
      change (b.1 * a.1) 0 0 = 1
      simp [a, b, mat2, Matrix.mul_apply, Fin.sum_univ_two]
    have hval : (2 : ZMod 131) = 1 := h21.symm.trans (h00.trans h12)
    have h10 : (1 : ZMod 131) = 0 := by linear_combination hval
    exact one_ne_zero h10
  have hcard : Fintype.card (ZMod 131) = 131 := ZMod.card 131
  have hodd : Odd (Fintype.card (ZMod 131)) := by
    rw [hcard]
    exact ⟨65, by norm_num⟩
  have hq : slQ0 2 2 < Fintype.card (ZMod 131) := by
    rw [slQ0_def, hcard]
    omega
  have halpha : slAlpha 2 2 = (1 : ℝ) / 1024 := by
    rw [slAlpha_def]
    norm_num
  exact ⟨⟨a, b, hnonab⟩, hodd, hq, halpha,
    theorem_3_2_explicit (by omega) (by omega) (ZMod 131) hq⟩

end Papers.arxiv_2511_06650
