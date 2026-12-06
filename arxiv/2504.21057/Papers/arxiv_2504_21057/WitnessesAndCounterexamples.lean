module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajebbar Omar, Elqorachi Elhoucien, Jafar
   Ahmed, "Integral Kannappan-Sine subtraction and addition law on semigroups", arXiv:2504.21057
   (v1), https://arxiv.org/abs/2504.21057. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2504_21057.IntegralKannappanSineAdd
public import Papers.arxiv_2504_21057.IntegralKannappanSineSub

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Non-Vacuity Witnesses and Infinite-Discrete-Measure Counterexamples

This module provides:
1. Formal counterexamples showing why modeling discrete measures
   `\mu = \sum_{i \in I} \alpha_i \delta_{z_i}` (`integral_kannappan-sine.tex:98`) without finite
   support breaks unconditional integrability of exponentials (Proposition 3.1(b), line 133),
   integrability of solutions (Theorems 3.6(2) and 4.4(2), lines 299 and 565), and continuity
   preservation for discrete-measure integrals (Theorem 4.4 continuity proof, line 643).
2. Unconditional non-degenerate joint-hypothesis witnesses for the main predicates and
   classification theorems (`proposition_3_1`, `lemma_3_3`–`lemma_3_5`, `theorem_3_6`,
   `theorem_3_6_continuous`, `lemma_4_1`–`lemma_4_3`, `theorem_4_4`, `theorem_4_4_continuous`).

## Source correspondence

- Section 1 (`integral_kannappan-sine.tex:98`), Section 3 (`integral_kannappan-sine.tex:129-420`),
  Section 4 (`integral_kannappan-sine.tex:423-645`).
-/

public section

namespace Papers.arxiv_2504_21057

section Counterexamples

private lemma geom_half_prob_measure :
    Summable (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ (n + 1)‖) ∧
      (∑' n : ℕ, ‖(1 / 2 : ℂ) ^ (n + 1)‖ = 1) := by
  have hnorm : (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ (n + 1)‖) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
    funext n
    simp only [norm_pow, Complex.norm_div, norm_one, Complex.norm_ofNat]
  rw [hnorm]
  refine ⟨summable_geometric_two.comp_injective Nat.succ_injective, ?_⟩
  have hsplit : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [hsplit, tsum_geometric_two]
  norm_num

/-- Counterexample 1 (Proposition 3.1(b), `integral_kannappan-sine.tex:98, 133`):
for the infinite discrete probability measure `\mu = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{2^n}`
on `(ℝ, *)` with `\sigma = id`, the continuous exponential `\chi(x) = x` satisfies
`\chi \circ \sigma = \chi`, yet `n ↦ \alpha_n \chi(z_n)` is not summable. -/
theorem infinite_discreteMeasure_exp_not_summable :
    let α : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ (n + 1)
    let z : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    let σ : ℝ ≃* ℝ := MulEquiv.refl ℝ
    let χ : ℝ → ℂ := fun x ↦ (x : ℂ)
    Summable (fun n ↦ ‖α n‖) ∧ (∑' n, ‖α n‖ = 1) ∧
      IsExponential χ ∧ χ ∘ σ = χ ∧ Continuous χ ∧
      ¬ Summable (fun n ↦ α n * χ (z n)) := by
  intro α z σ χ
  obtain ⟨hsum_norm, htsum_norm⟩ := geom_half_prob_measure
  have hχ_mul : IsMultiplicative χ := fun x y ↦ Complex.ofReal_mul x y
  have hχ_ne : χ ≠ 0 := fun h ↦ by
    have h1 := congr_fun h 1
    simp [χ] at h1
  have hχ_cont : Continuous χ := Complex.continuous_ofReal
  have hterm : (fun n : ℕ ↦ α n * χ (z n)) = fun _ ↦ (1 / 2 : ℂ) := by
    funext n
    dsimp [α, z, χ]
    push_cast
    rw [pow_succ']
    have hpow : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (1 / 2 : ℂ) * hpow
  have hnot : ¬ Summable (fun n ↦ α n * χ (z n)) := by
    rw [hterm]
    intro hs
    have ht := hs.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    have hlim : (0 : ℂ) = (1 / 2 : ℂ) :=
      tendsto_nhds_unique ht (tendsto_const_nhds (x := (1 / 2 : ℂ)))
    norm_num at hlim
  exact ⟨hsum_norm, htsum_norm, ⟨hχ_mul, hχ_ne⟩, rfl, hχ_cont, hnot⟩

/-- Counterexample 2 (Theorems 3.6(2) and 4.4(2), `integral_kannappan-sine.tex:98, 299, 565`):
for an infinite discrete probability measure `\mu = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{z_n}`
on a semigroup without identity, a non-zero function `f` can solve both the integral
Kannappan-Sine subtraction and addition laws with `g = 0` and unconditionally summable
translates `n ↦ \alpha_n f(x \sigma(y) z_n)`, yet fail to be `\mu`-integrable itself. -/
theorem infinite_discreteMeasure_sol_not_integrable :
    ∃ (S : Type) (_ : Semigroup S) (α : ℕ → ℂ) (z : ℕ → S) (σ : S ≃* S) (f g : S → ℂ),
      Function.Involutive σ ∧
      Summable (fun n ↦ ‖α n‖) ∧ (∑' n, ‖α n‖ = 1) ∧ f ≠ 0 ∧
      (∀ x y : S, Summable (fun n ↦ α n * f (x * σ y * z n))) ∧
      (∀ x y : S, ∑' n, α n * f (x * σ y * z n) = f x * g y - f y * g x) ∧
      (∀ x y : S, ∑' n, α n * f (x * σ y * z n) = f x * g y + f y * g x) ∧
      ¬ Summable (fun n ↦ α n * f (z n)) := by
  let _ : Semigroup (ℕ × Bool) :=
    { mul := fun x y ↦ (x.fst + y.fst, false)
      mul_assoc := fun x y z ↦ by
        ext
        · exact add_assoc x.fst y.fst z.fst
        · rfl }
  let α : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ (n + 1)
  let z : ℕ → ℕ × Bool := fun n ↦ (n, true)
  let σ : (ℕ × Bool) ≃* (ℕ × Bool) := MulEquiv.refl (ℕ × Bool)
  let f : ℕ × Bool → ℂ := fun p ↦ if p.snd then (4 : ℂ) ^ p.fst else 0
  let g : ℕ × Bool → ℂ := fun _ ↦ 0
  obtain ⟨hsum_norm, htsum_norm⟩ := geom_half_prob_measure
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (0, true)
    simp [f] at h0
  have hprod0 : ∀ x y : ℕ × Bool, ∀ n : ℕ, α n * f (x * σ y * z n) = 0 := by
    intro x y n
    have hsnd : (x * σ y * z n).snd = false := rfl
    change α n * (if (x * σ y * z n).snd = true then (4 : ℂ) ^ (x * σ y * z n).fst else 0) = 0
    simp [hsnd]
  have hnot : ¬ Summable (fun n ↦ α n * f (z n)) := by
    intro hs
    have ht := hs.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    have hnorm_lim := ht.norm
    simp only [norm_zero] at hnorm_lim
    have hbound : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖α n * f (z n)‖ := by
      intro n
      have hterm : α n * f (z n) = (1 / 2 : ℂ) * (2 : ℂ) ^ n := by
        dsimp [α, z, f]
        have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
          rw [← mul_pow]
          norm_num
        rw [h4, pow_succ']
        have hpow : (1 / 2 : ℂ) ^ n * (2 : ℂ) ^ n = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (1 / 2 : ℂ) * (2 : ℂ) ^ n * hpow
      rw [hterm, norm_mul, norm_pow]
      simp only [Complex.norm_div, norm_one, Complex.norm_ofNat]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
    have hle : (1 / 2 : ℝ) ≤ 0 :=
      ge_of_tendsto hnorm_lim (Filter.Eventually.of_forall hbound)
    norm_num at hle
  refine ⟨ℕ × Bool, inferInstance, α, z, σ, f, g, fun _ ↦ rfl, hsum_norm, htsum_norm,
    hf_ne, ?_, ?_, ?_, hnot⟩
  · intro x y
    simp_rw [hprod0 x y]
    exact summable_zero
  · intro x y
    simp_rw [hprod0 x y, tsum_zero]
    simp [g]
  · intro x y
    simp_rw [hprod0 x y, tsum_zero]
    simp [g]

private noncomputable def bump (n : ℕ) (y : ℝ) : ℝ :=
  max 0 (1 - (2 : ℝ) ^ (n + 3) * |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))|)

private lemma continuous_bump (n : ℕ) : Continuous (bump n) :=
  continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))

private lemma bump_eq_zero_of_le (n : ℕ) {y : ℝ}
    (hy : y ≤ (n : ℝ) + 3 * (1 / 2 : ℝ) ^ (n + 3)) : bump n y = 0 := by
  dsimp [bump]
  rw [max_eq_left_iff]
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) = 4 * (1 / 2 : ℝ) ^ (n + 3) := by
    rw [pow_add]
    norm_num
    ring
  have hdist : (1 / 2 : ℝ) ^ (n + 3) ≤ |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| := by
    have h1 : (1 / 2 : ℝ) ^ (n + 3) ≤ ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1)) - y := by linarith
    rw [abs_sub_comm]
    exact h1.trans (le_abs_self _)
  have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 3) * |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| := by
    have hpow : (2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (1 : ℝ) = (2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) := hpow.symm
      _ ≤ (2 : ℝ) ^ (n + 3) * |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
  linarith

private lemma bump_eq_zero_of_ge (n : ℕ) {y : ℝ}
    (hy : (n : ℝ) + 5 * (1 / 2 : ℝ) ^ (n + 3) ≤ y) : bump n y = 0 := by
  dsimp [bump]
  rw [max_eq_left_iff]
  have hhalf : (1 / 2 : ℝ) ^ (n + 1) = 4 * (1 / 2 : ℝ) ^ (n + 3) := by
    rw [pow_add]
    norm_num
    ring
  have hdist : (1 / 2 : ℝ) ^ (n + 3) ≤ |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| := by
    have h1 : (1 / 2 : ℝ) ^ (n + 3) ≤ y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1)) := by linarith
    exact h1.trans (le_abs_self _)
  have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 3) * |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| := by
    have hpow : (2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (1 : ℝ) = (2 : ℝ) ^ (n + 3) * (1 / 2 : ℝ) ^ (n + 3) := hpow.symm
      _ ≤ (2 : ℝ) ^ (n + 3) * |y - ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1))| :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
  linarith

private lemma bump_bounds_of_ne_zero {n : ℕ} {y : ℝ} (h : bump n y ≠ 0) :
    (n : ℝ) + 3 * (1 / 2 : ℝ) ^ (n + 3) < y ∧ y < (n : ℝ) + 5 * (1 / 2 : ℝ) ^ (n + 3) := by
  constructor
  · by_contra hle
    push Not at hle
    exact h (bump_eq_zero_of_le n hle)
  · by_contra hge
    push Not at hge
    exact h (bump_eq_zero_of_ge n hge)

private lemma bump_at_center (n : ℕ) : bump n ((n : ℝ) + (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  simp [bump]

private lemma continuous_range_sum (N : ℕ) :
    Continuous (fun p : Multiplicative ℝ ↦
      ∑ m ∈ Finset.range N, (2 : ℂ) ^ (m + 1) * (bump m (Multiplicative.toAdd p) : ℂ)) := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    refine ih.add (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_bump N).comp continuous_toAdd)))

/-- Counterexample 3 (Continuity preservation step, `integral_kannappan-sine.tex:98, 643`):
for the topological semigroup `Multiplicative ℝ` and the infinite discrete probability measure
`\mu = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_n`, there exists a continuous function
`f : Multiplicative ℝ → ℂ` such that `n ↦ \alpha_n f(x * z_n)` is summable everywhere, yet
`x ↦ \sum'_{n=0}^{\infty} \alpha_n f(x * z_n)` is discontinuous at `0`. -/
theorem infinite_discreteMeasure_not_continuous :
    let α : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ (n + 1)
    let z : ℕ → Multiplicative ℝ := fun n ↦ Multiplicative.ofAdd (n : ℝ)
    Summable (fun n ↦ ‖α n‖) ∧ (∑' n, ‖α n‖ = 1) ∧
      ∃ f : Multiplicative ℝ → ℂ, Continuous f ∧
        (∀ x : Multiplicative ℝ, Summable (fun n : ℕ ↦ α n * f (x * z n))) ∧
        ¬ Continuous (fun x : Multiplicative ℝ ↦ ∑' n : ℕ, α n * f (x * z n)) := by
  intro α z
  obtain ⟨hsum_norm, htsum_norm⟩ := geom_half_prob_measure
  let f : Multiplicative ℝ → ℂ :=
    fun p ↦ ∑' m : ℕ, (2 : ℂ) ^ (m + 1) * (bump m (Multiplicative.toAdd p) : ℂ)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨N, hN⟩ := exists_nat_gt (Multiplicative.toAdd p₀)
    have hopen : IsOpen {p : Multiplicative ℝ | Multiplicative.toAdd p < (N : ℝ)} :=
      isOpen_Iio.preimage continuous_toAdd
    have hmem : {p : Multiplicative ℝ | Multiplicative.toAdd p < (N : ℝ)} ∈ nhds p₀ :=
      hopen.mem_nhds hN
    have hfin : ∀ᶠ p in nhds p₀,
        f p = ∑ m ∈ Finset.range N,
          (2 : ℂ) ^ (m + 1) * (bump m (Multiplicative.toAdd p) : ℂ) := by
      filter_upwards [hmem] with p hp
      change ∑' m : ℕ, (2 : ℂ) ^ (m + 1) * (bump m (Multiplicative.toAdd p) : ℂ) = _
      refine tsum_eq_sum fun m hm ↦ ?_
      rw [Finset.mem_range, not_lt] at hm
      have hp_le : Multiplicative.toAdd p ≤ (m : ℝ) + 3 * (1 / 2 : ℝ) ^ (m + 3) := by
        have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hpos : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ (m + 3) := by positivity
        linarith
      rw [bump_eq_zero_of_le m hp_le]
      simp
    exact (continuous_range_sum N).continuousAt.congr_of_eventuallyEq hfin
  have hsupp_unique : ∀ (x : Multiplicative ℝ) {n₁ n₂ : ℕ},
      f (x * z n₁) ≠ 0 → f (x * z n₂) ≠ 0 → n₁ = n₂ := by
    intro x n₁ n₂ hf₁ hf₂
    have hex₁ : ∃ m₁ : ℕ, bump m₁ (Multiplicative.toAdd x + (n₁ : ℝ)) ≠ 0 := by
      by_contra h
      push Not at h
      apply hf₁
      change ∑' m : ℕ, (2 : ℂ) ^ (m + 1) *
        (bump m (Multiplicative.toAdd (x * z n₁)) : ℂ) = 0
      simp only [z, toAdd_mul, toAdd_ofAdd, h, Complex.ofReal_zero, mul_zero, tsum_zero]
    have hex₂ : ∃ m₂ : ℕ, bump m₂ (Multiplicative.toAdd x + (n₂ : ℝ)) ≠ 0 := by
      by_contra h
      push Not at h
      apply hf₂
      change ∑' m : ℕ, (2 : ℂ) ^ (m + 1) *
        (bump m (Multiplicative.toAdd (x * z n₂)) : ℂ) = 0
      simp only [z, toAdd_mul, toAdd_ofAdd, h, Complex.ofReal_zero, mul_zero, tsum_zero]
    obtain ⟨m₁, hm₁⟩ := hex₁
    obtain ⟨m₂, hm₂⟩ := hex₂
    obtain ⟨h1L, h1R⟩ := bump_bounds_of_ne_zero hm₁
    obtain ⟨h2L, h2R⟩ := bump_bounds_of_ne_zero hm₂
    have h1_unit : (0 : ℝ) < Multiplicative.toAdd x + (n₁ : ℝ) - (m₁ : ℝ) ∧
        Multiplicative.toAdd x + (n₁ : ℝ) - (m₁ : ℝ) < 1 := by
      have hp1 : (0 : ℝ) < 3 * (1 / 2 : ℝ) ^ (m₁ + 3) := by positivity
      have hp2 : 5 * (1 / 2 : ℝ) ^ (m₁ + 3) < 1 := by
        have hle : (1 / 2 : ℝ) ^ (m₁ + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      constructor <;> linarith
    have h2_unit : (0 : ℝ) < Multiplicative.toAdd x + (n₂ : ℝ) - (m₂ : ℝ) ∧
        Multiplicative.toAdd x + (n₂ : ℝ) - (m₂ : ℝ) < 1 := by
      have hp1 : (0 : ℝ) < 3 * (1 / 2 : ℝ) ^ (m₂ + 3) := by positivity
      have hp2 : 5 * (1 / 2 : ℝ) ^ (m₂ + 3) < 1 := by
        have hle : (1 / 2 : ℝ) ^ (m₂ + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      constructor <;> linarith
    have hdiff_int : ((n₁ : ℤ) - (m₁ : ℤ)) = ((n₂ : ℤ) - (m₂ : ℤ)) := by
      have hlt1 : (((n₁ : ℤ) - (m₁ : ℤ) - ((n₂ : ℤ) - (m₂ : ℤ)) : ℤ) : ℝ) < 1 := by
        push_cast; linarith
      have hgt1 : (-1 : ℝ) < (((n₁ : ℤ) - (m₁ : ℤ) - ((n₂ : ℤ) - (m₂ : ℤ)) : ℤ) : ℝ) := by
        push_cast; linarith
      have hlt1' : (n₁ : ℤ) - (m₁ : ℤ) - ((n₂ : ℤ) - (m₂ : ℤ)) < 1 := by exact_mod_cast hlt1
      have hgt1' : -1 < (n₁ : ℤ) - (m₁ : ℤ) - ((n₂ : ℤ) - (m₂ : ℤ)) := by exact_mod_cast hgt1
      omega
    have hdiff_real :
        (Multiplicative.toAdd x + (n₁ : ℝ) - (m₁ : ℝ)) =
          (Multiplicative.toAdd x + (n₂ : ℝ) - (m₂ : ℝ)) := by
      have hcast : ((n₁ : ℝ) - (m₁ : ℝ)) = ((n₂ : ℝ) - (m₂ : ℝ)) := by exact_mod_cast hdiff_int
      linarith
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hle : 5 * (1 / 2 : ℝ) ^ (m₂ + 3) ≤ 5 * (1 / 2 : ℝ) ^ (m₁ + 4) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
        have hstep : 5 * (1 / 2 : ℝ) ^ (m₁ + 4) < 3 * (1 / 2 : ℝ) ^ (m₁ + 3) := by
          rw [pow_succ']
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m₁ + 3) := by positivity
          linarith
        linarith
      · have hle : 5 * (1 / 2 : ℝ) ^ (m₁ + 3) ≤ 5 * (1 / 2 : ℝ) ^ (m₂ + 4) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
        have hstep : 5 * (1 / 2 : ℝ) ^ (m₂ + 4) < 3 * (1 / 2 : ℝ) ^ (m₂ + 3) := by
          rw [pow_succ']
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m₂ + 3) := by positivity
          linarith
        linarith
    omega
  have hsumm : ∀ x : Multiplicative ℝ, Summable (fun n : ℕ ↦ α n * f (x * z n)) := by
    intro x
    by_cases hex : ∃ n₀ : ℕ, f (x * z n₀) ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      refine summable_of_ne_finset_zero (s := {n₀}) fun n hn ↦ ?_
      rw [Finset.mem_singleton] at hn
      by_contra hne
      have hfn : f (x * z n) ≠ 0 := fun h0 ↦ hne (by simp [h0])
      exact hn (hsupp_unique x hfn hn₀)
    · push Not at hex
      have hzero : (fun n : ℕ ↦ α n * f (x * z n)) = fun _ ↦ 0 := by
        funext n
        simp [hex n]
      rw [hzero]
      exact summable_zero
  have hnot_cont :
      ¬ Continuous (fun x : Multiplicative ℝ ↦ ∑' n : ℕ, α n * f (x * z n)) := by
    intro hcont
    let F : Multiplicative ℝ → ℂ := fun x ↦ ∑' n : ℕ, α n * f (x * z n)
    have hF0 : F (Multiplicative.ofAdd 0) = 0 := by
      have hf0 : ∀ n : ℕ, f (z n) = 0 := by
        intro n
        change ∑' m : ℕ, (2 : ℂ) ^ (m + 1) *
          (bump m (Multiplicative.toAdd (z n)) : ℂ) = 0
        have hm0 : ∀ m : ℕ, bump m (n : ℝ) = 0 := by
          intro m
          by_cases hmn : n ≤ m
          · refine bump_eq_zero_of_le m ?_
            have hle : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmn
            have hpos : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ (m + 3) := by positivity
            linarith
          · have hlt : m + 1 ≤ n := by omega
            refine bump_eq_zero_of_ge m ?_
            have hle1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
            have hle2 : 5 * (1 / 2 : ℝ) ^ (m + 3) < 1 := by
              have hle : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            linarith
        simp only [z, toAdd_ofAdd, hm0, Complex.ofReal_zero, mul_zero, tsum_zero]
      simp [F, ofAdd_zero, hf0]
    have hFk : ∀ k : ℕ, F (Multiplicative.ofAdd ((1 / 2 : ℝ) ^ (k + 1))) = 1 := by
      intro k
      let xk : Multiplicative ℝ := Multiplicative.ofAdd ((1 / 2 : ℝ) ^ (k + 1))
      have hfk : f (xk * z k) = (2 : ℂ) ^ (k + 1) := by
        change ∑' m : ℕ, (2 : ℂ) ^ (m + 1) *
          (bump m (Multiplicative.toAdd (xk * z k)) : ℂ) = (2 : ℂ) ^ (k + 1)
        have hxzk : Multiplicative.toAdd (xk * z k) = (1 / 2 : ℝ) ^ (k + 1) + (k : ℝ) := by
          simp [xk, z]
        rw [hxzk]
        have hm_zero : ∀ m : ℕ, m ≠ k → bump m ((1 / 2 : ℝ) ^ (k + 1) + (k : ℝ)) = 0 := by
          intro m hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · refine bump_eq_zero_of_ge m ?_
            have hle1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
            have hle2 : 5 * (1 / 2 : ℝ) ^ (m + 3) < 1 := by
              have hle : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              linarith
            have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
            linarith
          · refine bump_eq_zero_of_le m ?_
            have hle1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
            have hlt1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            have hpos : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ (m + 3) := by positivity
            linarith
        rw [tsum_eq_single k (fun m hm ↦ by rw [hm_zero m hm]; simp)]
        have hval : (1 / 2 : ℝ) ^ (k + 1) + (k : ℝ) = (k : ℝ) + (1 / 2 : ℝ) ^ (k + 1) := by ring
        rw [hval, bump_at_center]
        simp
      have hfk_ne : f (xk * z k) ≠ 0 := by
        rw [hfk]
        exact pow_ne_zero (k + 1) (by norm_num)
      have hn_zero : ∀ n : ℕ, n ≠ k → α n * f (xk * z n) = 0 := by
        intro n hne
        by_contra hfne
        have hfn : f (xk * z n) ≠ 0 := fun h0 ↦ hfne (by simp [h0])
        exact hne (hsupp_unique xk hfn hfk_ne)
      change ∑' n : ℕ, α n * f (xk * z n) = 1
      rw [tsum_eq_single k hn_zero, hfk]
      dsimp [α]
      rw [← mul_pow]
      norm_num
    have htend_x :
        Filter.Tendsto (fun k : ℕ ↦ Multiplicative.ofAdd ((1 / 2 : ℝ) ^ (k + 1)))
          Filter.atTop (nhds (Multiplicative.ofAdd (0 : ℝ))) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      exact (continuous_ofAdd.tendsto 0).comp (ht.comp (Filter.tendsto_add_atTop_nat 1))
    have htend_F := (hcont.tendsto (Multiplicative.ofAdd 0)).comp htend_x
    have hconst :
        (fun k : ℕ ↦ F (Multiplicative.ofAdd ((1 / 2 : ℝ) ^ (k + 1)))) = fun _ ↦ (1 : ℂ) :=
      funext hFk
    change Filter.Tendsto (fun k : ℕ ↦ F (Multiplicative.ofAdd ((1 / 2 : ℝ) ^ (k + 1))))
      Filter.atTop (nhds (F (Multiplicative.ofAdd 0))) at htend_F
    rw [hconst, hF0] at htend_F
    have h10 : (0 : ℂ) = 1 := tendsto_nhds_unique htend_F (tendsto_const_nhds (x := (1 : ℂ)))
    norm_num at h10
  exact ⟨hsum_norm, htsum_norm, f, hf_cont, hsumm, hnot_cont⟩

end Counterexamples

section NonVacuityWitnesses

private lemma complex_exp_one_ne_neg_one : Complex.exp 1 ≠ Complex.exp (-1) := by
  intro heq
  have hsq : Complex.exp 1 * Complex.exp 1 = 1 := by
    have hmul : Complex.exp 1 * Complex.exp (-1) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rwa [← heq] at hmul
  have hc := congr_arg Complex.re hsq
  have h1 : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
  rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hc
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

private lemma exp_sub_exp_neg_linearIndependent :
    LinearIndependent ℂ
      ![fun x : Multiplicative ℝ ↦
        Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) -
          Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ)),
        fun x : Multiplicative ℝ ↦
          (Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) +
            Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ))) / 2] := by
  rw [linearIndependent_pair_pointwise_iff]
  intro a b h
  have h0 := h (Multiplicative.ofAdd 0)
  have h1 := h (Multiplicative.ofAdd 1)
  simp only [toAdd_ofAdd, Complex.ofReal_zero, Complex.exp_zero, neg_zero,
    Complex.ofReal_one] at h0 h1
  have hb0 : b = 0 := by linear_combination h0
  rw [hb0] at h1
  have h1' : a * (Complex.exp 1 - Complex.exp (-1)) = 0 := by linear_combination h1
  have hexp_ne : Complex.exp 1 - Complex.exp (-1) ≠ 0 :=
    sub_ne_zero.mpr complex_exp_one_ne_neg_one
  exact ⟨(mul_eq_zero.mp h1').resolve_right hexp_ne, hb0⟩

private lemma continuous_exp_multiplicativeReal :
    Continuous (fun x : Multiplicative ℝ ↦ Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_toAdd)

private lemma continuous_exp_neg_multiplicativeReal :
    Continuous (fun x : Multiplicative ℝ ↦ Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp continuous_toAdd).neg

/-- Unconditional non-vacuity witness for `IsIntegralKannappanMul` and `proposition_3_1_b_ne_zero`
on `Multiplicative ℝ` with a two-point discrete measure and non-constant continuous exponential. -/
theorem witness_proposition_3_1 :
    let σ : Multiplicative ℝ ≃* Multiplicative ℝ := MulEquiv.refl (Multiplicative ℝ)
    let μ : Multiplicative ℝ →₀ ℂ :=
      Finsupp.single (Multiplicative.ofAdd 0) 1 + Finsupp.single (Multiplicative.ofAdd 1) 1
    let χ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)
    let f : Multiplicative ℝ → ℂ := fun x ↦ discreteIntegral μ χ * χ x
    Function.Involutive σ ∧ IsIntegralKannappanMul σ μ f ∧ f ≠ 0 ∧
      discreteIntegral μ f ≠ 0 := by
  intro σ μ χ f
  have hχ_mul : IsMultiplicative χ := fun x y ↦ by
    dsimp [χ]
    rw [Complex.ofReal_add, Complex.exp_add]
  have hmul : IsIntegralKannappanMul σ μ f :=
    proposition_3_1_converse hχ_mul rfl
  have hIχ : discreteIntegral μ χ = 1 + Complex.exp 1 := by
    dsimp [μ, χ]
    rw [discreteIntegral_def, Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
    simp
  have hIχ_ne : discreteIntegral μ χ ≠ 0 := by
    rw [hIχ]
    intro h0
    have hre := congr_arg Complex.re h0
    have h1 : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
    rw [h1, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos 1]
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 (Multiplicative.ofAdd 0)
    dsimp [f, χ] at hv
    simp only [Complex.exp_zero, mul_one] at hv
    exact hIχ_ne hv
  exact ⟨fun _ ↦ rfl, hmul, hf_ne, (proposition_3_1_a hmul).mpr hf_ne⟩

/-- Unconditional non-vacuity witness for `IsIntegralKannappanSineSub`, `IsSineSub`, `lemma_3_3`,
`lemma_3_4`, `lemma_3_5`, `theorem_3_6`, and `theorem_3_6_continuous` on `Multiplicative ℝ` with
involutive automorphism `x ↦ x⁻¹` and a two-point symmetric discrete measure. -/
theorem witness_theorem_3_6 :
    let σ : Multiplicative ℝ ≃* Multiplicative ℝ := MulEquiv.inv (Multiplicative ℝ)
    let μ : Multiplicative ℝ →₀ ℂ :=
      Finsupp.single (Multiplicative.ofAdd 1) 1 + Finsupp.single (Multiplicative.ofAdd (-1)) 1
    let χ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)
    let c : ℂ := discreteIntegral μ χ
    let f : Multiplicative ℝ → ℂ := fun x ↦ χ x - χ (σ x)
    let g : Multiplicative ℝ → ℂ := fun x ↦ (χ x + χ (σ x)) / (2 * (1 / c))
    Function.Involutive σ ∧ IsIntegralKannappanSineSub σ μ f g ∧
      LinearIndependent ℂ ![f, g] ∧ Continuous f ∧ Continuous g ∧
      IsSineSub σ f (fun x ↦ (1 / c) * g x) := by
  intro σ μ χ c f g
  have hσ : Function.Involutive σ := inv_involutive
  have hIχ : c = Complex.exp 1 + Complex.exp (-1) := by
    dsimp [c, μ, χ]
    rw [discreteIntegral_def, Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
    simp
  have hc_ne : c ≠ 0 := by
    rw [hIχ]
    intro h0
    have hre := congr_arg Complex.re h0
    have h1 : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp]
    have h2 : Complex.exp (-1 : ℂ) = (Real.exp (-1) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.exp_pos 1, Real.exp_pos (-1)]
  have hIχσ : discreteIntegral μ (χ ∘ σ) = c := by
    dsimp [c, μ, χ, σ]
    rw [discreteIntegral_def, discreteIntegral_def,
      Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
      Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
    simp only [Function.comp_apply, MulEquiv.inv_apply]
    rw [Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring),
      Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
    simp only [one_mul, toAdd_inv, toAdd_ofAdd, neg_neg, Complex.ofReal_neg, Complex.ofReal_one]
    rw [add_comm]
  have hχ_mul : IsMultiplicative χ := fun x y ↦ by
    dsimp [χ]
    rw [Complex.ofReal_add, Complex.exp_add]
  have hχ_exp : IsExponential χ := ⟨hχ_mul, fun h0 ↦ by
    have hv := congr_fun h0 (Multiplicative.ofAdd 0)
    simp [χ] at hv⟩
  have hχ_ne : χ ≠ χ ∘ σ := fun heq ↦ by
    have hv := congr_fun heq (Multiplicative.ofAdd 1)
    simp only [χ, σ, Function.comp_apply, MulEquiv.inv_apply, toAdd_inv, toAdd_ofAdd,
      Complex.ofReal_one, Complex.ofReal_neg] at hv
    exact complex_exp_one_ne_neg_one hv
  have hclass : IsIntegralKannappanSineSubClassification σ μ f g := by
    rw [isIntegralKannappanSineSubClassification_def]
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨1 / c, 1, 0, χ, one_div_ne_zero hc_ne, one_ne_zero, hχ_exp, hχ_ne, ?_, ?_, ?_, ?_⟩
    · exact (one_div_one_div c).symm
    · rw [hIχσ, one_div_one_div]
    · funext x; simp [f]
    · funext x; simp [g]
  have hsub : IsIntegralKannappanSineSub σ μ f g :=
    (theorem_3_6 hσ μ f g).mpr hclass
  have hlin : LinearIndependent ℂ ![f, g] := by
    have hf_eq : f = fun x : Multiplicative ℝ ↦
        Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) -
          Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ)) := by
      funext x
      simp [f, χ, σ]
    have hsmul : g =
        c • (fun x : Multiplicative ℝ ↦
          (Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) +
            Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ))) / 2) := by
      funext x
      dsimp [g, χ, σ]
      simp only [MulEquiv.inv_apply, toAdd_inv, Complex.ofReal_neg]
      field_simp [hc_ne]
    rw [hf_eq, hsmul]
    exact linearIndependent_pair_smul_right hc_ne exp_sub_exp_neg_linearIndependent
  have hf_cont : Continuous f := by
    have heq : f = fun x : Multiplicative ℝ ↦
        Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) -
          Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ)) := by
      funext x
      simp [f, χ, σ]
    rw [heq]
    exact continuous_exp_multiplicativeReal.sub continuous_exp_neg_multiplicativeReal
  have hg_cont : Continuous g := by
    have heq : g = fun x : Multiplicative ℝ ↦
        (Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ) +
          Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ))) / (2 * (1 / c)) := by
      funext x
      simp [g, χ, σ]
    rw [heq]
    exact (continuous_exp_multiplicativeReal.add continuous_exp_neg_multiplicativeReal).div_const _
  have hsine : IsSineSub σ f (fun x ↦ (1 / c) * g x) := fun x y ↦ by
    dsimp [f, g, χ, σ]
    simp only [MulEquiv.inv_apply, toAdd_inv, toAdd_mul, neg_add, neg_neg]
    push_cast
    rw [Complex.exp_add, Complex.exp_add]
    simp only [Complex.exp_neg]
    field_simp [hc_ne, Complex.exp_ne_zero]
    ring
  exact ⟨hσ, hsub, hlin, hf_cont, hg_cont, hsine⟩

/-- Unconditional non-vacuity witness for `IsIntegralKannappanSineAdd`, `IsSineAdd`, `lemma_4_1`,
`lemma_4_2`, `lemma_4_3`, `theorem_4_4`, `theorem_4_4_continuous`, and
`IsSpecialIntegralKannappanSineAdd` on `Multiplicative ℝ`. -/
theorem witness_theorem_4_4 :
    let σ : Multiplicative ℝ ≃* Multiplicative ℝ := MulEquiv.refl (Multiplicative ℝ)
    let μ : Multiplicative ℝ →₀ ℂ := Finsupp.single (Multiplicative.ofAdd 0) 1
    let χ₁ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp ((Multiplicative.toAdd x : ℝ) : ℂ)
    let χ₂ : Multiplicative ℝ → ℂ := fun x ↦ Complex.exp (-((Multiplicative.toAdd x : ℝ) : ℂ))
    let f : Multiplicative ℝ → ℂ := fun x ↦ χ₁ x - χ₂ x
    let g : Multiplicative ℝ → ℂ := fun x ↦ (χ₁ x + χ₂ x) / 2
    let χ : Multiplicative ℝ → ℂ := fun _ ↦ 1
    let Φ : Multiplicative ℝ → ℂ := fun x ↦ ((Multiplicative.toAdd x : ℝ) : ℂ)
    Function.Involutive σ ∧ IsIntegralKannappanSineAdd σ μ f g ∧
      discreteIntegral μ f = 0 ∧ LinearIndependent ℂ ![f, g] ∧
      Continuous f ∧ Continuous g ∧ IsSineAdd σ f g ∧
      IsSpecialIntegralKannappanSineAdd σ μ χ Φ ∧ Φ ≠ 0 := by
  intro σ μ χ₁ χ₂ f g χ Φ
  have hχ₁_mul : IsMultiplicative χ₁ := fun x y ↦ by
    dsimp [χ₁]
    rw [Complex.ofReal_add, Complex.exp_add]
  have hχ₂_mul : IsMultiplicative χ₂ := fun x y ↦ by
    dsimp [χ₂]
    rw [Complex.ofReal_add, neg_add, Complex.exp_add]
  have hχ₁ : IsExponential χ₁ := ⟨hχ₁_mul, fun h0 ↦ by
    have hv := congr_fun h0 (Multiplicative.ofAdd 0); simp [χ₁] at hv⟩
  have hχ₂ : IsExponential χ₂ := ⟨hχ₂_mul, fun h0 ↦ by
    have hv := congr_fun h0 (Multiplicative.ofAdd 0); simp [χ₂] at hv⟩
  have hne : χ₁ ≠ χ₂ := fun heq ↦ by
    have hv := congr_fun heq (Multiplicative.ofAdd 1)
    simp only [χ₁, χ₂, toAdd_ofAdd] at hv
    push_cast at hv
    exact complex_exp_one_ne_neg_one hv
  have hI₁ : discreteIntegral μ χ₁ = 1 := by
    dsimp [μ, χ₁]
    rw [discreteIntegral_single]
    simp
  have hI₂ : discreteIntegral μ χ₂ = 1 := by
    dsimp [μ, χ₂]
    rw [discreteIntegral_single]
    simp
  have hclass : IsIntegralKannappanSineAddClassification σ μ f g := by
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨1 / 2, χ₁, χ₂, by norm_num, hχ₁, hχ₂, hne, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hI₁]; exact one_ne_zero
    · rw [hI₂]; exact one_ne_zero
    · funext x
      rw [hI₁, hI₂]
      simp [f]
    · funext x
      rw [hI₁, hI₂]
      simp only [g]
      ring
  have hadd : IsIntegralKannappanSineAdd σ μ f g :=
    (theorem_4_4 (fun _ ↦ rfl) f g).mpr hclass
  have hf0 : discreteIntegral μ f = 0 := by
    dsimp [μ, f, χ₁, χ₂]
    rw [discreteIntegral_single]
    simp
  have hf_cont : Continuous f :=
    continuous_exp_multiplicativeReal.sub continuous_exp_neg_multiplicativeReal
  have hg_cont : Continuous g :=
    (continuous_exp_multiplicativeReal.add continuous_exp_neg_multiplicativeReal).div_const 2
  have hsine : IsSineAdd σ f g := fun x y ↦ by
    dsimp [f, g, σ, χ₁, χ₂]
    push_cast
    rw [neg_add, Complex.exp_add, Complex.exp_add]
    simp only [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
    ring
  have hspec : IsSpecialIntegralKannappanSineAdd σ μ χ Φ := fun x y ↦ by
    dsimp [χ, Φ, σ, μ]
    rw [discreteIntegral_single, discreteIntegral_single]
    simp only [toAdd_one, add_zero]
    push_cast
    ring
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 (Multiplicative.ofAdd 1)
    simp [Φ] at hv
  exact ⟨fun _ ↦ rfl, hadd, hf0, exp_sub_exp_neg_linearIndependent,
    hf_cont, hg_cont, hsine, hspec, hΦ_ne⟩

end NonVacuityWitnesses

end Papers.arxiv_2504_21057
