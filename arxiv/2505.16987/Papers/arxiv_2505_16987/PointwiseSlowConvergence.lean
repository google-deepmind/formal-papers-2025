module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Slow convergence of ergodic averages for actions of amenable groups",
arXiv:2505.16987 (v2), https://arxiv.org/abs/2505.16987. Original paper copyright (c) 2025
Valery V. Ryzhikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Pointwise Slow Convergence of Birkhoff Averages

This module formalizes under standard Lean axioms the almost-everywhere slow-convergence theorem
for unweighted Birkhoff averages of an ergodic automorphism on an atomless, countably separated
probability space (`arXiv:2505.16987v2`, "Slow convergence almost everywhere").

Given an ergodic measurable automorphism `T : X ≃ᵐ X` of an atomless countably separated
probability space `(X, m)`, a nonzero integrable observable `f : X → ℝ`, a target rate `a : ℕ → ℝ`
tending to `0`, and `ε > 0`, there exists a measurable set `Y ⊆ X` with `1 - ε < m.real Y` whose
truncated observable `Y.indicator f` satisfies, for `m`-almost every `x`,
`{n : ℕ | 1 ≤ n ∧ a n < birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m}` being
infinite.

We also establish the automatic aperiodicity of ergodic automorphisms on atomless countably
separated probability spaces, an atomic ergodic counterexample on `(Fin 2, uniformFinTwoMeasure)`
demonstrating sharpness of `[IsAtomless m]`, and a concrete irrational-rotation instantiation on
`(AddCircle (1 : ℝ), volume)` via translation by `√2`.

## Main declarations

- `isAperiodic_of_ergodic_of_isAtomless`: every ergodic automorphism of an atomless countably
  separated probability space is aperiodic.
- `exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt`: one-sided
  almost-everywhere slow convergence with explicit horizon guard `1 ≤ n`.
- `exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt`: one-sided
  almost-everywhere slow convergence over `{n : ℕ | a n < ...}.Infinite`.
- `exists_measurableSet_measureReal_gt_ae_infinite_abs_birkhoffAverage_sub_integral_gt`:
  two-sided absolute-deviation almost-everywhere slow convergence.
- `exists_ergodic_atomic_counterexample_pointwise_slow`: atomic ergodic counterexample on
  `(Fin 2, uniformFinTwoMeasure)` under the swap `x ↦ 1 - x` refuting the conclusion without
  `[IsAtomless m]`.
- `exists_slow_pointwise_birkhoffAverage_addCircle_sqrt_two`: concrete instantiation on
  `(AddCircle (1 : ℝ), volume)` for irrational rotation by `√2` and observable `f = 1`.

## Source correspondence

`main.tex` (`arXiv:2505.16987v2`, lines 89–110; Russian text lines
186–208):
- Implicit standard-probability-space aperiodicity step:
  `isAperiodic_of_ergodic_of_isAtomless`.
- Theorem 3 ("Slow convergence almost everywhere", lines 92–94 and line 109):
  `exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt`,
  `exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt`,
  `exists_measurableSet_measureReal_gt_ae_infinite_abs_birkhoffAverage_sub_integral_gt`.
- Atomlessness sharpness and intended-domain rotation witness:
  `exists_ergodic_atomic_counterexample_pointwise_slow`,
  `exists_slow_pointwise_birkhoffAverage_addCircle_sqrt_two`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_16987

/-! ### 1. Ergodicity and Atomlessness Imply Aperiodicity -/

section Aperiodicity

private lemma measurableSet_iterate_eq_self {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (T : X ≃ᵐ X) (n : ℕ) :
    MeasurableSet {x : X | (T : X → X)^[n] x = x} := by
  obtain ⟨φ, hφ_meas, hφ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hEq : {x : X | (T : X → X)^[n] x = x} =
      ⋂ k : ℕ, (({x : X | φ ((T : X → X)^[n] x) k = true} ∩ {x : X | φ x k = true}) ∪
        ({x : X | φ ((T : X → X)^[n] x) k = false} ∩ {x : X | φ x k = false})) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_inter_iff]
    refine ⟨fun hx k ↦ ?_, fun hx ↦ hφ_inj (funext fun k ↦ ?_)⟩
    · rw [hx]
      cases φ x k <;> simp
    · rcases hx k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [hEq]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hg₁ : Measurable fun x : X ↦ φ ((T : X → X)^[n] x) k :=
    (measurable_pi_apply k).comp (hφ_meas.comp (T.measurable.iterate n))
  have hg₂ : Measurable fun x : X ↦ φ x k := (measurable_pi_apply k).comp hφ_meas
  exact ((hg₁ (measurableSet_singleton true)).inter (hg₂ (measurableSet_singleton true))).union
    ((hg₁ (measurableSet_singleton false)).inter (hg₂ (measurableSet_singleton false)))

/-- Every ergodic measurable automorphism `T : X ≃ᵐ X` of an atomless, countably separated
probability space `(X, m)` is aperiodic (`IsAperiodic T m`). -/
theorem isAperiodic_of_ergodic_of_isAtomless
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {m : Measure X} [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m) : IsAperiodic T m := by
  rw [isAperiodic_iff]
  have hsub : {x : X | ∃ n : ℕ, 1 ≤ n ∧ (T : X → X)^[n] x = x} ⊆
      ⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {x : X | (T : X → X)^[n] x = x} := by
    rintro x ⟨n, hn, hx⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, hx⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦ ?_)
  set P : Set X := {x : X | (T : X → X)^[n] x = x}
  have hPm : MeasurableSet P := measurableSet_iterate_eq_self T n
  by_contra hP_ne
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n_top : (2 : ℝ≥0∞) * (n : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)
  let t : ℝ≥0∞ := min (m P / 2) ((2 * (n : ℝ≥0∞))⁻¹)
  have ht_pos : 0 < t :=
    lt_min (ENNReal.div_pos hP_ne ENNReal.ofNat_ne_top) (ENNReal.inv_pos.mpr h2n_top)
  have ht_le : t ≤ m P := min_le_of_left_le ENNReal.half_le_self
  obtain ⟨B, hBm, hBP, hB_eq⟩ := IsAtomless.exists_subset_measure_eq hPm ht_le
  have hB_pos : 0 < m B := hB_eq.symm ▸ ht_pos
  let S : Set X := ⋃ j : Fin n, (T : X → X)^[j.1] ⁻¹' B
  have hSm : MeasurableSet S :=
    MeasurableSet.iUnion fun j ↦ (T.measurable.iterate j.1) hBm
  have hBS : B ⊆ S := fun x hx ↦ mem_iUnion.mpr ⟨⟨0, hn⟩, hx⟩
  have hS_pos : 0 < m S := hB_pos.trans_le (measure_mono hBS)
  have hS_le : m S ≤ 2⁻¹ := by
    calc m S
        ≤ ∑ j : Fin n, m ((T : X → X)^[j.1] ⁻¹' B) := measure_iUnion_fintype_le m _
      _ = ∑ _j : Fin n, m B := Finset.sum_congr rfl fun j _ ↦
          (hT.toMeasurePreserving.iterate j.1).measure_preimage hBm.nullMeasurableSet
      _ = (n : ℝ≥0∞) * m B := by simp
      _ ≤ (n : ℝ≥0∞) * ((2 * (n : ℝ≥0∞))⁻¹) :=
          mul_le_mul_right (hB_eq ▸ min_le_right _ _) _
      _ = 2⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
            mul_comm (n : ℝ≥0∞) 2⁻¹, mul_assoc,
            ENNReal.mul_inv_cancel hn_ne (ENNReal.natCast_ne_top n), mul_one]
  have hS_inv : (T : X → X) ⁻¹' S = S := by
    ext x
    simp only [S, mem_preimage, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj⟩
      have hj' : (T : X → X)^[j.1 + 1] x ∈ B := by simpa only [iterate_succ_apply] using hj
      by_cases hlt : j.1 + 1 < n
      · exact ⟨⟨j.1 + 1, hlt⟩, hj'⟩
      · have heq : j.1 + 1 = n := by omega
        rw [heq] at hj'
        have hfix : (T : X → X)^[n] x = x := (T.injective.iterate n) (hBP hj')
        exact ⟨⟨0, hn⟩, by simpa [hfix] using hj'⟩
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j.1 0 with hj0 | hj0
      · have hxB : x ∈ B := by simpa [hj0] using hj
        have hnxB : (T : X → X)^[n] x ∈ B := by rwa [hBP hxB]
        have hn_eq : (n - 1).succ = n := by omega
        rw [← hn_eq, iterate_succ_apply] at hnxB
        exact ⟨⟨n - 1, by omega⟩, hnxB⟩
      · have hj_eq : (j.1 - 1).succ = j.1 := by omega
        rw [← hj_eq, iterate_succ_apply] at hj
        exact ⟨⟨j.1 - 1, by omega⟩, hj⟩
  have hS_ae : (T : X → X) ⁻¹' S =ᵐ[m] S := by rw [hS_inv]
  rcases hT.prob_eq_zero_or_one hSm.nullMeasurableSet hS_ae with h0 | h1
  · exact hS_pos.ne' h0
  · have hlt1 : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
    exact (hS_le.trans_lt hlt1).ne h1

end Aperiodicity

/-! ### 2. Rokhlin Column Selection and Borel–Cantelli Helpers -/

section PointwiseHelpers

private lemma measurableEquiv_iterate_symm_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T : X → X)^[n] ((T.symm : X → X)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply, ih (T.symm x), T.apply_symm_apply]

private lemma measurableEquiv_symm_iterate_apply {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (n : ℕ) (x : X) : (T.symm : X → X)^[n] ((T : X → X)^[n] x) = x :=
  measurableEquiv_iterate_symm_apply T.symm n x

private lemma measurableEquiv_iterate_image_eq_preimage {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) (n : ℕ) (A : Set X) :
    (T : X → X)^[n] '' A = (T.symm : X → X)^[n] ⁻¹' A := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(T.symm : X → X)^[n] x, hx, measurableEquiv_iterate_symm_apply T n x⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa only [mem_preimage, measurableEquiv_symm_iterate_apply] using hy

private lemma measurableSet_iterate_image {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) : MeasurableSet ((T : X → X)^[n] '' A) := by
  rw [measurableEquiv_iterate_image_eq_preimage]
  exact (T.symm.measurable.iterate n) hA

private lemma measure_iterate_image {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {m : Measure X}
    (hT : MeasurePreserving T m m) (n : ℕ) {A : Set X} (hA : MeasurableSet A) :
    m ((T : X → X)^[n] '' A) = m A := by
  rw [measurableEquiv_iterate_image_eq_preimage]
  exact ((hT.symm T).iterate n).measure_preimage hA.nullMeasurableSet

private lemma measure_iUnion_le_ofReal_two_mul {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsFiniteMeasure m] {S : ℕ → Set X} {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ j : ℕ, m.real (S j) ≤ c * (1 / 2 : ℝ) ^ j) :
    m (⋃ j : ℕ, S j) ≤ ENNReal.ofReal (2 * c) := by
  have hterm : ∀ j : ℕ, m (S j) ≤ ENNReal.ofReal (c * (1 / 2 : ℝ) ^ j) := fun j ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top m (S j)), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (hS j)
  have hsum_real : HasSum (fun j : ℕ ↦ c * (1 / 2 : ℝ) ^ j) (c * 2) :=
    hasSum_geometric_two.mul_left c
  calc m (⋃ j : ℕ, S j)
      ≤ ∑' j : ℕ, m (S j) := measure_iUnion_le S
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (c * (1 / 2 : ℝ) ^ j) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, c * (1 / 2 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum_real.summable).symm
    _ = ENNReal.ofReal (2 * c) := by rw [hsum_real.tsum_eq, mul_comm]

private lemma exists_pos_setIntegral_lt_of_measureReal_le {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsFiniteMeasure m] {u : X → ℝ} (hu_meas : Measurable u)
    (hu_int : Integrable u m) (hu_nn : ∀ x, 0 ≤ u x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ E : Set X, MeasurableSet E → m.real E ≤ ρ → ∫ x in E, u x ∂m < τ := by
  let v : ℕ → X → ℝ := fun R x ↦ u x - min (u x) (R : ℝ)
  have hv_meas : ∀ R : ℕ, Measurable (v R) :=
    fun R ↦ hu_meas.sub (hu_meas.min measurable_const)
  have hv_nn : ∀ (R : ℕ) (x : X), 0 ≤ v R x := fun R x ↦ sub_nonneg.mpr (min_le_left _ _)
  have hv_le : ∀ (R : ℕ) (x : X), v R x ≤ u x := fun R x ↦
    sub_le_self _ (le_min (hu_nn x) (Nat.cast_nonneg R))
  have hv_lim : ∀ x : X, Tendsto (fun R : ℕ ↦ v R x) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge (u x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hle : u x ≤ (R : ℝ) := hR₀.trans (Nat.cast_le.mpr hR)
    simp [v, min_eq_left hle]
  have hint_lim : Tendsto (fun R : ℕ ↦ ∫ x, v R x ∂m) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence u
        (fun R ↦ (hv_meas R).aestronglyMeasurable) hu_int
        (fun R ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hv_nn R x)]; exact hv_le R x)
        (Eventually.of_forall hv_lim)
  obtain ⟨R, hR⟩ := (hint_lim.eventually (gt_mem_nhds (half_pos hτ))).exists
  let ρ : ℝ := (τ / 2) / ((R : ℝ) + 1)
  refine ⟨ρ, by positivity, fun E _ hmE ↦ ?_⟩
  have hvR_int : Integrable (v R) m :=
    hu_int.mono' (hv_meas R).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hv_nn R x)]; exact hv_le R x)
  let w : X → ℝ := fun x ↦ min (u x) (R : ℝ)
  have hw_meas : Measurable w := hu_meas.min measurable_const
  have hw_int : Integrable w m :=
    hu_int.mono' hw_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (hu_nn x) (Nat.cast_nonneg R))]
      exact min_le_left _ _)
  have hu_split : u = v R + w := funext fun x ↦ (sub_add_cancel _ _).symm
  have h₁ : ∫ x in E, v R x ∂m < τ / 2 :=
    (setIntegral_le_integral hvR_int (Eventually.of_forall (hv_nn R))).trans_lt hR
  have h₂ : ∫ x in E, w x ∂m ≤ τ / 2 := by
    calc ∫ x in E, w x ∂m
        ≤ ∫ _x in E, (R : ℝ) ∂m :=
          setIntegral_mono hw_int.integrableOn (integrable_const _).integrableOn
            fun x ↦ min_le_right _ _
      _ = m.real E * (R : ℝ) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ρ * (R : ℝ) := by gcongr
      _ ≤ ρ * ((R : ℝ) + 1) := by gcongr; linarith
      _ = τ / 2 := div_mul_cancel₀ (τ / 2) (by positivity)
  rw [hu_split, Pi.add_def, integral_add hvR_int.integrableOn hw_int.integrableOn]
  linarith

private lemma exists_horizon_bad_measureReal_lt {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {T : X ≃ᵐ X} (hT : Ergodic T m)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g m)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (N_min : ℕ)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    ∃ N : ℕ, 1 ≤ N ∧ N_min ≤ N ∧ b N < δ ∧
      m.real {x : X | δ ≤ |birkhoffAverage ℝ T g N x - ∫ y, g y ∂m|} < θ := by
  let D : ℕ → Set X := fun n ↦ {x : X | δ ≤ |birkhoffAverage ℝ T g n x - ∫ y, g y ∂m|}
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦ by
    have hAn_meas : Measurable (birkhoffAverage ℝ T g n) := by
      have hfn : birkhoffAverage ℝ T g n =
          fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g ((T : X → X)^[i] x) := by
        ext x; simp [birkhoffAverage, birkhoffSum]
      rw [hfn]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ ↦ hg_meas.comp (T.measurable.iterate i))
    exact ((hAn_meas.sub measurable_const).norm) measurableSet_Ici
  let Bad : ℕ → Set X := fun N ↦ ⋃ (n : ℕ) (_ : N ≤ n), D n
  have hBad_meas : ∀ N : ℕ, MeasurableSet (Bad N) :=
    fun N ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hD_meas n
  have hBad_anti : Antitone Bad := fun N₁ N₂ hle x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    rcases mem_iUnion.mp hn with ⟨hN₂n, hxD⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hle.trans hN₂n, hxD⟩⟩
  have hBad_inter : m (⋂ N : ℕ, Bad N) = 0 := by
    have hae := ae_iff.mp (hT.ae_tendsto_bochner_birkhoffAverage_integral hg_int)
    refine measure_mono_null (t := {x : X |
      ¬ Tendsto (fun n ↦ birkhoffAverage ℝ T g n x) atTop (𝓝 (∫ y, g y ∂m))})
      (fun x hx ↦ ?_) hae
    intro hlim
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    rcases mem_iUnion.mp (mem_iInter.mp hx N₀) with ⟨n, hn⟩
    rcases mem_iUnion.mp hn with ⟨hn_ge, hxn⟩
    have hlt := hN₀ n hn_ge
    rw [Real.dist_eq] at hlt
    exact hlt.not_ge hxn
  have hBad_tendsto : Tendsto (fun N : ℕ ↦ m (Bad N)) atTop (𝓝 0) := by
    simpa only [hBad_inter, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun N ↦ (hBad_meas N).nullMeasurableSet) hBad_anti
        ⟨0, measure_ne_top m _⟩
  have hev := (eventually_ge_atTop (max 1 N_min)).and
    ((hb.eventually (gt_mem_nhds hδ)).and
      (hBad_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hθ))))
  obtain ⟨N, hN_ge, hbN, hmBad⟩ := hev.exists
  have hDN_lt : m (D N) < ENNReal.ofReal θ :=
    (measure_mono fun x hx ↦ mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩).trans_lt hmBad
  have hreal_lt : m.real (D N) < θ := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal hθ.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top m _) ENNReal.ofReal_ne_top).mpr hDN_lt
  exact ⟨N, (le_max_left 1 N_min).trans hN_ge, (le_max_right 1 N_min).trans hN_ge, hbN, hreal_lt⟩

private lemma measureReal_short_sweep_lt {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsProbabilityMeasure m] {T : X ≃ᵐ X} (hmp : MeasurePreserving T m m)
    {B₀ : Set X} (hB₀m : MeasurableSet B₀) (N H : ℕ) {η : ℝ}
    (hV_lt : m.real (⋃ j : Fin H, (T : X → X)^[j.1] '' B₀) < η / 2)
    (hB₀_le : m.real B₀ ≤ 1 / (H : ℝ)) (hNH : (N : ℝ) / (H : ℝ) < η / 2) :
    m.real (⋃ i ∈ Finset.range N,
      (T : X → X)^[i] ⁻¹' (⋃ j : Fin H, (T : X → X)^[j.1] '' B₀)) < η := by
  set V : Set X := ⋃ j : Fin H, (T : X → X)^[j.1] '' B₀
  have hsub : (⋃ i ∈ Finset.range N, (T : X → X)^[i] ⁻¹' V) ⊆
      V ∪ ⋃ k ∈ Finset.range N, (T : X → X)^[k] ⁻¹' B₀ := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i, hi_mem, hxV⟩
    have hi_lt : i < N := Finset.mem_range.mp hi_mem
    rcases mem_iUnion.mp hxV with ⟨j, z, hzB, hEq⟩
    by_cases hle : i ≤ j.1
    · left
      rw [(Nat.add_sub_of_le hle).symm, iterate_add_apply] at hEq
      have hxz : (T : X → X)^[j.1 - i] z = x := (T.injective.iterate i) hEq
      exact mem_iUnion.mpr ⟨⟨j.1 - i, by omega⟩, z, hzB, hxz⟩
    · right
      have hlt : j.1 < i := by omega
      rw [(Nat.add_sub_of_le hlt.le).symm, iterate_add_apply] at hEq
      have hzx : z = (T : X → X)^[i - j.1] x := (T.injective.iterate j.1) hEq
      refine mem_iUnion₂.mpr ⟨i - j.1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [mem_preimage, ← hzx] using hzB
  have hpre_sum : m.real (⋃ k ∈ Finset.range N, (T : X → X)^[k] ⁻¹' B₀) ≤ (N : ℝ) / (H : ℝ) := by
    calc m.real (⋃ k ∈ Finset.range N, (T : X → X)^[k] ⁻¹' B₀)
        ≤ ∑ k ∈ Finset.range N, m.real ((T : X → X)^[k] ⁻¹' B₀) :=
          measureReal_biUnion_finset_le (Finset.range N) _
      _ = ∑ _k ∈ Finset.range N, m.real B₀ := Finset.sum_congr rfl fun k _ ↦ by
          simp only [measureReal_def, (hmp.iterate k).measure_preimage hB₀m.nullMeasurableSet]
      _ = (N : ℝ) * m.real B₀ := by simp
      _ ≤ (N : ℝ) * (1 / (H : ℝ)) := by gcongr
      _ = (N : ℝ) / (H : ℝ) := mul_one_div (N : ℝ) (H : ℝ)
  calc m.real (⋃ i ∈ Finset.range N, (T : X → X)^[i] ⁻¹' V)
      ≤ m.real (V ∪ ⋃ k ∈ Finset.range N, (T : X → X)^[k] ⁻¹' B₀) :=
        measureReal_mono hsub (measure_ne_top m _)
    _ ≤ m.real V + m.real (⋃ k ∈ Finset.range N, (T : X → X)^[k] ⁻¹' B₀) :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hV_lt (hpre_sum.trans_lt hNH)
    _ = η := add_halves η

private structure RokhlinColumnChoice {X : Type*} [MeasurableSpace X]
    (m : Measure X) (T : X ≃ᵐ X) (u : X → ℝ) (S : Set X) (g : X → ℝ)
    (b : ℕ → ℝ) (N_min : ℕ) (η θ : ℝ) where
  N : ℕ
  δ : ℝ
  V : Set X
  one_le : 1 ≤ N
  min_le : N_min ≤ N
  δ_pos : 0 < δ
  b_lt : b N < δ
  measurableSet_V : MeasurableSet V
  measureReal_lt : m.real V < η
  sweep_lt : m.real (⋃ i ∈ Finset.range N, (T : X → X)^[i] ⁻¹' V) < η
  bad_lt : m.real {x : X | δ ≤ |birkhoffAverage ℝ T g N x - ∫ y, g y ∂m|} < θ
  six_δ_le : 6 * δ ≤ ∫ x in S ∩ V, u x ∂m
  sdiff_pos : 0 < ∫ x in S \ V, u x ∂m

private lemma nonempty_rokhlinColumnChoice
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {m : Measure X} [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {u : X → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u m) (hu_nn : ∀ x, 0 ≤ u x)
    {S : Set X} (hSm : MeasurableSet S) (hS_pos : 0 < ∫ x in S, u x ∂m)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g m)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (N_min : ℕ)
    (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) :
    Nonempty (RokhlinColumnChoice m T u S g b N_min η θ) := by
  have : IsAperiodic T m := isAperiodic_of_ergodic_of_isAtomless hT
  set I : ℝ := ∫ x in S, u x ∂m
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ :=
    exists_pos_setIntegral_lt_of_measureReal_le hu_meas hu_int hu_nn (half_pos hS_pos)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (lt_min hρ₁_pos (half_pos hη))
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_inv_ρ₁ : 1 / (M : ℝ) < ρ₁ := by
    simpa only [M, Nat.cast_add, Nat.cast_one] using hM₀.trans_le (min_le_left _ _)
  have hM_inv_η : 1 / (M : ℝ) < η / 2 := by
    simpa only [M, Nat.cast_add, Nat.cast_one] using hM₀.trans_le (min_le_right _ _)
  let δ : ℝ := I / (8 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN1, hN_min, hbN, hN_bad⟩ :=
    exists_horizon_bad_measureReal_lt hT hg_meas hg_int hb N_min hδ_pos hθ
  obtain ⟨γ, hγ_pos, hγ⟩ :=
    exists_pos_setIntegral_lt_of_measureReal_le hu_meas hu_int hu_nn (by positivity : 0 < I / 4)
  obtain ⟨H₀, hH₀⟩ := exists_nat_gt (((N : ℝ) + 1) / (η / 2))
  let H : ℕ := max 1 H₀
  have hH1 : 1 ≤ H := le_max_left 1 H₀
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hNH : (N : ℝ) / (H : ℝ) < η / 2 := by
    have hltH : ((N : ℝ) + 1) / (η / 2) < (H : ℝ) :=
      hH₀.trans_le (Nat.cast_le.mpr (le_max_right 1 H₀))
    have hmul : (N : ℝ) + 1 < (H : ℝ) * (η / 2) := (div_lt_iff₀ (half_pos hη)).mp hltH
    exact (div_lt_iff₀ hH_pos).mpr (by linarith)
  obtain ⟨B, hBm, hB_disj, hB_rem⟩ :=
    exists_rokhlin_tower hT.toMeasurePreserving hH1 (ENNReal.ofReal_pos.mpr hγ_pos)
  set W : Set X := ⋃ j : Fin H, (T : X → X)^[j.1] '' B
  have hWm : MeasurableSet W :=
    MeasurableSet.iUnion fun j ↦ measurableSet_iterate_image T j.1 hBm
  have hSW_int : (3 / 4) * I < ∫ x in S ∩ W, u x ∂m := by
    have hm_rem : m.real (S \ W) ≤ γ := by
      have hsub : S \ W ⊆ Set.univ \ W := sdiff_subset_sdiff (subset_univ S) Subset.rfl
      calc m.real (S \ W)
          ≤ m.real (Set.univ \ W) := measureReal_mono hsub (measure_ne_top m _)
        _ ≤ (ENNReal.ofReal γ).toReal := by
            rw [measureReal_def]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_rem.le
        _ = γ := ENNReal.toReal_ofReal hγ_pos.le
    have hSW_diff : ∫ x in S \ W, u x ∂m < I / 4 := hγ (S \ W) (hSm.diff hWm) hm_rem
    have hsplit : I = ∫ x in S ∩ W, u x ∂m + ∫ x in S \ W, u x ∂m := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hSm.diff hWm) hu_int.integrableOn hu_int.integrableOn, inter_union_sdiff]
    linarith
  have : NeZero M := ⟨by omega⟩
  have hsum_B : ∑ _r ∈ (Finset.univ : Finset (Fin M)), m B / (M : ℝ≥0∞) = m B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M)]
  obtain ⟨Bp, hBp_meas', hBp_disj', hBp_union', hBp_eq'⟩ :=
    IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hBm (measure_lt_top m B)
      Finset.univ_nonempty hsum_B
  have hBp_meas : ∀ r : Fin M, MeasurableSet (Bp r) := fun r ↦ hBp_meas' r (Finset.mem_univ r)
  have hBp_sub : ∀ r : Fin M, Bp r ⊆ B := fun r x hx ↦
    hBp_union' ▸ mem_iUnion₂.mpr ⟨r, Finset.mem_univ r, hx⟩
  let Vcol : Fin M → Set X := fun r ↦ ⋃ j : Fin H, (T : X → X)^[j.1] '' Bp r
  have hVcol_meas : ∀ r : Fin M, MeasurableSet (Vcol r) :=
    fun r ↦ MeasurableSet.iUnion fun j ↦ measurableSet_iterate_image T j.1 (hBp_meas r)
  have hVcol_disj : Pairwise (Disjoint on Vcol) := fun r₁ r₂ hne ↦ by
    refine Set.disjoint_iUnion_left.mpr fun j₁ ↦ Set.disjoint_iUnion_right.mpr fun j₂ ↦ ?_
    by_cases hj : j₁ = j₂
    · subst hj
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hx : x₁ = x₂ := (T.injective.iterate j₁.1) hEq.symm
      exact Set.disjoint_left.mp
        (hBp_disj' (Finset.mem_univ r₁) (Finset.mem_univ r₂) hne) hx₁ (hx ▸ hx₂)
    · exact (hB_disj hj).mono (Set.image_mono (hBp_sub r₁)) (Set.image_mono (hBp_sub r₂))
  have hVcol_union : (⋃ r : Fin M, Vcol r) = W := by
    simp only [Vcol, W]
    rw [iUnion_comm]
    refine iUnion_congr fun j ↦ ?_
    rw [← image_iUnion, show (⋃ r : Fin M, Bp r) = B by simpa using hBp_union']
  have hSW_sum : ∑ r : Fin M, ∫ x in S ∩ Vcol r, u x ∂m = ∫ x in S ∩ W, u x ∂m := by
    have hdisj_S : Pairwise (Disjoint on fun r : Fin M ↦ S ∩ Vcol r) :=
      fun _ _ hne ↦ (hVcol_disj hne).mono inter_subset_right inter_subset_right
    have hunion_S : (⋃ r : Fin M, S ∩ Vcol r) = S ∩ W := by
      rw [← inter_iUnion, hVcol_union]
    rw [← hunion_S, integral_iUnion_fintype (fun r ↦ hSm.inter (hVcol_meas r)) hdisj_S
      (fun _ ↦ hu_int.integrableOn)]
  obtain ⟨r₀, hr₀⟩ : ∃ r : Fin M, 6 * δ ≤ ∫ x in S ∩ Vcol r, u x ∂m := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ r ∈ (Finset.univ : Finset (Fin M)), ∫ x in S ∩ Vcol r, u x ∂m <
        ∑ _r ∈ (Finset.univ : Finset (Fin M)), 6 * δ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hall r
    have hrhs : ∑ _r ∈ (Finset.univ : Finset (Fin M)), 6 * δ = (3 / 4) * I := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]
      field_simp [hM_pos.ne']
      ring
    linarith [hSW_sum, hSW_int]
  set V : Set X := Vcol r₀
  have hmBp₀ : m (Bp r₀) = m B / (M : ℝ≥0∞) := hBp_eq' r₀ (Finset.mem_univ r₀)
  have hmV_eq : m V = (H : ℝ≥0∞) * m (Bp r₀) := by
    rw [measure_iUnion
      (fun j₁ j₂ hne ↦ (hB_disj hne).mono (image_mono (hBp_sub r₀)) (image_mono (hBp_sub r₀)))
      (fun j ↦ measurableSet_iterate_image T j.1 (hBp_meas r₀)), tsum_fintype]
    simp_rw [measure_iterate_image hT.toMeasurePreserving _ (hBp_meas r₀)]
    simp
  have hmW_eq : m W = (H : ℝ≥0∞) * m B := by
    rw [measure_iUnion hB_disj (fun j ↦ measurableSet_iterate_image T j.1 hBm), tsum_fintype]
    simp_rw [measure_iterate_image hT.toMeasurePreserving _ hBm]
    simp
  have hmV_real_le : m.real V ≤ 1 / (M : ℝ) := by
    have hmW_le1 : (H : ℝ≥0∞) * m B ≤ 1 :=
      hmW_eq ▸ (measure_mono (subset_univ W)).trans_eq measure_univ
    have hmV_le : m V ≤ 1 / (M : ℝ≥0∞) := by
      rw [hmV_eq, hmBp₀, div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]
      exact ENNReal.div_le_div_right hmW_le1 (M : ℝ≥0∞)
    have htr := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top
      (Nat.cast_ne_zero.mpr (by omega))) hmV_le
    simpa [measureReal_def, ENNReal.toReal_div] using htr
  have hmBp₀_real_le : m.real (Bp r₀) ≤ 1 / (H : ℝ) := by
    have hmul_le : (H : ℝ) * m.real (Bp r₀) ≤ 1 := by
      have hV_real : m.real V = (H : ℝ) * m.real (Bp r₀) := by
        simp [measureReal_def, hmV_eq, ENNReal.toReal_mul]
      have hMinv_le1 : 1 / (M : ℝ) ≤ 1 :=
        div_le_self zero_le_one (by exact_mod_cast Nat.succ_pos M₀)
      linarith [hmV_real_le]
    exact (le_div_iff₀' hH_pos).mpr hmul_le
  have hV_lt_half : m.real V < η / 2 := hmV_real_le.trans_lt hM_inv_η
  have hsweep : m.real (⋃ i ∈ Finset.range N, (T : X → X)^[i] ⁻¹' V) < η :=
    measureReal_short_sweep_lt hT.toMeasurePreserving (hBp_meas r₀) N H hV_lt_half hmBp₀_real_le hNH
  have hSV_pos : 0 < ∫ x in S \ V, u x ∂m := by
    have hSV_inter : ∫ x in S ∩ V, u x ∂m < I / 2 :=
      hρ₁ (S ∩ V) (hSm.inter (hVcol_meas r₀))
        ((measureReal_mono inter_subset_right (measure_ne_top m _)).trans
          (hmV_real_le.trans hM_inv_ρ₁.le))
    have hsplit : I = ∫ x in S ∩ V, u x ∂m + ∫ x in S \ V, u x ∂m := by
      rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hSm.diff (hVcol_meas r₀)) hu_int.integrableOn hu_int.integrableOn, inter_union_sdiff]
    linarith
  exact ⟨⟨N, δ, V, hN1, hN_min, hδ_pos, hbN, hVcol_meas r₀,
    hV_lt_half.trans (half_lt_self hη), hsweep, hN_bad, hr₀, hSV_pos⟩⟩

private lemma antitone_of_succ_eq_sdiff {X : Type*} {S V : ℕ → Set X}
    (hS : ∀ k, S (k + 1) = S k \ V k) : Antitone S :=
  antitone_nat_of_succ_le fun k ↦ by rw [hS k]; exact sdiff_subset

private lemma inter_subset_sdiff_iInter_of_succ_eq_sdiff {X : Type*} {S V : ℕ → Set X}
    (hS : ∀ k, S (k + 1) = S k \ V k) (k : ℕ) :
    S k ∩ V k ⊆ S k \ (⋂ m : ℕ, S m) := by
  rintro x ⟨hxS, hxV⟩
  refine ⟨hxS, fun hxI ↦ ?_⟩
  have hx_succ : x ∈ S (k + 1) := mem_iInter.mp hxI (k + 1)
  rw [hS k] at hx_succ
  exact hx_succ.2 hxV

private lemma sdiff_iInter_subset_iUnion_add_of_succ_eq_sdiff {X : Type*} {S V : ℕ → Set X}
    (hS : ∀ k, S (k + 1) = S k \ V k) (k : ℕ) :
    S k \ (⋂ m : ℕ, S m) ⊆ ⋃ j : ℕ, V (k + j) := by
  rintro x ⟨hxSk, hx_notI⟩
  by_contra hnotU
  have hnoV : ∀ j : ℕ, x ∉ V (k + j) := fun j hj ↦ hnotU (mem_iUnion.mpr ⟨j, hj⟩)
  have hall_add : ∀ j : ℕ, x ∈ S (k + j) := fun j ↦ by
    induction j with
    | zero => simpa using hxSk
    | succ j ih =>
      rw [Nat.add_succ, hS (k + j)]
      exact ⟨ih, hnoV j⟩
  have hanti : Antitone S := antitone_of_succ_eq_sdiff hS
  refine hx_notI (mem_iInter.mpr fun m ↦ ?_)
  by_cases hmk : m ≤ k
  · exact hanti hmk hxSk
  · have hkm : k + (m - k) = m := by omega
    exact hkm ▸ hall_add (m - k)

private lemma ae_infinite_birkhoffAverage_sub_integral_gt_of_tower_seq
    {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {T : X ≃ᵐ X} {a : ℕ → ℝ} {g_obs : X → ℝ} {g_approx : ℕ → X → ℝ}
    {n_seq : ℕ → ℕ} (hn_mono : StrictMono n_seq) (hn_one : ∀ k, 1 ≤ n_seq k)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_seq k) (ha_lt : ∀ k, a (n_seq k) < δ_seq k)
    {V_seq : ℕ → Set X}
    (hsweep : ∀ k,
      m.real (⋃ i ∈ Finset.range (n_seq k), (T : X → X)^[i] ⁻¹' V_seq k) < 1 / 2 ^ (k + 3))
    (hbad_birk : ∀ k,
      m.real {x : X |
        δ_seq k ≤ |birkhoffAverage ℝ T (g_approx k) (n_seq k) x - ∫ y, g_approx k y ∂m|} <
          1 / 2 ^ (k + 2))
    (hagree : ∀ k z, (∀ j : ℕ, z ∉ V_seq (k + j)) → g_approx k z = g_obs z)
    (hint_gap : ∀ k, 6 * δ_seq k ≤ ∫ y, g_approx k y ∂m - ∫ y, g_obs y ∂m) :
    ∀ᵐ x ∂m, {n : ℕ | 1 ≤ n ∧
      a n < birkhoffAverage ℝ T g_obs n x - ∫ y, g_obs y ∂m}.Infinite := by
  let BadBirk : ℕ → Set X := fun k ↦
    {x : X | δ_seq k ≤ |birkhoffAverage ℝ T (g_approx k) (n_seq k) x - ∫ y, g_approx k y ∂m|}
  let BadOrbit : ℕ → Set X := fun k ↦
    ⋃ j : ℕ, ⋃ i ∈ Finset.range (n_seq k), (T : X → X)^[i] ⁻¹' V_seq (k + j)
  let BadStep : ℕ → Set X := fun k ↦ BadBirk k ∪ BadOrbit k
  have hm_orbit : ∀ k : ℕ, m.real (BadOrbit k) ≤ 1 / 2 ^ (k + 2) := fun k ↦ by
    have hterm : ∀ j : ℕ,
        m.real (⋃ i ∈ Finset.range (n_seq k), (T : X → X)^[i] ⁻¹' V_seq (k + j)) ≤
          (1 / 2 ^ (k + 3) : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
      have hsub : (⋃ i ∈ Finset.range (n_seq k), (T : X → X)^[i] ⁻¹' V_seq (k + j)) ⊆
          ⋃ i ∈ Finset.range (n_seq (k + j)), (T : X → X)^[i] ⁻¹' V_seq (k + j) := by
        intro x hx
        rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ?_, hxi⟩
        exact (Finset.mem_range.mp hi).trans_le (hn_mono.monotone (Nat.le_add_right k j))
      calc m.real (⋃ i ∈ Finset.range (n_seq k), (T : X → X)^[i] ⁻¹' V_seq (k + j))
          ≤ m.real (⋃ i ∈ Finset.range (n_seq (k + j)), (T : X → X)^[i] ⁻¹' V_seq (k + j)) :=
            measureReal_mono hsub (measure_ne_top m _)
        _ ≤ 1 / 2 ^ (k + j + 3) := (hsweep (k + j)).le
        _ = (1 / 2 ^ (k + 3) : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [show k + j + 3 = (k + 3) + j by omega, pow_add, one_div_pow]; ring
    have hm_le := measure_iUnion_le_ofReal_two_mul (m := m) (by positivity) hterm
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_le
    rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htr
    refine htr.trans_eq ?_
    rw [pow_succ']
    ring
  have hm_step : ∀ k : ℕ, m.real (BadStep k) ≤ 1 / 2 ^ (k + 1) := fun k ↦ by
    calc m.real (BadStep k)
        ≤ m.real (BadBirk k) + m.real (BadOrbit k) := measureReal_union_le _ _
      _ ≤ 1 / 2 ^ (k + 2) + 1 / 2 ^ (k + 2) := add_le_add (hbad_birk k).le (hm_orbit k)
      _ = 1 / 2 ^ (k + 1) := by rw [pow_succ']; ring
  let Tail : ℕ → Set X := fun K ↦ ⋃ j : ℕ, BadStep (K + j)
  have hm_inter_tail : m (⋂ K : ℕ, Tail K) = 0 := by
    have hm_le : ∀ K : ℕ, m (⋂ N : ℕ, Tail N) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := fun K ↦ by
      have hterm : ∀ j : ℕ, m.real (BadStep (K + j)) ≤
          (1 / 2 ^ (K + 1) : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦
        (hm_step (K + j)).trans_eq
          (by rw [show K + j + 1 = (K + 1) + j by omega, pow_add, one_div_pow]; ring)
      calc m (⋂ N : ℕ, Tail N)
          ≤ m (Tail K) := measure_mono (iInter_subset Tail K)
        _ ≤ ENNReal.ofReal (2 * (1 / 2 ^ (K + 1) : ℝ)) :=
            measure_iUnion_le_ofReal_two_mul (by positivity) hterm
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ K) := by
            congr 1; rw [pow_succ', one_div_pow]; ring
    have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ K)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hm_le)
  have hae_not_inter : ∀ᵐ x ∂m, x ∉ ⋂ K : ℕ, Tail K :=
    measure_eq_zero_iff_ae_notMem.mp hm_inter_tail
  filter_upwards [hae_not_inter] with x hx_not
  rw [mem_iInter, not_forall] at hx_not
  obtain ⟨K₀, hK₀⟩ := hx_not
  let ψ : ℕ → ℕ := fun j ↦ n_seq (K₀ + j)
  have hψ_inj : Injective ψ := hn_mono.injective.comp (add_right_injective K₀)
  refine (Set.infinite_range_of_injective hψ_inj).mono ?_
  rintro _ ⟨j, rfl⟩
  set k : ℕ := K₀ + j
  have hx_good : x ∉ BadStep k := fun hbad ↦ hK₀ (mem_iUnion.mpr ⟨j, hbad⟩)
  have hx_birk : |birkhoffAverage ℝ T (g_approx k) (n_seq k) x - ∫ y, g_approx k y ∂m| <
      δ_seq k :=
    lt_of_not_ge fun hge ↦ hx_good (Or.inl hge)
  have hx_orb : ∀ (r : ℕ) (i : ℕ), i ∈ Finset.range (n_seq k) →
      (T : X → X)^[i] x ∉ V_seq (k + r) :=
    fun r i hi hmem ↦ hx_good (Or.inr (mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨i, hi, hmem⟩⟩))
  have hAn_eq : birkhoffAverage ℝ T g_obs (n_seq k) x =
      birkhoffAverage ℝ T (g_approx k) (n_seq k) x := by
    simp only [birkhoffAverage, birkhoffSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (hagree k ((T : X → X)^[i] x) fun r ↦ hx_orb r i hi).symm
  have hlow : ∫ y, g_approx k y ∂m - δ_seq k < birkhoffAverage ℝ T (g_approx k) (n_seq k) x := by
    linarith [(abs_sub_lt_iff.mp hx_birk).2]
  refine ⟨hn_one k, ?_⟩
  have hgap := hint_gap k
  have hδ := hδ_pos k
  have ha := ha_lt k
  linarith [hAn_eq]

private lemma ae_birkhoffAverage_indicator_eq_of_ae_eq {X : Type*} [MeasurableSpace X]
    {m : Measure X} {T : X → X} (hmp : MeasurePreserving T m m)
    {f₁ f₂ : X → ℝ} (hf : f₁ =ᵐ[m] f₂) (Y : Set X) :
    (∀ᵐ x ∂m, ∀ n : ℕ,
      birkhoffAverage ℝ T (Y.indicator f₁) n x = birkhoffAverage ℝ T (Y.indicator f₂) n x) ∧
      ∫ y, Y.indicator f₁ y ∂m = ∫ y, Y.indicator f₂ y ∂m := by
  refine ⟨?_, integral_congr_ae (hf.indicator)⟩
  have horb : ∀ᵐ x ∂m, ∀ i : ℕ, f₁ (T^[i] x) = f₂ (T^[i] x) :=
    ae_all_iff.mpr fun i ↦ (hmp.iterate i).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [horb] with x hx n
  simp only [birkhoffAverage, birkhoffSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : T^[i] x ∈ Y <;> simp [hmem, hx i]

private structure SlowStepState (X : Type*) where
  S : Set X
  n_prev : ℕ

private lemma exists_slow_of_nonneg
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {m : Measure X} [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {u : X → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u m)
    (hu_nn : ∀ x, 0 ≤ u x) (hu_pos : 0 < ∫ x, u x ∂m)
    {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Set X, MeasurableSet Y ∧ 1 - ε < m.real Y ∧
      ∀ᵐ x ∂m, {n : ℕ | 1 ≤ n ∧
        a n < birkhoffAverage ℝ T (Y.indicator u) n x - ∫ y, Y.indicator u y ∂m}.Infinite := by
  let stepOf : ∀ (k : ℕ) (S : Set X), MeasurableSet S → 0 < ∫ x in S, u x ∂m → ∀ N_min : ℕ,
      RokhlinColumnChoice m T u S (S.indicator u) b N_min
        (min (ε / 2 ^ (k + 2)) (1 / 2 ^ (k + 3))) (1 / 2 ^ (k + 2)) :=
    fun k S hSm hSpos N_min ↦ Classical.choice
      (nonempty_rokhlinColumnChoice hT hu_meas hu_int hu_nn hSm hSpos (hu_meas.indicator hSm)
        (hu_int.indicator hSm) hb N_min (min (ε / 2 ^ (k + 2)) (1 / 2 ^ (k + 3)))
        (1 / 2 ^ (k + 2)) (lt_min (by positivity) (by positivity)) (by positivity))
  let build : ∀ _k : ℕ, {st : SlowStepState X // MeasurableSet st.S ∧ 0 < ∫ x in st.S, u x ∂m} :=
    Nat.rec ⟨⟨Set.univ, 1⟩, MeasurableSet.univ, by simpa only [Measure.restrict_univ] using hu_pos⟩
      fun k prev ↦
        let c := stepOf k prev.1.S prev.2.1 prev.2.2 prev.1.n_prev
        ⟨⟨prev.1.S \ c.V, c.N + 1⟩, prev.2.1.diff c.measurableSet_V, c.sdiff_pos⟩
  let Y_seq : ℕ → Set X := fun k ↦ (build k).1.S
  let step : ∀ k : ℕ, RokhlinColumnChoice m T u (Y_seq k) ((Y_seq k).indicator u) b
      (build k).1.n_prev (min (ε / 2 ^ (k + 2)) (1 / 2 ^ (k + 3))) (1 / 2 ^ (k + 2)) :=
    fun k ↦ stepOf k (build k).1.S (build k).2.1 (build k).2.2 (build k).1.n_prev
  let n_seq : ℕ → ℕ := fun k ↦ (step k).N
  let δ_seq : ℕ → ℝ := fun k ↦ (step k).δ
  let V_seq : ℕ → Set X := fun k ↦ (step k).V
  have hY_succ : ∀ k : ℕ, Y_seq (k + 1) = Y_seq k \ V_seq k := fun _ ↦ rfl
  have hn_mono : StrictMono n_seq := strictMono_nat_of_lt_succ fun k ↦ (step (k + 1)).min_le
  let Y : Set X := ⋂ k : ℕ, Y_seq k
  have hYm : MeasurableSet Y := MeasurableSet.iInter fun k ↦ (build k).2.1
  have hY_meas_gt : 1 - ε < m.real Y := by
    have hcompl_sub : Set.univ \ Y ⊆ ⋃ j : ℕ, V_seq j := by
      simpa only [show Y_seq 0 = Set.univ from rfl, zero_add] using
        sdiff_iInter_subset_iUnion_add_of_succ_eq_sdiff hY_succ 0
    have hV_term : ∀ j : ℕ, m.real (V_seq j) ≤ (ε / 4) * (1 / 2 : ℝ) ^ j := fun j ↦
      ((step j).measureReal_lt.le.trans (min_le_left _ _)).trans_eq
        (by rw [pow_add, one_div_pow]; ring)
    have hm_compl : m (Set.univ \ Y) ≤ ENNReal.ofReal (2 * (ε / 4)) :=
      (measure_mono hcompl_sub).trans
        (measure_iUnion_le_ofReal_two_mul (by positivity) hV_term)
    have hreal_compl : m.real (Set.univ \ Y) ≤ ε / 2 := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_compl
      rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htr
      linarith
    have hsum1 : m.real Y + m.real (Set.univ \ Y) = 1 := by
      rw [← measureReal_union disjoint_sdiff_self_right (MeasurableSet.univ.diff hYm),
        union_sdiff_self, union_univ, probReal_univ]
    linarith
  refine ⟨Y, hYm, hY_meas_gt,
    ae_infinite_birkhoffAverage_sub_integral_gt_of_tower_seq hn_mono
      (fun k ↦ (step k).one_le) (fun k ↦ (step k).δ_pos)
      (fun k ↦ (hab (n_seq k)).trans_lt (step k).b_lt)
      (fun k ↦ (step k).sweep_lt.trans_le (min_le_right _ _))
      (fun k ↦ (step k).bad_lt)
      (fun k z hz ↦ ?_) (fun k ↦ ?_)⟩
  · by_cases hzY : z ∈ Y
    · have hzYk : z ∈ Y_seq k := mem_iInter.mp hzY k
      simp [hzY, hzYk]
    · have hz_not_Yk : z ∉ Y_seq k := fun hzYk ↦ by
        have hmem := sdiff_iInter_subset_iUnion_add_of_succ_eq_sdiff hY_succ k ⟨hzYk, hzY⟩
        rcases mem_iUnion.mp hmem with ⟨j, hj⟩
        exact hz j hj
      simp [hzY, hz_not_Yk]
  · have hYk_m : MeasurableSet (Y_seq k) := (build k).2.1
    rw [integral_indicator hYk_m, integral_indicator hYm]
    have hY_sub : Y ⊆ Y_seq k := iInter_subset Y_seq k
    have hsplit : ∫ y in Y_seq k, u y ∂m = ∫ y in Y, u y ∂m + ∫ y in Y_seq k \ Y, u y ∂m := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hYk_m.diff hYm)
        hu_int.integrableOn hu_int.integrableOn, union_sdiff_cancel hY_sub]
    have hmono : ∫ y in Y_seq k ∩ V_seq k, u y ∂m ≤ ∫ y in Y_seq k \ Y, u y ∂m :=
      setIntegral_mono_set hu_int.integrableOn (Eventually.of_forall hu_nn)
        (Eventually.of_forall (inter_subset_sdiff_iInter_of_succ_eq_sdiff hY_succ k))
    linarith [(step k).six_δ_le]

private lemma exists_slow_of_neg_pos
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {m : Measure X} [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {f₀ : X → ℝ} (hf₀_meas : Measurable f₀) (hf₀_int : Integrable f₀ m)
    (hneg_pos : 0 < m {x : X | f₀ x < 0})
    {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n) (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Set X, MeasurableSet Y ∧ 1 - ε < m.real Y ∧
      ∀ᵐ x ∂m, {n : ℕ | 1 ≤ n ∧
        a n < birkhoffAverage ℝ T (Y.indicator f₀) n x - ∫ y, Y.indicator f₀ y ∂m}.Infinite := by
  have hneg_meas : MeasurableSet {x : X | f₀ x < 0} := hf₀_meas measurableSet_Iio
  let t₀ : ℝ≥0∞ := min (m {x : X | f₀ x < 0}) (ENNReal.ofReal (ε / 2))
  have ht₀_pos : 0 < t₀ := lt_min hneg_pos (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨E₀, hE₀m, hE₀_sub, hE₀_eq⟩ :=
    IsAtomless.exists_subset_measure_eq hneg_meas (min_le_left _ _ : t₀ ≤ m {x : X | f₀ x < 0})
  have hE₀_pos : 0 < m E₀ := hE₀_eq.symm ▸ ht₀_pos
  let u : X → ℝ := fun x ↦ max (-f₀ x) 0
  have hu_meas : Measurable u := hf₀_meas.neg.max measurable_const
  have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦ le_max_right _ _
  have hu_int : Integrable u m :=
    hf₀_int.norm.mono' hu_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hu_nn x), Real.norm_eq_abs]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hu_on_E₀ : ∀ x ∈ E₀, u x = -f₀ x ∧ 0 < u x := fun x hx ↦ by
    have hlt : f₀ x < 0 := hE₀_sub hx
    exact ⟨max_eq_left (by linarith), lt_max_of_lt_left (by linarith)⟩
  have hE₀_int_pos : 0 < ∫ x in E₀, u x ∂m := by
    have hnn : 0 ≤ ∫ x in E₀, u x ∂m := setIntegral_nonneg hE₀m fun x _ ↦ hu_nn x
    refine lt_of_le_of_ne hnn fun h0 ↦ hE₀_pos.ne' ?_
    have hae0 : u =ᵐ[m.restrict E₀] 0 :=
      (integral_eq_zero_iff_of_nonneg hu_nn hu_int.integrableOn).mp h0.symm
    have hnull := (ae_restrict_iff' hE₀m).mp hae0
    rw [ae_iff] at hnull
    refine measure_mono_null (t := {x : X | ¬ (x ∈ E₀ → u x = 0)}) (fun x hx ↦ ?_) hnull
    intro hux
    exact (hu_on_E₀ x hx).2.ne' (hux hx)
  let stepOf : ∀ (k : ℕ) (E_k : Set X), MeasurableSet E_k → 0 < ∫ x in E_k, u x ∂m →
      ∀ N_min : ℕ, RokhlinColumnChoice m T u E_k ((Set.univ \ E_k).indicator f₀) b N_min
        (1 / 2 ^ (k + 3)) (1 / 2 ^ (k + 2)) :=
    fun k E_k hEkm hEkpos N_min ↦
      have hcm : MeasurableSet (Set.univ \ E_k) := MeasurableSet.univ.diff hEkm
      Classical.choice (nonempty_rokhlinColumnChoice hT hu_meas hu_int hu_nn hEkm hEkpos
        (hf₀_meas.indicator hcm) (hf₀_int.indicator hcm) hb N_min
        (1 / 2 ^ (k + 3)) (1 / 2 ^ (k + 2)) (by positivity) (by positivity))
  let build : ∀ _k : ℕ,
      {st : SlowStepState X // MeasurableSet st.S ∧ st.S ⊆ E₀ ∧ 0 < ∫ x in st.S, u x ∂m} :=
    Nat.rec ⟨⟨E₀, 1⟩, hE₀m, Subset.rfl, hE₀_int_pos⟩ fun k prev ↦
      let c := stepOf k prev.1.S prev.2.1 prev.2.2.2 prev.1.n_prev
      ⟨⟨prev.1.S \ c.V, c.N + 1⟩, prev.2.1.diff c.measurableSet_V,
        sdiff_subset.trans prev.2.2.1, c.sdiff_pos⟩
  let E_seq : ℕ → Set X := fun k ↦ (build k).1.S
  let step : ∀ k : ℕ, RokhlinColumnChoice m T u (E_seq k)
      ((Set.univ \ E_seq k).indicator f₀) b (build k).1.n_prev
      (1 / 2 ^ (k + 3)) (1 / 2 ^ (k + 2)) :=
    fun k ↦ stepOf k (build k).1.S (build k).2.1 (build k).2.2.2 (build k).1.n_prev
  let n_seq : ℕ → ℕ := fun k ↦ (step k).N
  let δ_seq : ℕ → ℝ := fun k ↦ (step k).δ
  let V_seq : ℕ → Set X := fun k ↦ (step k).V
  have hE_succ : ∀ k : ℕ, E_seq (k + 1) = E_seq k \ V_seq k := fun _ ↦ rfl
  have hn_mono : StrictMono n_seq := strictMono_nat_of_lt_succ fun k ↦ (step (k + 1)).min_le
  let E : Set X := ⋂ k : ℕ, E_seq k
  have hEm : MeasurableSet E := MeasurableSet.iInter fun k ↦ (build k).2.1
  let Y : Set X := Set.univ \ E
  have hYm : MeasurableSet Y := MeasurableSet.univ.diff hEm
  have hY_meas_gt : 1 - ε < m.real Y := by
    have hE_sub_E₀ : E ⊆ E₀ := iInter_subset E_seq 0
    have hmE_le : m.real E ≤ ε / 2 := by
      calc m.real E
          ≤ m.real E₀ := measureReal_mono hE_sub_E₀ (measure_ne_top m _)
        _ ≤ (ENNReal.ofReal (ε / 2)).toReal := by
            rw [measureReal_def, hE₀_eq]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)
        _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
    have hsum1 : m.real Y + m.real E = 1 := by
      rw [← measureReal_union disjoint_sdiff_self_left hEm, sdiff_union_self, univ_union,
        probReal_univ]
    linarith
  refine ⟨Y, hYm, hY_meas_gt,
    ae_infinite_birkhoffAverage_sub_integral_gt_of_tower_seq hn_mono
      (fun k ↦ (step k).one_le) (fun k ↦ (step k).δ_pos)
      (fun k ↦ (hab (n_seq k)).trans_lt (step k).b_lt)
      (fun k ↦ (step k).sweep_lt)
      (fun k ↦ (step k).bad_lt)
      (fun k z hz ↦ ?_) (fun k ↦ ?_)⟩
  · by_cases hzE : z ∈ E
    · have hzEk : z ∈ E_seq k := mem_iInter.mp hzE k
      simp [Y, hzE, hzEk]
    · have hz_not_Ek : z ∉ E_seq k := fun hzEk ↦ by
        have hmem := sdiff_iInter_subset_iUnion_add_of_succ_eq_sdiff hE_succ k ⟨hzEk, hzE⟩
        rcases mem_iUnion.mp hmem with ⟨j, hj⟩
        exact hz j hj
      simp [Y, hzE, hz_not_Ek]
  · have hEkm : MeasurableSet (E_seq k) := (build k).2.1
    have hcm : MeasurableSet (Set.univ \ E_seq k) := MeasurableSet.univ.diff hEkm
    rw [integral_indicator hcm, integral_indicator hYm]
    have hE_sub_Ek : E ⊆ E_seq k := iInter_subset E_seq k
    have hY_union : Y = (Set.univ \ E_seq k) ∪ (E_seq k \ E) := by
      ext y
      simp only [Y, Set.mem_sdiff, mem_univ, true_and, mem_union]
      exact ⟨fun hyE ↦ by_cases (fun hyEk : y ∈ E_seq k ↦ Or.inr ⟨hyEk, hyE⟩) Or.inl,
        fun h ↦ h.elim (fun hyEk hyE ↦ hyEk (hE_sub_Ek hyE)) And.right⟩
    have hdisj : Disjoint (Set.univ \ E_seq k) (E_seq k \ E) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.1
    have hint_Y : ∫ y in Y, f₀ y ∂m =
        ∫ y in Set.univ \ E_seq k, f₀ y ∂m + ∫ y in E_seq k \ E, f₀ y ∂m := by
      rw [hY_union, setIntegral_union hdisj (hEkm.diff hEm)
        hf₀_int.integrableOn hf₀_int.integrableOn]
    have hu_eq_neg : ∫ y in E_seq k \ E, (-f₀ y) ∂m = ∫ y in E_seq k \ E, u y ∂m :=
      setIntegral_congr_fun (hEkm.diff hEm) fun y hy ↦
        (hu_on_E₀ y ((build k).2.2.1 hy.1)).1.symm
    have hneg_int : - ∫ y in E_seq k \ E, f₀ y ∂m = ∫ y in E_seq k \ E, u y ∂m := by
      rw [← integral_neg, hu_eq_neg]
    have hmono : ∫ y in E_seq k ∩ V_seq k, u y ∂m ≤ ∫ y in E_seq k \ E, u y ∂m :=
      setIntegral_mono_set hu_int.integrableOn (Eventually.of_forall hu_nn)
        (Eventually.of_forall (inter_subset_sdiff_iInter_of_succ_eq_sdiff hE_succ k))
    linarith [hint_Y, hneg_int, (step k).six_δ_le]

end PointwiseHelpers

/-! ### 3. Main Pointwise Slow-Convergence Theorems -/

section PointwiseSlowConvergence

/-- **Pointwise slow convergence of Birkhoff averages (one-sided form with `1 ≤ n`)**: let `T` be
an ergodic measurable automorphism of an atomless, countably separated probability space `(X, m)`,
let `f : X → ℝ` be an `m`-integrable observable that is not `m`-a.e. zero, let `a : ℕ → ℝ` tend to
`0`, and let `0 < ε`. Then there exists a measurable subset `Y ⊆ X` with `1 - ε < m.real Y` such
that for `m`-almost every `x`, the set of positive horizons `n ≥ 1` satisfying
`a n < birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m` is infinite. -/
theorem exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {f : X → ℝ} (hf : Integrable f m) (hf0 : ¬ (f =ᵐ[m] 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Set X, MeasurableSet Y ∧ 1 - ε < m.real Y ∧
      ∀ᵐ x ∂m, {n : ℕ | 1 ≤ n ∧
        a n < birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m}.Infinite := by
  let f₀ : X → ℝ := hf.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
  have hf_ae : f =ᵐ[m] f₀ := hf.aemeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ m := hf.congr hf_ae
  have hf₀_ne : ¬ (f₀ =ᵐ[m] 0) := fun h ↦ hf0 (hf_ae.trans h)
  let b : ℕ → ℝ := fun n ↦ max (a n) (1 / ((n : ℝ) + 1))
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ le_max_left _ _
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [max_self] using ha.max tendsto_one_div_add_atTop_nhds_zero_nat
  rcases eq_zero_or_pos (m {x : X | f₀ x < 0}) with hneg_zero | hneg_pos
  · let u : X → ℝ := fun x ↦ max (f₀ x) 0
    have hu_meas : Measurable u := hf₀_meas.max measurable_const
    have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦ le_max_right _ _
    have hfu_ae : f₀ =ᵐ[m] u := by
      have hae_nn : ∀ᵐ x ∂m, 0 ≤ f₀ x := by
        rw [ae_iff]
        simpa only [not_le] using hneg_zero
      filter_upwards [hae_nn] with x hx
      exact (max_eq_left hx).symm
    have hu_int : Integrable u m := hf₀_int.congr hfu_ae
    have hu_pos : 0 < ∫ x, u x ∂m := by
      refine lt_of_le_of_ne (integral_nonneg hu_nn) fun h0 ↦ hf₀_ne ?_
      exact hfu_ae.trans ((integral_eq_zero_iff_of_nonneg hu_nn hu_int).mp h0.symm)
    obtain ⟨Y, hYm, hY_gt, hY_ae⟩ :=
      exists_slow_of_nonneg hT hu_meas hu_int hu_nn hu_pos hab hb hε
    obtain ⟨horb, hint⟩ :=
      ae_birkhoffAverage_indicator_eq_of_ae_eq hT.toMeasurePreserving (hf_ae.trans hfu_ae) Y
    refine ⟨Y, hYm, hY_gt, ?_⟩
    filter_upwards [hY_ae, horb] with x hx hx_eq
    refine Set.Infinite.mono ?_ hx
    rintro n ⟨hn1, hn2⟩
    refine ⟨hn1, ?_⟩
    rw [hx_eq n, hint]
    exact hn2
  · obtain ⟨Y, hYm, hY_gt, hY_ae⟩ :=
      exists_slow_of_neg_pos hT hf₀_meas hf₀_int hneg_pos hab hb hε
    obtain ⟨horb, hint⟩ :=
      ae_birkhoffAverage_indicator_eq_of_ae_eq hT.toMeasurePreserving hf_ae Y
    refine ⟨Y, hYm, hY_gt, ?_⟩
    filter_upwards [hY_ae, horb] with x hx hx_eq
    refine Set.Infinite.mono ?_ hx
    rintro n ⟨hn1, hn2⟩
    refine ⟨hn1, ?_⟩
    rw [hx_eq n, hint]
    exact hn2

/-- **Pointwise slow convergence of Birkhoff averages (unrestricted index-set form)**: under the
hypotheses of `exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt`,
there exists a measurable set `Y ⊆ X` with `1 - ε < m.real Y` such that for `m`-almost every `x`,
`{n : ℕ | a n < birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m}` is infinite. -/
theorem exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {f : X → ℝ} (hf : Integrable f m) (hf0 : ¬ (f =ᵐ[m] 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Set X, MeasurableSet Y ∧ 1 - ε < m.real Y ∧
      ∀ᵐ x ∂m, {n : ℕ |
        a n < birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m}.Infinite := by
  obtain ⟨Y, hYm, hY_gt, hY_ae⟩ :=
    exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt
      m hT hf hf0 ha hε
  refine ⟨Y, hYm, hY_gt, ?_⟩
  filter_upwards [hY_ae] with x hx
  refine Set.Infinite.mono ?_ hx
  exact fun _ hn ↦ hn.2

/-- **Pointwise slow convergence of Birkhoff averages (two-sided absolute-deviation form)**: under
the hypotheses of
`exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt`, there exists a
measurable set `Y ⊆ X` with `1 - ε < m.real Y` such that for `m`-almost every `x`,
`{n : ℕ | 1 ≤ n ∧ a n < |birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m|}` is
infinite. -/
theorem exists_measurableSet_measureReal_gt_ae_infinite_abs_birkhoffAverage_sub_integral_gt
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [IsAtomless m]
    {T : X ≃ᵐ X} (hT : Ergodic T m)
    {f : X → ℝ} (hf : Integrable f m) (hf0 : ¬ (f =ᵐ[m] 0))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Set X, MeasurableSet Y ∧ 1 - ε < m.real Y ∧
      ∀ᵐ x ∂m, {n : ℕ | 1 ≤ n ∧
        a n < |birkhoffAverage ℝ T (Y.indicator f) n x - ∫ y, Y.indicator f y ∂m|}.Infinite := by
  obtain ⟨Y, hYm, hY_gt, hY_ae⟩ :=
    exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt
      m hT hf hf0 ha hε
  refine ⟨Y, hYm, hY_gt, ?_⟩
  filter_upwards [hY_ae] with x hx
  refine Set.Infinite.mono ?_ hx
  exact fun _ hn ↦ ⟨hn.1, hn.2.trans_le (le_abs_self _)⟩

end PointwiseSlowConvergence

/-! ### 4. Atomlessness Sharpness Counterexample and Irrational Rotation Witness -/

section SharpnessAndWitnesses

/-- **Sharpness of `[IsAtomless m]` for pointwise slow convergence**: on the countably separated
probability space `(Fin 2, uniformFinTwoMeasure)`, the swap automorphism `x ↦ 1 - x`
(`Fin 2 ≃ᵐ Fin 2`) is ergodic and the constant observable `1 : Fin 2 → ℝ` is integrable and not
almost-everywhere zero, yet `uniformFinTwoMeasure` is not atomless and for `ε = 1 / 4` and
`a n = 1 / (n + 1 : ℝ)` no set `Y : Set (Fin 2)` with `1 - 1 / 4 < uniformFinTwoMeasure.real Y`
satisfies almost-everywhere infinitely many one-sided deviations above `a n` (either with or
without `1 ≤ n`). -/
theorem exists_ergodic_atomic_counterexample_pointwise_slow :
    ∃ T_swap : Fin 2 ≃ᵐ Fin 2,
      Ergodic T_swap uniformFinTwoMeasure ∧
      ¬ IsAtomless uniformFinTwoMeasure ∧
      Integrable (1 : Fin 2 → ℝ) uniformFinTwoMeasure ∧
      ¬ ((1 : Fin 2 → ℝ) =ᵐ[uniformFinTwoMeasure] 0) ∧
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      (¬ ∃ Y : Set (Fin 2), 1 - (1 / 4 : ℝ) < uniformFinTwoMeasure.real Y ∧
        ∀ᵐ x ∂uniformFinTwoMeasure,
          {n : ℕ | 1 ≤ n ∧ 1 / ((n : ℝ) + 1) <
            birkhoffAverage ℝ T_swap (Y.indicator (1 : Fin 2 → ℝ)) n x -
              ∫ y, Y.indicator (1 : Fin 2 → ℝ) y ∂uniformFinTwoMeasure}.Infinite) ∧
      (¬ ∃ Y : Set (Fin 2), 1 - (1 / 4 : ℝ) < uniformFinTwoMeasure.real Y ∧
        ∀ᵐ x ∂uniformFinTwoMeasure,
          {n : ℕ | 1 / ((n : ℝ) + 1) <
            birkhoffAverage ℝ T_swap (Y.indicator (1 : Fin 2 → ℝ)) n x -
              ∫ y, Y.indicator (1 : Fin 2 → ℝ) y ∂uniformFinTwoMeasure}.Infinite) := by
  let e_swap : Fin 2 ≃ Fin 2 :=
    { toFun := fun x ↦ 1 - x
      invFun := fun x ↦ 1 - x
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl }
  let T_swap : Fin 2 ≃ᵐ Fin 2 :=
    { toEquiv := e_swap
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  have hErg : Ergodic T_swap uniformFinTwoMeasure := ergodic_swap_uniformFinTwoMeasure
  have hNotAtomless : ¬ IsAtomless uniformFinTwoMeasure := fun h ↦ by
    have h0 := @IsAtomless.measure_singleton_eq_zero _ _ uniformFinTwoMeasure h 0
      (MeasurableSet.singleton 0)
    rw [uniformFinTwoMeasure_singleton] at h0
    exact (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) h0
  have hInt : Integrable (1 : Fin 2 → ℝ) uniformFinTwoMeasure := integrable_const (1 : ℝ)
  have hNe0 : ¬ ((1 : Fin 2 → ℝ) =ᵐ[uniformFinTwoMeasure] 0) := fun hae ↦ by
    have h1 : ∫ _x, (1 : ℝ) ∂uniformFinTwoMeasure = ∫ _x, (0 : ℝ) ∂uniformFinTwoMeasure :=
      integral_congr_ae hae
    rw [integral_const, probReal_univ, one_smul, integral_zero] at h1
    exact one_ne_zero h1
  have hNoSet : ¬ ∃ Y : Set (Fin 2), 1 - (1 / 4 : ℝ) < uniformFinTwoMeasure.real Y ∧
      ∀ᵐ x ∂uniformFinTwoMeasure,
        {n : ℕ | 1 / ((n : ℝ) + 1) <
          birkhoffAverage ℝ T_swap (Y.indicator (1 : Fin 2 → ℝ)) n x -
            ∫ y, Y.indicator (1 : Fin 2 → ℝ) y ∂uniformFinTwoMeasure}.Infinite := by
    rintro ⟨Y, hY_gt, hY_ae⟩
    have hY_univ : Y = Set.univ := by
      ext i
      simp only [mem_univ, iff_true]
      by_contra hi
      have hsub : Y ⊆ {1 - i} := by
        intro j hj
        fin_cases i <;> fin_cases j
        · exact (hi hj).elim
        · rfl
        · rfl
        · exact (hi hj).elim
      have hm_le : uniformFinTwoMeasure.real Y ≤ 2⁻¹ :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans_eq
          (measureReal_uniformFinTwoMeasure_singleton (1 - i))
      linarith
    subst hY_univ
    simp only [indicator_univ] at hY_ae
    have hint1 : ∫ _y, (1 : Fin 2 → ℝ) _y ∂uniformFinTwoMeasure = 1 := by
      change ∫ _y, (1 : ℝ) ∂uniformFinTwoMeasure = 1
      rw [integral_const, probReal_univ, one_smul]
    have hempty : ∀ x : Fin 2,
        {n : ℕ | 1 / ((n : ℝ) + 1) <
          birkhoffAverage ℝ T_swap (1 : Fin 2 → ℝ) n x -
            ∫ y, (1 : Fin 2 → ℝ) y ∂uniformFinTwoMeasure} = ∅ := fun x ↦ by
      ext n
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, hint1]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hconst : birkhoffAverage ℝ T_swap (1 : Fin 2 → ℝ) n x = 1 := by
          simp [birkhoffAverage, birkhoffSum, inv_mul_cancel₀ hn_real]
        rw [hconst, sub_self]
        positivity
    have hae_false : ∀ᵐ _x ∂uniformFinTwoMeasure, False := by
      filter_upwards [hY_ae] with x hx
      rw [hempty x] at hx
      exact hx Set.finite_empty
    rw [ae_iff, show {_x : Fin 2 | ¬ False} = Set.univ by ext; simp] at hae_false
    exact one_ne_zero (measure_univ.symm.trans hae_false)
  refine ⟨T_swap, hErg, hNotAtomless, hInt, hNe0, tendsto_one_div_add_atTop_nhds_zero_nat,
    ?_, hNoSet⟩
  rintro ⟨Y, hY_gt, hY_ae⟩
  refine hNoSet ⟨Y, hY_gt, ?_⟩
  filter_upwards [hY_ae] with x hx
  refine Set.Infinite.mono ?_ hx
  exact fun _ hn ↦ hn.2

/-- **Concrete irrational-rotation witness on `AddCircle (1 : ℝ)`**: for translation by
`√2 : AddCircle (1 : ℝ)` on `(AddCircle (1 : ℝ), volume)` with constant observable `f = 1`, any
sequence `a : ℕ → ℝ` tending to `0`, and any `0 < ε`, the rotation is ergodic and admits a
measurable subset `Y ⊆ AddCircle (1 : ℝ)` of measure `1 - ε < volume.real Y` whose indicator
`Y.indicator 1` exhibits almost-everywhere slow Birkhoff convergence slower than `a`. -/
theorem exists_slow_pointwise_birkhoffAverage_addCircle_sqrt_two
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Ergodic (MeasurableEquiv.addLeft (Real.sqrt 2 : AddCircle (1 : ℝ))) volume ∧
      ∃ Y : Set (AddCircle (1 : ℝ)), MeasurableSet Y ∧
        1 - ε < (volume : Measure (AddCircle (1 : ℝ))).real Y ∧
        ∀ᵐ x ∂(volume : Measure (AddCircle (1 : ℝ))),
          {n : ℕ | a n < birkhoffAverage ℝ
            (MeasurableEquiv.addLeft (Real.sqrt 2 : AddCircle (1 : ℝ)))
            (Y.indicator (1 : AddCircle (1 : ℝ) → ℝ)) n x -
              ∫ y, Y.indicator (1 : AddCircle (1 : ℝ) → ℝ) y ∂volume}.Infinite := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have : MeasurableSpace.CountablySeparated (AddCircle (1 : ℝ)) := by
    let e := AddCircle.measurableEquivIoc (1 : ℝ) 0
    obtain ⟨φ, hφ_meas, hφ_inj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
    let ψ : AddCircle (1 : ℝ) → ℕ → Bool := fun x ↦ φ (e x).1
    have hψ_meas : Measurable ψ := hφ_meas.comp (measurable_subtype_coe.comp e.measurable)
    have hψ_inj : Injective ψ := fun x₁ x₂ hEq ↦ e.injective (Subtype.ext (hφ_inj hEq))
    refine ⟨⟨⟨Set.range fun k : ℕ ↦ {x | ψ x k = true}, Set.countable_range _, ?_, ?_⟩⟩⟩
    · rintro _ ⟨k, rfl⟩
      exact ((measurable_pi_apply k).comp hψ_meas) (measurableSet_singleton true)
    · intro x _ y _ hiff
      exact hψ_inj (funext fun k ↦ Bool.eq_iff_iff.mpr (hiff _ ⟨k, rfl⟩))
  set α : AddCircle (1 : ℝ) := (Real.sqrt 2 : AddCircle (1 : ℝ))
  let T_rot : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) := MeasurableEquiv.addLeft α
  have hord : addOrderOf α = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two
  have hErg : Ergodic T_rot volume := by
    change Ergodic (α + ·) volume
    exact AddCircle.ergodic_add_left.mpr hord
  have hper : Function.periodicPts T_rot = ∅ := by
    ext x
    simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
      mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n hn hiter
    have hiter_eq : ∀ k : ℕ,
        (T_rot : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))^[k] x = k • α + x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        change α + (k • α + x) = (k + 1) • α + x
        rw [succ_nsmul', ← add_assoc]
    rw [hiter_eq n, add_eq_right] at hiter
    exact addOrderOf_eq_zero_iff.mp hord (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, hiter⟩)
  have : IsAperiodic T_rot volume := IsAperiodic.of_periodicPts_eq_empty hper
  have : IsAtomless (volume : Measure (AddCircle (1 : ℝ))) :=
    IsAperiodic.isAtomless hErg.toMeasurePreserving
  have hInt : Integrable (1 : AddCircle (1 : ℝ) → ℝ) volume := integrable_const (1 : ℝ)
  have hNe0 : ¬ ((1 : AddCircle (1 : ℝ) → ℝ) =ᵐ[volume] 0) := fun hae ↦ by
    have h1 : ∫ _x : AddCircle (1 : ℝ), (1 : ℝ) ∂volume =
        ∫ _x : AddCircle (1 : ℝ), (0 : ℝ) ∂volume := integral_congr_ae hae
    rw [integral_const, probReal_univ, one_smul, integral_zero] at h1
    exact one_ne_zero h1
  exact ⟨hErg, exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt
    volume hErg hInt hNe0 ha hε⟩

end SharpnessAndWitnesses

end Papers.arxiv_2505_16987
