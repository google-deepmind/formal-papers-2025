module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2505_11688.AttackModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi

/-!
# Attack-Free Runs and Piecewise-Tanh Non-Contractivity

Consecutive attack-free run tail bounds, the run-length scaling counterexample, and the
piecewise-`tanh` non-contractivity disproof (`arXiv:2505.11688v3`).

## Main declarations

- `hasAttackFreeRun`, `hasAttackFreeRun_def`, `hasAttackFreeRun_zero`, `hasAttackFreeRun_le`,
  `hasAttackFreeRun_anti`, `maxAttackFreeRun`, `maxAttackFreeRun_def`, `maxAttackFreeRun_le`,
  `le_maxAttackFreeRun_iff`, `maxAttackFreeRun_lt_iff`, `prob_maxAttackFreeRun_lt_ge`,
  `prob_maxAttackFreeRun_lt_four_mul_ge`, `exists_bernoulli_prob_maxAttackFreeRun_lt_tau_log_lt`.
- `paperPiecewiseTanh`, `paperPiecewiseTanh_def`, `paperPiecewiseTanh_zero`,
  `paperPiecewiseTanh_neg`, `paperPiecewiseTanh_of_abs_le_one`, `paperPiecewiseTanh_of_one_le_abs`,
  `not_isContractiveIOModel_paperPiecewiseTanh`.

## Source correspondence (`example_paper.tex`)

- `Eq. (76)` (Appendix E): `hasAttackFreeRun`,
  `maxAttackFreeRun`, `prob_maxAttackFreeRun_lt_ge`, `prob_maxAttackFreeRun_lt_four_mul_ge`.
- `Eq. (79)`–`Eq. (81b)` (Appendix E):
  `paperPiecewiseTanh`, `not_isContractiveIOModel_paperPiecewiseTanh`.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

private abbrev Scal := EuclideanSpace ℝ (Fin 1)

section AttackFreeRuns

private noncomputable def unifMeasure (α : Type*) [MeasurableSpace α] [Fintype α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

private lemma unifMeasure_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] : unifMeasure α s =
    ((Fintype.card α : ℝ≥0∞)⁻¹) * ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) := by
  rw [unifMeasure, smul_apply, smul_eq_mul, Measure.count_apply_finite s (Set.toFinite s),
    show (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) by ext x; simp]

private instance instIsProbabilityMeasureUnifMeasure (α : Type*) [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (unifMeasure α) := ⟨by
  classical
  rw [unifMeasure_apply Set.univ]; simp [ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]⟩

private lemma unifMeasure_map_equiv {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (e : α ≃ α) (he : Measurable e) : (unifMeasure α).map e = unifMeasure α := by
  classical
  ext s hs; rw [Measure.map_apply he hs, unifMeasure_apply (e ⁻¹' s), unifMeasure_apply s]
  congr 1; exact congrArg Nat.cast <| Finset.card_bij (fun a _ ↦ e a)
    (fun _ ha ↦ by simpa using ha) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, by simpa using hb, by simp⟩)

private lemma pi_unifMeasure_eval_preimage {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] (i : ι) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (Measure.pi (fun _ : ι ↦ unifMeasure α)).real ((fun ω : ι → α ↦ ω i) ⁻¹' s) =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [measureReal_def, show (fun ω : ι → α ↦ ω i) = Function.eval i from rfl,
    (measurePreserving_eval (fun _ : ι ↦ unifMeasure α) i).measure_preimage
      (Set.toFinite s).measurableSet.nullMeasurableSet, unifMeasure_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Existence of a consecutive attack-free run of length `l` inside `[0, T)` for `ξ : ℕ → ℝ`. -/
def hasAttackFreeRun (ξ : ℕ → ℝ) (T l : ℕ) : Prop := ∃ t, t + l ≤ T ∧ ∀ k < l, ξ (t + k) = 0

/-- Definitional expansion of `hasAttackFreeRun`. -/
theorem hasAttackFreeRun_def (ξ : ℕ → ℝ) (T l : ℕ) :
    hasAttackFreeRun ξ T l ↔ ∃ t, t + l ≤ T ∧ ∀ k < l, ξ (t + k) = 0 := by rfl

@[simp] lemma hasAttackFreeRun_zero (ξ : ℕ → ℝ) (T : ℕ) : hasAttackFreeRun ξ T 0 :=
  ⟨0, by omega, by simp⟩

/-- Any consecutive attack-free run contained in `[0, T)` has length at most `T`. -/
theorem hasAttackFreeRun_le {ξ : ℕ → ℝ} {T l : ℕ} (h : hasAttackFreeRun ξ T l) : l ≤ T := by
  obtain ⟨_, _, _⟩ := h; omega

/-- Antitonicity of `hasAttackFreeRun` in the run length `l`. -/
theorem hasAttackFreeRun_anti {ξ : ℕ → ℝ} {T l₁ l₂ : ℕ} (hl : l₁ ≤ l₂)
    (h : hasAttackFreeRun ξ T l₂) : hasAttackFreeRun ξ T l₁ := by
  obtain ⟨t, _, hk⟩ := h; exact ⟨t, by omega, fun k hkl ↦ hk k (lt_of_lt_of_le hkl hl)⟩

/-- Maximum length of a consecutive attack-free run `ξ (t + k) = 0` (`k < l`) in `[0, T)`. -/
noncomputable def maxAttackFreeRun (ξ : ℕ → ℝ) (T : ℕ) : ℕ :=
  (Finset.range (T + 1)).sup
    (fun l ↦ @ite ℕ (hasAttackFreeRun ξ T l) (Classical.propDecidable _) l 0)

/-- Definitional unfolding of `maxAttackFreeRun`. -/
theorem maxAttackFreeRun_def (ξ : ℕ → ℝ) (T : ℕ) :
    maxAttackFreeRun ξ T = (Finset.range (T + 1)).sup
      (fun l ↦ @ite ℕ (hasAttackFreeRun ξ T l) (Classical.propDecidable _) l 0) := by rfl

private lemma maxAttackFreeRun_eq_sup_filter (ξ : ℕ → ℝ) (T : ℕ)
    [DecidablePred (hasAttackFreeRun ξ T)] :
    maxAttackFreeRun ξ T =
      Finset.sup ((Finset.range (T + 1)).filter (hasAttackFreeRun ξ T)) id := by
  rw [maxAttackFreeRun_def]; refine le_antisymm (Finset.sup_le fun l hl ↦ ?_)
    (Finset.sup_le fun l hl ↦ ?_)
  · split_ifs with h
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hl, h⟩)
    · exact Nat.zero_le _
  · obtain ⟨hlr, h⟩ := Finset.mem_filter.mp hl
    have hsup := Finset.le_sup
      (f := fun x ↦ @ite ℕ (hasAttackFreeRun ξ T x) (Classical.propDecidable _) x 0) hlr
    split_ifs at hsup; exact hsup

/-- `maxAttackFreeRun ξ T` never exceeds the horizon `T`. -/
theorem maxAttackFreeRun_le (ξ : ℕ → ℝ) (T : ℕ) : maxAttackFreeRun ξ T ≤ T := by
  classical
  rw [maxAttackFreeRun_eq_sup_filter]; exact Finset.sup_le fun _ hl ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)

@[simp, grind =]
theorem le_maxAttackFreeRun_iff {ξ : ℕ → ℝ} {T l : ℕ} :
    l ≤ maxAttackFreeRun ξ T ↔ hasAttackFreeRun ξ T l := by
  classical
  rw [maxAttackFreeRun_eq_sup_filter]; refine ⟨fun hl ↦ ?_, fun h ↦ Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hasAttackFreeRun_le h)), h⟩)⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos T), hasAttackFreeRun_zero ξ T⟩⟩ id
  rw [hsup] at hl; exact hasAttackFreeRun_anti hl (Finset.mem_filter.mp hm).2

@[simp, grind =]
theorem maxAttackFreeRun_lt_iff {ξ : ℕ → ℝ} {T l : ℕ} :
    maxAttackFreeRun ξ T < l ↔ ¬ hasAttackFreeRun ξ T l := by rw [← not_le, le_maxAttackFreeRun_iff]

private lemma prob_run_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T t l : ℕ} {ξ : ℕ → Ω → ℝ} {p : ℝ} (hm : ∀ s < T, Measurable (ξ s))
    (hb : ∀ s < T, (∀ ω, ξ s ω = 0 ∨ ξ s ω = 1) ∧ μ.real {ω | ξ s ω = 1} = p)
    (hi : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) (htl : t + l ≤ T) :
    μ.real {ω | ∀ k < l, ξ (t + k) ω = 0} = (1 - p) ^ l := by
  have hinj : Function.Injective (fun k : Fin l ↦ (⟨t + k.val, by omega⟩ : Fin T)) :=
    fun k₁ k₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [measureReal_def, show {ω | ∀ k < l, ξ (t + k) ω = 0} = ⋂ k : Fin l, ξ (t + k.val) ⁻¹' {0}
    by ext ω; simp [Fin.forall_iff], (hi.precomp hinj).meas_iInter fun _ ↦
    ⟨{0}, MeasurableSet.singleton 0, rfl⟩, ENNReal.toReal_prod]
  simp_rw [show ∀ k : Fin l, (μ (ξ (t + k.val) ⁻¹' {0})).toReal = 1 - p from
    fun k ↦ prob_ξ_eq_zero hm hb (by omega : t + k.val < T)]
  simp

private lemma prob_maxAttackFreeRun_lt_nat_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {δ : ℝ} (hτ : 1 ≤ τ) (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioc 0 1)
    (hm : ∀ t < T, Measurable (ξ t)) (hb : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧
      μ.real {ω | ξ t ω = 1} = 1 / (2 * (τ : ℝ) + 1))
    (hi : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) :
    1 - δ ≤ μ.real {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T <
      Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ)) + 1} := by
  have := hi.isProbabilityMeasure; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set p : ℝ := 1 / (2 * τ + 1); have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := div_le_one_of_le₀ (by linarith [(by exact_mod_cast hτ : (1 : ℝ) ≤ τ)])
    (by positivity)
  set B : ℝ := (2 * τ + 1) * Real.log (T / δ); set l : ℕ := Nat.floor B + 1
  by_cases hlT : l ≤ T
  · have hpow_lt : (1 - p) ^ l < δ / T := by
      have h1 : (1 - p) ^ l ≤ Real.exp (-(l : ℝ) * p) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr hp_le)
          (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)) l).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      have hmul : Real.log (T / δ) < p * l := by
        rw [show Real.log (T / δ) = p * B by
          dsimp [p, B]; field_simp [(by positivity : 2 * (τ : ℝ) + 1 ≠ 0)]]
        exact mul_lt_mul_of_pos_left (by simpa [l] using Nat.lt_floor_add_one B) hp_pos
      exact h1.trans_lt ((Real.exp_lt_exp.mpr (by
        rw [show δ / T = (T / δ)⁻¹ by field_simp, Real.log_inv]; linarith)).trans_eq
        (Real.exp_log (div_pos hδ.1 hT_pos)))
    have hUnion : {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} =
        ⋃ t ∈ Finset.range (T + 1 - l), {ω | ∀ k < l, ξ (t + k) ω = 0} := by
      ext ω; simp only [Set.mem_ofPred_eq, hasAttackFreeRun_def, Set.mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨t, _, hk⟩ ↦ ⟨t, by omega, hk⟩, fun ⟨t, _, hk⟩ ↦ ⟨t, by omega, hk⟩⟩
    have hMeas : MeasurableSet {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} := by
      rw [hUnion]; refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
      rw [show {ω | ∀ k < l, ξ (t + k) ω = 0} = ⋂ k ∈ Finset.range l, {ω | ξ (t + k) ω = 0}
        by ext ω; simp]
      exact Finset.measurableSet_biInter _ fun k hk ↦ measurableSet_eq_fun
        (hm (t + k) (by rw [Finset.mem_range] at ht hk; omega)) measurable_const
    have hBad : μ.real {ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l} < δ := by
      rw [hUnion]
      have := (measureReal_biUnion_finset_le (Finset.range (T + 1 - l))
        (fun t ↦ {ω | ∀ k < l, ξ (t + k) ω = 0})).trans_eq (by
          rw [Finset.sum_congr rfl fun t ht ↦ prob_run_eq hm hb hi
            (by rw [Finset.mem_range] at ht; omega), Finset.sum_const, Finset.card_range,
            nsmul_eq_mul])
      have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (by omega : T + 1 - l ≤ T))
        (pow_nonneg (sub_nonneg.mpr hp_le) l)
      have := (mul_lt_mul_of_pos_left hpow_lt hT_pos).trans_eq (mul_div_cancel₀ δ hT_pos.ne')
      linarith
    rw [show {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T < l} =
      ({ω | hasAttackFreeRun (fun s ↦ ξ s ω) T l})ᶜ by ext ω; simp,
      measureReal_compl hMeas, probReal_univ]; linarith
  · rw [show {ω | maxAttackFreeRun (fun s ↦ ξ s ω) T < l} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ lt_of_le_of_lt (maxAttackFreeRun_le _ T) (by omega),
      probReal_univ]; linarith [hδ.1]

/-- High-probability upper bound `(2 * τ + 1) * log (T / δ) + 1` on `maxAttackFreeRun` for i.i.d.
`Bernoulli(1 / (2 * τ + 1))` attack gates over horizon `T ≥ 1`. -/
theorem prob_maxAttackFreeRun_lt_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {δ : ℝ} (hτ : 1 ≤ τ) (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioc 0 1)
    (hξ_meas : ∀ t < T, Measurable (ξ t)) (hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧
      μ.real {ω | ξ t ω = 1} = 1 / (2 * (τ : ℝ) + 1))
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) :
    1 - δ ≤ μ.real {ω | (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) <
      (2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ) + 1} := by
  have := hξ_indep.isProbabilityMeasure
  have hB : 0 ≤ (2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ) := mul_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div hδ.1).mpr (hδ.2.trans (Nat.one_le_cast.mpr hT))))
  refine (prob_maxAttackFreeRun_lt_nat_ge hτ hT hδ hξ_meas hξ_bern hξ_indep).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
  have : (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) ≤
      (Nat.floor ((2 * (τ : ℝ) + 1) * Real.log ((T : ℝ) / δ)) : ℝ) :=
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp hω)
  change (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) < _; linarith [Nat.floor_le hB]

/-- Simplified `4 * τ * (log (T / δ) + 1)` consecutive attack-free run tail bound. -/
theorem prob_maxAttackFreeRun_lt_four_mul_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ T : ℕ} {ξ : ℕ → Ω → ℝ} {δ : ℝ} (hτ : 1 ≤ τ) (hT : 1 ≤ T) (hδ : δ ∈ Set.Ioc 0 1)
    (hξ_meas : ∀ t < T, Measurable (ξ t)) (hξ_bern : ∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧
      μ.real {ω | ξ t ω = 1} = 1 / (2 * (τ : ℝ) + 1))
    (hξ_indep : iIndepFun (fun i : Fin T ↦ ξ i.val) μ) :
    1 - δ ≤ μ.real {ω | (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) <
      4 * (τ : ℝ) * (Real.log ((T : ℝ) / δ) + 1)} := by
  have := hξ_indep.isProbabilityMeasure; have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := Nat.one_le_cast.mpr hτ
  have hL : 0 ≤ Real.log ((T : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (hδ.2.trans (Nat.one_le_cast.mpr hT)))
  exact (prob_maxAttackFreeRun_lt_ge hτ hT hδ hξ_meas hξ_bern hξ_indep).trans
    (measureReal_mono (fun ω (hω : _ < _) ↦ hω.trans_le (by nlinarith)) (measure_ne_top μ _))

/-- Explicit i.i.d. `Bernoulli(1 / 3)` counterexample at `τ = 1`, `T = 10`, and
`δ = 10 * exp (-10) ∈ (0, 1]` refuting the unscaled run-length bound `M_T < τ * log (T / δ)` with
probability `1 - δ`. -/
theorem exists_bernoulli_prob_maxAttackFreeRun_lt_tau_log_lt :
    let τ : ℕ := 1; let T : ℕ := 10; let δ : ℝ := 10 * Real.exp (-10)
    δ ∈ Set.Ioc 0 1 ∧ (τ : ℝ) * Real.log ((T : ℝ) / δ) = 10 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ξ : ℕ → Ω → ℝ), (∀ t < T, Measurable (ξ t)) ∧
      (∀ t < T, (∀ ω, ξ t ω = 0 ∨ ξ t ω = 1) ∧
        μ.real {ω | ξ t ω = 1} = 1 / (2 * (τ : ℝ) + 1)) ∧
      iIndepFun (fun i : Fin T ↦ ξ i.val) μ ∧
      μ.real {ω | (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) <
        (τ : ℝ) * Real.log ((T : ℝ) / δ)} = 1 - (2 / 3 : ℝ) ^ 10 ∧
      μ.real {ω | (maxAttackFreeRun (fun s ↦ ξ s ω) T : ℝ) <
        (τ : ℝ) * Real.log ((T : ℝ) / δ)} < 1 - δ := by
  dsimp only
  have hexp10 : (5 / 2 : ℝ) ^ 10 < Real.exp 10 :=
    (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (5 / 2 : ℝ) < Real.exp 1)
      (by norm_num) (by norm_num)).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have hnum : 10 * Real.exp (-10) < (2 / 3 : ℝ) ^ 10 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 10)]
    exact (by norm_num : (10 : ℝ) < (2 / 3 : ℝ) ^ 10 * (5 / 2 : ℝ) ^ 10).trans
      (mul_lt_mul_of_pos_left hexp10 (by positivity))
  have hlog_eq : ((1 : ℕ) : ℝ) * Real.log (((10 : ℕ) : ℝ) / (10 * Real.exp (-10))) = 10 := by
    rw [show ((10 : ℕ) : ℝ) / (10 * Real.exp (-10)) = Real.exp 10 by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 10).ne']; norm_num, Real.log_exp]; norm_num
  let Ω₁₀ : Type := Fin 10 → Fin 3
  let μ₁₀ : Measure Ω₁₀ := Measure.pi (fun _ ↦ unifMeasure (Fin 3))
  let bern3 : Fin 3 → ℝ := fun a ↦ if a = 0 then 1 else 0
  let ξ₁₀ : ℕ → Ω₁₀ → ℝ := fun t ω ↦ if ht : t < 10 then bern3 (ω ⟨t, ht⟩) else 0
  have hξ_eq : ∀ {t : ℕ} (ht : t < 10), ξ₁₀ t = bern3 ∘ fun ω : Ω₁₀ ↦ ω ⟨t, ht⟩ :=
    fun ht ↦ funext fun ω ↦ by simp [ξ₁₀, ht]
  have hξ_indep : iIndepFun (fun i : Fin 10 ↦ ξ₁₀ i.val) μ₁₀ :=
    ((iIndepFun_pi (X := fun _ (a : Fin 3) ↦ a) fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ ↦ bern3) (fun _ ↦ measurable_of_finite _)).congr
      fun i ↦ ae_of_all _ fun ω ↦ (congrFun (hξ_eq i.isLt) ω).symm
  have hξ_bern : ∀ t < 10, (∀ ω, ξ₁₀ t ω = 0 ∨ ξ₁₀ t ω = 1) ∧
      μ₁₀.real {ω | ξ₁₀ t ω = 1} = 1 / (2 * ((1 : ℕ) : ℝ) + 1) := fun t ht ↦ by
    refine ⟨fun ω ↦ by simp only [ξ₁₀, ht, ↓reduceDIte, bern3]; split_ifs <;> simp, ?_⟩
    rw [show {ω : Ω₁₀ | ξ₁₀ t ω = 1} = (fun ω : Fin 10 → Fin 3 ↦ ω ⟨t, ht⟩) ⁻¹' {(0 : Fin 3)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        congrFun (hξ_eq ht) ω, Function.comp_apply, bern3]; split_ifs with h <;> simp [h],
      pi_unifMeasure_eval_preimage, show (Finset.univ.filter (· ∈ ({(0 : Fin 3)} :
        Set (Fin 3)))).card = 1 from (congrArg Finset.card (by ext x; simp)).trans
        (Finset.card_singleton 0)]; norm_num
  have hEventEq : {ω : Ω₁₀ | (maxAttackFreeRun (fun s ↦ ξ₁₀ s ω) 10 : ℝ) < 10} =
      ({ω : Ω₁₀ | ∀ k < 10, ξ₁₀ (0 + k) ω = 0})ᶜ := by
    ext ω; rw [Set.mem_ofPred_eq, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Nat.cast_lt,
      maxAttackFreeRun_lt_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, hasAttackFreeRun_def]
    exact not_congr ⟨fun ⟨t, _, hk⟩ ↦ by obtain rfl : t = 0 := (by omega); exact hk,
      fun hk ↦ ⟨0, le_rfl, hk⟩⟩
  have hProbEq : μ₁₀.real {ω | (maxAttackFreeRun (fun s ↦ ξ₁₀ s ω) 10 : ℝ) <
      ((1 : ℕ) : ℝ) * Real.log (((10 : ℕ) : ℝ) / (10 * Real.exp (-10)))} =
      1 - (2 / 3 : ℝ) ^ 10 := by
    rw [hlog_eq, hEventEq, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
      prob_run_eq (fun _ _ ↦ measurable_of_finite _) hξ_bern hξ_indep (by omega : 0 + 10 ≤ 10)]
    norm_num
  exact ⟨⟨by positivity, hnum.le.trans (by norm_num)⟩, hlog_eq, Ω₁₀, inferInstance, μ₁₀,
    inferInstance, ξ₁₀, fun _ _ ↦ measurable_of_finite _, hξ_bern, hξ_indep, hProbEq, by linarith⟩

end AttackFreeRuns

/-! ### 2. Piecewise Hyperbolic-Tangent Nonlinearity and Disproof of Contractivity -/

section PiecewiseTanhDisproof

/-- Piecewise hyperbolic-tangent nonlinearity equal to `tanh(x) / tanh(1)` on `[-1, 1]` and the
identity outside `[-1, 1]`. -/
noncomputable def paperPiecewiseTanh (x : ℝ) : ℝ :=
  if |x| ≤ 1 then Real.tanh x / Real.tanh 1 else x

/-- Definitional unfolding of `paperPiecewiseTanh`. -/
theorem paperPiecewiseTanh_def (x : ℝ) :
    paperPiecewiseTanh x = if |x| ≤ 1 then Real.tanh x / Real.tanh 1 else x := by rfl

@[simp, grind =] lemma paperPiecewiseTanh_zero : paperPiecewiseTanh 0 = 0 := by
  simp [paperPiecewiseTanh_def]

/-- Oddness of `paperPiecewiseTanh`. -/
@[simp, grind =] lemma paperPiecewiseTanh_neg (x : ℝ) :
    paperPiecewiseTanh (-x) = -paperPiecewiseTanh x := by
  rw [paperPiecewiseTanh_def, paperPiecewiseTanh_def, abs_neg]
  split_ifs with hx <;> [rw [Real.tanh_neg, neg_div]; rfl]

/-- Evaluation of `paperPiecewiseTanh` inside `[-1, 1]`. -/
theorem paperPiecewiseTanh_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    paperPiecewiseTanh x = Real.tanh x / Real.tanh 1 := by
  rw [paperPiecewiseTanh_def]; split_ifs; rfl

private lemma tanh_one_bounds : 0 < Real.tanh 1 ∧ Real.tanh 1 < 1 := by
  have hsinh : 1 / 2 ≤ Real.sinh 1 := by
    rw [Real.sinh_eq]
    linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
  have hcosh : 0 < Real.cosh 1 := by rw [Real.cosh_eq]; positivity
  rw [Real.tanh_eq_sinh_div_cosh]; refine ⟨div_pos (by linarith) hcosh, (div_lt_one hcosh).mpr ?_⟩
  rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-1 : ℝ)]

/-- Outside `(-1, 1)` (including `±1`), `paperPiecewiseTanh` coincides with the identity. -/
theorem paperPiecewiseTanh_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : paperPiecewiseTanh x = x := by
  rw [paperPiecewiseTanh_def]; split_ifs with hle
  · rcases abs_eq zero_le_one |>.mp (le_antisymm hle hx) with rfl | rfl
    · exact div_self tanh_one_bounds.1.ne'
    · rw [Real.tanh_neg, neg_div, div_self tanh_one_bounds.1.ne']
  · rfl

private lemma paperPiecewiseTanh_small_bounds {y : ℝ} (hy0 : 0 ≤ y)
    (hy_le : y ≤ (1 - Real.tanh 1) / 4) :
    ((1 + Real.tanh 1) / (2 * Real.tanh 1)) * y ≤ paperPiecewiseTanh y ∧
      paperPiecewiseTanh y ≤ (2 / Real.tanh 1) * y := by
  obtain ⟨ht1_pos, ht1_lt⟩ := tanh_one_bounds
  have habs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hexp1 : Real.exp y ≤ 1 + y + y ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2]
  have hexp2 : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
    linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; exact habs))).2,
      neg_sq y]
  have hsinh_lo : y - y ^ 2 / 2 ≤ Real.sinh y := by
    rw [Real.sinh_eq]; linarith [Real.add_one_le_exp y]
  have hsinh_hi : Real.sinh y ≤ 2 * y := by
    rw [Real.sinh_eq]
    have : y ^ 2 ≤ y := by nlinarith
    linarith [Real.add_one_le_exp (-y)]
  have hcosh_hi : Real.cosh y ≤ 1 + y ^ 2 := by rw [Real.cosh_eq]; linarith
  have hcosh_lo : 1 ≤ Real.cosh y := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]
  rw [paperPiecewiseTanh_of_abs_le_one habs]; refine ⟨?_, ?_⟩
  · have htan : ((1 + Real.tanh 1) / 2) * y ≤ Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh (x := y), le_div_iff₀ (Real.cosh_pos y)]
      have : y ^ 2 ≤ y := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left hcosh_hi (by positivity : 0 ≤ (1 + Real.tanh 1) / 2 * y)
      have h2 := mul_le_mul_of_nonneg_right
        (by nlinarith : ((1 + Real.tanh 1) / 2) * (1 + y ^ 2) ≤ 1 - y / 2) hy0
      linarith
    exact (div_le_div_of_nonneg_right htan ht1_pos.le).trans_eq' (by ring)
  · have htan : Real.tanh y ≤ 2 * y := by
      rw [Real.tanh_eq_sinh_div_cosh (x := y), div_le_iff₀ (Real.cosh_pos y)]; nlinarith
    exact (div_le_div_of_nonneg_right htan ht1_pos.le).trans_eq (by ring)

/-- For every `0 < ρ < 1`, `C > 0`, `L > 0`, and readout `g`, the scalar dynamics
`x_{t+1} = paperPiecewiseTanh (ρ * (x_t + u_t + w_t))` violates `IsContractiveIOModel`. -/
theorem not_isContractiveIOModel_paperPiecewiseTanh {r : ℕ} {C L ρ : ℝ}
    (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin r)) :
    ¬ IsContractiveIOModel Set.univ
      (fun (x u w : EuclideanSpace ℝ (Fin 1)) ↦ WithLp.toLp 2
        (fun _ ↦ paperPiecewiseTanh (ρ * (x.ofLp 0 + u.ofLp 0 + w.ofLp 0))))
      g C L ρ := by
  intro hM; obtain ⟨ht1_pos, ht1_lt⟩ := tanh_one_bounds; have hC := hM.C_pos; have hρ0 := hM.ρ_pos
  set f₂ : Scal → Scal → Scal → Scal :=
    fun x u w ↦ WithLp.toLp 2 (fun _ ↦ paperPiecewiseTanh (ρ * (x.ofLp 0 + u.ofLp 0 + w.ofLp 0)))
  set α : ℝ := (1 + Real.tanh 1) / (2 * Real.tanh 1)
  have hα_gt : 1 < α := by dsimp [α]; rw [one_lt_div (by positivity)]; linarith
  set k' : ℕ := Nat.floor (C / (α - 1))
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (α - 1) ≤ α ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.cast_add, Nat.cast_one]; nlinarith [sq_nonneg (α - 1)]
  have hpow_gt : C < α ^ (k' + 1) := by
    have h2 : C / (α - 1) < ((k' + 1 : ℕ) : ℝ) := by simpa [k'] using Nat.lt_floor_add_one _
    linarith [hbern (k' + 1), (div_lt_iff₀ (sub_pos.mpr hα_gt)).mp h2]
  set y₀ : ℝ := (1 - Real.tanh 1) / 4; have hy₀_pos : 0 < y₀ := by dsimp [y₀]; linarith
  set B_up : ℝ := max 1 (2 * ρ / Real.tanh 1); have hB1 : 1 ≤ B_up := le_max_left _ _
  have hB_pos : 0 < B_up := lt_of_lt_of_le zero_lt_one hB1
  set x_init : ℝ := y₀ / (ρ * B_up ^ (k' + 1)); have hx_pos : 0 < x_init := by positivity
  let xVec : Scal := WithLp.toLp 2 (fun _ ↦ x_init)
  have hIter : ∀ j ≤ k' + 1, let z := (iterStep f₂ j xVec 0 0).ofLp 0
      0 ≤ z ∧ (α * ρ) ^ j * x_init ≤ z ∧ z ≤ B_up ^ j * x_init := fun j hj ↦ by
    induction j with
    | zero => simp [xVec, hx_pos.le]
    | succ j ih =>
      obtain ⟨hz0, hz_lo, hz_hi⟩ := ih (Nat.le_of_succ_le hj)
      have hStep : (iterStep f₂ (j + 1) xVec 0 0).ofLp 0 =
          paperPiecewiseTanh (ρ * (iterStep f₂ j xVec 0 0).ofLp 0) := by
        rw [iterStep_castSucc]; change (f₂ (iterStep f₂ j xVec 0 0) 0 0).ofLp 0 = _; simp [f₂]
      rw [hStep]
      have hρz_le : ρ * (iterStep f₂ j xVec 0 0).ofLp 0 ≤ y₀ := by
        have := mul_le_mul_of_nonneg_left hz_hi hρ0.le
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hB1 (by omega : j ≤ k' + 1)) hx_pos.le) hρ0.le
        have : ρ * (B_up ^ (k' + 1) * x_init) = y₀ := by
          dsimp [x_init]; field_simp [hρ0.ne', (pow_pos hB_pos _).ne']
        linarith
      obtain ⟨hp_lo, hp_hi⟩ := paperPiecewiseTanh_small_bounds (mul_nonneg hρ0.le hz0) hρz_le
      have hlo : (α * ρ) ^ (j + 1) * x_init ≤
          paperPiecewiseTanh (ρ * (iterStep f₂ j xVec 0 0).ofLp 0) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_lo hρ0.le)
          (zero_le_one.trans hα_gt.le)
        rw [pow_succ]; nlinarith
      have hhi : paperPiecewiseTanh (ρ * (iterStep f₂ j xVec 0 0).ofLp 0) ≤
          B_up ^ (j + 1) * x_init := by
        have := mul_le_mul (le_max_right (1 : ℝ) (2 * ρ / Real.tanh 1)) hz_hi hz0 hB_pos.le
        have : (2 / Real.tanh 1) * (ρ * (iterStep f₂ j xVec 0 0).ofLp 0) =
            (2 * ρ / Real.tanh 1) * (iterStep f₂ j xVec 0 0).ofLp 0 := by ring
        rw [pow_succ]; linarith
      exact ⟨le_trans (by positivity) hlo, hlo, hhi⟩
  obtain ⟨hz_nonneg, hz_lo, _⟩ := hIter (k' + 1) le_rfl
  have hContract := hM.norm_iterStep_sub_le (Nat.succ_pos k') xVec 0
    (u := (0 : Fin (k' + 1) → Scal)) (u' := 0) (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (w := (0 : Fin (k' + 1) → Scal)) (w' := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [iterStep_zero_of_map_zero hM.map_zero, sub_zero, sub_zero, sub_self, norm_zero, add_zero,
    add_zero, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2] at hContract
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
    Real.sqrt_sq_eq_abs, xVec, abs_of_pos hx_pos, abs_of_nonneg hz_nonneg] at hContract
  have hContract' : (iterStep f₂ (k' + 1) xVec 0 0).ofLp 0 ≤ C * ρ ^ (k' + 1) * x_init := by
    simpa [Nat.succ_eq_add_one] using hContract
  have hStrict : C * ρ ^ (k' + 1) * x_init < (α * ρ) ^ (k' + 1) * x_init := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hpow_gt (pow_pos hρ0 _)) hx_pos
  exact (hStrict.trans_le (hz_lo.trans hContract')).false

end PiecewiseTanhDisproof

end Papers.arxiv_2505_11688
