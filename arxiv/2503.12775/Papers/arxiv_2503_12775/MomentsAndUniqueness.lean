module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12775.Defs

import TauCeti.Probability.Moments.Variance

/-!
# Antlion Random Walk: Moments, Path Uniqueness, and Golden-Ratio Counterexample
  (`arXiv:2503.12775`)

Formalization of Sections 2.1, 3.1, 3.2, and the Section 4 path-uniqueness discussion of
Akihiro Narimatsu and Tomoki Yamagami, *A study of the Antlion Random Walk*
(`00_paper_antlion.tex`).

## Main declarations

- **Small-time distributions (Section 2.1)**:
  `ProbabilityTheory.arw_prob_zero`, `ProbabilityTheory.arw_prob_one`,
  `ProbabilityTheory.arw_two_atoms_distinct`, `ProbabilityTheory.arw_prob_two_distinct`,
  `ProbabilityTheory.arw_alpha_zero_two_collision`, `ProbabilityTheory.arw_alpha_zero_eq_step`,
  `ProbabilityTheory.arw_alpha_zero_iIndepFun`, `ProbabilityTheory.arw_prob_two_alpha_zero`.
- **Expectation and variance (Section 3.1)**:
  `ProbabilityTheory.arw_step_memLp`, `ProbabilityTheory.arw_step_integral`,
  `ProbabilityTheory.arw_step_variance`, `ProbabilityTheory.arw_memLp_two`,
  `ProbabilityTheory.arw_integrable`, `ProbabilityTheory.arw_integral_eq_sum`,
  `ProbabilityTheory.arw_variance_eq_sum`, `ProbabilityTheory.prp_feature_integral`,
  `ProbabilityTheory.prp_feature_variance`, `ProbabilityTheory.prp_feature`,
  `ProbabilityTheory.arw_integral_alpha_one`, `ProbabilityTheory.arw_variance_alpha_one`,
  `ProbabilityTheory.arw_variance_subdiffusive`, `ProbabilityTheory.arw_variance_taylor_two`.
- **Path uniqueness and uniform support distribution (Section 3.2)**:
  `ProbabilityTheory.arwSignSum_injective_of_rat`, `ProbabilityTheory.prp_pathuniq`,
  `ProbabilityTheory.prp_pathuniq_existsUnique`, `ProbabilityTheory.prp_pathuniq_ae`,
  `ProbabilityTheory.arw_prob_eq_of_arwSignSum`, `ProbabilityTheory.arw_prob_eq_of_support`,
  `ProbabilityTheory.cor_uniform`, `ProbabilityTheory.cor_uniform_real`,
  `ProbabilityTheory.ncard_arwSupport_of_rat`.
- **Golden-ratio counterexample and erratum (Section 4)**:
  `ProbabilityTheory.erratum_goldenRatio_collision_ne_at_two`,
  `ProbabilityTheory.goldenRatio_pathUniqueness_counterexample`.

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 2.1 (`t = 0, 1, 2` probabilities and `α = 0` behavior / collision remark):
  `ProbabilityTheory.arw_prob_zero`, `ProbabilityTheory.arw_prob_one`,
  `ProbabilityTheory.arw_prob_two_distinct`, `ProbabilityTheory.arw_alpha_zero_two_collision`,
  `ProbabilityTheory.arw_alpha_zero_eq_step`, `ProbabilityTheory.arw_alpha_zero_iIndepFun`,
  `ProbabilityTheory.arw_prob_two_alpha_zero`.
- Section 3.1 (`\label{analyses:prp:feature}` and subdiffusive Taylor expansion):
  `ProbabilityTheory.arw_integral_eq_sum`, `ProbabilityTheory.arw_variance_eq_sum`,
  `ProbabilityTheory.prp_feature_integral`, `ProbabilityTheory.prp_feature_variance`,
  `ProbabilityTheory.prp_feature`, `ProbabilityTheory.arw_integral_alpha_one`,
  `ProbabilityTheory.arw_variance_alpha_one`, `ProbabilityTheory.arw_variance_subdiffusive`,
  `ProbabilityTheory.arw_variance_taylor_two`.
- Section 3.2 (`\label{prp:pathuniq}`, `\label{cor:uniform}`):
  `ProbabilityTheory.arwSignSum_injective_of_rat`, `ProbabilityTheory.prp_pathuniq`,
  `ProbabilityTheory.arw_prob_eq_of_support`, `ProbabilityTheory.cor_uniform`,
  `ProbabilityTheory.ncard_arwSupport_of_rat`.
- Section 4 (golden-ratio counterexample to path uniqueness):
  `ProbabilityTheory.erratum_goldenRatio_collision_ne_at_two`,
  `ProbabilityTheory.goldenRatio_pathUniqueness_counterexample`.

-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Small-Time Distributions -/

section SmallTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}

/-- At time `t = 0`, the Antlion Random Walk is deterministically at `0`:
`P {ω | X 0 ω = x} = 1` if `x = 0` and `0` otherwise. -/
theorem arw_prob_zero (h : IsAntlionRandomWalk P X ξ α p) (x : ℝ) :
    P {ω | X 0 ω = x} = if x = 0 then 1 else 0 := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  by_cases hx : x = 0
  · subst hx
    have hset : {ω | X 0 ω = 0} = Set.univ := by
      ext ω
      simp [h.x_zero ω]
    simp [hset]
  · have hset : {ω | X 0 ω = x} = ∅ := by
      ext ω
      simp [h.x_zero ω, Ne.symm hx]
    simp [hx, hset]

/-- At time `t = 1`, `X 1 = ξ 1` has the `Ber(-1, 1, p)` point probabilities. -/
theorem arw_prob_one (h : IsAntlionRandomWalk P X ξ α p) (x : ℝ) :
    P {ω | X 1 ω = x} =
      if x = -1 then ENNReal.ofReal (p : ℝ)
      else if x = 1 then ENNReal.ofReal (1 - (p : ℝ))
      else 0 := by
  have hX1 : ∀ ω, X 1 ω = ξ (1 : ℕ+) ω := fun ω ↦ by
    rw [h.step_recurrence 0 ω, h.x_zero ω, mul_zero, zero_add]
    rfl
  have hset : {ω | X 1 ω = x} = {ω | ξ (1 : ℕ+) ω = x} := by
    ext ω
    simp [hX1 ω]
  rw [hset]
  by_cases hxneg : x = -1
  · subst hxneg
    simpa using h.step_prob_neg_one 1
  · by_cases hxpos : x = 1
    · subst hxpos
      simpa [hxneg] using h.step_prob_pos_one 1
    · simp only [hxneg, hxpos, ite_false]
      rw [(h.hasLaw_step 1).measure_eq (measurableSet_singleton x)]
      exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton x)
        (fun hmem ↦ hxneg hmem.symm) (fun hmem ↦ hxpos hmem.symm)

/-- For `0 < α < 1`, the four time-`2` arrival positions `-α - 1`, `-α + 1`, `α - 1`, `α + 1`
are pairwise distinct. -/
theorem arw_two_atoms_distinct {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ([-α - 1, -α + 1, α - 1, α + 1] : List ℝ).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith

private theorem arw_two_ae_eq_prefix (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 < α) (hα₁ : α < 1) {a b : ℝ} (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    P {ω | X 2 ω = α * a + b} =
      P {ω | ∀ s ∈ Finset.Icc 1 2, ξ s ω = (fun s ↦ if s = 1 then a else b) s} := by
  have hae :
      {ω | X 2 ω = α * a + b} =ᵐ[P]
        {ω | ∀ s ∈ Finset.Icc 1 2, ξ s ω = (fun s ↦ if s = 1 then a else b) s} := by
    filter_upwards [h.ae_step_mem 1, h.ae_step_mem 2] with ω hω1 hω2
    have hX2 : X 2 ω = α * ξ 1 ω + ξ 2 ω := by
      rw [h.step_recurrence 1 ω, h.step_recurrence 0 ω, h.x_zero ω, mul_zero, zero_add]
    have h1 : ξ 1 ω = -1 ∨ ξ 1 ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω1
    have h2 : ξ 2 ω = -1 ∨ ξ 2 ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω2
    constructor
    · intro hval s hs
      have hs12 : s = 1 ∨ s = 2 := by
        simp only [Finset.mem_Icc] at hs
        omega
      have hlin : α * ξ 1 ω + ξ 2 ω = α * a + b := hX2 ▸ hval
      have hpair : ξ 1 ω = a ∧ ξ 2 ω = b := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          rw [h1, h2, ha, hb] at hlin <;> exact ⟨by linarith, by linarith⟩
      rcases hs12 with rfl | rfl <;> simp [hpair.1, hpair.2]
    · intro hprefix
      have hs1 : ξ 1 ω = a := by simpa using hprefix 1 (by decide)
      have hs2 : ξ 2 ω = b := by simpa using hprefix 2 (by decide)
      rw [hX2, hs1, hs2]
  exact measure_congr hae

private theorem arw_prob_two_atom (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 < α) (hα₁ : α < 1) {a b : ℝ} (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    P {ω | X 2 ω = α * a + b} =
      (if a = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) *
        (if b = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) := by
  rw [arw_two_ae_eq_prefix h hα₀ hα₁ ha hb]
  rw [h.prob_steps_prefix_eq_of_mem 2 (η := fun s ↦ if s = 1 then a else b) fun s hs ↦ ?_]
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_pair (by decide)]
    simp
  · have hs12 : s = 1 ∨ s = 2 := by
      simp only [Finset.mem_Icc] at hs
      omega
    rcases hs12 with rfl | rfl <;> simpa

/-- At time `t = 2` with `0 < α < 1`, the Antlion Random Walk has four distinct atoms
`-α - 1`, `-α + 1`, `α - 1`, and `α + 1` with probabilities `p^2`, `p(1 - p)`, `p(1 - p)`, and
`(1 - p)^2`, and zero probability elsewhere. -/
theorem arw_prob_two_distinct (hα₀ : 0 < α) (hα₁ : α < 1)
    (h : IsAntlionRandomWalk P X ξ α p) (x : ℝ) :
    P {ω | X 2 ω = x} =
      if x = -α - 1 then ENNReal.ofReal ((p : ℝ) ^ 2)
      else if x = -α + 1 then ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)))
      else if x = α - 1 then ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)))
      else if x = α + 1 then ENNReal.ofReal ((1 - (p : ℝ)) ^ 2)
      else 0 := by
  have hp₀ : 0 ≤ (p : ℝ) := p.2.1
  have hp₁ : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  by_cases h1 : x = -α - 1
  · subst h1
    have heq : α * (-1) + (-1) = -α - 1 := by ring
    simp only [ite_true]
    rw [← heq, arw_prob_two_atom h hα₀ hα₁ (Or.inl rfl) (Or.inl rfl)]
    norm_num [sq, ENNReal.ofReal_mul hp₀]
  · by_cases h2 : x = -α + 1
    · subst h2
      have heq : α * (-1) + 1 = -α + 1 := by ring
      simp only [h1, ite_false, ite_true]
      rw [← heq, arw_prob_two_atom h hα₀ hα₁ (Or.inl rfl) (Or.inr rfl)]
      norm_num [ENNReal.ofReal_mul hp₀]
    · by_cases h3 : x = α - 1
      · subst h3
        have heq : α * 1 + (-1) = α - 1 := by ring
        simp only [h1, h2, ite_false, ite_true]
        rw [← heq, arw_prob_two_atom h hα₀ hα₁ (Or.inr rfl) (Or.inl rfl)]
        norm_num [mul_comm, ENNReal.ofReal_mul hp₀]
      · by_cases h4 : x = α + 1
        · subst h4
          have heq : α * 1 + 1 = α + 1 := by ring
          simp only [h1, h2, h3, ite_false, ite_true]
          rw [← heq, arw_prob_two_atom h hα₀ hα₁ (Or.inr rfl) (Or.inr rfl)]
          norm_num [sq, ENNReal.ofReal_mul hp₁]
        · simp only [h1, h2, h3, h4, ite_false]
          refine measure_mono_null (fun ω hω ↦ ?_)
            (ae_iff.mp ((h.ae_step_mem 1).and (h.ae_step_mem 2)))
          rintro ⟨hω1, hω2⟩
          have hX2 : X 2 ω = α * ξ 1 ω + ξ 2 ω := by
            rw [h.step_recurrence 1 ω, h.step_recurrence 0 ω, h.x_zero ω, mul_zero, zero_add]
          have hξ1 : ξ 1 ω = -1 ∨ ξ 1 ω = 1 := by
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω1
          have hξ2 : ξ 2 ω = -1 ∨ ξ 2 ω = 1 := by
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω2
          have hval : α * ξ 1 ω + ξ 2 ω = x := hX2 ▸ hω
          rcases hξ1 with ha | ha <;> rcases hξ2 with hb | hb <;> rw [ha, hb] at hval
          · exact h1 (by linarith)
          · exact h2 (by linarith)
          · exact h3 (by linarith)
          · exact h4 (by linarith)

/-- At `α = 0`, the two distinct length-`2` step paths `(1, 1)` and `(-1, 1)` collide at
position `1`. -/
theorem arw_alpha_zero_two_collision :
    arwPathSum 0 2 (fun _ ↦ 1) = 1 ∧
      arwPathSum 0 2 (fun s ↦ if s = 1 then -1 else 1) = 1 := by
  constructor <;>
  · rw [arwPathSum_succ, arwPathSum_succ, arwPathSum_zero]
    norm_num

/-- When `α = 0`, `X t` equals `ξ t` identically for every positive time `t ≥ 1`. -/
theorem arw_alpha_zero_eq_step (h : IsAntlionRandomWalk P X ξ 0 p) {t : ℕ} (ht : 0 < t)
    (ω : Ω) : X t ω = ξ t ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [h.step_recurrence m ω, zero_mul, zero_add]

/-- When `α = 0`, the positive-time positions `(X s)_{s ∈ ℕ+}` are mutually independent under
`P`. -/
theorem arw_alpha_zero_iIndepFun (h : IsAntlionRandomWalk P X ξ 0 p) :
    iIndepFun (fun s : ℕ+ ↦ X s) P := by
  have heq : (fun s : ℕ+ ↦ X s) = fun s : ℕ+ ↦ ξ s := by
    ext s ω
    exact arw_alpha_zero_eq_step h s.2 ω
  rw [heq]
  exact h.indep_steps

/-- When `α = 0`, the colliding pairs `{-α - 1, α - 1}` and `{-α + 1, α + 1}` merge at `-1` and
`1`, and the point probabilities sum to `p^2 + p(1 - p) = p` and `p(1 - p) + (1 - p)^2 = 1 - p`. -/
theorem arw_prob_two_alpha_zero (h : IsAntlionRandomWalk P X ξ 0 p) (x : ℝ) :
    P {ω | X 2 ω = x} =
      if x = -1 then ENNReal.ofReal ((p : ℝ) ^ 2 + (p : ℝ) * (1 - (p : ℝ)))
      else if x = 1 then ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) ^ 2)
      else 0 := by
  have h1 : (p : ℝ) ^ 2 + (p : ℝ) * (1 - (p : ℝ)) = (p : ℝ) := by ring
  have h2 : (p : ℝ) * (1 - (p : ℝ)) + (1 - (p : ℝ)) ^ 2 = 1 - (p : ℝ) := by ring
  rw [h1, h2]
  have hX2 : ∀ ω, X 2 ω = ξ (2 : ℕ+) ω := fun ω ↦ arw_alpha_zero_eq_step h (by decide) ω
  have hset : {ω | X 2 ω = x} = {ω | ξ (2 : ℕ+) ω = x} := by
    ext ω
    simp [hX2 ω]
  rw [hset]
  by_cases hxneg : x = -1
  · subst hxneg
    simpa using h.step_prob_neg_one 2
  · by_cases hxpos : x = 1
    · subst hxpos
      simpa [hxneg] using h.step_prob_pos_one 2
    · simp only [hxneg, hxpos, ite_false]
      rw [(h.hasLaw_step 2).measure_eq (measurableSet_singleton x)]
      exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton x)
        (fun hmem ↦ hxneg hmem.symm) (fun hmem ↦ hxpos hmem.symm)

end SmallTime

/-! ### 2. Expectation and Variance (Section 3.1) -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}

/-- Each step increment `ξ s` (`s : ℕ+`) is square-integrable (`MemLp (ξ s) 2 P`). -/
theorem arw_step_memLp (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) : MemLp (ξ s) 2 P := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine MemLp.of_bound (h.aemeasurable_step s).aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_step_mem s] with ω hω
  have hs : ξ s ω = -1 ∨ ξ s ω = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
  rcases hs with h1 | h1 <;> simp [h1]

/-- Expectation of a single step increment: `P[ξ s] = 1 - 2 * p`. -/
theorem arw_step_integral (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    P[ξ s] = 1 - 2 * (p : ℝ) := by
  rw [(h.hasLaw_step s).integral_eq, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-- Variance of a single step increment: `Var[ξ s; P] = 4 * p * (1 - p)`. -/
theorem arw_step_variance (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    Var[ξ s; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [(h.hasLaw_step s).variance_eq, variance_eq_integral aemeasurable_id,
    integral_bernoulliMeasure, integral_bernoulliMeasure]
  simp only [id_eq, smul_eq_mul]
  ring

/-- The Antlion Random Walk position `X t` is square-integrable for every `t : ℕ`. -/
theorem arw_memLp_two (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) : MemLp (X t) 2 P := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  induction t with
  | zero =>
    have h0 : X 0 = fun _ ↦ 0 := funext h.x_zero
    rw [h0]
    exact memLp_const 0
  | succ t ih =>
    have hrec : X (t + 1) = fun ω ↦ α * X t ω + ξ (t + 1) ω := funext (h.step_recurrence t)
    rw [hrec]
    exact (ih.const_mul α).add (arw_step_memLp h ⟨t + 1, Nat.succ_pos t⟩)

/-- The Antlion Random Walk position `X t` is integrable for every `t : ℕ`. -/
theorem arw_integrable (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) : Integrable (X t) P := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact (arw_memLp_two h t).integrable one_le_two

/-- Explicit finite-sum formula for the expectation `P[X t]` for arbitrary `α : ℝ`. -/
theorem arw_integral_eq_sum (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    P[X t] = (1 - 2 * (p : ℝ)) * ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  induction t with
  | zero =>
    have h0 : X 0 = fun _ ↦ 0 := funext h.x_zero
    simp [h0]
  | succ t ih =>
    have hrec : X (t + 1) = fun ω ↦ α * X t ω + ξ (t + 1) ω := funext (h.step_recurrence t)
    have hint1 : Integrable (fun ω ↦ α * X t ω) P := (arw_integrable h t).const_mul α
    have hint2 : Integrable (fun ω ↦ ξ (t + 1) ω) P :=
      (arw_step_memLp h ⟨t + 1, Nat.succ_pos t⟩).integrable one_le_two
    have hsum :
        ∑ s ∈ Finset.Icc 1 (t + 1), α ^ (t + 1 - s) =
          α * ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) + 1 := by
      have hsucc := arwPathSum_succ α t (fun _ ↦ 1)
      simp only [arwPathSum_def, mul_one] at hsucc
      exact hsucc
    have hstep : P[ξ (t + 1)] = 1 - 2 * (p : ℝ) :=
      arw_step_integral h ⟨t + 1, Nat.succ_pos t⟩
    rw [hrec, integral_add hint1 hint2, integral_const_mul, ih, hstep, hsum]
    ring

/-- Explicit finite-sum formula for the variance `Var[X t; P]` for arbitrary `α : ℝ`, derived
from `TauCeti.Probability.variance_weighted_coordinate_sum`. -/
theorem arw_variance_eq_sum (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    Var[X t; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) * ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) := by
  let a : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ := fun s ↦ α ^ (t - s.1)
  let Y : {s : ℕ // s ∈ Finset.Icc 1 t} → Ω → ℝ := fun s ω ↦ ξ s.1 ω
  have hX : X t = fun ω ↦ ∑ s : {s : ℕ // s ∈ Finset.Icc 1 t}, a s * Y s ω := by
    ext ω
    rw [h.eq_arwPathSum t ω, arwPathSum_def, ← Finset.sum_coe_sort (Finset.Icc 1 t)]
  have hY_mem : ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, MemLp (Y s) 2 P := fun s ↦
    arw_step_memLp h ⟨s.1, (Finset.mem_Icc.mp s.2).1⟩
  have hindep : Pairwise fun s₁ s₂ : {s : ℕ // s ∈ Finset.Icc 1 t} ↦ IndepFun (Y s₁) (Y s₂) P := by
    intro s₁ s₂ hne
    have hne_pnat : (⟨s₁.1, (Finset.mem_Icc.mp s₁.2).1⟩ : ℕ+) ≠
        ⟨s₂.1, (Finset.mem_Icc.mp s₂.2).1⟩ := fun heq ↦
      hne (Subtype.ext (congrArg PNat.val heq))
    exact h.indep_steps.indepFun hne_pnat
  rw [hX, TauCeti.Probability.variance_weighted_coordinate_sum a hY_mem hindep]
  calc
    ∑ s : {s : ℕ // s ∈ Finset.Icc 1 t}, a s ^ 2 * Var[Y s; P]
        = ∑ s : {s : ℕ // s ∈ Finset.Icc 1 t},
            α ^ (2 * (t - s.1)) * (4 * (p : ℝ) * (1 - (p : ℝ))) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hpow : a s ^ 2 = α ^ (2 * (t - s.1)) := by
            dsimp [a]
            rw [← pow_mul, mul_comm]
          have hvar : Var[Y s; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) := by
            simpa [Y] using arw_step_variance h ⟨s.1, (Finset.mem_Icc.mp s.2).1⟩
          rw [hpow, hvar]
    _ = 4 * (p : ℝ) * (1 - (p : ℝ)) * ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) := by
          rw [Finset.sum_coe_sort (Finset.Icc 1 t)
            (fun s ↦ α ^ (2 * (t - s)) * (4 * (p : ℝ) * (1 - (p : ℝ)))), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Closed-form expectation `P[X t] = (1 - 2 * p) * (1 - α ^ t) / (1 - α)` for `α ≠ 1`. -/
theorem prp_feature_integral (hα : α ≠ 1) (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    P[X t] = (1 - 2 * (p : ℝ)) * (1 - α ^ t) / (1 - α) := by
  rw [arw_integral_eq_sum h t]
  have hsum : ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) = (1 - α ^ t) / (1 - α) := by
    simpa [arwPathSum_def] using arwPathSum_const_one hα t
  rw [hsum, mul_div_assoc]

/-- Closed-form variance `Var[X t; P] = 4 * p * (1 - p) * (1 - α ^ (2 * t)) / (1 - α ^ 2)` for
`α ^ 2 ≠ 1`. -/
theorem prp_feature_variance (hα : α ^ 2 ≠ 1) (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    Var[X t; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) * (1 - α ^ (2 * t)) / (1 - α ^ 2) := by
  rw [arw_variance_eq_sum h t]
  have hsum : ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) = (1 - α ^ (2 * t)) / (1 - α ^ 2) := by
    have hpow : ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) = arwPathSum (α ^ 2) t (fun _ ↦ 1) := by
      rw [arwPathSum_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pow_mul, mul_one]
    rw [hpow, arwPathSum_const_one hα t, ← pow_mul]
  rw [hsum, mul_div_assoc]

/-- For `0 ≤ α < 1` and all `t : ℕ`, paired closed-form expectation and variance formulas for the
Antlion Random Walk. -/
theorem prp_feature (hα₀ : 0 ≤ α) (hα₁ : α < 1) (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    P[X t] = (1 - 2 * (p : ℝ)) * (1 - α ^ t) / (1 - α) ∧
      Var[X t; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) * (1 - α ^ (2 * t)) / (1 - α ^ 2) := by
  have hsq_lt : α ^ 2 < 1 := by nlinarith
  exact ⟨prp_feature_integral hα₁.ne h t, prp_feature_variance hsq_lt.ne h t⟩

/-- For the simple random walk case `α = 1`, `P[X t] = (1 - 2 * p) * t`. -/
theorem arw_integral_alpha_one (h : IsAntlionRandomWalk P X ξ 1 p) (t : ℕ) :
    P[X t] = (1 - 2 * (p : ℝ)) * t := by
  rw [arw_integral_eq_sum h t]
  simp [Nat.card_Icc]

/-- For the simple random walk case `α = 1`, `Var[X t; P] = 4 * p * (1 - p) * t`. -/
theorem arw_variance_alpha_one (h : IsAntlionRandomWalk P X ξ 1 p) (t : ℕ) :
    Var[X t; P] = 4 * (p : ℝ) * (1 - (p : ℝ)) * t := by
  rw [arw_variance_eq_sum h t]
  simp [Nat.card_Icc]

/-- Subdiffusion for `0 ≤ α < 1` and `0 < p < 1`: for all `t ≥ 2`, the Antlion Random Walk
variance is strictly smaller than the simple random walk variance `4 * p * (1 - p) * t`. -/
theorem arw_variance_subdiffusive (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {t : ℕ} (ht : 2 ≤ t) :
    Var[X t; P] < 4 * (p : ℝ) * (1 - (p : ℝ)) * t := by
  rw [arw_variance_eq_sum h t]
  have hcoef : 0 < 4 * (p : ℝ) * (1 - (p : ℝ)) := by nlinarith
  have hsum_lt : ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) < t := by
    have hconst : (t : ℝ) = ∑ _s ∈ Finset.Icc 1 t, (1 : ℝ) := by simp [Nat.card_Icc]
    rw [hconst]
    refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · exact pow_le_one₀ hα₀ hα₁.le
    · refine pow_lt_one₀ hα₀ hα₁ (by omega)
  exact mul_lt_mul_of_pos_left hsum_lt hcoef

/-- Near `α = 1`, the Antlion Random Walk variance satisfies the second-order expansion
`Var[X t; P] = 4 * p * (1 - p) * (t - (1 / 2) * t * (t - 1) * (1 - α ^ 2)) + R`, with remainder
`0 ≤ R ≤ 4 * p * (1 - p) * (t * (t - 1) * (t - 2) / 6) * (1 - α ^ 2) ^ 2` for `|α| ≤ 1`. -/
theorem arw_variance_taylor_two (h : IsAntlionRandomWalk P X ξ α p)
    (hα : |α| ≤ 1) (t : ℕ) :
    let rem : ℝ :=
      Var[X t; P] -
        4 * (p : ℝ) * (1 - (p : ℝ)) *
          ((t : ℝ) - (1 / 2 : ℝ) * (t : ℝ) * ((t : ℝ) - 1) * (1 - α ^ 2))
    0 ≤ rem ∧
      rem ≤ 4 * (p : ℝ) * (1 - (p : ℝ)) *
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by
  have hsq_nonneg : 0 ≤ α ^ 2 := sq_nonneg α
  have hsq_le_one : α ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg α]
  have hrem_aux :
      ∀ n : ℕ,
        let r : ℝ :=
          (∑ s ∈ Finset.Icc 1 n, α ^ (2 * (n - s))) -
            ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (1 - α ^ 2))
        0 ≤ r ∧ r ≤ ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hsum_succ :
          ∑ s ∈ Finset.Icc 1 (n + 1), α ^ (2 * (n + 1 - s)) =
            α ^ 2 * ∑ s ∈ Finset.Icc 1 n, α ^ (2 * (n - s)) + 1 := by
        have hp1 : ∀ m, ∑ s ∈ Finset.Icc 1 m, α ^ (2 * (m - s)) =
            arwPathSum (α ^ 2) m (fun _ ↦ 1) := fun m ↦ by
          rw [arwPathSum_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← pow_mul, mul_one]
        rw [hp1 (n + 1), hp1 n, arwPathSum_succ]
      have hid :
          (∑ s ∈ Finset.Icc 1 (n + 1), α ^ (2 * (n + 1 - s))) -
              (((n + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) *
                (((n + 1 : ℕ) : ℝ) - 1) * (1 - α ^ 2)) =
            α ^ 2 *
                ((∑ s ∈ Finset.Icc 1 n, α ^ (2 * (n - s))) -
                  ((n : ℝ) - (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * (1 - α ^ 2))) +
              ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * (1 - α ^ 2) ^ 2 := by
        rw [hsum_succ]
        push_cast
        ring
      have hcoef_nonneg : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
        cases n with
        | zero => norm_num
        | succ k =>
          have h1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) - 1) := by push_cast; linarith
          positivity
      have hid_bnd :
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 +
              ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * (1 - α ^ 2) ^ 2 =
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
              (((n + 1 : ℕ) : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by
        push_cast
        ring
      rw [hid]
      constructor
      · positivity
      · calc
          α ^ 2 * _ + ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * (1 - α ^ 2) ^ 2
              ≤ 1 * (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2) +
                  ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) * (1 - α ^ 2) ^ 2 := by
                refine add_le_add ?_ le_rfl
                have hfac_nonneg :
                    0 ≤ ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by
                  cases n with
                  | zero => norm_num
                  | succ k =>
                    cases k with
                    | zero => norm_num
                    | succ j =>
                      push_cast
                      exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
                        (by linarith)) (by linarith)) (by norm_num)) (sq_nonneg _)
                exact (mul_le_mul_of_nonneg_left ih1 hsq_nonneg).trans
                  (mul_le_mul_of_nonneg_right hsq_le_one hfac_nonneg)
          _ = (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
                (((n + 1 : ℕ) : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by
                simpa only [one_mul] using hid_bnd
  obtain ⟨hr0, hr1⟩ := hrem_aux t
  have hcoef_nonneg : 0 ≤ 4 * (p : ℝ) * (1 - (p : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) p.2.1) (unitInterval.one_sub_nonneg p)
  dsimp only
  rw [arw_variance_eq_sum h t, ← mul_sub]
  refine ⟨mul_nonneg hcoef_nonneg hr0, ?_⟩
  calc
    4 * (p : ℝ) * (1 - (p : ℝ)) * _
        ≤ 4 * (p : ℝ) * (1 - (p : ℝ)) *
            (((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hr1 hcoef_nonneg
    _ = 4 * (p : ℝ) * (1 - (p : ℝ)) *
          ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2) / 6) * (1 - α ^ 2) ^ 2 := by ring

end Moments

/-! ### 3. Path Uniqueness and Uniform Support Distribution (Section 3.2) -/

section PathUniqueness

private theorem fin_weighted_sign_eq_zero_of_dvd_den {m n : ℤ} (hn2 : 2 ≤ n)
    (hcop : Int.gcd m n = 1) :
    ∀ (t : ℕ) (c : Fin t → ℤ), (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      (∑ i : Fin t, m ^ (t - 1 - i.1) * n ^ i.1 * c i = 0) → ∀ i, c i = 0 := by
  intro t
  induction t with
  | zero =>
    intro c _ _ i
    exact Fin.elim0 i
  | succ t ih =>
    intro c hc hsum
    have hsplit : m ^ t * c 0 + n * ∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.succ = 0 := by
      rw [Fin.sum_univ_succ] at hsum
      have htail :
          ∑ j : Fin t, m ^ (t - (j.1 + 1)) * n ^ (j.1 + 1) * c j.succ =
            n * ∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.succ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : t - (j.1 + 1) = t - 1 - j.1 := by omega
        rw [hidx, pow_succ']
        ring
      simpa [htail] using hsum
    have hdvd_mul : n ∣ m ^ t * c 0 :=
      ⟨-(∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.succ), by linarith⟩
    have hcop_pow : Int.gcd n (m ^ t) = 1 := by
      rw [Int.gcd_comm, Int.gcd_def, Int.natAbs_pow]
      exact Nat.Coprime.pow_left t (by simpa [Int.gcd_def] using hcop)
    have hdvd : n ∣ c 0 := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd_mul hcop_pow
    have hc0 : c 0 = 0 := by
      rcases hc 0 with h0 | h0 | h0
      · exfalso
        have h1 : n ∣ (1 : ℤ) := by simpa [h0] using Int.dvd_neg.mpr hdvd
        have hle : n ≤ 1 := Int.le_of_dvd (by decide) h1
        omega
      · exact h0
      · exfalso
        have h1 : n ∣ (1 : ℤ) := h0 ▸ hdvd
        have hle : n ≤ 1 := Int.le_of_dvd (by decide) h1
        omega
    have hn0 : n ≠ 0 := by omega
    have htail_zero : ∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.succ = 0 := by
      rw [hc0, mul_zero, zero_add] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left hn0
    have htail_c := ih (fun j ↦ c j.succ) (fun j ↦ hc j.succ) htail_zero
    intro i
    refine Fin.cases hc0 htail_c i

private theorem fin_weighted_sign_eq_zero_of_dvd_num {m n : ℤ}
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hm_neg1 : m ≠ -1) (hcop : Int.gcd m n = 1) :
    ∀ (t : ℕ) (c : Fin t → ℤ), (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      (∑ i : Fin t, m ^ (t - 1 - i.1) * n ^ i.1 * c i = 0) → ∀ i, c i = 0 := by
  intro t
  induction t with
  | zero =>
    intro c _ _ i
    exact Fin.elim0 i
  | succ t ih =>
    intro c hc hsum
    have hsplit : m * (∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.castSucc) +
        n ^ t * c (Fin.last t) = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum
      have hhead :
          ∑ j : Fin t, m ^ (t - j.1) * n ^ j.1 * c j.castSucc =
            m * ∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.castSucc := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : t - j.1 = (t - 1 - j.1) + 1 := by omega
        rw [hidx, pow_succ']
        ring
      simpa [hhead] using hsum
    have hdvd_mul : m ∣ n ^ t * c (Fin.last t) :=
      ⟨-(∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.castSucc), by linarith⟩
    have hcop_pow : Int.gcd m (n ^ t) = 1 := by
      rw [Int.gcd_def, Int.natAbs_pow]
      exact Nat.Coprime.pow_right t (by simpa [Int.gcd_def] using hcop)
    have hdvd : m ∣ c (Fin.last t) := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd_mul hcop_pow
    have hclast : c (Fin.last t) = 0 := by
      rcases hc (Fin.last t) with h0 | h0 | h0
      · exfalso
        have h1 : m ∣ (1 : ℤ) := by simpa [h0] using Int.dvd_neg.mpr hdvd
        have hnat : m.natAbs = 1 := Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr h1)
        rcases Int.natAbs_eq_iff.mp hnat with rfl | rfl <;> contradiction
      · exact h0
      · exfalso
        have h1 : m ∣ (1 : ℤ) := h0 ▸ hdvd
        have hnat : m.natAbs = 1 := Nat.dvd_one.mp (by simpa using Int.natAbs_dvd_natAbs.mpr h1)
        rcases Int.natAbs_eq_iff.mp hnat with rfl | rfl <;> contradiction
    have hhead_zero : ∑ j : Fin t, m ^ (t - 1 - j.1) * n ^ j.1 * c j.castSucc = 0 := by
      rw [hclast, mul_zero, add_zero] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left hm0
    have hhead_c := ih (fun j ↦ c j.castSucc) (fun j ↦ hc j.castSucc) hhead_zero
    intro i
    refine Fin.lastCases hclast hhead_c i

/-- Injectivity of `ProbabilityTheory.arwSignSum (α : ℝ) t` on `{-1, 1}`-valued sign vectors for
every rational `α ∉ {0, 1, -1}`. -/
theorem arwSignSum_injective_of_rat {α : ℚ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαm1 : α ≠ -1)
    (t : ℕ) {η₁ η₂ : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ}
    (hη₁ : ∀ s, η₁ s = -1 ∨ η₁ s = 1) (hη₂ : ∀ s, η₂ s = -1 ∨ η₂ s = 1)
    (heq : arwSignSum (α : ℝ) t η₁ = arwSignSum (α : ℝ) t η₂) :
    η₁ = η₂ := by
  cases t with
  | zero =>
    ext s
    exact False.elim (by simpa using s.2)
  | succ t =>
    set m : ℤ := α.num
    set n : ℤ := (α.den : ℤ)
    let d : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)} → ℤ := fun s ↦
      if η₁ s = η₂ s then 0 else if η₁ s = 1 then 1 else -1
    have hd_mem : ∀ s, d s = -1 ∨ d s = 0 ∨ d s = 1 := fun s ↦ by
      dsimp [d]
      split_ifs <;> simp
    have hd_diff : ∀ s, η₁ s - η₂ s = 2 * (d s : ℝ) := fun s ↦ by
      dsimp [d]
      rcases hη₁ s with h1 | h1 <;> rcases hη₂ s with h2 | h2 <;>
        simp only [h1, h2, ite_true] <;> norm_num
    have hden_pos : 0 < α.den := α.pos
    have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hden_pos.ne')
    have hrat_cast : (α : ℝ) = (m : ℝ) / (n : ℝ) := by
      rw [Rat.cast_def]
      rfl
    have hsum_real :
        (2 : ℝ) * ∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
            (m : ℝ) ^ (t + 1 - s.1) * (n : ℝ) ^ (s.1 - 1) * (d s : ℝ) = 0 := by
      have hsub : arwSignSum (α : ℝ) (t + 1) η₁ - arwSignSum (α : ℝ) (t + 1) η₂ = 0 :=
        sub_eq_zero.mpr heq
      rw [arwSignSum_def, arwSignSum_def, ← Finset.sum_sub_distrib] at hsub
      have hmul := congrArg (· * (n : ℝ) ^ t) hsub
      rw [zero_mul, Finset.sum_mul] at hmul
      have hterm :
          ∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
              ((α : ℝ) ^ (t + 1 - s.1) * η₁ s - (α : ℝ) ^ (t + 1 - s.1) * η₂ s) * (n : ℝ) ^ t =
            (2 : ℝ) * ∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
              (m : ℝ) ^ (t + 1 - s.1) * (n : ℝ) ^ (s.1 - 1) * (d s : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs_mem := Finset.mem_Icc.mp s.2
        have hexp : (t + 1 - s.1) + (s.1 - 1) = t := by omega
        rw [← mul_sub, hd_diff s, hrat_cast, div_pow]
        have hn_pow : (n : ℝ) ^ t = (n : ℝ) ^ (t + 1 - s.1) * (n : ℝ) ^ (s.1 - 1) := by
          rw [← pow_add, hexp]
        have hpow_ne : (n : ℝ) ^ (t + 1 - s.1) ≠ 0 := pow_ne_zero _ hn_ne
        rw [hn_pow]
        field_simp [hpow_ne]
      exact hterm.symm.trans hmul
    have hsum_int :
        ∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
            m ^ (t + 1 - s.1) * n ^ (s.1 - 1) * d s = 0 := by
      have hsum_cast :
          ((∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
              m ^ (t + 1 - s.1) * n ^ (s.1 - 1) * d s : ℤ) : ℝ) = 0 := by
        push_cast
        exact (mul_eq_zero.mp hsum_real).resolve_left (by norm_num)
      exact Int.cast_eq_zero.mp hsum_cast
    let c : Fin (t + 1) → ℤ := fun i ↦
      d ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.isLt⟩⟩
    have hsum_fin : ∑ i : Fin (t + 1), m ^ (t + 1 - 1 - i.1) * n ^ i.1 * c i = 0 := by
      have hbij :
          ∑ i : Fin (t + 1), m ^ (t + 1 - 1 - i.1) * n ^ i.1 * c i =
            ∑ s : {s : ℕ // s ∈ Finset.Icc 1 (t + 1)},
              m ^ (t + 1 - s.1) * n ^ (s.1 - 1) * d s := by
        refine Finset.sum_bij
          (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.isLt⟩⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i j _ _ hij ↦ Fin.ext (by
            have hval := congrArg Subtype.val hij
            dsimp only at hval
            omega))
          (fun s _ ↦ ⟨⟨s.1 - 1, by
            have hs := Finset.mem_Icc.mp s.2
            omega⟩, Finset.mem_univ _, Subtype.ext (by
            have hs := Finset.mem_Icc.mp s.2
            dsimp only
            omega)⟩)
          fun i _ ↦ ?_
        have h1 : t + 1 - 1 - i.1 = t + 1 - (i.1 + 1) := by omega
        dsimp only [c]
        rw [h1]
        rfl
      rw [hbij]
      exact hsum_int
    have hcop : Int.gcd m n = 1 := by
      rw [Int.gcd_def]
      simpa [m, n, Int.natAbs_natCast] using α.reduced
    have hc_zero : ∀ i : Fin (t + 1), c i = 0 := by
      by_cases hden : 2 ≤ α.den
      · have hn2 : 2 ≤ n := by
          dsimp [n]
          exact_mod_cast hden
        exact fin_weighted_sign_eq_zero_of_dvd_den hn2 hcop (t + 1) c
          (fun i ↦ hd_mem _) hsum_fin
      · have hden1 : α.den = 1 := by omega
        have hrat_num : α = (m : ℚ) := by
          have hdef := α.num_divInt_den
          rw [hden1] at hdef
          simpa [m] using hdef.symm
        have hm0 : m ≠ 0 := fun hm ↦ hα₀ (by simpa [hm] using hrat_num)
        have hm1 : m ≠ 1 := fun hm ↦ hα₁ (by simpa [hm] using hrat_num)
        have hm_neg1 : m ≠ -1 := fun hm ↦ hαm1 (by simpa [hm] using hrat_num)
        exact fin_weighted_sign_eq_zero_of_dvd_num hm0 hm1 hm_neg1 hcop (t + 1) c
          (fun i ↦ hd_mem _) hsum_fin
    ext s
    have hs := Finset.mem_Icc.mp s.2
    let i : Fin (t + 1) := ⟨s.1 - 1, by omega⟩
    have hi_sub : (⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.isLt⟩⟩ :
        {s : ℕ // s ∈ Finset.Icc 1 (t + 1)}) = s := Subtype.ext (by dsimp [i]; omega)
    have hds : d s = 0 := by
      simpa [c, hi_sub] using hc_zero i
    dsimp [d] at hds
    by_contra hne
    simp only [hne, ite_false] at hds
    rcases hη₁ s with h1 | h1 <;> norm_num [h1] at hds

/-- Almost sure step-uniqueness along a reachable arrival position `x` for rational `α ∈ (0, 1)`. -/
theorem prp_pathuniq_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) p) {t : ℕ} {x : ℝ}
    {η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ}
    (hη : ∀ s, η s = -1 ∨ η s = 1) (hsum : arwSignSum (α : ℝ) t η = x) :
    ∀ᵐ ω ∂P, X t ω = x → ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s := by
  filter_upwards [h.ae_forall_steps_mem] with ω hω hX
  have hsum_ω : arwSignSum (α : ℝ) t (fun s ↦ ξ s.1 ω) = arwSignSum (α : ℝ) t η := by
    rw [← arwPathSum_eq_arwSignSum (α := (α : ℝ)) t (fun s ↦ ξ s ω), ← h.eq_arwPathSum t ω,
      hX, hsum]
  have hmem_ω : ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = -1 ∨ ξ s.1 ω = 1 := fun s ↦ by
    have hs := hω ⟨s.1, (Finset.mem_Icc.mp s.2).1⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
  have heq := arwSignSum_injective_of_rat hα₀.ne' hα₁.ne (by linarith) t hmem_ω hη hsum_ω
  exact fun s ↦ congrFun heq s

/-- Unique-existence of the `{-1, 1}`-valued sign vector reaching a positive-probability arrival
position `x` at time `t` for rational `α ∈ (0, 1)`. -/
theorem prp_pathuniq_existsUnique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) p) {t : ℕ} {x : ℝ}
    (hx : 0 < P {ω | X t ω = x}) :
    ∃! η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
      (∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum (α : ℝ) t η = x := by
  have hx_supp : x ∈ arwSupport (α : ℝ) t := by
    by_contra hnot
    have hzero : P {ω | X t ω = x} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (h.ae_walk_mem_arwSupport t))
      exact fun hmem ↦ hnot (hω ▸ hmem)
    exact hx.ne' hzero
  obtain ⟨η, hη, hsum⟩ := mem_arwSupport_iff.mp hx_supp
  refine ⟨η, ⟨hη, hsum⟩, fun η' ⟨hη', hsum'⟩ ↦ ?_⟩
  exact arwSignSum_injective_of_rat hα₀.ne' hα₁.ne (by linarith) t hη' hη (hsum'.trans hsum.symm)

/-- Path uniqueness for rational `α ∈ (0, 1)`: for any position `x` with `P {ω | X t ω = x} > 0`,
there exists a unique `{-1, 1}`-valued sign vector `η` on `Finset.Icc 1 t` summing to `x`, and
almost surely every path reaching `x` at time `t` agrees with `η` on `Finset.Icc 1 t`. -/
theorem prp_pathuniq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) p) {t : ℕ} {x : ℝ}
    (hx : 0 < P {ω | X t ω = x}) :
    ∃ η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
      ((∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum (α : ℝ) t η = x) ∧
        (∀ η', (∀ s, η' s = -1 ∨ η' s = 1) ∧ arwSignSum (α : ℝ) t η' = x → η' = η) ∧
        (∀ᵐ ω ∂P, X t ω = x → ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s) := by
  obtain ⟨η, ⟨hη, hsum⟩, huniq⟩ := prp_pathuniq_existsUnique hα₀ hα₁ h hx
  exact ⟨η, ⟨hη, hsum⟩, huniq, prp_pathuniq_ae hα₀ hα₁ h hη hsum⟩

/-- Exact probability of arriving at `arwSignSum (α : ℝ) t η` at time `t` for rational
`α ∈ (0, 1)` and any `{-1, 1}`-valued sign vector `η`. -/
theorem arw_prob_eq_of_arwSignSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) p) (t : ℕ)
    {η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ} (hη : ∀ s, η s = -1 ∨ η s = 1) :
    P {ω | X t ω = arwSignSum (α : ℝ) t η} =
      ∏ s : {s : ℕ // s ∈ Finset.Icc 1 t},
        if η s = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
  have hae :
      {ω | X t ω = arwSignSum (α : ℝ) t η} =ᵐ[P]
        {ω | ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s} := by
    filter_upwards [h.ae_forall_steps_mem,
        prp_pathuniq_ae hα₀ hα₁ h hη rfl] with ω hω hpath
    constructor
    · exact hpath
    · intro hsteps
      rw [h.eq_arwPathSum t ω, arwPathSum_eq_arwSignSum]
      congr 1
      ext s
      exact hsteps s
  rw [measure_congr hae, h.prob_steps_prefix_subtype_eq]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rcases hη s with hneg | hpos
  · rw [hneg]
    simp only [↓reduceIte]
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton (-1)) rfl (by norm_num)]
    rw [ENNReal.ofReal_eq_coe_nnreal p.2.1]
    rfl
  · rw [hpos]
    simp only [show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 1) (by norm_num) rfl]
    rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.one_sub_nonneg p)]
    rfl

/-- Support-dichotomy probability formula for rational `α ∈ (0, 1)`: inside `arwSupport (α : ℝ) t`,
`P {ω | X t ω = x}` equals the product probability of the unique sign path summing to `x`, and
outside `arwSupport (α : ℝ) t`, `P {ω | X t ω = x} = 0`. -/
theorem arw_prob_eq_of_support {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1) {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) p) (t : ℕ) (x : ℝ) :
    (x ∈ arwSupport (α : ℝ) t →
      ∃ η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
        (∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum (α : ℝ) t η = x ∧
          P {ω | X t ω = x} =
            ∏ s : {s : ℕ // s ∈ Finset.Icc 1 t},
              if η s = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) ∧
      (x ∉ arwSupport (α : ℝ) t → P {ω | X t ω = x} = 0) := by
  constructor
  · intro hx
    obtain ⟨η, hη, rfl⟩ := mem_arwSupport_iff.mp hx
    exact ⟨η, hη, rfl, arw_prob_eq_of_arwSignSum hα₀ hα₁ h t hη⟩
  · intro hnot
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (h.ae_walk_mem_arwSupport t))
    exact fun hmem ↦ hnot (hω ▸ hmem)

/-- For a symmetric Antlion Random Walk (`p = 1 / 2`) with rational `α ∈ (0, 1)`, `X t` is
uniformly distributed on `arwSupport (α : ℝ) t` with point mass `(2⁻¹ : ℝ≥0∞) ^ t` at each support
point and `0` outside. -/
theorem cor_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) ⟨1 / 2, by constructor <;> norm_num⟩)
    (t : ℕ) (x : ℝ) :
    P {ω | X t ω = x} =
      @ite _ (x ∈ arwSupport (α : ℝ) t) (Classical.propDecidable _) ((2⁻¹ : ℝ≥0∞) ^ t) 0 := by
  obtain ⟨hin, hout⟩ := arw_prob_eq_of_support hα₀ hα₁ h t x
  by_cases hx : x ∈ arwSupport (α : ℝ) t
  · simp only [hx, ite_true]
    obtain ⟨η, _, _, hprob⟩ := hin hx
    rw [hprob]
    have hfactor :
        ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t},
          (if η s = -1 then ENNReal.ofReal ((⟨1 / 2, by constructor <;> norm_num⟩ :
              unitInterval) : ℝ)
            else ENNReal.ofReal (1 - ((⟨1 / 2, by constructor <;> norm_num⟩ :
              unitInterval) : ℝ))) = (2⁻¹ : ℝ≥0∞) := by
      intro s
      have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      have hsub : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
      simp only [one_div]
      split_ifs <;> simp [hsub, hhalf]
    rw [Finset.prod_congr rfl fun s _ ↦ hfactor s, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Nat.card_Icc]
    simp
  · simp only [hx, ite_false]
    exact hout hx

/-- Real-valued probability form of the uniform support law for `p = 1 / 2` and rational
`α ∈ (0, 1)`: `P.real {X t = x}` equals `(2⁻¹ : ℝ) ^ t` on `arwSupport (α : ℝ) t` and `0`
elsewhere. -/
theorem cor_uniform_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℚ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (h : IsAntlionRandomWalk P X ξ (α : ℝ) ⟨1 / 2, by constructor <;> norm_num⟩)
    (t : ℕ) (x : ℝ) :
    P.real {ω | X t ω = x} =
      @ite _ (x ∈ arwSupport (α : ℝ) t) (Classical.propDecidable _) ((2⁻¹ : ℝ) ^ t) 0 := by
  rw [measureReal_def, cor_uniform hα₀ hα₁ h t x]
  by_cases hx : x ∈ arwSupport (α : ℝ) t
  · simp [hx]
  · simp [hx]

/-- Exact cardinality `(arwSupport (α : ℝ) t).ncard = 2 ^ t` for every rational
`α ∉ {0, 1, -1}`. -/
theorem ncard_arwSupport_of_rat {α : ℚ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hαm1 : α ≠ -1) (t : ℕ) :
    (arwSupport (α : ℝ) t).ncard = 2 ^ t := by
  let f : ({s : ℕ // s ∈ Finset.Icc 1 t} → Bool) → ℝ :=
    fun b ↦ arwSignSum (α : ℝ) t (fun s ↦ if b s then 1 else -1)
  have hrange : arwSupport (α : ℝ) t = Set.range f := by
    ext x
    rw [mem_arwSupport_iff, Set.mem_range]
    constructor
    · rintro ⟨η, hη, rfl⟩
      refine ⟨fun s ↦ decide (η s = 1), ?_⟩
      dsimp [f]
      congr 1
      ext s
      rcases hη s with h | h
      · norm_num [h]
      · simp [h]
    · rintro ⟨b, rfl⟩
      refine ⟨fun s ↦ if b s then 1 else -1, fun s ↦ ?_, rfl⟩
      cases h : b s
      · exact Or.inl (by simp [h])
      · exact Or.inr (by simp [h])
  have hinj : Function.Injective f := by
    intro b₁ b₂ hfab
    have heq := arwSignSum_injective_of_rat hα₀ hα₁ hαm1 t
      (fun s ↦ by cases b₁ s <;> simp)
      (fun s ↦ by cases b₂ s <;> simp)
      hfab
    ext s
    have hs := congrFun heq s
    cases h1 : b₁ s <;> cases h2 : b₂ s <;> simp only [h1, h2, ite_true] at hs
    · rfl
    · norm_num at hs
    · norm_num at hs
    · rfl
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Nat.card_Icc]
  simp

end PathUniqueness

/-! ### 4. Golden Ratio Irrational Counterexample and Erratum (Section 4) -/

section GoldenRatio

/-- For `α = (-1 + √5) / 2`, the prefixes `(1, 1, -1)` and `(-1, -1, 1)` do not share the same
arrival point at time `t = 2`, since at `t = 2` they reach `α + 1` and `-α - 1`, respectively. -/
theorem erratum_goldenRatio_collision_ne_at_two :
    arwPathSum ((-1 + √5) / 2) 2 (fun s ↦ if s = 3 then -1 else 1) ≠
      arwPathSum ((-1 + √5) / 2) 2 (fun s ↦ if s = 3 then 1 else -1) := by
  have h1 : arwPathSum ((-1 + √5) / 2) 2 (fun s ↦ if s = 3 then -1 else 1) =
      (-1 + √5) / 2 + 1 := by
    rw [arwPathSum_succ, arwPathSum_succ, arwPathSum_zero]
    norm_num
  have h2 : arwPathSum ((-1 + √5) / 2) 2 (fun s ↦ if s = 3 then 1 else -1) =
      -((-1 + √5) / 2 + 1) := by
    rw [arwPathSum_succ, arwPathSum_succ, arwPathSum_zero]
    norm_num
    ring
  rw [h1, h2]
  have hsqrt : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Counterexample to path uniqueness for irrational `α ∈ (0, 1)`: at `α = (-1 + √5) / 2`, which
satisfies `α ^ 2 + α - 1 = 0`, the two distinct sign vectors `(1, 1, -1)` and `(-1, -1, 1)` on
`Finset.Icc 1 3` both sum to `0` at time `t = 3`, and in the canonical symmetric Antlion Random Walk
`(ℕ → ℝ, arwSeqMeasure ⟨1 / 2, ...⟩)`, `0` is reached with strictly positive probability via both
distinct prefixes. -/
theorem goldenRatio_pathUniqueness_counterexample :
    let α : ℝ := (-1 + √5) / 2
    (0 < α ∧ α < 1) ∧
      (∃ η₁ η₂ : {s : ℕ // s ∈ Finset.Icc 1 3} → ℝ,
        (∀ s, η₁ s = -1 ∨ η₁ s = 1) ∧
          (∀ s, η₂ s = -1 ∨ η₂ s = 1) ∧
          η₁ ≠ η₂ ∧
          arwSignSum α 3 η₁ = 0 ∧
          arwSignSum α 3 η₂ = 0 ∧
          0 < arwSeqMeasure ⟨1 / 2, by constructor <;> norm_num⟩
            {ω | canonArwWalk α 3 ω = 0} ∧
          0 < arwSeqMeasure ⟨1 / 2, by constructor <;> norm_num⟩
            {ω | (∀ s : {s : ℕ // s ∈ Finset.Icc 1 3}, canonArwStep s.1 ω = η₁ s) ∧
              canonArwWalk α 3 ω = 0} ∧
          0 < arwSeqMeasure ⟨1 / 2, by constructor <;> norm_num⟩
            {ω | (∀ s : {s : ℕ // s ∈ Finset.Icc 1 3}, canonArwStep s.1 ω = η₂ s) ∧
              canonArwWalk α 3 ω = 0}) := by
  dsimp only
  have hsqrt_gt : (2 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : √5 < (3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hbounds : 0 < (-1 + √5) / 2 ∧ (-1 + √5) / 2 < 1 := ⟨by linarith, by linarith⟩
  refine ⟨hbounds, ?_⟩
  let η₁ : {s : ℕ // s ∈ Finset.Icc 1 3} → ℝ := fun s ↦ if s.1 = 3 then -1 else 1
  let η₂ : {s : ℕ // s ∈ Finset.Icc 1 3} → ℝ := fun s ↦ if s.1 = 3 then 1 else -1
  have hη₁ : ∀ s, η₁ s = -1 ∨ η₁ s = 1 := fun s ↦ by
    dsimp [η₁]
    split_ifs <;> simp
  have hη₂ : ∀ s, η₂ s = -1 ∨ η₂ s = 1 := fun s ↦ by
    dsimp [η₂]
    split_ifs <;> simp
  have hne : η₁ ≠ η₂ := by
    intro heq
    have h3 := congrFun heq ⟨3, by decide⟩
    norm_num [η₁, η₂] at h3
  have hroot : ((-1 + √5) / 2) ^ 2 + (-1 + √5) / 2 - 1 = 0 := by
    have hsq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith [hsq]
  have hsum1 : arwSignSum ((-1 + √5) / 2) 3 η₁ = 0 := by
    have hext : arwSignSum ((-1 + √5) / 2) 3 η₁ =
        arwPathSum ((-1 + √5) / 2) 3 (fun s ↦ if s = 3 then -1 else 1) := by
      rw [arwPathSum_eq_arwSignSum]
    rw [hext, arwPathSum_succ, arwPathSum_succ, arwPathSum_succ, arwPathSum_zero]
    simp only [show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
    ring_nf at hroot ⊢
    linarith [hroot]
  have hsum2 : arwSignSum ((-1 + √5) / 2) 3 η₂ = 0 := by
    have hneg : η₂ = fun s ↦ -η₁ s := by
      ext s
      dsimp [η₁, η₂]
      split_ifs <;> norm_num
    rw [hneg, arwSignSum_neg, hsum1, neg_zero]
  let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hwalk := isAntlionRandomWalk_canonArwWalk ((-1 + √5) / 2) pHalf
  have hp₀ : (0 : ℝ) < (pHalf : ℝ) := by norm_num [pHalf]
  have hp₁ : (pHalf : ℝ) < 1 := by norm_num [pHalf]
  have hpos_of :
      ∀ η : {s : ℕ // s ∈ Finset.Icc 1 3} → ℝ, (∀ s, η s = -1 ∨ η s = 1) →
        arwSignSum ((-1 + √5) / 2) 3 η = 0 →
        0 < arwSeqMeasure pHalf
          {ω | (∀ s : {s : ℕ // s ∈ Finset.Icc 1 3}, canonArwStep s.1 ω = η s) ∧
            canonArwWalk ((-1 + √5) / 2) 3 ω = 0} := by
    intro η hη hsum
    have hset :
        {ω | ∀ s : {s : ℕ // s ∈ Finset.Icc 1 3}, canonArwStep s.1 ω = η s} =
          {ω | (∀ s : {s : ℕ // s ∈ Finset.Icc 1 3}, canonArwStep s.1 ω = η s) ∧
            canonArwWalk ((-1 + √5) / 2) 3 ω = 0} := by
      refine Set.ext fun ω ↦ ⟨fun hsteps ↦ ⟨hsteps, ?_⟩, fun hω ↦ hω.1⟩
      rw [canonArwWalk_def, arwPathSum_eq_arwSignSum]
      calc
        arwSignSum ((-1 + √5) / 2) 3 (fun s ↦ ω s.1)
            = arwSignSum ((-1 + √5) / 2) 3 η := by
              congr 1
              ext s
              have hs := hsteps s
              rw [canonArwStep_apply] at hs
              exact hs
        _ = 0 := hsum
    rw [← hset]
    exact hwalk.prob_steps_prefix_subtype_pos hp₀ hp₁ 3 hη
  have hpos1 := hpos_of η₁ hη₁ hsum1
  have hpos2 := hpos_of η₂ hη₂ hsum2
  have hpos_walk : 0 < arwSeqMeasure pHalf {ω | canonArwWalk ((-1 + √5) / 2) 3 ω = 0} :=
    hpos1.trans_le (measure_mono fun _ hω ↦ hω.2)
  exact ⟨η₁, η₂, hη₁, hη₂, hne, hsum1, hsum2, hpos_walk, hpos1, hpos2⟩

end GoldenRatio

end ProbabilityTheory

end Papers.arxiv_2503_12775
