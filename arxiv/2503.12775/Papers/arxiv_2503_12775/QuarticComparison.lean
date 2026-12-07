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

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2503_12775.GaussianDeviation
import Papers.arxiv_2503_12775.GaussianTail
import Papers.arxiv_2503_12775.MomentsAndUniqueness
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Symmetric ARW Fourth Moment and Truncated-Quartic CvM Comparison (`arXiv:2503.12775`)

Exact fourth-moment recurrence and standardized fourth-moment bound `E[(A_t^(α))^4] ≤ 3 - 2 *`
`(1 - α^2) / (1 + α^2)` for the symmetric Antlion Random Walk (`p = 1 / 2`), together with the
truncated-quartic Cauchy–Schwarz lower bound for `measureCvmDist (P.map (arwStandardized X α t))`
`(gaussianReal 0 1)` used to complete Section 4 of
`00_paper_antlion.tex`.

## Main declarations

- `ProbabilityTheory.arw_fourth_moment_eq`
- `ProbabilityTheory.arwStandardized_sq_integral_eq_one`
- `ProbabilityTheory.arwStandardized_fourth_moment_le`
- `ProbabilityTheory.arwStandardized_cvmDist_ge_quartic_ratio`

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 4 (`\label{discussions}`, lines 762–765), symmetric ARW (`(p : ℝ) = 1 / 2` from Sec. 3.5):
  fourth-moment and truncated-quartic Cauchy–Schwarz comparison supporting the unconditional
  Cramér–von Mises lower bound.

-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Symmetric ARW Fourth Moment Recurrence and Bounds -/

section FourthMoment

private theorem arw_step_pow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (s : ℕ+) (k : ℕ) : Integrable (fun ω ↦ ξ s ω ^ k) P := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine Integrable.of_bound ((h.aemeasurable_step s).pow_const k).aestronglyMeasurable 1 ?_
  filter_upwards [h.ae_step_mem s] with ω hω
  have h1 : ξ s ω = -1 ∨ ξ s ω = 1 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
  rcases h1 with h1 | h1
  · rw [Real.norm_eq_abs, h1, abs_pow, abs_neg, abs_one, one_pow]
  · rw [Real.norm_eq_abs, h1, one_pow]; norm_num

private theorem arw_walk_pow_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (t k : ℕ) : Integrable (fun ω ↦ X t ω ^ k) P := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  let M : ℝ := (∑ s ∈ Finset.Icc 1 t, |α| ^ (t - s)) ^ k
  refine Integrable.of_bound ((h.aemeasurable_walk t).pow_const k).aestronglyMeasurable M ?_
  filter_upwards [h.ae_forall_steps_mem] with ω hω
  have habs_walk : |X t ω| ≤ ∑ s ∈ Finset.Icc 1 t, |α| ^ (t - s) := by
    rw [h.eq_arwPathSum t ω, arwPathSum_def]
    calc
      |∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * ξ s ω|
          ≤ ∑ s ∈ Finset.Icc 1 t, |α ^ (t - s) * ξ s ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ Finset.Icc 1 t, |α| ^ (t - s) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have h1 : ξ s ω = -1 ∨ ξ s ω = 1 := by
            simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω ⟨s, (Finset.mem_Icc.mp hs).1⟩
          rw [abs_mul, abs_pow]
          rcases h1 with hs1 | hs1 <;> simp [hs1]
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) habs_walk k

private theorem arw_indepFun_walk_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (t : ℕ) : IndepFun (X t) (ξ (t + 1)) P := by
  let S : Finset ℕ+ :=
    (Finset.Icc 1 t).preimage (fun s : ℕ+ ↦ (s : ℕ)) PNat.coe_injective.injOn
  let t1 : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
  let T : Finset ℕ+ := {t1}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_right]
    intro s hsT hsS
    rw [Finset.mem_singleton] at hsT
    subst hsT
    have hmem : (t1 : ℕ) ∈ Finset.Icc 1 t := Finset.mem_preimage.mp hsS
    simp only [Finset.mem_Icc, t1, PNat.mk_coe] at hmem
    omega
  have hind := h.indep_steps.indepFun_finset₀ S T hST (fun s ↦ h.aemeasurable_step s)
  let f : (S → ℝ) → ℝ := fun v ↦ ∑ s : S, α ^ (t - (s.1 : ℕ)) * v s
  let s0 : T := ⟨t1, Finset.mem_singleton_self t1⟩
  let g : (T → ℝ) → ℝ := fun v ↦ v s0
  have hf : Measurable f := Finset.measurable_sum Finset.univ fun s _ ↦
    measurable_const.mul (measurable_pi_apply s)
  have hg : Measurable g := measurable_pi_apply s0
  have hcomp := hind.comp hf hg
  have hX_eq : f ∘ (fun ω (s : S) ↦ ξ s ω) = X t := by
    ext ω
    dsimp [f]
    rw [h.eq_arwPathSum t ω, arwPathSum_def]
    refine Finset.sum_bij (fun (s : S) _ ↦ (s.1 : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro s _
      exact Finset.mem_preimage.mp s.2
    · intro s₁ _ s₂ _ heq
      exact Subtype.ext (PNat.coe_injective heq)
    · intro s hs
      have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
      exact ⟨⟨⟨s, hs_pos⟩, Finset.mem_preimage.mpr hs⟩, Finset.mem_univ _, rfl⟩
  have hξ_eq : g ∘ (fun ω (s : T) ↦ ξ s ω) = ξ (t + 1) := rfl
  rwa [hX_eq, hξ_eq] at hcomp

private theorem arw_step_moments_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (s : ℕ+) :
    (∫ ω, ξ s ω ∂P = 0) ∧ (∫ ω, ξ s ω ^ 2 ∂P = 1) ∧
      (∫ ω, ξ s ω ^ 3 ∂P = 0) ∧ (∫ ω, ξ s ω ^ 4 ∂P = 1) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hm1 : ∫ ω, ξ s ω ∂P = 0 := by
    rw [arw_step_integral h s, hp]
    norm_num
  have hsq_ae : (fun ω ↦ ξ s ω ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [h.ae_step_mem s] with ω hω
    have h1 : ξ s ω = -1 ∨ ξ s ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
    rcases h1 with h1 | h1 <;> simp [h1]
  have h3_ae : (fun ω ↦ ξ s ω ^ 3) =ᵐ[P] fun ω ↦ ξ s ω := by
    filter_upwards [h.ae_step_mem s] with ω hω
    have h1 : ξ s ω = -1 ∨ ξ s ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
    rcases h1 with h1 | h1 <;> simp [h1]; norm_num
  have h4_ae : (fun ω ↦ ξ s ω ^ 4) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [h.ae_step_mem s] with ω hω
    have h1 : ξ s ω = -1 ∨ ξ s ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω
    rcases h1 with h1 | h1 <;> simp [h1]; norm_num
  refine ⟨hm1, ?_, ?_, ?_⟩
  · rw [integral_congr_ae hsq_ae, integral_const, probReal_univ, smul_eq_mul, mul_one]
  · rw [integral_congr_ae h3_ae, hm1]
  · rw [integral_congr_ae h4_ae, integral_const, probReal_univ, smul_eq_mul, mul_one]

private theorem arw_sq_integral_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (t : ℕ) :
    ∫ ω, X t ω ^ 2 ∂P = ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hv := variance_eq_sub (arw_memLp_two h t)
  have hm : P[X t] = 0 := by
    rw [arw_integral_eq_sum h t, hp]
    norm_num
  have hvar : Var[X t; P] = ∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s)) := by
    rw [arw_variance_eq_sum h t, hp]
    norm_num
  simp only [Pi.pow_apply, hm, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hv
  exact hv.symm.trans hvar

private lemma sum_Icc_pow_mul {α : ℝ} {k : ℕ} (hk : α ^ k ≠ 1) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, α ^ (k * (t - s)) = (1 - α ^ (k * t)) / (1 - α ^ k) := by
  have hp : ∑ s ∈ Finset.Icc 1 t, α ^ (k * (t - s)) = arwPathSum (α ^ k) t (fun _ ↦ 1) := by
    simp only [arwPathSum_def, mul_one, ← pow_mul]
  rw [hp, arwPathSum_const_one hk t, ← pow_mul]

/-- Exact fourth moment of the symmetric Antlion Random Walk (`p = 1 / 2`) for every `α : ℝ` and
`t : ℕ`:
`∫ ω, X t ω ^ 4 ∂P = 3 * (∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s))) ^ 2 -`
`2 * ∑ s ∈ Finset.Icc 1 t, α ^ (4 * (t - s))`. -/
theorem arw_fourth_moment_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (t : ℕ) :
    ∫ ω, X t ω ^ 4 ∂P =
      3 * (∑ s ∈ Finset.Icc 1 t, α ^ (2 * (t - s))) ^ 2 -
        2 * ∑ s ∈ Finset.Icc 1 t, α ^ (4 * (t - s)) := by
  let m2 : ℕ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc 1 n, α ^ (2 * (n - s))
  let m4 : ℕ → ℝ := fun n ↦ ∑ s ∈ Finset.Icc 1 n, α ^ (4 * (n - s))
  have hm2_succ : ∀ n, m2 (n + 1) = α ^ 2 * m2 n + 1 := fun n ↦ by
    have hp2 : ∀ k, m2 k = arwPathSum (α ^ 2) k (fun _ ↦ 1) := fun k ↦ by
      simp only [m2, arwPathSum_def, mul_one, ← pow_mul]
    rw [hp2 (n + 1), hp2 n, arwPathSum_succ]
  have hm4_succ : ∀ n, m4 (n + 1) = α ^ 4 * m4 n + 1 := fun n ↦ by
    have hp4 : ∀ k, m4 k = arwPathSum (α ^ 4) k (fun _ ↦ 1) := fun k ↦ by
      simp only [m4, arwPathSum_def, mul_one, ← pow_mul]
    rw [hp4 (n + 1), hp4 n, arwPathSum_succ]
  induction t with
  | zero =>
    have h0 : X 0 = fun _ ↦ 0 := funext h.x_zero
    simp [h0]
  | succ t ih =>
    let t1 : ℕ+ := ⟨t + 1, Nat.succ_pos t⟩
    have hind : IndepFun (X t) (ξ t1) P := arw_indepFun_walk_step h t
    have hmX : ∀ k, AEStronglyMeasurable (fun ω ↦ X t ω ^ k) P := fun k ↦
      ((h.aemeasurable_walk t).pow_const k).aestronglyMeasurable
    have hmξ : ∀ k, AEStronglyMeasurable (fun ω ↦ ξ t1 ω ^ k) P := fun k ↦
      ((h.aemeasurable_step t1).pow_const k).aestronglyMeasurable
    have hprod_int : ∀ k m,
        Integrable (fun ω ↦ X t ω ^ k * ξ t1 ω ^ m) P := fun k m ↦
      (hind.comp (measurable_id.pow_const k) (measurable_id.pow_const m)).integrable_mul
        (arw_walk_pow_integrable h t k) (arw_step_pow_integrable h t1 m)
    have hprod_eq : ∀ k m,
        ∫ ω, X t ω ^ k * ξ t1 ω ^ m ∂P =
          (∫ ω, X t ω ^ k ∂P) * (∫ ω, ξ t1 ω ^ m ∂P) := fun k m ↦
      (hind.comp (measurable_id.pow_const k)
        (measurable_id.pow_const m)).integral_fun_mul_eq_mul_integral (hmX k) (hmξ m)
    obtain ⟨hs1, hs2, hs3, hs4⟩ := arw_step_moments_half h hp t1
    have hadd4 : (∫ ω, X (t + 1) ω ^ 4 ∂P) =
        α ^ 4 * (∫ ω, X t ω ^ 4 ∂P) + 4 * α ^ 3 * (∫ ω, X t ω ^ 3 * ξ t1 ω ∂P) +
          6 * α ^ 2 * (∫ ω, X t ω ^ 2 * ξ t1 ω ^ 2 ∂P) +
          4 * α * (∫ ω, X t ω * ξ t1 ω ^ 3 ∂P) + ∫ ω, ξ t1 ω ^ 4 ∂P := by
      have hexp : ∀ ω, X (t + 1) ω ^ 4 =
          α ^ 4 * X t ω ^ 4 + 4 * α ^ 3 * (X t ω ^ 3 * ξ t1 ω) +
            6 * α ^ 2 * (X t ω ^ 2 * ξ t1 ω ^ 2) +
            4 * α * (X t ω * ξ t1 ω ^ 3) + ξ t1 ω ^ 4 := by
        intro ω
        rw [h.step_recurrence t ω]
        change (α * X t ω + ξ (t1 : ℕ) ω) ^ 4 = _
        ring
      have hp31 : Integrable (fun ω ↦ X t ω ^ 3 * ξ t1 ω) P := by
        simpa only [pow_one] using hprod_int 3 1
      have hp13 : Integrable (fun ω ↦ X t ω * ξ t1 ω ^ 3) P := by
        simpa only [pow_one] using hprod_int 1 3
      have hi0 : Integrable (fun ω ↦ α ^ 4 * X t ω ^ 4) P :=
        (arw_walk_pow_integrable h t 4).const_mul (α ^ 4)
      have hi1 : Integrable (fun ω ↦ 4 * α ^ 3 * (X t ω ^ 3 * ξ t1 ω)) P :=
        hp31.const_mul (4 * α ^ 3)
      have hi2 : Integrable (fun ω ↦ 6 * α ^ 2 * (X t ω ^ 2 * ξ t1 ω ^ 2)) P :=
        (hprod_int 2 2).const_mul (6 * α ^ 2)
      have hi3 : Integrable (fun ω ↦ 4 * α * (X t ω * ξ t1 ω ^ 3)) P :=
        hp13.const_mul (4 * α)
      have hi4 : Integrable (fun ω ↦ ξ t1 ω ^ 4) P := arw_step_pow_integrable h t1 4
      have hi01 :
          Integrable (fun ω ↦ α ^ 4 * X t ω ^ 4 + 4 * α ^ 3 * (X t ω ^ 3 * ξ t1 ω)) P :=
        hi0.add hi1
      have hi012 : Integrable (fun ω ↦ α ^ 4 * X t ω ^ 4 + 4 * α ^ 3 * (X t ω ^ 3 * ξ t1 ω) +
          6 * α ^ 2 * (X t ω ^ 2 * ξ t1 ω ^ 2)) P := hi01.add hi2
      have hi0123 : Integrable (fun ω ↦ α ^ 4 * X t ω ^ 4 + 4 * α ^ 3 * (X t ω ^ 3 * ξ t1 ω) +
          6 * α ^ 2 * (X t ω ^ 2 * ξ t1 ω ^ 2) + 4 * α * (X t ω * ξ t1 ω ^ 3)) P := hi012.add hi3
      simp_rw [hexp]
      rw [integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2,
        integral_add hi0 hi1, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul]
    have h31 : ∫ ω, X t ω ^ 3 * ξ t1 ω ∂P = 0 := by
      have h0 := hprod_eq 3 1
      simp only [pow_one] at h0
      rw [h0, hs1, mul_zero]
    have h22 : ∫ ω, X t ω ^ 2 * ξ t1 ω ^ 2 ∂P = m2 t := by
      rw [hprod_eq 2 2, hs2, mul_one, arw_sq_integral_eq_sum h hp t]
    have h13 : ∫ ω, X t ω * ξ t1 ω ^ 3 ∂P = 0 := by
      have h0 := hprod_eq 1 3
      simp only [pow_one] at h0
      rw [h0, hs3, mul_zero]
    rw [hadd4, h31, h22, h13, hs4, ih]
    change α ^ 4 * (3 * m2 t ^ 2 - 2 * m4 t) + 4 * α ^ 3 * 0 + 6 * α ^ 2 * m2 t +
        4 * α * 0 + 1 =
      3 * m2 (t + 1) ^ 2 - 2 * m4 (t + 1)
    rw [hm2_succ t, hm4_succ t]
    ring

/-- For the symmetric ARW (`p = 1 / 2`) with `0 ≤ α < 1` and `t > 0`, the standardized second
moment equals `1`. -/
theorem arwStandardized_sq_integral_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (hα₀ : 0 ≤ α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    ∫ ω, arwStandardized X α t ω ^ 2 ∂P = 1 := by
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
  have hpow : α ^ (2 * t) < 1 := pow_lt_one₀ hα₀ hα₁ (by omega)
  have h1a2t : 0 < 1 - α ^ (2 * t) := by linarith
  have hc_nonneg : 0 ≤ (1 - α ^ 2) / (1 - α ^ (2 * t)) := div_nonneg h1a2.le h1a2t.le
  have hpow_eq : (fun ω ↦ arwStandardized X α t ω ^ 2) =
      fun ω ↦ ((1 - α ^ 2) / (1 - α ^ (2 * t))) * X t ω ^ 2 := by
    ext ω
    rw [arwStandardized_apply, mul_pow, Real.sq_sqrt hc_nonneg]
  rw [hpow_eq, integral_const_mul, arw_sq_integral_eq_sum h hp t,
    sum_Icc_pow_mul (by nlinarith : α ^ 2 ≠ 1) t]
  field_simp [h1a2.ne', h1a2t.ne']

/-- For the symmetric ARW (`p = 1 / 2`) with `0 ≤ α < 1` and `t > 0`, the standardized fourth
moment satisfies `E[(A_t^(α))^4] ≤ 3 - 2 * (1 - α ^ 2) / (1 + α ^ 2)`. -/
theorem arwStandardized_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (hα₀ : 0 ≤ α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    ∫ ω, arwStandardized X α t ω ^ 4 ∂P ≤ 3 - 2 * (1 - α ^ 2) / (1 + α ^ 2) := by
  have h1a2 : 0 < 1 - α ^ 2 := by nlinarith
  have h1pa2 : 0 < 1 + α ^ 2 := by positivity
  have h1a4 : 0 < 1 - α ^ 4 := by
    have : 1 - α ^ 4 = (1 - α ^ 2) * (1 + α ^ 2) := by ring
    rw [this]; exact mul_pos h1a2 h1pa2
  have hpow2t_nn : 0 ≤ α ^ (2 * t) := pow_nonneg hα₀ _
  have hpow2t_lt : α ^ (2 * t) < 1 := pow_lt_one₀ hα₀ hα₁ (by omega)
  have h1a2t : 0 < 1 - α ^ (2 * t) := by linarith
  have hc_nonneg : 0 ≤ (1 - α ^ 2) / (1 - α ^ (2 * t)) := div_nonneg h1a2.le h1a2t.le
  have hc4 : (√((1 - α ^ 2) / (1 - α ^ (2 * t)))) ^ 4 =
      ((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc_nonneg]
  have hpow_eq : (fun ω ↦ arwStandardized X α t ω ^ 4) =
      fun ω ↦ ((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 2 * X t ω ^ 4 := by
    ext ω
    rw [arwStandardized_apply, mul_pow, hc4]
  rw [hpow_eq, integral_const_mul, arw_fourth_moment_eq h hp t,
    sum_Icc_pow_mul (by nlinarith : α ^ 2 ≠ 1) t,
    sum_Icc_pow_mul (by nlinarith [sq_nonneg α] : α ^ 4 ≠ 1) t]
  have hid :
      ((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 2 *
          (3 * ((1 - α ^ (2 * t)) / (1 - α ^ 2)) ^ 2 -
            2 * ((1 - α ^ (4 * t)) / (1 - α ^ 4))) =
        3 - 2 * (((1 + α ^ (2 * t)) / (1 - α ^ (2 * t))) * ((1 - α ^ 2) / (1 + α ^ 2))) := by
    have h4t : 1 - α ^ (4 * t) = (1 - α ^ (2 * t)) * (1 + α ^ (2 * t)) := by
      rw [show 4 * t = 2 * t + 2 * t by omega, pow_add]; ring
    have h4 : 1 - α ^ 4 = (1 - α ^ 2) * (1 + α ^ 2) := by ring
    rw [h4t, h4]
    field_simp [h1a2.ne', h1pa2.ne', h1a2t.ne']
  rw [hid]
  have hge1 : 1 ≤ (1 + α ^ (2 * t)) / (1 - α ^ (2 * t)) := by
    rw [one_le_div h1a2t]
    linarith
  have hcoef_nn : 0 ≤ (1 - α ^ 2) / (1 + α ^ 2) := div_nonneg h1a2.le h1pa2.le
  have hmul :
      (1 - α ^ 2) / (1 + α ^ 2) ≤
        ((1 + α ^ (2 * t)) / (1 - α ^ (2 * t))) * ((1 - α ^ 2) / (1 + α ^ 2)) := by
    simpa using mul_le_mul_of_nonneg_right hge1 hcoef_nn
  linarith [show 2 * (1 - α ^ 2) / (1 + α ^ 2) = 2 * ((1 - α ^ 2) / (1 + α ^ 2)) by ring]

end FourthMoment

/-! ### 2. Truncated-Quartic Cauchy–Schwarz Comparison -/

section QuarticComparison

private theorem sq_setIntegral_mul_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf2 : IntegrableOn (fun u ↦ f u ^ 2) s) (hg2 : IntegrableOn (fun u ↦ g u ^ 2) s)
    (hfg : IntegrableOn (fun u ↦ f u * g u) s) :
    (∫ u in s, f u * g u) ^ 2 ≤ (∫ u in s, f u ^ 2) * (∫ u in s, g u ^ 2) := by
  let valI : ℝ := ∫ u in s, f u ^ 2
  let valJ : ℝ := ∫ u in s, f u * g u
  let valK : ℝ := ∫ u in s, g u ^ 2
  have hK_nn : 0 ≤ valK := setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
  have hquad : ∀ lam : ℝ, 0 ≤ valI - 2 * lam * valJ + lam ^ 2 * valK := by
    intro lam
    have hnonneg : 0 ≤ ∫ u in s, (f u - lam * g u) ^ 2 :=
      setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
    have hid : (fun u ↦ (f u - lam * g u) ^ 2) =
        fun u ↦ (f u ^ 2 - (2 * lam) * (f u * g u)) + lam ^ 2 * g u ^ 2 := by
      ext u; ring
    have h12 : IntegrableOn (fun u ↦ f u ^ 2 - (2 * lam) * (f u * g u)) s :=
      hf2.sub (hfg.const_mul (2 * lam))
    have hint :
        ∫ u in s, (f u - lam * g u) ^ 2 = valI - 2 * lam * valJ + lam ^ 2 * valK := by
      rw [hid, integral_add h12 (hg2.const_mul (lam ^ 2)),
        integral_sub hf2 (hfg.const_mul (2 * lam)), integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
  · have hJ0 : valJ = 0 := by
      by_contra hne
      have hbad := hquad ((valI + 1) / (2 * valJ))
      have hsimp :
          valI - 2 * ((valI + 1) / (2 * valJ)) * valJ +
              ((valI + 1) / (2 * valJ)) ^ 2 * valK = -1 := by
        rw [← hK0]
        field_simp [hne]
        ring
      linarith
    change valJ ^ 2 ≤ valI * valK
    simp [hJ0, ← hK0]
  · have h1 := hquad (valJ / valK)
    have h2 := mul_le_mul_of_nonneg_right h1 hKpos.le
    have hsimp :
        (valI - 2 * (valJ / valK) * valJ + (valJ / valK) ^ 2 * valK) * valK =
          valI * valK - valJ ^ 2 := by
      field_simp [hKpos.ne']
      ring
    change valJ ^ 2 ≤ valI * valK
    linarith

private theorem integral_Icc_symm_quartic_norm (B : ℝ) (hB : 0 ≤ B) :
    ∫ u in Set.Icc (-B) B, (u ^ 3 - (7 / 10 : ℝ) * B ^ 2 * u) ^ 2 = (11 / 210 : ℝ) * B ^ 7 := by
  let c : ℝ := (7 / 10 : ℝ) * B ^ 2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ u ∈ Set.uIcc (-B) B,
      HasDerivAt (fun x : ℝ ↦ x ^ 7 / 7 - 2 * c * x ^ 5 / 5 + c ^ 2 * x ^ 3 / 3)
        ((u ^ 3 - c * u) ^ 2) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_pow 7 u).div_const 7).sub
      (((hasDerivAt_pow 5 u).const_mul (2 * c)).div_const 5)
    refine (h1.add (((hasDerivAt_pow 3 u).const_mul (c ^ 2)).div_const 3)).congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ (u ^ 3 - c * u) ^ 2).intervalIntegrable (-B) B)
  rw [hftc]
  simp only [c]
  ring

private lemma abs_quarticCut_le {B c : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    |min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2| ≤ B ^ 4 / 4 + |c| * B ^ 2 / 2 := by
  have h0 : 0 ≤ min |x| B := le_min (abs_nonneg _) hB
  have h1 : min |x| B ≤ B := min_le_right _ _
  have h2 : min |x| B ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h4 : min |x| B ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ h0 h1 4
  calc
    |min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2|
        ≤ |min |x| B ^ 4 / 4| + |c * min |x| B ^ 2 / 2| := abs_sub _ _
    _ = min |x| B ^ 4 / 4 + |c| * min |x| B ^ 2 / 2 := by
        rw [abs_of_nonneg (div_nonneg (pow_nonneg h0 4) (by norm_num)), abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul,
          abs_of_nonneg (pow_nonneg h0 2)]
    _ ≤ B ^ 4 / 4 + |c| * B ^ 2 / 2 := by gcongr

private lemma integrable_quarticCut (m : Measure ℝ) [IsProbabilityMeasure m]
    {B c : ℝ} (hB : 0 ≤ B) :
    Integrable (fun x : ℝ ↦ min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2) m :=
  Integrable.of_bound (by fun_prop : Continuous fun x : ℝ ↦
      min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2).aestronglyMeasurable
    (B ^ 4 / 4 + |c| * B ^ 2 / 2)
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_quarticCut_le hB x)

private theorem setIntegral_Icc_ite_le {B c : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    ∫ u in Set.Icc (-B) B, (if x ≤ u then u ^ 3 - c * u else 0) =
      (B ^ 4 / 4 - c * B ^ 2 / 2) - (min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2) := by
  let w : ℝ → ℝ := fun u ↦ u ^ 3 - c * u
  let κ : ℝ → ℝ := fun u ↦ if x ≤ u then w u else 0
  have hx_split : ∀ a b : ℝ,
      ∫ u in a..b, w u = (b ^ 4 / 4 - c * b ^ 2 / 2) - (a ^ 4 / 4 - c * a ^ 2 / 2) := fun a b ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (((hasDerivAt_pow 4 u).div_const 4).sub
        (((hasDerivAt_pow 2 u).const_mul c).div_const 2)).congr_deriv (by simp only [w]; ring))
      ((by fun_prop : Continuous w).intervalIntegrable a b)
  rw [integral_Icc_eq_integral_Ioc]
  by_cases hle : x ≤ -B
  · have hcongr : ∫ u in Set.Ioc (-B) B, κ u = ∫ u in Set.Ioc (-B) B, w u :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp [κ, show x ≤ u from hle.trans hu.1.le]
    have hmin : min |x| B = B := min_eq_right (by linarith [neg_le_abs x])
    rw [hcongr, ← intervalIntegral.integral_of_le (by linarith), hx_split (-B) B, hmin]
    ring
  · push Not at hle
    by_cases hleB : x ≤ B
    · have huni : Set.Ioc (-B) B = Set.Ioc (-B) x ∪ Set.Ioc x B :=
        (Set.Ioc_union_Ioc_eq_Ioc hle.le hleB).symm
      have hint1 : IntegrableOn κ (Set.Ioc (-B) x) := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact (integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioo_lt_top.ne)).congr_fun
          (fun u hu ↦ by simp [κ, not_le.mpr hu.2]) measurableSet_Ioo
      have hint2 : IntegrableOn κ (Set.Ioc x B) :=
        ((by fun_prop : Continuous w).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self).congr_fun (fun u hu ↦ by simp [κ, hu.1.le]) measurableSet_Ioc
      have hsplit : ∫ u in Set.Ioc (-B) B, κ u =
          (∫ u in Set.Ioc (-B) x, κ u) + ∫ u in Set.Ioc x B, κ u := by
        rw [huni]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2
      have hleft0 : ∫ u in Set.Ioc (-B) x, κ u = 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by simp [κ, not_le.mpr hu.2]
      have hright_eq : ∫ u in Set.Ioc x B, κ u = ∫ u in Set.Ioc x B, w u :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [κ, hu.1.le]
      have hmin : min |x| B = |x| := min_eq_left (abs_le.mpr ⟨by linarith, hleB⟩)
      have hx4 : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [hsplit, hleft0, zero_add, hright_eq, ← intervalIntegral.integral_of_le hleB,
        hx_split x B, hmin, sq_abs, hx4]
    · push Not at hleB
      have hzero : ∫ u in Set.Ioc (-B) B, κ u = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [κ, show ¬ x ≤ u by linarith [hu.2]]
      have hmin : min |x| B = B := min_eq_right (hleB.le.trans (le_abs_self x))
      rw [hzero, hmin, sub_self]

private theorem fubini_quartic_ibp (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {B c : ℝ} (hB : 0 ≤ B) :
    let ψ : ℝ → ℝ := fun x ↦ min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2
    ∫ x, ψ x ∂ν - ∫ x, ψ x ∂μ =
      ∫ u in Set.Icc (-B) B, (u ^ 3 - c * u) * (cdf μ u - cdf ν u) := by
  intro ψ
  let w : ℝ → ℝ := fun u ↦ u ^ 3 - c * u
  let κ : ℝ → ℝ → ℝ := fun u x ↦ if x ≤ u then w u else 0
  let C0 : ℝ := B ^ 4 / 4 - c * B ^ 2 / 2
  have hinner_u : ∀ (m : Measure ℝ) [IsProbabilityMeasure m] (u : ℝ),
      ∫ x, κ u x ∂m = w u * cdf m u := fun m _ u ↦ by
    have heq : (fun x ↦ κ u x) = (Set.Iic u).indicator (fun _ ↦ w u) := by
      ext x
      simp [κ, Set.indicator, Set.mem_Iic]
    rw [heq, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, ← cdf_eq_real, mul_comm]
  have hfub : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      ∫ u in Set.Icc (-B) B, w u * cdf m u = C0 - ∫ x, ψ x ∂m := by
    intro m _
    have hprod_int :
        Integrable (Function.uncurry fun u x ↦ κ u x)
          ((volume.restrict (Set.Icc (-B) B)).prod m) := by
      have hm_meas : Measurable (Function.uncurry fun u x ↦ κ u x) :=
        Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          ((by fun_prop : Continuous w).measurable.comp measurable_fst) measurable_const
      have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-B) B)) := ⟨by simp⟩
      have hprod_fin : IsFiniteMeasure ((volume.restrict (Set.Icc (-B) B)).prod m) := inferInstance
      refine Integrable.of_bound hm_meas.aestronglyMeasurable (B ^ 3 + |c| * B) ?_
      have hae_prod :
          ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Icc (-B) B)).prod m, p.1 ∈ Set.Icc (-B) B := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        exact ae_of_all m fun _ ↦ hu
      filter_upwards [hae_prod] with p hp
      have hp_abs : |p.1| ≤ B := abs_le.mpr hp
      have hw_bnd : |w p.1| ≤ B ^ 3 + |c| * B := by
        calc
          |p.1 ^ 3 - c * p.1| ≤ |p.1 ^ 3| + |c * p.1| := abs_sub _ _
          _ = |p.1| ^ 3 + |c| * |p.1| := by rw [abs_pow, abs_mul]
          _ ≤ B ^ 3 + |c| * B := by gcongr
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      dsimp only [κ]
      split_ifs
      · exact hw_bnd
      · rw [abs_zero]; positivity
    calc
      ∫ u in Set.Icc (-B) B, w u * cdf m u
          = ∫ u in Set.Icc (-B) B, ∫ x, κ u x ∂m :=
              setIntegral_congr_fun measurableSet_Icc fun u _ ↦ (hinner_u m u).symm
      _ = ∫ x, (∫ u in Set.Icc (-B) B, κ u x) ∂m := integral_integral_swap hprod_int
      _ = ∫ x, (C0 - ψ x) ∂m :=
          integral_congr_ae (ae_of_all m fun x ↦ setIntegral_Icc_ite_le hB x)
      _ = C0 - ∫ x, ψ x ∂m := by
          rw [integral_sub (integrable_const C0) (integrable_quarticCut m hB), integral_const,
            probReal_univ, smul_eq_mul, one_mul]
  have hw_int : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      IntegrableOn (fun u ↦ w u * cdf m u) (Set.Icc (-B) B) := fun m _ ↦ by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-B) B)) := ⟨by simp⟩
    have hm_meas :
        AEStronglyMeasurable (fun u ↦ w u * cdf m u) (volume.restrict (Set.Icc (-B) B)) :=
      ((by fun_prop : Continuous w).measurable.mul
        (monotone_cdf m).measurable).aestronglyMeasurable.restrict
    refine Integrable.of_bound hm_meas (B ^ 3 + |c| * B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu_abs : |u| ≤ B := abs_le.mpr hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg m u)]
    have hc1 : cdf m u ≤ 1 := cdf_le_one m u
    calc
      |w u| * cdf m u ≤ |w u| * 1 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
      _ = |u ^ 3 - c * u| := mul_one _
      _ ≤ |u ^ 3| + |c * u| := abs_sub _ _
      _ = |u| ^ 3 + |c| * |u| := by rw [abs_pow, abs_mul]
      _ ≤ B ^ 3 + |c| * B := by gcongr
  have hsub_int :
      ∫ u in Set.Icc (-B) B, w u * (cdf μ u - cdf ν u) =
        (∫ u in Set.Icc (-B) B, w u * cdf μ u) - ∫ u in Set.Icc (-B) B, w u * cdf ν u := by
    have hrew : (fun u ↦ w u * (cdf μ u - cdf ν u)) = fun u ↦ w u * cdf μ u - w u * cdf ν u := by
      ext u; ring
    rw [hrew, integral_sub (hw_int μ) (hw_int ν)]
  rw [hsub_int, hfub μ, hfub ν]
  ring

private theorem integral_tail_quartic_gaussian {B c : ℝ} :
    ∫ u in Set.Ioi B, ((u ^ 4 / 4 - c * u ^ 2 / 2) - (B ^ 4 / 4 - c * B ^ 2 / 2)) *
        gaussianPDFReal 0 1 u =
      (1 / 4 : ℝ) * ((B ^ 3 + (3 - 2 * c) * B) * gaussianPDFReal 0 1 B +
        (3 - 2 * c - B ^ 4 + 2 * c * B ^ 2) * cdf (gaussianReal 0 1) (-B)) := by
  let k : ℝ := 3 - 2 * c
  let C1 : ℝ := k - B ^ 4 + 2 * c * B ^ 2
  let F : ℝ → ℝ := fun u ↦
    -(u ^ 3 + k * u) * gaussianPDFReal 0 1 u - C1 * cdf (gaussianReal 0 1) (-u)
  let F' : ℝ → ℝ := fun u ↦ (u ^ 4 - 2 * c * u ^ 2 - B ^ 4 + 2 * c * B ^ 2) * gaussianPDFReal 0 1 u
  have hderiv : ∀ u ∈ Set.Ici B, HasDerivAt F (F' u) u := fun u _ ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ -(x ^ 3 + k * x)) (-(3 * u ^ 2 + k)) u :=
      ((hasDerivAt_pow 3 u).add ((hasDerivAt_id' u).const_mul k)).neg.congr_deriv (by ring)
    have hφ : HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u
    have hcdf :
        HasDerivAt (fun x : ℝ ↦ cdf (gaussianReal 0 1) (-x)) (-gaussianPDFReal 0 1 u) u := by
      have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-u)).comp u
        (hasDerivAt_neg u)
      refine h1.congr_deriv ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 u]
      ring
    refine ((hpoly.mul hφ).sub (hcdf.const_mul C1)).congr_deriv ?_
    simp only [F', k, C1]
    ring
  have hF'_int : IntegrableOn F' (Set.Ioi B) := by
    let g : ℝ → ℝ := fun u ↦ u ^ 4 - 2 * c * u ^ 2 - B ^ 4 + 2 * c * B ^ 2
    have hg_int : Integrable g (gaussianReal 0 1) := by
      have hi4 : Integrable (fun u : ℝ ↦ u ^ 4) (gaussianReal 0 1) :=
        TauCeti.integrable_pow_gaussianReal 0 1 4
      have hi2 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) :=
        TauCeti.integrable_pow_gaussianReal 0 1 2
      exact ((hi4.sub (hi2.const_mul (2 * c))).sub (integrable_const _)).add (integrable_const _)
    have hle := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := g)).mp hg_int
    have heq : (fun u ↦ gaussianPDFReal 0 1 u • g u) = F' := by
      ext u; simp [F', g, smul_eq_mul, mul_comm]
    rw [heq] at hle
    exact hle.integrableOn
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -(u ^ 3 + k * u) * gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
      have h0 := tendsto_mul_exp_neg_half_sq_of_poly (a := (-1 : ℝ)) (b := -k)
      refine h0.congr fun u ↦ ?_
      ring
    have h2 : Tendsto (fun u : ℝ ↦ C1 * cdf (gaussianReal 0 1) (-u)) atTop (𝓝 0) := by
      simpa using ((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot).const_mul C1
    simpa [F] using h1.sub h2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hlimF
  have hid :
      (fun u ↦ ((u ^ 4 / 4 - c * u ^ 2 / 2) - (B ^ 4 / 4 - c * B ^ 2 / 2)) *
          gaussianPDFReal 0 1 u) =
        fun u ↦ (1 / 4 : ℝ) * F' u := by
    ext u
    simp only [F']
    ring
  rw [hid, integral_const_mul, hftc]
  simp only [F, k, C1]
  ring

private theorem integral_psi_gaussian_lower {B : ℝ} (hB : 1 ≤ B) :
    let c : ℝ := (7 / 10 : ℝ) * B ^ 2
    let ψ : ℝ → ℝ := fun x ↦ min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2
    let err : ℝ := (1 / 2) * gaussianPDFReal 0 1 B * quarticErrFactor B
    (3 / 4 - c / 2) - err ≤ ∫ x, ψ x ∂gaussianReal 0 1 := by
  intro c ψ err
  let q : ℝ → ℝ := fun x ↦ x ^ 4 / 4 - c * x ^ 2 / 2
  let ν : Measure ℝ := gaussianReal 0 1
  have hB0 : 0 ≤ B := by linarith
  have hi4 : Integrable (fun x : ℝ ↦ x ^ 4) ν := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hq_int : Integrable q ν := (hi4.div_const 4).sub ((hi2.const_mul c).div_const 2)
  have hq_val : ∫ x, q x ∂ν = 3 / 4 - c / 2 := by
    have h4 : ∫ x, x ^ 4 ∂ν = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    have h2 : ∫ x, x ^ 2 ∂ν = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    simp only [q]
    rw [integral_sub (hi4.div_const 4) ((hi2.const_mul c).div_const 2), integral_div,
      integral_div, integral_const_mul, h4, h2]
    ring
  have hψ_int : Integrable ψ ν := integrable_quarticCut ν hB0
  have hdiff_dens :
      ∫ x, (q x - ψ x) ∂ν = ∫ x, (q x - ψ x) * gaussianPDFReal 0 1 x := by
    rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
    congr 1; ext x; rw [smul_eq_mul, mul_comm]
  have hdens_int : Integrable (fun x ↦ (q x - ψ x) * gaussianPDFReal 0 1 x) := by
    have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x ↦ q x - ψ x)).mp (hq_int.sub hψ_int)
    simpa [smul_eq_mul, mul_comm] using h0
  let R : ℝ → ℝ := fun u ↦ ((u ^ 4 / 4 - c * u ^ 2 / 2) - (B ^ 4 / 4 - c * B ^ 2 / 2)) *
    gaussianPDFReal 0 1 u
  have heven : ∫ x, (q x - ψ x) * gaussianPDFReal 0 1 x = 2 * ∫ u in Set.Ioi B, R u := by
    let G : ℝ → ℝ := fun x ↦ (q x - ψ x) * gaussianPDFReal 0 1 x
    have hcompl_eq : (Set.Icc (-B) B)ᶜ = Set.Iio (-B) ∪ Set.Ioi B := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    have hdisj2 : Disjoint (Set.Iio (-B)) (Set.Ioi B) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2]
    have hzero_box : ∫ x in Set.Icc (-B) B, G x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx4 : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      simp [G, q, ψ, min_eq_left (abs_le.mpr hx), sq_abs, hx4]
    have hIoi_eq : ∫ x in Set.Ioi B, G x = ∫ u in Set.Ioi B, R u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_gt : B < |x| := (Set.mem_Ioi.mp hx).trans_le (le_abs_self x)
      simp [G, R, q, ψ, min_eq_right hx_gt.le]
    have hIio_eq : ∫ x in Set.Iio (-B), G x = ∫ u in Set.Ioi B, R u := by
      have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      have hpre : Neg.neg ⁻¹' Set.Iio (-B) = Set.Ioi B := by
        ext u; simp [Set.mem_Ioi]
      have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        hemb G (Set.Iio (-B))
      rw [hpre] at hneg
      rw [← hneg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_ge : B ≤ |u| := (Set.mem_Ioi.mp hu).le.trans (le_abs_self u)
      have hφ_neg : gaussianPDFReal 0 1 (-u) = gaussianPDFReal 0 1 u :=
        TauCeti.Probability.gaussianPDFReal_zero_neg 1 u
      have hu4 : (-u) ^ 4 = u ^ 4 := by ring
      simp [G, R, q, ψ, hu4, min_eq_right hu_ge, hφ_neg]
    have hadd := (integral_add_compl (s := Set.Icc (-B) B) measurableSet_Icc hdens_int).symm
    rw [hzero_box, zero_add, hcompl_eq,
      setIntegral_union hdisj2 measurableSet_Ioi hdens_int.integrableOn hdens_int.integrableOn,
      hIio_eq, hIoi_eq] at hadd
    linarith
  have hcoef_pos : 0 < 3 - 2 * c - B ^ 4 + 2 * c * B ^ 2 := by
    have hid : 3 - 2 * c - B ^ 4 + 2 * c * B ^ 2 =
        (2 / 5 : ℝ) * ((B ^ 2 - 7 / 4) ^ 2 + 71 / 16) := by
      simp only [c]; ring
    rw [hid]
    positivity
  have hcdf_ub := cdf_gaussianReal_neg_le_mul_millsU hB
  have herr_le : ∫ x, (q x - ψ x) ∂ν ≤ err := by
    rw [hdiff_dens, heven]
    rw [integral_tail_quartic_gaussian]
    have hmul_le := mul_le_mul_of_nonneg_left hcdf_ub hcoef_pos.le
    have hcomb :
        2 * ((1 / 4 : ℝ) * ((B ^ 3 + (3 - 2 * c) * B) * gaussianPDFReal 0 1 B +
            (3 - 2 * c - B ^ 4 + 2 * c * B ^ 2) * (gaussianPDFReal 0 1 B * millsU B))) =
          err := by
      have hd_ne : B ^ 4 + 6 * B ^ 2 + 1 ≠ 0 := by positivity
      simp only [err, c]
      rw [quarticErrFactor_def, millsU_def]
      field_simp
      ring
    linarith
  have hsub_eq : ∫ x, ψ x ∂ν = ∫ x, q x ∂ν - ∫ x, (q x - ψ x) ∂ν := by
    rw [integral_sub hq_int hψ_int]
    ring
  linarith

/-- Truncated-quartic Cramér–von Mises comparison for the symmetric ARW (`p = 1 / 2`) across
`0 ≤ α < 1` and `0 < t`: if `err ≤ main`, then
`(main - err) ^ 2 / ((11 / 210) * B ^ 7) ≤`
`measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1)`. -/
theorem arwStandardized_cvmDist_ge_quartic_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hp : (p : ℝ) = 1 / 2)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {t : ℕ} (ht : 0 < t) :
    let B : ℝ := √((1 + α) / (1 - α))
    let main : ℝ := (1 - α ^ 2) / (2 * (1 + α ^ 2))
    let err : ℝ := (1 / 2) * gaussianPDFReal 0 1 B *
      ((6 * B ^ 5 + 68 * B ^ 3 + 90 * B) / (5 * (B ^ 4 + 6 * B ^ 2 + 1)))
    err ≤ main →
      (main - err) ^ 2 / ((11 / 210 : ℝ) * B ^ 7) ≤
        measureCvmDist (P.map (arwStandardized X α t)) (gaussianReal 0 1) := by
  intro B main err herr_le
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  have hB_ge1 : 1 ≤ B := by
    refine Real.one_le_sqrt.mpr ?_
    rw [one_le_div h1a]
    linarith
  have hB0 : 0 ≤ B := by linarith
  let c : ℝ := (7 / 10 : ℝ) * B ^ 2
  let ψ : ℝ → ℝ := fun x ↦ min |x| B ^ 4 / 4 - c * min |x| B ^ 2 / 2
  let μ : Measure ℝ := P.map (arwStandardized X α t)
  let ν : Measure ℝ := gaussianReal 0 1
  have hprobP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hprobμ : IsProbabilityMeasure μ := h.isProbabilityMeasure_map_arwStandardized t
  have hm : AEMeasurable (arwStandardized X α t) P :=
    aemeasurable_arwStandardized (h.aemeasurable_walk t) α
  have hψ_cont : Continuous ψ := by fun_prop
  have hμ_int : ∫ x, ψ x ∂μ ≤ (3 / 4 - c / 2) - main := by
    rw [integral_map hm hψ_cont.aestronglyMeasurable]
    have hae_eq :
        (fun ω ↦ ψ (arwStandardized X α t ω)) =ᵐ[P]
          fun ω ↦ arwStandardized X α t ω ^ 4 / 4 - c * arwStandardized X α t ω ^ 2 / 2 := by
      filter_upwards [h.ae_abs_arwStandardized_le hα₀ hα₁ t] with ω hω
      have hmin : min |arwStandardized X α t ω| B = |arwStandardized X α t ω| := min_eq_left hω
      have ha4 : |arwStandardized X α t ω| ^ 4 = arwStandardized X α t ω ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      dsimp only [ψ]
      rw [hmin, sq_abs, ha4]
    have hi2 : Integrable (fun ω ↦ arwStandardized X α t ω ^ 2) P := by
      have heq : (fun ω ↦ arwStandardized X α t ω ^ 2) =
          fun ω ↦ ((1 - α ^ 2) / (1 - α ^ (2 * t))) * X t ω ^ 2 := by
        ext ω
        have hnn : 0 ≤ (1 - α ^ 2) / (1 - α ^ (2 * t)) :=
          div_nonneg (by nlinarith) (sub_nonneg.mpr (pow_le_one₀ hα₀ hα₁.le))
        rw [arwStandardized_apply, mul_pow, Real.sq_sqrt hnn]
      rw [heq]
      exact (arw_walk_pow_integrable h t 2).const_mul _
    have hi4 : Integrable (fun ω ↦ arwStandardized X α t ω ^ 4) P := by
      have heq : (fun ω ↦ arwStandardized X α t ω ^ 4) =
          fun ω ↦ ((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 2 * X t ω ^ 4 := by
        ext ω
        have hnn : 0 ≤ (1 - α ^ 2) / (1 - α ^ (2 * t)) :=
          div_nonneg (by nlinarith) (sub_nonneg.mpr (pow_le_one₀ hα₀ hα₁.le))
        have hsqrt4 : √((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 4 =
            ((1 - α ^ 2) / (1 - α ^ (2 * t))) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hnn]
        rw [arwStandardized_apply, mul_pow, hsqrt4]
      rw [heq]
      exact (arw_walk_pow_integrable h t 4).const_mul _
    rw [integral_congr_ae hae_eq, integral_sub (hi4.div_const 4) ((hi2.const_mul c).div_const 2),
      integral_div, integral_div, integral_const_mul,
      arwStandardized_sq_integral_eq_one h hp hα₀ hα₁ ht, mul_one]
    have h4 := arwStandardized_fourth_moment_le h hp hα₀ hα₁ ht
    have h4' : (3 - 2 * (1 - α ^ 2) / (1 + α ^ 2)) / 4 = 3 / 4 - main := by
      dsimp only [main]
      field_simp
      ring
    linarith
  have hν_int := integral_psi_gaussian_lower hB_ge1
  have hibp := fubini_quartic_ibp μ ν hB0 (c := c)
  have hdiff_ge : main - err ≤ ∫ u in Set.Icc (-B) B, (u ^ 3 - c * u) * (cdf μ u - cdf ν u) := by
    have h1 : (main - err : ℝ) ≤ (∫ x, ψ x ∂ν) - ∫ x, ψ x ∂μ := by
      dsimp only [ψ, c] at hν_int hμ_int ⊢
      change _ ≤ ∫ x, ψ x ∂ν - ∫ x, ψ x ∂μ
      have herr_eq : (1 / 2 : ℝ) * gaussianPDFReal 0 1 B * quarticErrFactor B = err := by
        simp only [err]
        rw [quarticErrFactor_def]
      linarith
    exact h1.trans_eq (by simpa [ψ, c] using hibp)
  let w : ℝ → ℝ := fun u ↦ u ^ 3 - c * u
  let d : ℝ → ℝ := fun u ↦ cdf μ u - cdf ν u
  have hw2_int : IntegrableOn (fun u ↦ w u ^ 2) (Set.Icc (-B) B) :=
    (by fun_prop : Continuous fun u ↦ w u ^ 2).continuousOn.integrableOn_Icc
  have hg_int : Integrable (fun u ↦ d u ^ 2) :=
    integrable_cdf_sub_sq_of_integrable (arwStandardized_integrable h t)
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hd2_int : IntegrableOn (fun u ↦ d u ^ 2) (Set.Icc (-B) B) := hg_int.integrableOn
  have hwd_int : IntegrableOn (fun u ↦ w u * d u) (Set.Icc (-B) B) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-B) B)) := ⟨by simp⟩
    have hm_wd :
        AEStronglyMeasurable (fun u ↦ w u * d u) (volume.restrict (Set.Icc (-B) B)) :=
      ((by fun_prop : Continuous w).measurable.mul
        ((monotone_cdf μ).measurable.sub
          (monotone_cdf ν).measurable)).aestronglyMeasurable.restrict
    refine Integrable.of_bound hm_wd (B ^ 3 + |c| * B) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu_abs : |u| ≤ B := abs_le.mpr hu
    have hd_abs : |d u| ≤ 1 := abs_le.mpr
      ⟨by linarith [cdf_nonneg μ u, cdf_le_one ν u], by linarith [cdf_nonneg ν u, cdf_le_one μ u]⟩
    have hw_abs : |w u| ≤ B ^ 3 + |c| * B := by
      calc
        |u ^ 3 - c * u| ≤ |u ^ 3| + |c * u| := abs_sub _ _
        _ = |u| ^ 3 + |c| * |u| := by rw [abs_pow, abs_mul]
        _ ≤ B ^ 3 + |c| * B := by gcongr
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hw_abs hd_abs (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hcs := sq_setIntegral_mul_le measurableSet_Icc hw2_int hd2_int hwd_int
  have hnorm : ∫ u in Set.Icc (-B) B, w u ^ 2 = (11 / 210 : ℝ) * B ^ 7 := by
    simpa [w, c] using integral_Icc_symm_quartic_norm B hB0
  have hd_le_cvm : ∫ u in Set.Icc (-B) B, d u ^ 2 ≤ measureCvmDist μ ν := by
    rw [measureCvmDist_def]
    exact setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hsq_ge : (main - err) ^ 2 ≤ (∫ u in Set.Icc (-B) B, w u * d u) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr herr_le) hdiff_ge 2
  have hden_pos : 0 < (11 / 210 : ℝ) * B ^ 7 := by
    have : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
    positivity
  have hprod_le : (main - err) ^ 2 ≤ ((11 / 210 : ℝ) * B ^ 7) * measureCvmDist μ ν := by
    calc
      (main - err) ^ 2 ≤ (∫ u in Set.Icc (-B) B, w u * d u) ^ 2 := hsq_ge
      _ ≤ (∫ u in Set.Icc (-B) B, w u ^ 2) * (∫ u in Set.Icc (-B) B, d u ^ 2) := hcs
      _ = ((11 / 210 : ℝ) * B ^ 7) * (∫ u in Set.Icc (-B) B, d u ^ 2) := by rw [hnorm]
      _ ≤ ((11 / 210 : ℝ) * B ^ 7) * measureCvmDist μ ν :=
          mul_le_mul_of_nonneg_left hd_le_cvm hden_pos.le
  exact (div_le_iff₀' hden_pos).mpr hprod_le

end QuarticComparison

end ProbabilityTheory

end Papers.arxiv_2503_12775
