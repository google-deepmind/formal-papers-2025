module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.ForceBootstrap
public import Papers.arxiv_2509_08072.Scattering

import PaperLib.Analysis.KineticTransport.KernelInterpolation
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Small-Data Global Existence and Unconditional Uniqueness (`arXiv:2509.08072v1`)

Picard iteration, Bielecki contraction, unconditional uniqueness, uniform spatial equicontinuity
and uniform convergence of force-field Jacobians, Theorem 1.1 (`T1`) for small-data global
classical solutions of the 3D relativistic and non-relativistic Vlasov equations ($1 \le c \le
\infty$) under standard Lean axioms, and a nontrivial $C^\infty_c$ initial data witness.

## Main declarations

- `picardForceField`, `picardAmplitude`, `isDecayingForceField_picardForceField`: Picard iteration
  and uniform-in-$c$ dispersive decay closure.
- `fieldSupDiff`, `norm_charFlow_sub_le_of_fieldSupDiff`,
  `norm_selfForceField_perturbedFlowDist_sub_le`, `eq_of_isClassicalVlasovSol`: characteristic
  comparison, Bielecki contraction, and unconditional uniqueness of classical Vlasov solutions.
- `globalExistenceThreshold`, `exists_unique_global_classicalVlasovSol`,
  `scattering_of_globalExistenceThreshold`: global existence, unconditional uniqueness (`T1`), and
  combined `T1 + T2` scattering corollary.
- `exists_nonzero_compactSupport_smallData_vlasovSol`: nontrivial $C^\infty_c$ small-data witness.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 1.2 (Theorem 1.1), lines 207--218.
- Section 4.1 (Global existence and uniqueness), lines 853--963.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Picard Iteration and Uniform-in-$c$ Dispersive Decay -/

section PicardIteration

/-- Picard force-field sequence $\{E_c^{(n)}\}_{n \in \mathbb{N}}$ starting from $E_c^{(0)} = 0$
and iterating $E_c^{(n+1)} = \beta \nabla w * \rho_{f_c^{(n)}}$. -/
@[expose, nolint defsWithUnderscore]
def picardForceField (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ) (f₀ : E3 → E3 → ℝ) :
    ℕ → ℝ → E3 → E3
  | 0 => fun _ _ ↦ 0
  | n + 1 => selfForceField β w (perturbedFlowDist c (picardForceField c β w f₀ n) f₀)

lemma picardForceField_zero_def (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ) (f₀ : E3 → E3 → ℝ) :
    picardForceField c β w f₀ 0 = fun _ _ ↦ 0 := rfl
lemma picardForceField_succ_def (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ) (f₀ : E3 → E3 → ℝ)
    (n : ℕ) : picardForceField c β w f₀ (n + 1) =
      selfForceField β w (perturbedFlowDist c (picardForceField c β w f₀ n) f₀) := rfl
@[simp, grind =] lemma picardForceField_zero (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ)
    (f₀ : E3 → E3 → ℝ) (t : ℝ) (x : E3) : picardForceField c β w f₀ 0 t x = 0 := rfl
@[simp, grind =] lemma picardForceField_succ (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ)
    (f₀ : E3 → E3 → ℝ) (n : ℕ) (t : ℝ) (x : E3) : picardForceField c β w f₀ (n + 1) t x =
      selfForceField β w (perturbedFlowDist c (picardForceField c β w f₀ n) f₀) t x := rfl

/-- Uniform-in-$c$ dispersive amplitude $\eta_0(\alpha) =
\min\bigl(\alpha / 2,\, (2 C_W(\alpha))^{-1}\bigr) > 0$. -/
@[expose, nolint defsWithUnderscore] def picardAmplitude (α : ℝ) : ℝ :=
  min (α / 2) (1 / (2 * waveOpDerivConst α))

lemma picardAmplitude_def :
    picardAmplitude = fun α ↦ min (α / 2) (1 / (2 * waveOpDerivConst α)) := rfl
@[simp, grind =] lemma picardAmplitude_apply (α : ℝ) :
    picardAmplitude α = min (α / 2) (1 / (2 * waveOpDerivConst α)) := rfl

/-- Strict positivity `0 < picardAmplitude α` for `1 < α`. -/
lemma picardAmplitude_pos {α : ℝ} (hα : 1 < α) : 0 < picardAmplitude α := by
  have hC := waveOpDerivConst_pos hα; rw [picardAmplitude_apply]
  exact lt_min (by linarith) (by positivity)

/-- Amplitude bound `picardAmplitude α ≤ α / 2`. -/
lemma picardAmplitude_le_half_alpha (α : ℝ) : picardAmplitude α ≤ α / 2 := min_le_left _ _

/-- Amplitude bound `picardAmplitude α ≤ α` for `0 ≤ α`. -/
lemma picardAmplitude_le_alpha {α : ℝ} (hα : 0 ≤ α) : picardAmplitude α ≤ α :=
  (picardAmplitude_le_half_alpha α).trans (by linarith)

/-- Smallness bound `waveOpDerivConst α * picardAmplitude α ≤ 1 / 2` for `1 < α`. -/
lemma waveOpDerivConst_mul_picardAmplitude_le {α : ℝ} (hα : 1 < α) :
    waveOpDerivConst α * picardAmplitude α ≤ 1 / 2 := by
  have hC := waveOpDerivConst_pos hα
  calc waveOpDerivConst α * picardAmplitude α
      ≤ waveOpDerivConst α * (1 / (2 * waveOpDerivConst α)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    _ = 1 / 2 := by field_simp [hC.ne']

/-- Uniform-in-$c$ inductive dispersive decay for every Picard iterate `picardForceField`. -/
theorem isDecayingForceField_picardForceField {c : WithTop ℝ} {α C_w η₀ s η : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {β : ℝ}
    (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀) (n : ℕ) :
    IsDecayingForceField α η₀ (picardForceField c β w f₀ n) := by
  induction n with
  | zero =>
    have hfd : (fun q : ℝ × E3 ↦ fderiv ℝ (picardForceField c β w f₀ 0 q.1) q.2) = fun _ ↦ 0 := by
      ext q v; simp [picardForceField_zero_def]
    refine ⟨continuous_const, fun _ ↦ contDiff_const, hfd ▸ continuous_const, fun t ht x y ↦ ?_⟩
    simp [picardForceField_zero_def, hη₀_nn]
  | succ n ih =>
    rw [picardForceField_succ_def]
    exact (isDecayingForceField_selfForceField_perturbedFlowDist hc hα hs hη₀_le hsmall hK ih hf₀
      β).mono hboot

end PicardIteration

/-! ### 2. Characteristic Comparison, Bielecki Contraction, and Unconditional Uniqueness -/

section BieleckiContraction

/-- Spatial $L^\infty$ difference $\sup_{x \in \mathbb{R}^3} \|E_1(\tau, x) - E_2(\tau, x)\|$
between two force fields at time $\tau$. -/
@[expose, nolint defsWithUnderscore] def fieldSupDiff (E₁ E₂ : ℝ → E3 → E3) (τ : ℝ) : ℝ :=
  sSup (Set.range fun x : E3 ↦ ‖E₁ τ x - E₂ τ x‖)

lemma fieldSupDiff_def (E₁ E₂ : ℝ → E3 → E3) :
    fieldSupDiff E₁ E₂ = fun τ ↦ sSup (Set.range fun x : E3 ↦ ‖E₁ τ x - E₂ τ x‖) := rfl
@[simp, grind =] lemma fieldSupDiff_apply (E₁ E₂ : ℝ → E3 → E3) (τ : ℝ) :
    fieldSupDiff E₁ E₂ τ = sSup (Set.range fun x : E3 ↦ ‖E₁ τ x - E₂ τ x‖) := rfl

private lemma bddAbove_fieldSupDiff_of_le {E₁ E₂ : ℝ → E3 → E3} {τ M : ℝ}
    (hM : ∀ x : E3, ‖E₁ τ x - E₂ τ x‖ ≤ M) : BddAbove (Set.range fun x : E3 ↦ ‖E₁ τ x - E₂ τ x‖) :=
  ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩
private lemma fieldSupDiff_nonneg {E₁ E₂ : ℝ → E3 → E3} {τ M : ℝ}
    (hM : ∀ x : E3, ‖E₁ τ x - E₂ τ x‖ ≤ M) : 0 ≤ fieldSupDiff E₁ E₂ τ :=
  le_csSup_of_le (bddAbove_fieldSupDiff_of_le hM) ⟨0, rfl⟩ (norm_nonneg _)
private lemma norm_sub_le_fieldSupDiff {E₁ E₂ : ℝ → E3 → E3} {τ M : ℝ}
    (hM : ∀ x : E3, ‖E₁ τ x - E₂ τ x‖ ≤ M) (x : E3) : ‖E₁ τ x - E₂ τ x‖ ≤ fieldSupDiff E₁ E₂ τ :=
  le_csSup (bddAbove_fieldSupDiff_of_le hM) ⟨x, rfl⟩
private lemma fieldSupDiff_le_of_forall {E₁ E₂ : ℝ → E3 → E3} {τ B : ℝ}
    (hle : ∀ x : E3, ‖E₁ τ x - E₂ τ x‖ ≤ B) : fieldSupDiff E₁ E₂ τ ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle x)

private lemma intervalIntegrable_fieldSupDiff {E₁ E₂ : ℝ → E3 → E3}
    (hE₁ : IsCompactBoundedForceField E₁) (hE₂ : IsCompactBoundedForceField E₂)
    {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fieldSupDiff E₁ E₂) volume 0 t := by
  obtain ⟨M₁, _, hM₁⟩ := hE₁.exists_bounds hT
  obtain ⟨M₂, _, hM₂⟩ := hE₂.exists_bounds hT
  have hB : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₁ τ x - E₂ τ x‖ ≤ M₁ + M₂ := fun τ hτ x ↦
    (norm_sub_le _ _).trans (add_le_add (hM₁ τ hτ x).1 (hM₂ τ hτ x).1)
  have hmeas : Measurable (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) := by
    refine measurable_of_Ioi fun a ↦ ?_
    let U : Set ℝ := ⋃ x : E3, {τ : ℝ | a < ‖E₁ (max τ 0) x - E₂ (max τ 0) x‖}
    have hU : IsOpen U := isOpen_iUnion fun x ↦ isOpen_lt continuous_const
      (((hE₁.continuous_clamp.comp (continuous_id.prodMk continuous_const)).sub
        (hE₂.continuous_clamp.comp (continuous_id.prodMk continuous_const))).norm)
    have hmem : ∀ τ ∈ Set.Icc 0 T, a < fieldSupDiff E₁ E₂ τ ↔ τ ∈ U := fun τ hτ ↦ by
      rw [fieldSupDiff_apply, lt_csSup_iff (bddAbove_fieldSupDiff_of_le (hB τ hτ))
        (Set.range_nonempty _)]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range, exists_exists_eq_and, U,
        max_eq_left hτ.1]
    by_cases ha : a < 0
    · rw [show (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) ⁻¹' Set.Ioi a = Set.univ by
        ext τ; by_cases hτ : τ ∈ Set.Icc 0 T
        · simpa [Set.indicator_of_mem hτ] using ha.trans_le (fieldSupDiff_nonneg (hB τ hτ))
        · simpa [Set.indicator_of_notMem hτ] using ha]
      exact MeasurableSet.univ
    · rw [show (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) ⁻¹' Set.Ioi a =
          Set.Icc 0 T ∩ U by
        ext τ; by_cases hτ : τ ∈ Set.Icc 0 T
        · simp only [Set.mem_preimage, Set.mem_Ioi, Set.indicator_of_mem hτ, Set.mem_inter_iff,
            hτ, true_and]; exact hmem τ hτ
        · simpa [Set.indicator_of_notMem hτ, hτ] using ha]
      exact measurableSet_Icc.inter hU.measurableSet
  have hint : IntegrableOn (Set.indicator (Set.Icc 0 T) (fieldSupDiff E₁ E₂)) (Set.Icc 0 T)
      volume := IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable (M₁ + M₂)
    (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ ↦ by
      rw [Set.indicator_of_mem hτ, Real.norm_of_nonneg (fieldSupDiff_nonneg (hB τ hτ))]
      exact fieldSupDiff_le_of_forall (hB τ hτ))
  have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
    ((hint.mono_set hsub).congr_fun (fun τ hτ ↦ Set.indicator_of_mem (hsub hτ) _)
      measurableSet_Ioc)

private lemma norm_relativisticVelocity_sub_le_two (c : WithTop ℝ) (p₁ p₂ : E3) :
    ‖KineticTransport.relativisticVelocity c p₁ - KineticTransport.relativisticVelocity c p₂‖ ≤
      2 * ‖p₁ - p₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun q _ ↦ (KineticTransport.contDiff_relativisticVelocity c).differentiable (by simp) q)
    (fun q _ ↦ by
      rw [(KineticTransport.hasFDerivAt_relativisticVelocity c q).fderiv]
      exact (KineticTransport.norm_relativisticJacobian_le c q).trans (mul_le_of_le_one_right
        zero_le_two (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c q))))
    (mem_univ p₂) (mem_univ p₁)

theorem norm_charFlow_sub_le_of_fieldSupDiff {E₁ E₂ : ℝ → E3 → E3}
    (hE₁ : IsCompactBoundedForceField E₁) (hE₂ : IsCompactBoundedForceField E₂)
    (c : WithTop ℝ) {T M L t : ℝ} (hT : 0 ≤ T) (hL_nn : 0 ≤ L)
    (hB₁ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₁ τ x‖ ≤ M ∧ ‖fderiv ℝ (E₁ τ) x‖ ≤ L)
    (hB₂ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₂ τ x‖ ≤ M ∧ ‖fderiv ℝ (E₂ τ) x‖ ≤ L)
    (ht : t ∈ Set.Icc 0 T) (y p : E3) :
    ‖charFlow c E₁ 0 t y p - charFlow c E₂ 0 t y p‖ ≤
      Real.exp ((1 + L) * T) * ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ := by
  have hE₂_lip : ∀ τ ∈ Set.Icc 0 T, ∀ x₁ x₂ : E3, ‖E₂ τ x₁ - E₂ τ x₂‖ ≤ L * ‖x₁ - x₂‖ :=
    fun τ hτ x₁ x₂ ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hE₂.contDiff hτ.1).differentiable one_ne_zero x)
      (fun x _ ↦ (hB₂ τ hτ x).2) (mem_univ x₂) (mem_univ x₁)
  let u₁ : ℝ → E3 := fun σ ↦ charX c E₁ (t - σ) t y p - charX c E₂ (t - σ) t y p
  let u₂ : ℝ → E3 := fun σ ↦ charP c E₁ (t - σ) t y p - charP c E₂ (t - σ) t y p
  let u₁' : ℝ → E3 := fun σ ↦ -(KineticTransport.relativisticVelocity c
      (charP c E₁ (t - σ) t y p) -
    KineticTransport.relativisticVelocity c (charP c E₂ (t - σ) t y p))
  let u₂' : ℝ → E3 := fun σ ↦ -(E₁ (max (t - σ) 0) (charX c E₁ (t - σ) t y p) -
    E₂ (max (t - σ) 0) (charX c E₂ (t - σ) t y p))
  have ht_sub : ∀ σ : ℝ, HasDerivAt (fun r : ℝ ↦ t - r) (-1) σ := fun σ ↦
    ((hasDerivAt_id σ).const_sub t).congr_deriv (by simp)
  have hu₁_deriv : ∀ σ : ℝ, HasDerivAt u₁ (u₁' σ) σ := fun σ ↦
    (((hasDerivAt_charX hE₁ c (t - σ) t y p).scomp σ (ht_sub σ)).sub
      ((hasDerivAt_charX hE₂ c (t - σ) t y p).scomp σ (ht_sub σ))).congr_deriv
        (by simp only [u₁', neg_smul, one_smul]; abel)
  have hu₂_deriv : ∀ σ : ℝ, HasDerivAt u₂ (u₂' σ) σ := fun σ ↦
    (((hasDerivAt_charP hE₁ c (t - σ) t y p).scomp σ (ht_sub σ)).sub
      ((hasDerivAt_charP hE₂ c (t - σ) t y p).scomp σ (ht_sub σ))).congr_deriv
        (by simp only [u₂', neg_smul, one_smul]; abel)
  have hP_cont : ∀ E', IsCompactBoundedForceField E' →
      Continuous (fun σ ↦ charP c E' (t - σ) t y p) := fun E' hE' ↦
    continuous_iff_continuousAt.mpr fun σ ↦
      ((hasDerivAt_charP hE' c (t - σ) t y p).scomp σ (ht_sub σ)).continuousAt
  have hX_cont : ∀ E', IsCompactBoundedForceField E' →
      Continuous (fun σ ↦ charX c E' (t - σ) t y p) := fun E' hE' ↦
    continuous_iff_continuousAt.mpr fun σ ↦
      ((hasDerivAt_charX hE' c (t - σ) t y p).scomp σ (ht_sub σ)).continuousAt
  have hu₁_cont : Continuous u₁ :=
    continuous_iff_continuousAt.mpr fun σ ↦ (hu₁_deriv σ).continuousAt
  have hu₂_cont : Continuous u₂ :=
    continuous_iff_continuousAt.mpr fun σ ↦ (hu₂_deriv σ).continuousAt
  have hu₁'_cont : Continuous u₁' :=
    (((KineticTransport.contDiff_relativisticVelocity c).continuous.comp (hP_cont E₁ hE₁)).sub
      ((KineticTransport.contDiff_relativisticVelocity c).continuous.comp (hP_cont E₂ hE₂))).neg
  have hu₂'_cont : Continuous u₂' :=
    ((hE₁.continuous_clamp.comp ((continuous_const.sub continuous_id).prodMk
      (hX_cont E₁ hE₁))).sub (hE₂.continuous_clamp.comp
        ((continuous_const.sub continuous_id).prodMk (hX_cont E₂ hE₂)))).neg
  have hint_d_rev : IntervalIntegrable (fun σ ↦ fieldSupDiff E₁ E₂ (t - σ)) volume 0 t := by
    simpa only [sub_zero, sub_self] using
      ((intervalIntegrable_fieldSupDiff hE₁ hE₂ hT ht).comp_sub_left t).symm
  have hε_bound : ∀ {ε : ℝ}, 0 < ε → Real.sqrt (‖u₁ t‖ ^ 2 + ‖u₂ t‖ ^ 2 + ε ^ 2) ≤
      Real.exp ((1 + L) * T) * (ε + ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ) := fun {ε} hε ↦ by
    let R : ℝ → ℝ := fun σ ↦ Real.sqrt (‖u₁ σ‖ ^ 2 + ‖u₂ σ‖ ^ 2 + ε ^ 2)
    have hR_pos : ∀ σ : ℝ, 0 < R σ := fun σ ↦ Real.sqrt_pos.mpr (by positivity)
    let R' : ℝ → ℝ := fun σ ↦ (⟪u₁ σ, u₁' σ⟫ + ⟪u₂ σ, u₂' σ⟫) / R σ
    have hsq_d : ∀ {f f' : ℝ → E3} {σ : ℝ}, HasDerivAt f (f' σ) σ →
        HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (2 * ⟪f σ, f' σ⟫) σ := fun hd ↦ by
      simpa only [real_inner_self_eq_norm_sq] using
        (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm, ← two_mul])
    have hR_deriv : ∀ σ : ℝ, HasDerivAt R (R' σ) σ := fun σ ↦
      ((((hsq_d (hu₁_deriv σ)).add (hsq_d (hu₂_deriv σ))).add_const (ε ^ 2)).sqrt
        (ne_of_gt (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (sq_pos_of_pos hε)))).congr_deriv (by
        change (2 * ⟪u₁ σ, u₁' σ⟫ + 2 * ⟪u₂ σ, u₂' σ⟫) / (2 * R σ) = R' σ
        dsimp only [R']; field_simp)
    have hR_cont : Continuous R :=
      ((hu₁_cont.norm.pow 2).add (hu₂_cont.norm.pow 2) |>.add continuous_const).sqrt
    have hR'_cont : Continuous R' :=
      ((hu₁_cont.inner hu₁'_cont).add (hu₂_cont.inner hu₂'_cont)).div hR_cont fun σ ↦ (hR_pos σ).ne'
    let ψ : ℝ → ℝ := fun σ ↦ Real.exp (-(1 + L) * σ) * R σ
    let ψ' : ℝ → ℝ := fun σ ↦ Real.exp (-(1 + L) * σ) * (R' σ - (1 + L) * R σ)
    have hψ_deriv : ∀ σ : ℝ, HasDerivAt ψ (ψ' σ) σ := fun σ ↦
      ((((Real.hasDerivAt_exp (-(1 + L) * σ)).comp σ ((hasDerivAt_id σ).const_mul (-(1 + L)))).mul
        (hR_deriv σ)).congr_deriv
          (by dsimp only [ψ']; simp only [Function.comp_apply, mul_one]; ring))
    have hψ'_cont : Continuous ψ' := (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul (hR'_cont.sub (continuous_const.mul hR_cont))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hψ_deriv σ)
      (hψ'_cont.intervalIntegrable 0 t)
    have hψ'_le : ∀ σ ∈ Set.Icc 0 t, ψ' σ ≤ fieldSupDiff E₁ E₂ (t - σ) := fun σ hσ ↦ by
      have hts : t - σ ∈ Set.Icc 0 T := ⟨by linarith [hσ.2], by linarith [hσ.1, ht.2]⟩
      have hB : ∀ x : E3, ‖E₁ (t - σ) x - E₂ (t - σ) x‖ ≤ M + M := fun x ↦
        (norm_sub_le _ _).trans (add_le_add (hB₁ _ hts x).1 (hB₂ _ hts x).1)
      have hu₁'_le : ‖u₁' σ‖ ≤ 2 * ‖u₂ σ‖ := by
        dsimp only [u₁', u₂]; rw [norm_neg]; exact norm_relativisticVelocity_sub_le_two c _ _
      have hu₂'_le : ‖u₂' σ‖ ≤ fieldSupDiff E₁ E₂ (t - σ) + L * ‖u₁ σ‖ := by
        dsimp only [u₂', u₁]; rw [norm_neg, max_eq_left hts.1]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (E₂ (t - σ) (charX c E₁ (t - σ) t y p)) _).trans
          (add_le_add (norm_sub_le_fieldSupDiff hB _) (hE₂_lip (t - σ) hts _ _))
      have hR_ge₂ : ‖u₂ σ‖ ≤ R σ :=
        Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u₁ σ‖, sq_nonneg ε])
      have hR_sq : 2 * (‖u₁ σ‖ * ‖u₂ σ‖) ≤ R σ ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (‖u₁ σ‖ - ‖u₂ σ‖), sq_nonneg ε]
      have hd_nn : 0 ≤ fieldSupDiff E₁ E₂ (t - σ) := fieldSupDiff_nonneg hB
      have hR'_le : R' σ - (1 + L) * R σ ≤ fieldSupDiff E₁ E₂ (t - σ) := by
        have h1 : ‖u₁ σ‖ * ‖u₁' σ‖ ≤ 2 * (‖u₁ σ‖ * ‖u₂ σ‖) := by
          nlinarith [norm_nonneg (u₁ σ), hu₁'_le]
        have h2 : ‖u₂ σ‖ * ‖u₂' σ‖ ≤ R σ * fieldSupDiff E₁ E₂ (t - σ) + L * (‖u₁ σ‖ * ‖u₂ σ‖) := by
          have := mul_le_mul_of_nonneg_left hu₂'_le (norm_nonneg (u₂ σ))
          nlinarith [mul_le_mul_of_nonneg_right hR_ge₂ hd_nn]
        have hL_prod : L * (‖u₁ σ‖ * ‖u₂ σ‖) ≤ L * R σ ^ 2 := mul_le_mul_of_nonneg_left
          (by nlinarith [hR_sq, norm_nonneg (u₁ σ), norm_nonneg (u₂ σ)]) hL_nn
        dsimp only [R']; rw [sub_le_iff_le_add, div_le_iff₀ (hR_pos σ)]
        linarith [real_inner_le_norm (u₁ σ) (u₁' σ), real_inner_le_norm (u₂ σ) (u₂' σ)]
      rcases le_total (R' σ - (1 + L) * R σ) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans hd_nn
      · exact (mul_le_of_le_one_left hpos (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ.1))).trans hR'_le
    have hint_le : ψ t - ψ 0 ≤ ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ := by
      have h1 : ψ t - ψ 0 ≤ ∫ σ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ (t - σ) := by
        rw [← hftc]; exact intervalIntegral.integral_mono_on ht.1
          (hψ'_cont.intervalIntegrable 0 t) hint_d_rev hψ'_le
      simpa only [sub_self, sub_zero] using h1.trans_eq
        (intervalIntegral.integral_comp_sub_left (fieldSupDiff E₁ E₂) t)
    have hψ0 : ψ 0 = ε := by simp [ψ, R, u₁, u₂, Real.sqrt_sq hε.le]
    have hle : R t ≤ Real.exp ((1 + L) * t) * (ε + ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ) := by
      simpa only [ψ, ← mul_assoc, ← Real.exp_add, show (1 + L) * t + -(1 + L) * t = 0 by ring,
        Real.exp_zero, one_mul] using mul_le_mul_of_nonneg_left
          (show ψ t ≤ ε + ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ by linarith)
          (Real.exp_pos ((1 + L) * t)).le
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ :=
      intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦ fieldSupDiff_nonneg fun x ↦
        (norm_sub_le _ _).trans (add_le_add (hB₁ τ ⟨hτ.1, hτ.2.trans ht.2⟩ x).1
          (hB₂ τ ⟨hτ.1, hτ.2.trans ht.2⟩ x).1)
    exact hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity))) (add_nonneg hε.le hint_nn))
  have hnorm_eq : ‖charFlow c E₁ 0 t y p - charFlow c E₂ 0 t y p‖ = max ‖u₁ t‖ ‖u₂ t‖ := by
    rw [Prod.norm_def]
    simp only [u₁, u₂, sub_self, charX_apply, charP_apply, Prod.fst_sub, Prod.snd_sub]
  by_contra hlt; push Not at hlt
  set δ := ‖charFlow c E₁ 0 t y p - charFlow c E₂ 0 t y p‖ -
    Real.exp ((1 + L) * T) * ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ
  have hδ : 0 < δ := sub_pos.mpr hlt
  set ε := δ / (2 * Real.exp ((1 + L) * T))
  have hmax : ‖charFlow c E₁ 0 t y p - charFlow c E₂ 0 t y p‖ ≤
      Real.sqrt (‖u₁ t‖ ^ 2 + ‖u₂ t‖ ^ 2 + ε ^ 2) :=
    hnorm_eq.symm ▸ max_le (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u₂ t‖, sq_nonneg ε]))
      (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖u₁ t‖, sq_nonneg ε]))
  have h1 := hmax.trans (hε_bound (by positivity))
  have h2 : Real.exp ((1 + L) * T) * ε = δ / 2 := by dsimp [ε]; field_simp
  linarith

private lemma norm_charFlow_sub_free_le {E : ℝ → E3 → E3} (hE : IsCompactBoundedForceField E)
    (c : WithTop ℝ) {T M t : ℝ} (hT : 0 ≤ T) (hM_nn : 0 ≤ M)
    (hB : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E τ x‖ ≤ M) (ht : t ∈ Set.Icc 0 T) (y p : E3) :
    ‖charFlow c E 0 t y p - (y - t • KineticTransport.relativisticVelocity c p, p)‖ ≤
      max (T * M) (2 * T ^ 2 * M) := by
  have hP : ∀ s ∈ Set.Icc 0 t, ‖charP c E s t y p - p‖ ≤ T * M := fun s hs ↦ by
    rw [charP_eq_integral hE c hs.1 ht.1 y p, sub_sub_cancel_left, norm_neg]
    exact ((intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [uIoc_of_le hs.2] at hτ; exact hB τ ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩ _).trans
      (mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1, ht.2]) hM_nn)).trans_eq
      (mul_comm _ _)
  have hX0 : ‖charX c E 0 t y p - (y - t • KineticTransport.relativisticVelocity c p)‖ ≤
      2 * T ^ 2 * M := by
    rw [charX_eq_integral hE c y p]
    have hv_cont :
        Continuous (fun τ ↦ KineticTransport.relativisticVelocity c (charP c E τ t y p)) :=
      (KineticTransport.contDiff_relativisticVelocity c).continuous.comp
        (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_charP hE c τ t y p).continuousAt)
    rw [show (y - ∫ τ in (0 : ℝ)..t, KineticTransport.relativisticVelocity c (charP c E τ t y p)) -
          (y - t • KineticTransport.relativisticVelocity c p) =
        -(∫ τ in (0 : ℝ)..t, KineticTransport.relativisticVelocity c (charP c E τ t y p) -
          KineticTransport.relativisticVelocity c p) by
      rw [intervalIntegral.integral_sub (hv_cont.intervalIntegrable 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero]; module, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [uIoc_of_le ht.1] at hτ
      exact (norm_relativisticVelocity_sub_le_two c _ _).trans
        (mul_le_mul_of_nonneg_left (hP τ ⟨hτ.1.le, hτ.2⟩) zero_le_two)).trans ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring)
  rw [Prod.norm_def, Prod.mk_sub_mk]
  exact max_le (hX0.trans (le_max_right _ _)) ((hP 0 ⟨le_rfl, ht.1⟩).trans (le_max_left _ _))

private lemma integrable_and_bound_momentumAverage_perturbedFlowDist {E : ℝ → E3 → E3}
    (hE : IsCompactBoundedForceField E) (c : WithTop ℝ) {s η : ℝ} (hs : 3 < s)
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀) (t : ℝ) :
    (∀ y : E3, Integrable (fun p : E3 ↦ perturbedFlowDist c E f₀ t y p) volume) ∧
    ∃ C : ℝ, ∀ y : E3, |momentumAverage (perturbedFlowDist c E f₀ t) y| ≤ C := by
  have hB₅ := hf₀.five_bounds (by linarith)
  obtain ⟨R₀, _, hR₀_nn, _, hRD₀⟩ := exists_compact_finiteWaveOpInv_bounds hE c (abs_nonneg t)
  have ht_m : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hp5 := integrable_jb_neg_rpow_E3 (r := 5) (by norm_num)
  have hpt : ∀ y p : E3, ‖perturbedFlowDist c E f₀ t y p‖ ≤
      ((1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0) * TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ) :=
    fun y p ↦ by
      rw [perturbedFlowDist_eq_wavePullbackDist, wavePullbackDist_apply]
      exact norm_comp_waveOp_le_japaneseBracket_neg_five hR₀_nn (hRD₀ t ht_m _).1 (H := f₀)
        (by rw [Real.norm_eq_abs]; exact (hB₅.choose_spec _ _).1)
  have hint : ∀ y : E3, Integrable (fun p : E3 ↦ perturbedFlowDist c E f₀ t y p) volume :=
    fun y ↦ (hp5.const_mul ((1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0)).mono'
      (hf₀.contDiff.continuous.comp ((contDiff_charFlow hE c 0 t).continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable (ae_of_all _ (hpt y))
  refine ⟨hint, (1 + R₀) ^ (5 : ℝ) * max hB₅.choose 0 *
      ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ), fun y ↦ ?_⟩
  rw [momentumAverage_apply, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono (hint y).norm
    (hp5.const_mul _) (hpt y)).trans_eq (integral_const_mul _ _))

/-- Explicit Bielecki contraction constant $A_T$ on $[0, T]$ for `selfForceField` difference. -/
@[expose, nolint defsWithUnderscore] def bieleckiLipConst (α C_w s η β T M L : ℝ) : ℝ :=
  let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  let I_s := ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)
  let J_9 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)
  let R_T := max (T * M) (2 * T ^ 2 * M)
  |β| * K_interp * I_s ^ ((2 - α) / 3) * J_9 * (1 + R_T) ^ (s + 9) * η * Real.exp ((1 + L) * T)

lemma bieleckiLipConst_def : bieleckiLipConst = fun α C_w s η β T M L ↦
    let K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
    let I_s := ∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)
    let J_9 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)
    let R_T := max (T * M) (2 * T ^ 2 * M)
    |β| * K_interp * I_s ^ ((2 - α) / 3) * J_9 * (1 + R_T) ^ (s + 9) * η *
      Real.exp ((1 + L) * T) := rfl

@[simp, grind =] lemma bieleckiLipConst_apply (α C_w s η β T M L : ℝ) :
    bieleckiLipConst α C_w s η β T M L =
      |β| * (2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1) *
        (∫ x : E3, TauCeti.PDE.japaneseBracket x ^ (-s)) ^ ((2 - α) / 3) *
        (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)) *
        (1 + max (T * M) (2 * T ^ 2 * M)) ^ (s + 9) * η * Real.exp ((1 + L) * T) := rfl

/-- Bielecki $L^\infty([0, T] \times \mathbb{R}^3)$ contraction estimate for the self-consistent
force-field operator `E ↦ selfForceField β w (perturbedFlowDist c E f₀)` on any two
`IsCompactBoundedForceField`s bounded by `(M, L)` on `[0, T]`. -/
theorem norm_selfForceField_perturbedFlowDist_sub_le {c : WithTop ℝ} {α C_w s η β T M L : ℝ}
    (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {E₁ E₂ : ℝ → E3 → E3} (hE₁ : IsCompactBoundedForceField E₁)
    (hE₂ : IsCompactBoundedForceField E₂) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hT : 0 ≤ T) (hM_nn : 0 ≤ M) (hL_nn : 0 ≤ L)
    (hB₁ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₁ τ x‖ ≤ M ∧ ‖fderiv ℝ (E₁ τ) x‖ ≤ L)
    (hB₂ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₂ τ x‖ ≤ M ∧ ‖fderiv ℝ (E₂ τ) x‖ ≤ L)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : E3) :
    ‖selfForceField β w (perturbedFlowDist c E₁ f₀) t x -
        selfForceField β w (perturbedFlowDist c E₂ f₀) t x‖ ≤
      bieleckiLipConst α C_w s η β T M L * ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ := by
  have hα0 : 0 < α := by linarith [hK.1]
  have hα2 : α < 2 := hK.2.1; have hC_nn : 0 ≤ C_w := hK.2.2.1.le; have hη_nn : 0 ≤ η := hf₀.nonneg
  set R_T := max (T * M) (2 * T ^ 2 * M)
  have hRT_nn : 0 ≤ R_T := le_max_of_le_left (mul_nonneg hT hM_nn)
  set D := ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
    fieldSupDiff_nonneg fun z ↦ (norm_sub_le _ _).trans
      (add_le_add (hB₁ τ ⟨hτ.1, hτ.2.trans ht.2⟩ z).1 (hB₂ τ ⟨hτ.1, hτ.2.trans ht.2⟩ z).1)
  set C₀ := (1 + R_T) ^ (s + 9) * η * Real.exp ((1 + L) * T) * D
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hpt_f : ∀ y p : E3,
      |perturbedFlowDist c E₁ f₀ t y p - perturbedFlowDist c E₂ f₀ t y p| ≤ C₀ *
        TauCeti.PDE.japaneseBracket (y - t • KineticTransport.relativisticVelocity c p) ^ (-s) *
          TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := fun y p ↦ by
    set q₀ := (y - t • KineticTransport.relativisticVelocity c p, p)
    have hgrad_b : ∀ q ∈ Metric.closedBall q₀ R_T, ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
        (1 + R_T) ^ (s + 9) * η *
          TauCeti.PDE.japaneseBracket (y - t • KineticTransport.relativisticVelocity c p) ^ (-s) *
          TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) := fun q hq ↦ by
      have hnc := (norm_comp_waveOp_le_japaneseBracket_neg hRT_nn (by linarith : 0 ≤ s)
        (by norm_num : (0 : ℝ) ≤ 9) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq)
        (B := η) (H := fun u v ↦ fderiv ℝ (Function.uncurry f₀) (u, v)) (by
          rw [show (9 : ℝ) = (9 : ℕ) from rfl, Real.rpow_natCast, Prod.mk.eta]
          linarith [hf₀.2.2 q.1 q.2, mul_nonneg (mul_nonneg (Real.rpow_nonneg
            (TauCeti.PDE.japaneseBracket_nonneg q.1) s) (pow_nonneg
            (TauCeti.PDE.japaneseBracket_nonneg q.2) 8)) (abs_nonneg (f₀ q.1 q.2))])).2
      rw [max_eq_left hη_nn] at hnc; exact hnc.trans_eq (by ring)
    have hmv := (convex_closedBall q₀ R_T).norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ hf₀.contDiff.differentiable one_ne_zero q) hgrad_b
      (by rw [Metric.mem_closedBall, dist_eq_norm]
          exact norm_charFlow_sub_free_le hE₂ c hT hM_nn (fun τ hτ z ↦ (hB₂ τ hτ z).1) ht y p)
      (by rw [Metric.mem_closedBall, dist_eq_norm]
          exact norm_charFlow_sub_free_le hE₁ c hT hM_nn (fun τ hτ z ↦ (hB₁ τ hτ z).1) ht y p)
    have hflow := norm_charFlow_sub_le_of_fieldSupDiff hE₁ hE₂ c hT hL_nn hB₁ hB₂ ht y p
    have hcoeff_nn : 0 ≤ (1 + R_T) ^ (s + 9) * η *
        TauCeti.PDE.japaneseBracket (y - t • KineticTransport.relativisticVelocity c p) ^ (-s) *
        TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hη_nn)
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _))
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)
    exact ((hmv.trans (mul_le_mul_of_nonneg_left hflow hcoeff_nn)).trans_eq
      (by dsimp only [C₀, D]; ring))
  set I_s := ∫ u : E3, TauCeti.PDE.japaneseBracket u ^ (-s)
  set J_9 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)
  have hI_nn : 0 ≤ I_s := (integral_japaneseBracket_neg_rpow_pos hs).le
  have hJ_nn : 0 ≤ J_9 := (integral_japaneseBracket_neg_rpow_pos (by norm_num)).le
  have hp9_int := integrable_jb_neg_rpow_E3 (r := 9) (by norm_num)
  have hf₀_int : Integrable (Function.uncurry f₀) volume :=
    (integral_le_jb_prod_five hs hf₀.contDiff.continuous.aestronglyMeasurable fun q ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact (hf₀.abs_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-8 : ℝ) ≤ -5))
        (mul_nonneg hη_nn (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))).trans_eq
          (by ring))).1
  have hρ₁_int := integrable_momentumAverage_perturbedFlowDist hE₁ c hf₀_int t
  have hρ₂_int := integrable_momentumAverage_perturbedFlowDist hE₂ c hf₀_int t
  obtain ⟨hp_int1, ⟨_, hρ₁_bound⟩⟩ :=
    integrable_and_bound_momentumAverage_perturbedFlowDist hE₁ c hs hf₀ t
  obtain ⟨hp_int2, ⟨_, hρ₂_bound⟩⟩ :=
    integrable_and_bound_momentumAverage_perturbedFlowDist hE₂ c hs hf₀ t
  let Δρ : E3 → ℝ := fun y ↦
    momentumAverage (perturbedFlowDist c E₁ f₀ t) y -
      momentumAverage (perturbedFlowDist c E₂ f₀ t) y
  let W : E3 → E3 → ℝ := fun z p ↦
    TauCeti.PDE.japaneseBracket z ^ (-s) * TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ)
  have hW_int : Integrable (Function.uncurry W) volume := by
    rw [Measure.volume_eq_prod]; exact Integrable.mul_prod (integrable_jb_neg_rpow_E3 hs) hp9_int
  have hjb_c : Continuous (TauCeti.PDE.japaneseBracket : E3 → ℝ) :=
    TauCeti.PDE.contDiff_japaneseBracket.continuous
  have hW_sub_int : ∀ y : E3,
      Integrable (fun p : E3 ↦ W (y - t • KineticTransport.relativisticVelocity c p) p) volume :=
    fun y ↦ hp9_int.mono' (((hjb_c.comp (continuous_const.sub
      ((KineticTransport.contDiff_relativisticVelocity c).continuous.const_smul t))).rpow_const
        (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')).mul (hjb_c.rpow_const
        (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne'))).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _))]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos
          (TauCeti.PDE.one_le_japaneseBracket _) (by linarith))
          (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)).trans_eq (one_mul _))
  have hΔρ_pt : ∀ y : E3, |Δρ y| ≤ C₀ * KineticTransport.interpFreeFlowIntegral c 1 t W volume y :=
    fun y ↦ by
      rw [show Δρ y = ∫ p : E3, perturbedFlowDist c E₁ f₀ t y p -
          perturbedFlowDist c E₂ f₀ t y p from (integral_sub (hp_int1 y) (hp_int2 y)).symm,
        ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono ((hp_int1 y).sub (hp_int2 y)).norm
          ((hW_sub_int y).const_mul C₀) fun p ↦ by
            simpa [Real.norm_eq_abs, W, mul_assoc] using hpt_f y p).trans_eq
            (by rw [integral_const_mul, interpFreeFlowIntegral_one_eq]))
  have hΔρ_Linf : ∀ y : E3, |Δρ y| ≤ C₀ * J_9 := fun y ↦ (hΔρ_pt y).trans <|
    mul_le_mul_of_nonneg_left (by
      rw [interpFreeFlowIntegral_one_eq]
      exact integral_mono (hW_sub_int y) hp9_int fun p ↦ (mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos (TauCeti.PDE.one_le_japaneseBracket _) (by linarith))
        (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_pos _).le _)).trans_eq (one_mul _)) hC₀_nn
  have hΔρ_L1 : ∫ y : E3, |Δρ y| ≤ C₀ * I_s * J_9 :=
    (integral_mono (hρ₁_int.sub hρ₂_int).abs
      ((KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hW_int).const_mul C₀)
      hΔρ_pt).trans_eq (by
        rw [integral_const_mul,
          KineticTransport.integral_interpFreeFlowIntegral_volume_eq c 1 t hW_int,
          Measure.volume_eq_prod, MeasureTheory.integral_prod_mul
            (f := fun u : E3 ↦ TauCeti.PDE.japaneseBracket u ^ (-s))
            (g := fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ (-9 : ℝ))]
        dsimp only [C₀, I_s, J_9]; ring)
  have hαd : α + 1 < (Module.finrank ℝ E3 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  have hdiff_eq : selfForceField β w (perturbedFlowDist c E₁ f₀) t x -
      selfForceField β w (perturbedFlowDist c E₂ f₀) t x =
      β • ∫ y : E3, Δρ y • gradient w (x - y) := by
    rw [selfForceField_apply, selfForceField_apply, ← smul_sub, ← integral_sub
      (KineticTransport.integrable_smul_kernel_sub_of_norm_le hα0 hαd hC_nn hK.2.2.2.1
        hK.2.2.2.2 hρ₁_int hρ₁_bound x)
      (KineticTransport.integrable_smul_kernel_sub_of_norm_le hα0 hαd hC_nn hK.2.2.2.1
        hK.2.2.2.2 hρ₂_int hρ₂_bound x)]
    exact congrArg (β • ·)
      (integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [Δρ]; rw [sub_smul]))
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
  have hconv := KineticTransport.norm_integral_smul_kernel_sub_three_le hα0 hα2 hC_nn hK.2.2.2.1
    hK.2.2.2.2 (hρ₁_int.sub hρ₂_int) hΔρ_Linf x
  set K_interp := 2 * C_w * max (3 * volume.real (Metric.ball (0 : E3) 1) / (2 - α)) 1
  have hpow1 : (∫ y : E3, |Δρ y|) ^ ((2 - α) / 3) ≤
      C₀ ^ ((2 - α) / 3) * (I_s ^ ((2 - α) / 3) * J_9 ^ ((2 - α) / 3)) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) (hΔρ_L1.trans_eq (mul_assoc _ _ _))
      (by linarith)).trans_eq (by rw [Real.mul_rpow hC₀_nn (mul_nonneg hI_nn hJ_nn),
        Real.mul_rpow hI_nn hJ_nn])
  have hc0_comb : C₀ ^ ((2 - α) / 3) * C₀ ^ ((α + 1) / 3) = C₀ := by
    rcases eq_or_lt_of_le hC₀_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hpos, show (2 - α) / 3 + (α + 1) / 3 = 1 by ring, Real.rpow_one]
  have hj9_comb : J_9 ^ ((2 - α) / 3) * J_9 ^ ((α + 1) / 3) = J_9 := by
    rw [← Real.rpow_add (integral_japaneseBracket_neg_rpow_pos (s := 9) (by norm_num)),
      show (2 - α) / 3 + (α + 1) / 3 = 1 by ring, Real.rpow_one]
  calc |β| * ‖∫ y : E3, Δρ y • gradient w (x - y)‖
      ≤ |β| * (K_interp * (∫ y : E3, |Δρ y|) ^ ((2 - α) / 3) * (C₀ * J_9) ^ ((α + 1) / 3)) :=
        mul_le_mul_of_nonneg_left hconv (abs_nonneg β)
    _ ≤ |β| * (K_interp * (C₀ ^ ((2 - α) / 3) * (I_s ^ ((2 - α) / 3) * J_9 ^ ((2 - α) / 3))) *
          (C₀ ^ ((α + 1) / 3) * J_9 ^ ((α + 1) / 3))) := by
        gcongr; exact (Real.mul_rpow hC₀_nn hJ_nn).le
    _ = bieleckiLipConst α C_w s η β T M L * D := by
        calc _ = |β| * K_interp * I_s ^ ((2 - α) / 3) *
              (J_9 ^ ((2 - α) / 3) * J_9 ^ ((α + 1) / 3)) *
              (C₀ ^ ((2 - α) / 3) * C₀ ^ ((α + 1) / 3)) := by ring
          _ = _ := by rw [hj9_comb, hc0_comb]; dsimp only [bieleckiLipConst, C₀]; ring

private lemma fieldSupDiff_bielecki_step {u v : ℝ → ℝ} {T A W B : ℝ}
    (hA : 0 ≤ A) (hW : W = 2 * A + 1) (hB : 0 ≤ B)
    (hu_int : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable u volume 0 t)
    (hu_bound : ∀ t ∈ Set.Icc 0 T, Real.exp (-W * t) * u t ≤ B)
    (hv_le : ∀ t ∈ Set.Icc 0 T, v t ≤ A * ∫ τ in (0 : ℝ)..t, u τ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Real.exp (-W * t) * v t ≤ (1 / 2) * B := by
  have hW_pos : 0 < W := by linarith
  have hexp_cont : Continuous (fun τ : ℝ ↦ Real.exp (W * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmono : ∫ τ in (0 : ℝ)..t, u τ ≤ ∫ τ in (0 : ℝ)..t, B * Real.exp (W * τ) :=
    intervalIntegral.integral_mono_on ht.1 (hu_int t ht)
      ((continuous_const.mul hexp_cont).intervalIntegrable 0 t) fun τ hτ ↦ by
        have h1 := mul_le_mul_of_nonneg_left (hu_bound τ ⟨hτ.1, hτ.2.trans ht.2⟩)
          (Real.exp_pos (W * τ)).le
        rwa [← mul_assoc, ← Real.exp_add, show W * τ + -W * τ = 0 by ring, Real.exp_zero,
          one_mul, mul_comm (Real.exp (W * τ)) B] at h1
  have hftc : ∫ τ in (0 : ℝ)..t, Real.exp (W * τ) = (Real.exp (W * t) - 1) / W := by
    have hd : ∀ τ : ℝ, HasDerivAt (fun r ↦ Real.exp (W * r) / W) (Real.exp (W * τ)) τ := fun τ ↦
      (((Real.hasDerivAt_exp (W * τ)).comp τ ((hasDerivAt_id τ).const_mul W)).div_const W
        ).congr_deriv (by simp only [mul_one]; field_simp [hW_pos.ne'])
    simpa [mul_zero, Real.exp_zero, sub_div] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
        (hexp_cont.intervalIntegrable 0 t)
  have hvt_le : v t ≤ (A / W) * B * Real.exp (W * t) := by
    calc v t ≤ A * ∫ τ in (0 : ℝ)..t, u τ := hv_le t ht
      _ ≤ A * (B * ((Real.exp (W * t) - 1) / W)) := mul_le_mul_of_nonneg_left
          (hmono.trans_eq (by rw [intervalIntegral.integral_const_mul, hftc])) hA
      _ ≤ A * (B * (Real.exp (W * t) / W)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (by linarith [Real.exp_pos (W * t)]) hW_pos.le) hB) hA
      _ = (A / W) * B * Real.exp (W * t) := by ring
  have hAW : A / W ≤ 1 / 2 := by rw [div_le_div_iff₀ hW_pos zero_lt_two]; linarith
  calc Real.exp (-W * t) * v t
      ≤ Real.exp (-W * t) * ((A / W) * B * Real.exp (W * t)) :=
        mul_le_mul_of_nonneg_left hvt_le (Real.exp_pos _).le
    _ = (A / W) * B * (Real.exp (-W * t) * Real.exp (W * t)) := by ring
    _ = (A / W) * B := by
        rw [← Real.exp_add, show -W * t + W * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (1 / 2) * B := mul_le_mul_of_nonneg_right hAW hB

private lemma bieleckiLipConst_nonneg {α C_w s η β T M L : ℝ} (hs : 3 < s) (hT : 0 ≤ T)
    (hM : 0 ≤ M) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) : 0 ≤ bieleckiLipConst α C_w s η β T M L := by
  have hα2 : 0 < 2 - α := sub_pos.mpr hK.2.1
  have hI := (integral_japaneseBracket_neg_rpow_pos hs).le
  have hJ := (integral_japaneseBracket_neg_rpow_pos (s := 9) (by norm_num)).le
  have hC := hK.2.2.1.le; have hη := hf₀.nonneg; rw [bieleckiLipConst_apply]; positivity

private lemma decaying_Icc_bounds {α η₀ T : ℝ} {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField α η₀ E) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) (x : E3) :
    ‖E τ x‖ ≤ η₀ * max 1 ((1 + T) ^ (-(α + 1))) ∧
      ‖fderiv ℝ (E τ) x‖ ≤ η₀ * max 1 ((1 + T) ^ (-(α + 2))) := by
  have hpow : ∀ e : ℝ, (1 + τ) ^ e ≤ max 1 ((1 + T) ^ e) := fun e ↦ by
    rcases le_total e 0 with he | he
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hτ.1]) he).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith [hτ.1]) (by linarith [hτ.2]) he).trans
        (le_max_right _ _)
  exact ⟨(hE.norm_le hτ.1 x).trans (mul_le_mul_of_nonneg_left (hpow _) hE.nonneg),
    (hE.norm_fderiv_le hτ.1 x).trans (mul_le_mul_of_nonneg_left (hpow _) hE.nonneg)⟩

private lemma bielecki_sSup_props {E₁ E₂ : ℝ → E3 → E3} {T M W : ℝ} (hT : 0 ≤ T) (hW_nn : 0 ≤ W)
    (hB₁ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₁ τ x‖ ≤ M)
    (hB₂ : ∀ τ ∈ Set.Icc 0 T, ∀ x : E3, ‖E₂ τ x‖ ≤ M) :
    let S := Set.range fun τ : Set.Icc 0 T ↦ Real.exp (-W * τ.1) * fieldSupDiff E₁ E₂ τ.1
    S.Nonempty ∧ BddAbove S ∧ 0 ≤ sSup S ∧
      ∀ t ∈ Set.Icc 0 T, fieldSupDiff E₁ E₂ t ≤ Real.exp (W * t) * sSup S := by
  intro S
  have hu_nn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ fieldSupDiff E₁ E₂ τ := fun τ hτ ↦
    fieldSupDiff_nonneg fun z ↦ (norm_sub_le _ _).trans (add_le_add (hB₁ τ hτ z) (hB₂ τ hτ z))
  have hS_ne : S.Nonempty := ⟨Real.exp (-W * 0) * fieldSupDiff E₁ E₂ 0, ⟨⟨0, le_rfl, hT⟩, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨2 * M, by
    rintro _ ⟨⟨τ, hτ⟩, rfl⟩
    have hle : fieldSupDiff E₁ E₂ τ ≤ 2 * M := fieldSupDiff_le_of_forall fun z ↦
      (norm_sub_le _ _).trans (by linarith [hB₁ τ hτ z, hB₂ τ hτ z])
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1))
      hle (hu_nn τ hτ) zero_le_one).trans (by linarith)⟩
  refine ⟨hS_ne, hS_bdd, le_csSup_of_le hS_bdd ⟨⟨0, le_rfl, hT⟩, rfl⟩
    (mul_nonneg (Real.exp_pos _).le (hu_nn 0 ⟨le_rfl, hT⟩)), fun t ht ↦ ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨⟨t, ht⟩, rfl⟩) (Real.exp_pos (W * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show W * t + -W * t = 0 by ring, Real.exp_zero, one_mul] at h3

/-- Unconditional uniqueness of classical Vlasov solutions on `[0, ∞) × ℝ³ × ℝ³`,
requiring no extra decay assumptions on `f₂`. -/
theorem eq_of_isClassicalVlasovSol {c : WithTop ℝ} {α C_w s η β : ℝ} (hs : 3 < s)
    {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) {f₁ f₂ : ℝ → E3 → E3 → ℝ}
    (hf₁ : IsClassicalVlasovSol c β w f₀ f₁) (hf₂ : IsClassicalVlasovSol c β w f₀ f₂)
    {t : ℝ} (ht : 0 ≤ t) (x p : E3) : f₁ t x p = f₂ t x p := by
  let E₁ := selfForceField β w f₁; let E₂ := selfForceField β w f₂
  have hE₁ := hf₁.isCompactBoundedForceField; have hE₂ := hf₂.isCompactBoundedForceField
  obtain ⟨M₁, L₁, hML₁⟩ := hE₁.exists_bounds ht; obtain ⟨M₂, L₂, hML₂⟩ := hE₂.exists_bounds ht
  set M := max (max M₁ M₂) 0; set L := max (max L₁ L₂) 0
  have hM_nn : 0 ≤ M := le_max_right _ _; have hL_nn : 0 ≤ L := le_max_right _ _
  have hB₁ : ∀ τ ∈ Set.Icc 0 t, ∀ z : E3, ‖E₁ τ z‖ ≤ M ∧ ‖fderiv ℝ (E₁ τ) z‖ ≤ L :=
    fun τ hτ z ↦ ⟨(hML₁ τ hτ z).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hML₁ τ hτ z).2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hB₂ : ∀ τ ∈ Set.Icc 0 t, ∀ z : E3, ‖E₂ τ z‖ ≤ M ∧ ‖fderiv ℝ (E₂ τ) z‖ ≤ L :=
    fun τ hτ z ↦ ⟨(hML₂ τ hτ z).1.trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hML₂ τ hτ z).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  set A := bieleckiLipConst α C_w s η β t M L
  have hA_nn : 0 ≤ A := bieleckiLipConst_nonneg hs ht hM_nn hK hf₀
  set W := 2 * A + 1
  obtain ⟨hS_ne, hS_bdd, hB_nn, hB_le⟩ := bielecki_sSup_props ht (by linarith : 0 ≤ W)
    (fun τ hτ z ↦ (hB₁ τ hτ z).1) (fun τ hτ z ↦ (hB₂ τ hτ z).1)
  set B := sSup (Set.range fun τ : Set.Icc 0 t ↦ Real.exp (-W * τ.1) * fieldSupDiff E₁ E₂ τ.1)
  have hE_eq : ∀ {f'}, IsClassicalVlasovSol c β w f₀ f' → ∀ τ : ℝ, 0 ≤ τ → ∀ z : E3,
      selfForceField β w f' τ z =
        selfForceField β w (perturbedFlowDist c (selfForceField β w f') f₀) τ z :=
    fun {_} hf' τ hτ z ↦ by
      simp only [selfForceField_apply, momentumAverage_apply, perturbedFlowDist_apply]
      exact congrArg (β • ·) (integral_congr_ae (ae_of_all _ fun y ↦
        congrArg (· • gradient w (z - y)) (integral_congr_ae (ae_of_all _ fun q ↦
          eq_charFlow_of_isClassicalVlasovSol hf' hτ y q))))
  have hB_zero : B = 0 := le_antisymm (by
    have hB_half : B ≤ (1 / 2) * B := csSup_le hS_ne <| by
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      exact fieldSupDiff_bielecki_step (u := fieldSupDiff E₁ E₂) (v := fieldSupDiff E₁ E₂)
        hA_nn rfl hB_nn (fun r hr ↦ intervalIntegrable_fieldSupDiff hE₁ hE₂ ht hr)
        (fun r hr ↦ le_csSup hS_bdd ⟨⟨r, hr⟩, rfl⟩)
        (fun r hr ↦ fieldSupDiff_le_of_forall fun z ↦ by
          dsimp only [E₁, E₂]; rw [hE_eq hf₁ r hr.1 z, hE_eq hf₂ r hr.1 z]
          exact norm_selfForceField_perturbedFlowDist_sub_le hs hK hE₁ hE₂ hf₀ ht hM_nn hL_nn
            hB₁ hB₂ hr z) hτ
    linarith) hB_nn
  have hd_zero : ∀ τ ∈ Set.Icc 0 t, fieldSupDiff E₁ E₂ τ = 0 := fun τ hτ ↦
    le_antisymm (by simpa [hB_zero] using hB_le τ hτ) (fieldSupDiff_nonneg fun z ↦
      (norm_sub_le _ _).trans (add_le_add (hB₁ τ hτ z).1 (hB₂ τ hτ z).1))
  have hint_zero : ∫ τ in (0 : ℝ)..t, fieldSupDiff E₁ E₂ τ = 0 := by
    rw [intervalIntegral.integral_congr (fun τ hτ ↦ hd_zero τ (by rwa [uIcc_of_le ht] at hτ))]
    exact intervalIntegral.integral_zero
  have hflow_eq : charFlow c E₁ 0 t x p = charFlow c E₂ 0 t x p := by
    have hnorm := norm_charFlow_sub_le_of_fieldSupDiff hE₁ hE₂ c ht hL_nn hB₁ hB₂ ⟨ht, le_rfl⟩ x p
    rw [hint_zero, mul_zero] at hnorm; exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  rw [eq_charFlow_of_isClassicalVlasovSol hf₁ ht x p,
    eq_charFlow_of_isClassicalVlasovSol hf₂ ht x p, charX_apply, charP_apply, charX_apply,
    charP_apply, hflow_eq]

/-- Geometric uniform Cauchy bound on `Icc 0 T ×ˢ univ` for `picardForceField`. -/
theorem picardForceField_cauchy_on_Icc {c : WithTop ℝ} {α C_w η₀ s η β T : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀)
    (hT : 0 ≤ T) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : E3,
      ‖picardForceField c β w f₀ (n + 1) t x - picardForceField c β w f₀ n t x‖ ≤
        C_T * (1 / 2 : ℝ) ^ n := by
  have hdec := isDecayingForceField_picardForceField (c := c)
    hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot
  have hcb : ∀ n : ℕ, IsCompactBoundedForceField (picardForceField c β w f₀ n) :=
    fun n ↦ (hdec n).isCompactBoundedForceField
  set M := η₀ * max 1 ((1 + T) ^ (-(α + 1))); set L := η₀ * max 1 ((1 + T) ^ (-(α + 2)))
  have hM_nn : 0 ≤ M := mul_nonneg hη₀_nn (by positivity)
  have hL_nn : 0 ≤ L := mul_nonneg hη₀_nn (by positivity)
  have hB : ∀ n : ℕ, ∀ τ ∈ Set.Icc 0 T, ∀ x : E3,
      ‖picardForceField c β w f₀ n τ x‖ ≤ M ∧ ‖fderiv ℝ (picardForceField c β w f₀ n τ) x‖ ≤ L :=
    fun n τ hτ x ↦ decaying_Icc_bounds (hdec n) hτ x
  set A := bieleckiLipConst α C_w s η β T M L
  have hA_nn : 0 ≤ A := bieleckiLipConst_nonneg hs hT hM_nn hK hf₀
  set W := 2 * A + 1
  have hP : ∀ n : ℕ, _ := fun n ↦ bielecki_sSup_props hT (by linarith : 0 ≤ W)
    (fun τ hτ z ↦ (hB (n + 1) τ hτ z).1) (fun τ hτ z ↦ (hB n τ hτ z).1)
  let B : ℕ → ℝ := fun n ↦ sSup (Set.range fun τ : Set.Icc 0 T ↦ Real.exp (-W * τ.1) *
    fieldSupDiff (picardForceField c β w f₀ (n + 1)) (picardForceField c β w f₀ n) τ.1)
  have hB_pow : ∀ n : ℕ, B n ≤ B 0 * (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : B (n + 1) ≤ (1 / 2) * B n := csSup_le (hP (n + 1)).1 <| by
        rintro _ ⟨⟨τ, hτ⟩, rfl⟩
        exact fieldSupDiff_bielecki_step hA_nn rfl (hP n).2.2.1
          (fun r hr ↦ intervalIntegrable_fieldSupDiff (hcb (n + 1)) (hcb n) hT hr)
          (fun r hr ↦ le_csSup (hP n).2.1 ⟨⟨r, hr⟩, rfl⟩) (fun r hr ↦
            fieldSupDiff_le_of_forall fun z ↦ norm_selfForceField_perturbedFlowDist_sub_le hs hK
              (hcb (n + 1)) (hcb n) hf₀ hT hM_nn hL_nn (hB (n + 1)) (hB n) hr z) hτ
      exact (hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))).trans_eq
        (by rw [pow_succ]; ring)
  refine ⟨B 0 * Real.exp (W * T), mul_nonneg (hP 0).2.2.1 (Real.exp_pos _).le, fun n t ht x ↦ ?_⟩
  have h1 := norm_sub_le_fieldSupDiff (E₁ := picardForceField c β w f₀ (n + 1))
    (E₂ := picardForceField c β w f₀ n)
    (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hB (n + 1) t ht z).1 (hB n t ht z).1)) x
  exact (h1.trans ((hP n).2.2.2 t ht)).trans ((mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
    (hB_pow n) (hP n).2.2.1 (Real.exp_pos _).le).trans_eq (by ring))

/-- Pointwise limit (clamped to $t \ge 0$) of the Picard force-field sequence. -/
@[expose, nolint defsWithUnderscore]
def picardLimitForceField (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ) (f₀ : E3 → E3 → ℝ)
    (t : ℝ) (x : E3) : E3 :=
  Filter.limUnder Filter.atTop (fun n ↦ picardForceField c β w f₀ n (max t 0) x)

lemma picardLimitForceField_def (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ) (f₀ : E3 → E3 → ℝ) :
    picardLimitForceField c β w f₀ = fun t x ↦
      Filter.limUnder Filter.atTop (fun n ↦ picardForceField c β w f₀ n (max t 0) x) := rfl

@[simp, grind =] lemma picardLimitForceField_apply (c : WithTop ℝ) (β : ℝ) (w : E3 → ℝ)
    (f₀ : E3 → E3 → ℝ) (t : ℝ) (x : E3) :
    picardLimitForceField c β w f₀ t x =
      Filter.limUnder Filter.atTop (fun n ↦ picardForceField c β w f₀ n (max t 0) x) := rfl

/-- Uniform convergence of `picardForceField` on `[0, T] × ℝ³` to `picardLimitForceField`,
with explicit geometric error bound `2 * C_T * (1 / 2) ^ n`. -/
theorem tendstoUniformlyOn_picardForceField {c : WithTop ℝ} {α C_w η₀ s η β T : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀)
    (hT : 0 ≤ T) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : E3,
        ‖picardForceField c β w f₀ n t x - picardLimitForceField c β w f₀ t x‖ ≤
          2 * C_T * (1 / 2 : ℝ) ^ n) ∧
      TendstoUniformlyOn (fun n (q : ℝ × E3) ↦ picardForceField c β w f₀ n q.1 q.2)
        (fun q ↦ picardLimitForceField c β w f₀ q.1 q.2) atTop (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨C_T, hC_nn, hstep⟩ :=
    picardForceField_cauchy_on_Icc hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot hT
  have hbound : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : E3,
      ‖picardForceField c β w f₀ n t x - picardLimitForceField c β w f₀ t x‖ ≤
        2 * C_T * (1 / 2 : ℝ) ^ n := fun n t ht x ↦ by
    have htend : Tendsto (fun k ↦ picardForceField c β w f₀ k t x) atTop
        (𝓝 (picardLimitForceField c β w f₀ t x)) := by
      rw [picardLimitForceField_apply, max_eq_left ht.1]
      exact (cauchySeq_of_le_geometric (1 / 2) C_T (by norm_num) fun k ↦ by
        rw [dist_eq_norm, norm_sub_rev]; exact hstep k t ht x).tendsto_limUnder
    have hdist := dist_le_of_le_geometric_of_tendsto (1 / 2) C_T (by norm_num)
      (fun k ↦ by rw [dist_eq_norm, norm_sub_rev]; exact hstep k t ht x) htend n
    rw [dist_eq_norm] at hdist; exact hdist.trans_eq (by ring)
  refine ⟨C_T, hC_nn, hbound, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (2 * max C_T 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N] with n hn q hq
  rw [dist_eq_norm, norm_sub_rev]
  have hm_pos : 0 < 2 * max C_T 1 := by positivity
  calc ‖picardForceField c β w f₀ n q.1 q.2 - picardLimitForceField c β w f₀ q.1 q.2‖
      ≤ 2 * C_T * (1 / 2 : ℝ) ^ n := hbound n q.1 hq.1 q.2
    _ ≤ 2 * max C_T 1 * (1 / 2 : ℝ) ^ N := mul_le_mul
        (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by positivity) (by positivity)
    _ < 2 * max C_T 1 * (ε / (2 * max C_T 1)) := mul_lt_mul_of_pos_left hN hm_pos
    _ = ε := by field_simp [hm_pos.ne']

end BieleckiContraction

/-! ### 3. Threshold, Equicontinuity, Arzelà--Ascoli Limit, and Dispersive Closure -/

section LimitRegularity

/-- Explicit smallness threshold $\eta_{\star}(\alpha, C_w, s, \beta) > 0$ ensuring
dispersive bootstrap closure and strict separation $\eta < \mathrm{picardAmplitude}(\alpha)$
uniformly in $1 \le c \le \infty$. -/
@[expose, nolint defsWithUnderscore] def globalExistenceThreshold (α C_w s β : ℝ) : ℝ :=
  picardAmplitude α / max (forceBootstrapConst α C_w s * |β| + 1) 2

lemma globalExistenceThreshold_def : globalExistenceThreshold = fun α C_w s β ↦
    picardAmplitude α / max (forceBootstrapConst α C_w s * |β| + 1) 2 := rfl

@[simp, grind =] lemma globalExistenceThreshold_apply (α C_w s β : ℝ) :
    globalExistenceThreshold α C_w s β =
      picardAmplitude α / max (forceBootstrapConst α C_w s * |β| + 1) 2 := rfl

/-- Strict positivity `0 < globalExistenceThreshold α C_w s β` for `1 < α`. -/
lemma globalExistenceThreshold_pos {α C_w s β : ℝ} (hα : 1 < α) :
    0 < globalExistenceThreshold α C_w s β :=
  div_pos (picardAmplitude_pos hα) (by positivity)

/-- Strict separation `globalExistenceThreshold α C_w s β < picardAmplitude α` for `1 < α`. -/
lemma globalExistenceThreshold_lt_picardAmplitude {α C_w s β : ℝ} (hα : 1 < α) :
    globalExistenceThreshold α C_w s β < picardAmplitude α :=
  div_lt_self (picardAmplitude_pos hα)
    (by linarith [le_max_right (forceBootstrapConst α C_w s * |β| + 1) (2 : ℝ)])

/-- Bootstrap amplitude closure `forceBootstrapConst α C_w s * |β| * η ≤ picardAmplitude α`
below `globalExistenceThreshold α C_w s β`. -/
lemma forceBootstrapConst_mul_le_picardAmplitude {α C_w s β η : ℝ} (hα : 1 < α) (hCw : 0 < C_w)
    (hs : 3 < s) (hη : η ≤ globalExistenceThreshold α C_w s β) :
    forceBootstrapConst α C_w s * |β| * η ≤ picardAmplitude α := by
  set D := max (forceBootstrapConst α C_w s * |β| + 1) 2
  have hD_pos : 0 < D := by positivity
  have hboot : 0 ≤ forceBootstrapConst α C_w s * |β| :=
    mul_nonneg (forceBootstrapConst_pos hα hCw hs).le (abs_nonneg β)
  have hle : forceBootstrapConst α C_w s * |β| ≤ D :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  calc forceBootstrapConst α C_w s * |β| * η
      ≤ forceBootstrapConst α C_w s * |β| * (picardAmplitude α / D) :=
        mul_le_mul_of_nonneg_left hη hboot
    _ ≤ D * (picardAmplitude α / D) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg (picardAmplitude_pos hα).le hD_pos.le)
    _ = picardAmplitude α := by field_simp [hD_pos.ne']

private lemma integrable_norm_fderiv_momentumAverage {c : WithTop ℝ} {α η₀ s η : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_le : η₀ ≤ α)
    (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {E : ℝ → E3 → E3}
    (hE : IsDecayingForceField α η₀ E) {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y : E3 ↦ ‖fderiv ℝ (momentumAverage (perturbedFlowDist c E f₀ t)) y‖)
      volume := by
  have hE_cb := hE.isCompactBoundedForceField; have hB₅ := hf₀.five_bounds (by linarith)
  have hfd_int := (integral_le_jb_prod_five hs
    (hf₀.contDiff.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable fun q ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hf₀.norm_fderiv_le q.1 q.2).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (TauCeti.PDE.one_le_japaneseBracket q.2)
          (by norm_num : (-9 : ℝ) ≤ -5))
        (mul_nonneg hf₀.nonneg (Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.1) _))
          ).trans_eq (by ring))).1
  have hg_int : Integrable (Function.uncurry fun y p : E3 ↦
      ‖fderiv ℝ (Function.uncurry f₀) (finiteWaveOpInv c E t (y, p))‖) volume :=
    ((integrable_comp_finiteWaveOpInv_iff hE_cb c t
      (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖)).mpr hfd_int).congr
      (ae_of_all _ fun q ↦ by simp [Function.uncurry])
  exact ((KineticTransport.integrable_interpFreeFlowIntegral_volume c 1 t hg_int).const_mul
    (1 + 2 * waveOpDerivConst α * η₀)).mono'
    (((contDiff_momentumAverage_perturbedFlowDist hE_cb c hf₀.contDiff hB₅
      t).continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_fderiv_momentumAverage_pointwise_le hc hα hη₀_le hsmall hE hf₀.contDiff hB₅ ht z)

private lemma integrable_indicator_ball_gradient {α C_w : ℝ} {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) (R : ℝ) :
    Integrable ((Metric.ball (0 : E3) R).indicator (gradient w)) volume := by
  have hα0 : 0 < α := by linarith [hK.1]
  have hαd : α + 1 < (Module.finrank ℝ E3 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith [hK.2.1]
  rw [integrable_indicator_iff measurableSet_ball]
  have hball := KineticTransport.integrableOn_ball_smul_kernel_sub_of_norm_le (μ := volume)
    hα0 hαd hK.2.2.1.le (hK.2.2.2.1.comp measurable_neg)
    (fun z hz ↦ (hK.2.2.2.2 (-z) (neg_ne_zero.mpr hz)).trans_eq (by rw [norm_neg]))
    (h := fun _ : E3 ↦ (1 : ℝ)) measurable_const (M_inf := 1) (fun _ ↦ by norm_num) (0 : E3) R
  exact hball.congr_fun (fun y _ ↦ by simp) measurableSet_ball

private lemma spatial_equiconti_fderiv_picardForceField {c : WithTop ℝ} {α C_w η₀ s η β : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ x₁ x₂ : E3, ‖x₁ - x₂‖ < δ →
      ‖fderiv ℝ (picardForceField c β w f₀ n t) x₁ -
        fderiv ℝ (picardForceField c β w f₀ n t) x₂‖ < ε := by
  have hdec := isDecayingForceField_picardForceField (c := c)
    hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot
  have hα0 : 0 < α := by linarith
  have hαd : α + 1 < (Module.finrank ℝ E3 : ℝ) := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith [hK.2.1]
  have hC_nn : 0 ≤ C_w := hK.2.2.1.le; have hη_nn : 0 ≤ η := hf₀.nonneg
  set I_s := ∫ u : E3, TauCeti.PDE.japaneseBracket u ^ (-s)
  set J_5 := ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ (-5 : ℝ)
  have hI_nn : 0 ≤ I_s := (integral_japaneseBracket_neg_rpow_pos hs).le
  have hJ_nn : 0 ≤ J_5 := (integral_japaneseBracket_neg_rpow_pos (by norm_num)).le
  set A₁ : ℝ := |β| * (2 * C_w) * (80 * I_s * J_5 * η) + 1
  have htend_r : Tendsto (fun R : ℝ ↦ A₁ * R ^ (-(α + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith : 0 < α + 1))
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (htend_r (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  set R := max (R₀ + 1) 2; have hR2 : 2 ≤ R := le_max_right _ _
  have hR_tail : A₁ * (R - 1) ^ (-(α + 1)) < ε / 3 :=
    hR₀ (R - 1) (by linarith [le_max_left (R₀ + 1) 2])
  let K_R : E3 → E3 := (Metric.ball (0 : E3) (R + 1)).indicator (gradient w)
  have hK_R_int : Integrable K_R volume := integrable_indicator_ball_gradient hK (R + 1)
  set A₂ : ℝ := |β| * (2 * gradDensitySupConst α s * η) + 1
  have hA₂_pos : 0 < A₂ := by have := (gradDensitySupConst_pos (s := s) hα).le; positivity
  have htend_tr : Tendsto (fun d : E3 ↦ ∫ z : E3, ‖K_R (z + d) - K_R z‖) (𝓝 0) (𝓝 0) := by
    simpa only [sub_neg_eq_add, sub_zero] using hK_R_int.tendsto_integral_norm_translate_sub
      (c := fun d : E3 ↦ -d) (b := (0 : E3)) (by simpa using (continuous_neg (G := E3)).tendsto 0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhds_nhds.mp htend_tr (ε / (3 * A₂)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun n t ht x₁ x₂ hdx ↦ ?_⟩
  cases n with
  | zero => simp [picardForceField_zero_def, hε]
  | succ n =>
    have hEn := hdec n; have hEn_cb := hEn.isCompactBoundedForceField
    have hρ_cd := contDiff_momentumAverage_perturbedFlowDist
      hEn_cb c hf₀.contDiff (hf₀.five_bounds (by linarith)) t
    set g := fderiv ℝ (momentumAverage (perturbedFlowDist c (picardForceField c β w f₀ n) f₀ t))
    have hg_int := integrable_norm_fderiv_momentumAverage hc hα hs hη₀_le hsmall hEn hf₀ ht
    have hg_L1 : ∫ y : E3, ‖g y‖ ≤ 80 * I_s * J_5 * η :=
      (integral_norm_fderiv_momentumAverage_le_of_isSmallInitialData
        hc hα hs hη₀_le hsmall hEn hf₀ ht).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by linarith))
          (by positivity)) hη_nn).trans_eq (by ring)
    have hg_Linf : ∀ y : E3, ‖g y‖ ≤ 2 * gradDensitySupConst α s * η := fun y ↦
      (norm_fderiv_momentumAverage_perturbedFlowDist_le_of_isSmallInitialData hc hα hs
        hη₀_le hsmall hEn hf₀ ht y).trans <| by
          have := (gradDensitySupConst_pos (s := s) hα).le
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))) (by positivity))
            hη_nn).trans_eq (by ring)
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
      (by linarith : (2 / 3) * ε < ε)
    set d : E3 := x₁ - x₂
    have hd_lt : ‖d‖ < δ₀ := lt_of_lt_of_le hdx (min_le_left _ _)
    have hd_le1 : ‖d‖ ≤ 1 := (lt_of_lt_of_le hdx (min_le_right _ _)).le
    have hK_d_int : Integrable (fun z : E3 ↦ ‖K_R (z + d) - K_R z‖) volume :=
      ((hK_R_int.comp_add_right d).sub hK_R_int).norm
    have hK_d_lt : ∫ z : E3, ‖K_R (z + d) - K_R z‖ < ε / (3 * A₂) := by
      simpa only [dist_eq_norm, sub_zero,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] using
          hδ₀ (by simpa [dist_eq_norm] using hd_lt)
    let h : E3 → ℝ := fun y ↦ g y v
    have hh_op : ∀ y : E3, |h y| ≤ ‖g y‖ * ‖v‖ := fun y ↦
      (Real.norm_eq_abs (h y)).symm.trans_le (ContinuousLinearMap.le_opNorm (g y) v)
    have hh_int : Integrable h volume := (hg_int.mul_const ‖v‖).mono'
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hρ_cd.continuous_fderiv one_ne_zero)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs (h y)).symm.trans_le (hh_op y))
    have hh_bound : ∀ y : E3, |h y| ≤ 2 * gradDensitySupConst α s * η * ‖v‖ := fun y ↦
      (hh_op y).trans (mul_le_mul_of_nonneg_right (hg_Linf y) (norm_nonneg v))
    have hk : ∀ u : E3, Integrable (fun y ↦ h y • gradient w (u - y)) volume := fun u ↦
      KineticTransport.integrable_smul_kernel_sub_of_norm_le hα0 hαd hC_nn
        hK.2.2.2.1 hK.2.2.2.2 hh_int hh_bound u
    let F₁ : E3 → E3 := fun z ↦ h (x₂ - z) • gradient w (z + d)
    let F₂ : E3 → E3 := fun z ↦ h (x₂ - z) • gradient w z
    have hF₁_eq : (fun y : E3 ↦ h y • gradient w (x₁ - y)) = fun y ↦ F₁ (x₂ - y) :=
      funext fun y ↦ by simp only [F₁, sub_sub_cancel]; congr 2; dsimp [d]; abel
    have hF₂_eq : (fun y : E3 ↦ h y • gradient w (x₂ - y)) = fun y ↦ F₂ (x₂ - y) :=
      funext fun y ↦ by simp only [F₂, sub_sub_cancel]
    have hmp := Measure.measurePreserving_sub_left volume x₂
    have hemb := (Homeomorph.subLeft x₂).measurableEmbedding
    have hF₁_int := (hmp.integrable_comp_emb (g := F₁) hemb).mp
      ((hk x₁).congr (ae_of_all _ fun y ↦ congrFun hF₁_eq y))
    have hF₂_int := (hmp.integrable_comp_emb (g := F₂) hemb).mp
      ((hk x₂).congr (ae_of_all _ fun y ↦ congrFun hF₂_eq y))
    let F : E3 → E3 := fun z ↦ h (x₂ - z) • (gradient w (z + d) - gradient w z)
    have hF_eq : F = fun z ↦ F₁ z - F₂ z := funext fun z ↦ smul_sub _ _ _
    have hF_int : Integrable F volume := hF_eq ▸ hF₁_int.sub hF₂_int
    have hdiff_eq : (fderiv ℝ (picardForceField c β w f₀ (n + 1) t) x₁ -
        fderiv ℝ (picardForceField c β w f₀ (n + 1) t) x₂) v = β • ∫ z : E3, F z := by
      simp only [sub_apply, picardForceField_succ_def,
        fderiv_selfForceField_perturbedFlowDist_apply hs hK hEn_cb hf₀ β t _ v, ← smul_sub]
      congr 1; rw [hF₁_eq, hF₂_eq, integral_sub_left_eq_self F₁ volume x₂,
        integral_sub_left_eq_self F₂ volume x₂, ← integral_sub hF₁_int hF₂_int, hF_eq]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
      ← integral_add_compl (s := Metric.ball (0 : E3) R) measurableSet_ball hF_int]
    have hball_eps : |β| * ‖∫ z in Metric.ball (0 : E3) R, F z‖ ≤ (ε / 3) * ‖v‖ := by
      have hM_nn : 0 ≤ 2 * gradDensitySupConst α s * η * ‖v‖ := by
        have := (gradDensitySupConst_pos (s := s) hα).le; positivity
      have hball_int : ‖∫ z in Metric.ball (0 : E3) R, F z‖ ≤
          2 * gradDensitySupConst α s * η * ‖v‖ * ∫ z : E3, ‖K_R (z + d) - K_R z‖ :=
        (norm_integral_le_integral_norm _).trans ((integral_mono_ae hF_int.integrableOn.norm
          (hK_d_int.const_mul _).integrableOn
          (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hz
            have hz1 : z ∈ Metric.ball (0 : E3) (R + 1) :=
              Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
            have hzd1 : z + d ∈ Metric.ball (0 : E3) (R + 1) := Metric.mem_ball.mpr
              (by rw [dist_zero_right]; exact (norm_add_le z d).trans_lt (by linarith))
            dsimp only [F]; rw [norm_smul, Real.norm_eq_abs,
              show gradient w (z + d) - gradient w z = K_R (z + d) - K_R z by
                simp only [K_R, Set.indicator_of_mem hzd1, Set.indicator_of_mem hz1]]
            exact mul_le_mul_of_nonneg_right (hh_bound _) (norm_nonneg _))).trans
          ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hK_d_int (ae_of_all _ fun _ ↦ norm_nonneg _)) hM_nn)))
      have hA2_le : |β| * (2 * gradDensitySupConst α s * η) ≤ A₂ := by dsimp [A₂]; linarith
      exact ((mul_le_mul_of_nonneg_left hball_int (abs_nonneg β)).trans_eq (by ring)).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul hA2_le hK_d_lt.le (integral_nonneg
          fun _ ↦ norm_nonneg _) hA₂_pos.le) (norm_nonneg v)).trans_eq
            (by field_simp [hA₂_pos.ne'])
    have hcompl_eps : |β| * ‖∫ z in (Metric.ball (0 : E3) R)ᶜ, F z‖ ≤ (ε / 3) * ‖v‖ := by
      have hg_sub_int : Integrable (fun z : E3 ↦ ‖g (x₂ - z)‖) volume :=
        (hmp.integrable_comp_emb hemb).mp (hg_int.congr (ae_of_all _ fun y ↦ by simp [g]))
      have hR1_pos : 0 < R - 1 := by linarith
      set K_c : ℝ := 2 * C_w * (R - 1) ^ (-(α + 1)) * ‖v‖
      have hcompl_int : ‖∫ z in (Metric.ball (0 : E3) R)ᶜ, F z‖ ≤
          2 * C_w * (R - 1) ^ (-(α + 1)) * (80 * I_s * J_5 * η) * ‖v‖ := by
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
          hF_int.integrableOn.norm (hg_sub_int.const_mul K_c).integrableOn
          (ae_restrict_of_forall_mem measurableSet_ball.compl fun z hz ↦ ?_)).trans
          ((integral_const_mul _ _).trans_le ?_))
        · have hRz : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have hzd_ge : R - 1 ≤ ‖z + d‖ := by
            have htri := norm_add_le (z + d) (-d)
            rw [add_neg_cancel_right, norm_neg] at htri; linarith
          have hk_bd : ∀ u : E3, R - 1 ≤ ‖u‖ → ‖gradient w u‖ ≤ C_w * (R - 1) ^ (-(α + 1)) :=
            fun u hu ↦ (hK.2.2.2.2 u (norm_pos_iff.mp (by linarith))).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hR1_pos hu (by linarith)) hC_nn)
          have hdiff_grad : ‖gradient w (z + d) - gradient w z‖ ≤ 2 * C_w * (R - 1) ^ (-(α + 1)) :=
            (norm_sub_le _ _).trans ((add_le_add (hk_bd _ hzd_ge)
              (hk_bd z (by linarith))).trans_eq (by ring))
          dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (hh_op (x₂ - z)) hdiff_grad (norm_nonneg _)
            (by positivity)).trans_eq (by dsimp only [K_c]; ring)
        · rw [← integral_sub_left_eq_self (fun z ↦ ‖g z‖) volume x₂] at hg_L1
          exact (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hg_sub_int
            (ae_of_all _ fun _ ↦ norm_nonneg _)).trans hg_L1)
            (by dsimp [K_c]; positivity)).trans_eq (by dsimp only [K_c]; ring)
      have hA1_le : |β| * (2 * C_w) * (80 * I_s * J_5 * η) ≤ A₁ := by dsimp [A₁]; linarith
      have hR1_nn : 0 ≤ (R - 1) ^ (-(α + 1)) := Real.rpow_nonneg (by linarith) _
      exact ((mul_le_mul_of_nonneg_left hcompl_int (abs_nonneg β)).trans_eq (by ring)).trans <|
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA1_le hR1_nn).trans hR_tail.le)
          (norm_nonneg v)
    exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg β)).trans_eq
      (mul_add _ _ _)).trans ((add_le_add hball_eps hcompl_eps).trans_eq (by ring))

private lemma tendstoUniformlyOn_fderiv_picardForceField {c : WithTop ℝ} {α C_w η₀ s η β T : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀)
    (hT : 0 ≤ T) :
    let G : ℝ × E3 → (E3 →L[ℝ] E3) := fun q ↦
      Filter.limUnder Filter.atTop (fun n ↦ fderiv ℝ (picardForceField c β w f₀ n (max q.1 0)) q.2)
    TendstoUniformlyOn (fun n (q : ℝ × E3) ↦ fderiv ℝ (picardForceField c β w f₀ n q.1) q.2)
      G atTop (Set.Icc 0 T ×ˢ Set.univ) := by
  intro G
  let E_n := picardForceField c β w f₀
  let E_lim := picardLimitForceField c β w f₀
  have hdec := isDecayingForceField_picardForceField (c := c)
    hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot
  obtain ⟨_, _, _, hE_unif⟩ := tendstoUniformlyOn_picardForceField
    hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot hT
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Set.Icc 0 T, ∀ x : E3,
      ‖fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x‖ ≤ (3 / 4) * ε := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := spatial_equiconti_fderiv_picardForceField
      hc hα hs hη₀_nn hη₀_le hsmall hK hf₀ hboot (ε := ε / 4) (by positivity)
    set h : ℝ := δ / 2; have hh_pos : 0 < h := by positivity
    have hmvt : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ x v : E3, ‖v‖ ≤ 1 →
        ‖E_n k t (x + h • v) - E_n k t x - h • fderiv ℝ (E_n k t) x v‖ ≤ (ε / 4) * h :=
      fun k t ht x v hv ↦ by
        let g : E3 → E3 := fun z ↦ E_n k t z - fderiv ℝ (E_n k t) x z
        have hg_deriv : ∀ z : E3,
            HasFDerivAt g (fderiv ℝ (E_n k t) z - fderiv ℝ (E_n k t) x) z := fun z ↦
          (((hdec k).contDiff t).differentiable one_ne_zero z).hasFDerivAt.sub
            (fderiv ℝ (E_n k t) x).hasFDerivAt
        have hmv := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ (hg_deriv z).differentiableAt)
          (fun z hz ↦ by
            rw [(hg_deriv z).fderiv]
            exact (hδ k t ht z x (by simpa [Metric.mem_ball, dist_eq_norm] using hz)).le)
          (Metric.mem_ball_self hδ_pos)
          (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul h v,
              Real.norm_of_nonneg hh_pos.le]
            exact (mul_le_of_le_one_right hh_pos.le hv).trans_lt (half_lt_self hδ_pos))
        have hg_diff : g (x + h • v) - g x =
            E_n k t (x + h • v) - E_n k t x - h • fderiv ℝ (E_n k t) x v := by
          simp only [g, map_add, map_smul]; abel
        rw [hg_diff, add_sub_cancel_left, norm_smul h v, Real.norm_of_nonneg hh_pos.le] at hmv
        exact hmv.trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh_pos.le hv) (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hE_unif (h * ε / 16) (by positivity))
    refine ⟨N, fun m hm n hn t ht x ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
    have hunit : ∀ u : E3, ‖u‖ ≤ 1 →
        ‖(fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x) u‖ ≤ (3 / 4) * ε := fun u hu ↦ by
      have hdiff : ∀ z : E3, ‖E_n m t z - E_n n t z‖ ≤ h * ε / 8 := fun z ↦ by
        have ha := hN m hm (t, z) ⟨ht, Set.mem_univ z⟩
        have hb := hN n hn (t, z) ⟨ht, Set.mem_univ z⟩
        dsimp only at ha hb
        rw [dist_eq_norm, norm_sub_rev] at ha; rw [dist_eq_norm] at hb
        exact ((norm_sub_le_norm_sub_add_norm_sub _ (E_lim t z) _).trans
          (add_le_add ha.le hb.le)).trans_eq (by ring)
      set a := E_n m t (x + h • u) - E_n m t x - h • fderiv ℝ (E_n m t) x u
      set b := (E_n m t (x + h • u) - E_n m t x) - (E_n n t (x + h • u) - E_n n t x)
      set d := E_n n t (x + h • u) - E_n n t x - h • fderiv ℝ (E_n n t) x u
      have hmid : ‖b‖ ≤ (ε / 4) * h := by
        rw [show b = (E_n m t (x + h • u) - E_n n t (x + h • u)) - (E_n m t x - E_n n t x) by
          dsimp [b]; abel]
        exact ((norm_sub_le _ _).trans (add_le_add (hdiff _) (hdiff _))).trans_eq (by ring)
      have hsplit : h • (fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x) u = -a + b + d := by
        dsimp [a, b, d]; rw [sub_apply, smul_sub]; abel
      have hle : ‖h • (fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x) u‖ ≤ h * ((3 / 4) * ε) := by
        rw [hsplit]
        calc ‖-a + b + d‖ ≤ ‖-a + b‖ + ‖d‖ := norm_add_le _ _
          _ ≤ ‖-a‖ + ‖b‖ + ‖d‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (ε / 4) * h + (ε / 4) * h + (ε / 4) * h := by
              rw [norm_neg]
              exact add_le_add (add_le_add (hmvt m t ht.1 x u hu) hmid) (hmvt n t ht.1 x u hu)
          _ = h * ((3 / 4) * ε) := by ring
      rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at hle
      exact le_of_mul_le_mul_left hle hh_pos
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hu := hunit (‖v‖⁻¹ • v) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])
      rw [show (fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x) v =
          ‖v‖ • (fderiv ℝ (E_n m t) x - fderiv ℝ (E_n n t) x) (‖v‖⁻¹ • v) by
            rw [map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul],
        norm_smul, Real.norm_of_nonneg hv_pos.le]
      exact (mul_le_mul_of_nonneg_left hu hv_pos.le).trans_eq (mul_comm _ _)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hcauchy ε hε
  filter_upwards [eventually_ge_atTop N] with n hn q hq
  have hcs : CauchySeq (fun m ↦ fderiv ℝ (E_n m q.1) q.2) := Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
    obtain ⟨M, hM⟩ := hcauchy δ hδ
    exact ⟨M, fun m hm k hk ↦ by
      rw [dist_eq_norm]; exact (hM m hm k hk q.1 hq.1 q.2).trans_lt (by linarith)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hGL : G q = L := by dsimp only [G]; rw [max_eq_left hq.1.1]; exact hL.limUnder_eq
  rw [hGL, dist_eq_norm, norm_sub_rev]
  have hle : ‖fderiv ℝ (E_n n q.1) q.2 - L‖ ≤ (3 / 4) * ε :=
    le_of_tendsto (tendsto_const_nhds.sub hL).norm
      ((eventually_ge_atTop N).mono fun m hm ↦ hN n hn m hm q.1 hq.1 q.2)
  exact hle.trans_lt (by linarith)

private lemma continuous_of_clamp_Icc {β : Type*} [TopologicalSpace β] {F : ℝ × E3 → β}
    (hclamp : ∀ t x, F (t, x) = F (max t 0, x))
    (hcon : ∀ T : ℝ, 0 ≤ T → ContinuousOn F (Set.Icc 0 T ×ˢ Set.univ)) :
    Continuous F := by
  rw [continuous_iff_continuousAt]; intro q₀
  set T : ℝ := max q₀.1 0 + 1; have hT0 : 0 ≤ T := by positivity
  let φ : ℝ × E3 → ℝ × E3 := fun q ↦ (max q.1 0, q.2)
  have hsub : ∀ q ∈ Metric.ball q₀.1 (1 / 2) ×ˢ (Set.univ : Set E3),
      φ q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E3) := fun q hq ↦ by
    have hlt : |q.1 - q₀.1| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hq.1
    exact ⟨⟨le_max_right _ _, max_le (by linarith [(abs_lt.mp hlt).2, le_max_left q₀.1 0]) hT0⟩,
      Set.mem_univ _⟩
  exact (((hcon T hT0).comp ((continuous_fst.max continuous_const).prodMk continuous_snd
    ).continuousOn hsub).continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self (by norm_num), Set.mem_univ _⟩)).congr
    (Eventually.of_forall fun q ↦ (hclamp q.1 q.2).symm)

/-- Dispersive regularity and decay closure `IsDecayingForceField α η₀` for
`picardLimitForceField`. -/
theorem isDecayingForceField_picardLimitForceField {c : WithTop ℝ} {α C_w η₀ s η β : ℝ}
    (hc : (1 : WithTop ℝ) ≤ c) (hα : 1 < α) (hs : 3 < s) (hη₀_nn : 0 ≤ η₀)
    (hη₀_le : η₀ ≤ α) (hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hboot : forceBootstrapConst α C_w s * |β| * η ≤ η₀) :
    IsDecayingForceField α η₀ (picardLimitForceField c β w f₀) := by
  let E_n := picardForceField c β w f₀; let E_lim := picardLimitForceField c β w f₀
  let G : ℝ × E3 → (E3 →L[ℝ] E3) := fun q ↦
    Filter.limUnder Filter.atTop (fun n ↦ fderiv ℝ (E_n n (max q.1 0)) q.2)
  have hdec := isDecayingForceField_picardForceField (c := c) hc hα hs hη₀_nn hη₀_le hsmall hK
    hf₀ hboot
  have hU_E := fun T (hT : 0 ≤ T) ↦ (tendstoUniformlyOn_picardForceField hc hα hs hη₀_nn hη₀_le
    hsmall hK hf₀ hboot hT).choose_spec.2.2
  have hU_F := fun T (hT : 0 ≤ T) ↦ tendstoUniformlyOn_fderiv_picardForceField hc hα hs hη₀_nn
    hη₀_le hsmall hK hf₀ hboot hT
  have hclamp_E : ∀ t : ℝ, E_lim t = E_lim (max t 0) := fun t ↦ by
    ext x i; simp only [E_lim, picardLimitForceField_apply, max_eq_left (le_max_right t 0)]
  have hfd_max : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Set.Icc 0 T, ∀ x : E3,
      HasFDerivAt (E_lim t) (G (t, x)) x := fun T hT t ht x ↦ by
    have hslice : ∀ {β} [PseudoMetricSpace β] {F : ℕ → ℝ × E3 → β} {G₀ : ℝ × E3 → β},
        TendstoUniformlyOn F G₀ atTop (Set.Icc 0 T ×ˢ Set.univ) →
        TendstoUniformly (fun n z ↦ F n (t, z)) (fun z ↦ G₀ (t, z)) atTop := fun hU ↦
      Metric.tendstoUniformly_iff.mpr fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.mp hU ε hε).mono fun _ hn z ↦ hn (t, z) ⟨ht, Set.mem_univ z⟩
    exact hasFDerivAt_of_tendstoUniformly (hslice (hU_F T hT))
      (fun n z ↦ (((hdec n).contDiff t).differentiable one_ne_zero z).hasFDerivAt)
      (fun z ↦ (hslice (hU_E T hT)).tendsto_at z) x
  have hfd_eq : ∀ t : ℝ, ∀ x : E3, fderiv ℝ (E_lim t) x = G (max t 0, x) := fun t x ↦ by
    rw [hclamp_E t]
    exact (hfd_max (max t 0) (le_max_right t 0) (max t 0) ⟨le_max_right t 0, le_rfl⟩ x).fderiv
  have hG_clamp : ∀ t : ℝ, ∀ x : E3, G (t, x) = G (max t 0, x) := fun t x ↦ by
    dsimp only [G]; rw [max_eq_left (le_max_right t 0)]
  have hcont_fd : Continuous (fun q : ℝ × E3 ↦ fderiv ℝ (E_lim q.1) q.2) :=
    (continuous_of_clamp_Icc hG_clamp fun T hT ↦ (hU_F T hT).continuousOn ((Eventually.of_forall
      fun n ↦ (hdec n).continuous_fderiv.continuousOn).frequently)).congr fun q ↦
      (hG_clamp q.1 q.2).trans (hfd_eq q.1 q.2).symm
  refine ⟨continuous_of_clamp_Icc (fun t x ↦ congrFun (hclamp_E t) x) fun T hT ↦
      (hU_E T hT).continuousOn ((Eventually.of_forall
        fun n ↦ (hdec n).continuous.continuousOn).frequently),
    fun t ↦ contDiff_one_iff_fderiv.mpr ⟨fun x ↦ by
      change DifferentiableAt ℝ (E_lim t) x; rw [hclamp_E t]
      exact (hfd_max _ (le_max_right t 0) _ ⟨le_max_right t 0, le_rfl⟩ x).differentiableAt,
      hcont_fd.comp (continuous_const.prodMk continuous_id)⟩, hcont_fd, fun t ht x y ↦ ?_⟩
  have htend_E : Tendsto (fun n ↦ E_n n t x) atTop (𝓝 (E_lim t x)) :=
    (hU_E t ht).tendsto_at (x := (t, x)) ⟨⟨ht, le_rfl⟩, Set.mem_univ x⟩
  have htend_fd : Tendsto (fun n ↦ fderiv ℝ (E_n n t) y) atTop (𝓝 (fderiv ℝ (E_lim t) y)) := by
    have hG := (hU_F t ht).tendsto_at (x := (t, y)) ⟨⟨ht, le_rfl⟩, Set.mem_univ y⟩
    change Tendsto (fun n ↦ fderiv ℝ (E_n n t) y) atTop (𝓝 (G (t, y))) at hG
    rwa [hfd_eq t y, max_eq_left ht]
  exact le_of_tendsto ((tendsto_const_nhds.mul htend_E.norm).add
    (tendsto_const_nhds.mul htend_fd.norm)) (Eventually.of_forall fun n ↦ (hdec n).2.2.2 t ht x y)

end LimitRegularity

/-! ### 4. Small-Data Global Existence, Uniqueness, and Non-Vacuity Witness -/

section GlobalExistenceMain

/-- Global existence and unconditional uniqueness of classical small-data solutions to the
3D relativistic ($1 \le c < \infty$) and non-relativistic ($c = \infty$) Vlasov equations with
short-range interaction potential, together with uniform-in-$c$ dispersive decay bounds on the
associated force field. -/
theorem exists_unique_global_classicalVlasovSol {α C_w s β η : ℝ}
    (hα : 1 < α) (hs : 3 < s) {w : E3 → ℝ} (hK : ShortRangeKernel α C_w (gradient w))
    {f₀ : E3 → E3 → ℝ} (hf₀ : IsSmallInitialData s η f₀)
    (hη : η ≤ globalExistenceThreshold α C_w s β) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η < η₀ ∧ η₀ ≤ α ∧ waveOpDerivConst α * η₀ ≤ 1 / 2 ∧
      ∀ c : WithTop ℝ, (1 : WithTop ℝ) ≤ c →
        ∃ f : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ f ∧
          IsDecayingForceField α η₀ (selfForceField β w f) ∧
          ∀ g : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ g →
            ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f t x p = g t x p := by
  set η₀ := picardAmplitude α
  have hη₀_pos : 0 < η₀ := picardAmplitude_pos hα
  have hη₀_le : η₀ ≤ α := picardAmplitude_le_alpha (by linarith)
  have hsmall : waveOpDerivConst α * η₀ ≤ 1 / 2 := waveOpDerivConst_mul_picardAmplitude_le hα
  have hboot := forceBootstrapConst_mul_le_picardAmplitude hα hK.2.2.1 hs hη
  refine ⟨η₀, hη₀_pos, hη.trans_lt (globalExistenceThreshold_lt_picardAmplitude hα),
    hη₀_le, hsmall, fun c hc ↦ ?_⟩
  let E_lim := picardLimitForceField c β w f₀
  have hE_lim := isDecayingForceField_picardLimitForceField hc hα hs hη₀_pos.le hη₀_le hsmall hK
    hf₀ hboot
  let E_sol := selfForceField β w (perturbedFlowDist c E_lim f₀)
  let f := perturbedFlowDist c E_sol f₀
  have hE_sol_dec : IsDecayingForceField α η₀ E_sol :=
    (isDecayingForceField_selfForceField_perturbedFlowDist hc hα hs hη₀_le hsmall hK hE_lim hf₀
      β).mono hboot
  have hdec := isDecayingForceField_picardForceField (c := c) hc hα hs hη₀_pos.le hη₀_le hsmall hK
    hf₀ hboot
  have hagree : ∀ t : ℝ, 0 ≤ t → ∀ x : E3, E_sol t x = E_lim t x := fun t ht x ↦ by
    obtain ⟨C_t, _, hbound, _⟩ := tendstoUniformlyOn_picardForceField hc hα hs hη₀_pos.le hη₀_le
      hsmall hK hf₀ hboot ht
    set M := η₀ * max 1 ((1 + t) ^ (-(α + 1))); set L := η₀ * max 1 ((1 + t) ^ (-(α + 2)))
    have hM_nn : 0 ≤ M := by positivity
    have hL_nn : 0 ≤ L := by positivity
    set A := bieleckiLipConst α C_w s η β t M L
    have hdiff : ∀ n : ℕ, ‖picardForceField c β w f₀ (n + 1) t x - E_sol t x‖ ≤
        A * (t * (2 * C_t * (1 / 2 : ℝ) ^ n)) := fun n ↦ by
      rw [picardForceField_succ_def]
      exact (norm_selfForceField_perturbedFlowDist_sub_le hs hK (hdec n).isCompactBoundedForceField
        hE_lim.isCompactBoundedForceField hf₀ ht hM_nn hL_nn (fun _ hτ z ↦ decaying_Icc_bounds
        (hdec n) hτ z) (fun _ hτ z ↦ decaying_Icc_bounds hE_lim hτ z) ⟨ht, le_rfl⟩ x).trans
        (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on ht
          (intervalIntegrable_fieldSupDiff (hdec n).isCompactBoundedForceField
            hE_lim.isCompactBoundedForceField ht ⟨ht, le_rfl⟩) intervalIntegrable_const
          fun τ hτ ↦ fieldSupDiff_le_of_forall fun z ↦ hbound n τ hτ z).trans_eq (by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]))
          (bieleckiLipConst_nonneg hs ht hM_nn hK hf₀))
    have htend_half : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff (by
        simpa only [mul_zero, mul_assoc] using
          (tendsto_const_nhds (x := A * (t * (2 * C_t)))).mul htend_half)))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
        hbound (n + 1) t ⟨ht, le_rfl⟩ x) (by simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := 2 * C_t)).mul (htend_half.comp (tendsto_add_atTop_nat 1)))))
  have hflow_eq : charFlow c E_sol = charFlow c E_lim := by
    have hvec : charVecField c E_sol = charVecField c E_lim := funext₂ fun s z ↦ by
      rw [charVecField_apply, charVecField_apply, hagree (max s 0) (le_max_right s 0) z.1]
    ext s t x p <;> simp only [charFlow_apply, hvec]
  have hf_eq : f = perturbedFlowDist c E_lim f₀ := by
    ext t x p; simp only [f, perturbedFlowDist_apply, charX_apply, charP_apply, hflow_eq]
  have hf_sol := isClassicalVlasovSol_of_isSmallInitialData hs hf₀
    hE_sol_dec.isCompactBoundedForceField (by change E_sol = selfForceField β w f; rw [hf_eq])
  exact ⟨f, hf_sol, by rwa [show selfForceField β w f = E_sol by dsimp only [E_sol]; rw [hf_eq]],
    fun g hg t ht x p ↦ eq_of_isClassicalVlasovSol hs hK hf₀ hf_sol hg ht x p⟩

/-- Non-vacuity witness: for any $1 < \alpha < 2$, $C_w > 0$, $s > 3$, $\beta \in \mathbb{R}$, and
short-range potential $w$, there exists a nontrivial nonnegative $f^0 \in C^\infty_c(\mathbb{R}^3
\times \mathbb{R}^3)$ with $f^0(0, 0) > 0$ below the global existence threshold, admitting a unique
global classical Vlasov solution with uniform-in-$c$ decaying force field for all $1 \le c \le
\infty$. -/
theorem exists_nonzero_compactSupport_smallData_vlasovSol {α C_w s β : ℝ}
    (hα : 1 < α) (hs : 3 < s) {w : E3 → ℝ} (hw : ShortRangePotential α C_w w) :
    ∃ (f₀ : E3 → E3 → ℝ) (η η₀ : ℝ),
      ContDiff ℝ ∞ (Function.uncurry f₀) ∧ HasCompactSupport (Function.uncurry f₀) ∧
      (∀ x p : E3, 0 ≤ f₀ x p) ∧ 0 < f₀ 0 0 ∧
      0 < η ∧ η ≤ globalExistenceThreshold α C_w s β ∧ IsSmallInitialData s η f₀ ∧
      0 < η₀ ∧ η < η₀ ∧ η₀ ≤ α ∧ waveOpDerivConst α * η₀ ≤ 1 / 2 ∧
      ∀ c : WithTop ℝ, (1 : WithTop ℝ) ≤ c →
        ∃ f : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ f ∧
          IsDecayingForceField α η₀ (selfForceField β w f) ∧
          ∀ g : ℝ → E3 → E3 → ℝ, IsClassicalVlasovSol c β w f₀ g →
            ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f t x p = g t x p := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g : E3 × E3 → ℝ := fun q ↦ b q.1 * b q.2
  have hg_cd : ContDiff ℝ ∞ g := (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  have hg_supp_sub : Function.support g ⊆ Metric.closedBall (0 : E3 × E3) 2 := fun q hq ↦ by
    have hq1 := b.support_eq ▸ Function.mem_support.mpr
      (left_ne_zero_of_mul (Function.mem_support.mp hq))
    have hq2 := b.support_eq ▸ Function.mem_support.mpr
      (right_ne_zero_of_mul (Function.mem_support.mp hq))
    rw [Metric.mem_ball, dist_zero_right] at hq1 hq2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; exact max_le hq1.le hq2.le
  have hg_tsupp_sub : tsupport g ⊆ Metric.closedBall (0 : E3 × E3) 2 :=
    closure_minimal hg_supp_sub Metric.isClosed_closedBall
  let W : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ 8 * |g q| +
      TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ 9 * ‖fderiv ℝ g q‖
  have hjb_pow : ∀ k : ℕ, Continuous (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ s * TauCeti.PDE.japaneseBracket q.2 ^ k) := fun k ↦
    ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_fst).rpow_const
      (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')).mul
      ((TauCeti.PDE.contDiff_japaneseBracket.continuous.comp continuous_snd).pow k)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3 × E3) 2).exists_bound_of_continuousOn
    (((hjb_pow 8).mul hg_cd.continuous.abs).add
      ((hjb_pow 9).mul (hg_cd.continuous_fderiv (by simp)).norm)).continuousOn
  set M₁ : ℝ := max M 1; have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_le : ∀ q : E3 × E3, W q ≤ M₁ := fun q ↦ by
    by_cases hq : q ∈ Metric.closedBall (0 : E3 × E3) 2
    · exact (le_abs_self _).trans ((hM q hq).trans (le_max_left _ _))
    · have hg0 : g q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (hg_tsupp_sub h)
      have hfd0 : fderiv ℝ g q = 0 := by_contra fun hne ↦
        hq (hg_tsupp_sub (support_fderiv_subset ℝ (Function.mem_support.mpr hne)))
      simpa [W, hg0, hfd0] using hM₁_pos.le
  set η := globalExistenceThreshold α C_w s β
  have hη_pos : 0 < η := globalExistenceThreshold_pos hα
  set ε : ℝ := η / M₁; have hε_pos : 0 < ε := div_pos hη_pos hM₁_pos
  let f₀ : E3 → E3 → ℝ := fun x p ↦ ε * g (x, p)
  have hf₀_cd : ContDiff ℝ ∞ (Function.uncurry f₀) :=
    show ContDiff ℝ ∞ (fun q ↦ ε * g q) from contDiff_const.mul hg_cd
  have hf₀_csupp : HasCompactSupport (Function.uncurry f₀) :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) 2)
      hg_supp_sub).comp_left (mul_zero ε)
  have hf₀_nn : ∀ x p : E3, 0 ≤ f₀ x p := fun _ _ ↦
    mul_nonneg hε_pos.le (mul_nonneg b.nonneg b.nonneg)
  have hf₀_pos : 0 < f₀ 0 0 := by
    simp [f₀, g, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), hε_pos]
  have hf₀_small : IsSmallInitialData s η f₀ := by
    refine ⟨hf₀_cd.of_le (by simp), hf₀_nn, fun x p ↦ ?_⟩
    have hfd : fderiv ℝ (Function.uncurry f₀) (x, p) = ε • fderiv ℝ g (x, p) :=
      ((hg_cd.differentiable (by simp) (x, p)).hasFDerivAt.const_smul ε).fderiv
    rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
      show |f₀ x p| = ε * |g (x, p)| by dsimp only [f₀]; rw [abs_mul, abs_of_pos hε_pos]]
    calc _ = ε * W (x, p) := by dsimp only [W]; ring
      _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hW_le (x, p)) hε_pos.le
      _ = η := by dsimp [ε]; field_simp [hM₁_pos.ne']
  obtain ⟨η₀, hη₀_pos, hη_lt, hη₀_le, hsmall, hsol⟩ :=
    exists_unique_global_classicalVlasovSol hα hs hw.shortRangeKernel hf₀_small le_rfl
  exact ⟨f₀, η, η₀, hf₀_cd, hf₀_csupp, hf₀_nn, hf₀_pos, hη_pos, le_rfl, hf₀_small, hη₀_pos, hη_lt,
    hη₀_le, hsmall, hsol⟩

/-- Combined global existence and repaired $O((1 + t)^{-(\alpha - 1)})$ $L^1(\mathbb{R}^6)$
scattering theorem under the global existence threshold `globalExistenceThreshold`. -/
theorem scattering_of_globalExistenceThreshold {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {α C_w s β η : ℝ} (hα : 1 < α) (hs : 3 < s) {w : E3 → ℝ}
    (hK : ShortRangeKernel α C_w (gradient w)) {f₀ : E3 → E3 → ℝ}
    (hf₀ : IsSmallInitialData s η f₀) (hη : η ≤ globalExistenceThreshold α C_w s β)
    {f : ℝ → E3 → E3 → ℝ} (hf : IsClassicalVlasovSol c β w f₀ f) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η < η₀ ∧ η₀ ≤ α ∧ waveOpDerivConst α * η₀ ≤ 1 / 2 ∧
      (∀ z : E3 × E3, 0 ≤ scatteringProfile c (selfForceField β w f) f₀ z) ∧
      Integrable (scatteringProfile c (selfForceField β w f) f₀) volume ∧
      Continuous (limitingWaveOp c (selfForceField β w f)) ∧
      (∀ x p : E3, Tendsto (fun t ↦ (charX c (selfForceField β w f) t 0 x p -
        t • KineticTransport.relativisticVelocity c (charP c (selfForceField β w f) t 0 x p),
        charP c (selfForceField β w f) t 0 x p))
        atTop (𝓝 (limitingWaveOp c (selfForceField β w f) (x, p)))) ∧
      (∀ x p : E3, Tendsto (fun t ↦ f t (x + t • KineticTransport.relativisticVelocity c p) p)
        atTop (𝓝 (scatteringProfile c (selfForceField β w f) f₀ (x, p)))) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫ z : E3 × E3,
          |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
            scatteringProfile c (selfForceField β w f) f₀ z| ≤
        scatteringRateConst α * η₀ * (1 + t) ^ (-(α - 1)) *
          ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖) := by
  obtain ⟨η₀, hη₀_pos, hη_lt, hη₀_le, hsmall, hsol⟩ :=
    exists_unique_global_classicalVlasovSol hα hs hK hf₀ hη
  obtain ⟨f_u, hf_u, hE_u, huniq⟩ := hsol c hc
  have heq : ∀ t : ℝ, 0 ≤ t → ∀ x p : E3, f t x p = f_u t x p :=
    fun t ht x p ↦ (huniq f hf t ht x p).symm
  have hEeq : ∀ t : ℝ, 0 ≤ t → ∀ x : E3,
      selfForceField β w f t x = selfForceField β w f_u t x := fun t ht x ↦ by
    simp only [selfForceField_apply]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [momentumAverage_apply]; congr 1
    exact integral_congr_ae (ae_of_all _ fun p ↦ heq t ht y p)
  have hflow : charFlow c (selfForceField β w f) = charFlow c (selfForceField β w f_u) := by
    have hvec : charVecField c (selfForceField β w f) = charVecField c (selfForceField β w f_u) :=
      funext₂ fun s z ↦ by simp only [charVecField_apply, hEeq (max s 0) (le_max_right s 0)]
    ext s t x p <;> simp only [charFlow_apply, hvec]
  have hwop : limitingWaveOp c (selfForceField β w f) =
      limitingWaveOp c (selfForceField β w f_u) := by
    refine funext fun z ↦ Prod.ext ?_ ?_ <;>
    · simp only [limitingWaveOp_apply, charX_apply, charP_apply, hflow]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        rw [hEeq τ (Set.mem_Ioi.mp hτ).le]
  have hprof : scatteringProfile c (selfForceField β w f) f₀ =
      scatteringProfile c (selfForceField β w f_u) f₀ := by
    ext z; simp only [scatteringProfile_apply, limitingWaveOpInv_apply, hwop]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    scattering_of_isSmallInitialData hc hα hs hη₀_le hsmall hf₀ hf_u hE_u
  refine ⟨η₀, hη₀_pos, hη_lt, hη₀_le, hsmall, hprof ▸ h1, hprof ▸ h2, hwop ▸ h3,
    fun x p ↦ by simpa only [charX_apply, charP_apply, hflow, hwop] using h4 x p,
    fun x p ↦ hprof ▸ (h5 x p).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq t ht _ _).symm),
    fun t ht ↦ ?_⟩
  simpa only [hprof, show ∀ z : E3 × E3,
      |f t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
        scatteringProfile c (selfForceField β w f_u) f₀ z| =
      |f_u t (z.1 + t • KineticTransport.relativisticVelocity c z.2) z.2 -
        scatteringProfile c (selfForceField β w f_u) f₀ z| from
    fun z ↦ by rw [heq t ht]] using h6 t ht

end GlobalExistenceMain

end Papers.arxiv_2509_08072
