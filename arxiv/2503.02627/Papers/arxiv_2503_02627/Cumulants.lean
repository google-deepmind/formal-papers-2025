module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MarcinkiewiczCumulantExt
public import Papers.arxiv_2503_02627.LatticeMomentsTail

import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Cumulant Expansions of Smooth Linear Statistics

This module formalizes the cumulant expansions of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, together with the uniform polynomial cumulant growth bound
Eq. (12) used in high-dimensional and heavy-tailed central limit theorems.
Variance asymptotics (Proposition 2.2, `prop_var*`) live in
`Papers/arxiv_2503_02627/VarianceAsymptotics.lean`.

## Main declarations

- `Papers.arxiv_2503_02627.lemma_poisson_k_0`: Schwartz-space perturbed-lattice Poisson summation
  identity.
- `Papers.arxiv_2503_02627.lemma_tail_0`: rapid $O(r^{-\beta})$ decay of the dilated non-zero
  lattice Fourier-convolution tail.
- `Papers.arxiv_2503_02627.diagCumulant_nonStatLinearStat_eq_tsum`: exact Fourier-convolution
  lattice series representation of $\kappa_m(T_r^0)$.
- `Papers.arxiv_2503_02627.prop_kappa`, `Papers.arxiv_2503_02627.prop_kappa_isBigO`: asymptotic
  expansion of $\kappa_m(T_r^0)$ up to $O(r^{-\beta})$.
- `Papers.arxiv_2503_02627.cor_expec_var_mean`,
  `Papers.arxiv_2503_02627.cor_expec_var_variance`, `Papers.arxiv_2503_02627.cor_expec_var`:
  mean and variance expansions of $T_r^0$.
- `Papers.arxiv_2503_02627.abs_diagCumulant_nonStatLinearStat_le`: uniform $O(r^d)$ upper bound
  on $|\kappa_m(T_r^0)|$ for $r \ge 1$.

## Source correspondence

- `main.tex`:
  - Section 2, Lemma 2.1, Eq. (5):
    `lemma_poisson_k_0`.
  - Lemma 2.2: `lemma_tail_0`.
  - Proposition 2.1, Eq. (6): `diagCumulant_nonStatLinearStat_eq_tsum`,
    `prop_kappa`, `prop_kappa_isBigO`.
  - Corollary 2.1, Eq. (8): `cor_expec_var_mean`,
    `cor_expec_var_variance`, `cor_expec_var`.
  - Eq. (12): `abs_diagCumulant_nonStatLinearStat_le`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Shared Internal Schwartz, Partition, and Iterated-Convolution Helpers -/

private noncomputable def fourierSchwartz {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ (toComplexSchwartz f)

private theorem norm_fourierPaperReal_eq_fourierSchwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fourierPaperReal f x‖ = ‖fourierSchwartz f x‖ := by
  dsimp only [fourierSchwartz]
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, norm_fourierPaperReal]
  have hcoe : (toComplexSchwartz f : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ) :=
    funext fun z ↦ toComplexSchwartz_apply f z
  rw [hcoe]

private theorem conj_fourierPaperReal_eq_fourierSchwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (fourierPaperReal f x) = fourierSchwartz f x := by
  dsimp only [fourierSchwartz]
  rw [conj_fourierPaperReal, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  have hcoe : (toComplexSchwartz f : EuclideanSpace ℝ (Fin d) → ℂ) = fun z ↦ (f z : ℂ) :=
    funext fun z ↦ toComplexSchwartz_apply f z
  rw [hcoe]

private theorem continuous_norm_fourierPaperReal_schwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖) :=
  (fourierSchwartz f).continuous.norm.congr fun x ↦
    (norm_fourierPaperReal_eq_fourierSchwartz f x).symm

private theorem continuous_conj_fourierPaperReal_schwartz {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ starRingEnd ℂ (fourierPaperReal f x)) :=
  (fourierSchwartz f).continuous.congr fun x ↦
    (conj_fourierPaperReal_eq_fourierSchwartz f x).symm

private theorem continuous_perturbationCharFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) : Continuous (perturbationCharFun X P) := by
  have heq : perturbationCharFun X P = fun t ↦ charFun (P.map X) ((2 * Real.pi) • t) :=
    funext (perturbationCharFun_eq_charFun hX)
  rw [heq]; exact continuous_charFun.comp (continuous_const_smul (2 * Real.pi))

/-- Integrability of $|\mathcal{F}[f](x)|^2$ on $\mathbb{R}^d$ for a real Schwartz function $f$. -/
theorem integrable_norm_sq_fourierPaperReal {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f x‖ ^ 2) volume := by
  let F_sch := fourierSchwartz f
  let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 F_sch
  refine (F_sch.integrable.norm.const_mul S₀).mono'
    ((continuous_norm_fourierPaperReal_schwartz f).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hle : ‖F_sch x‖ ≤ S₀ := by simpa [S₀] using SchwartzMap.le_seminorm ℝ 0 0 F_sch x
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_fourierPaperReal_eq_fourierSchwartz, sq, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem finpartition_parts_pos {m : ℕ} (hm : 1 ≤ m)
    (Q : Finpartition (Finset.univ : Finset (Fin m))) : 1 ≤ Q.parts.card := by
  have hsum := Q.sum_card_parts
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  by_contra h0
  have hc0 : Q.parts.card = 0 := by omega
  rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hsum; omega

private theorem finpartition_univ_parts_top {m : ℕ} (hm : 1 ≤ m) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rcases Finset.subset_singleton_iff.mp
      (Finpartition.parts_top_subset (Finset.univ : Finset (Fin m))) with h0 | h1
  · obtain ⟨B, hB⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts_nonempty hne
    simp [h0] at hB
  · exact h1

private theorem finpartition_filter_card_one {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      fun Q ↦ Q.parts.card = 1) = {⊤} := by
  ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hcard
    have hsum := Q.sum_card_parts
    rw [hB, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at hsum
    ext S
    rw [hB, Finset.eq_univ_of_card B (hsum.trans (Fintype.card_fin m).symm),
      finpartition_univ_parts_top hm]
  · rintro rfl; rw [finpartition_univ_parts_top hm, Finset.card_singleton]

private noncomputable def partPowSchwartz {d m : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : Finpartition (Finset.univ : Finset (Fin m))) (i : Fin Q.parts.card) :
    𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  powSchwartz f (Q.parts.equivFin.symm i).1.card
    (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts (Q.parts.equivFin.symm i).2))

private theorem dilate_partPowSchwartz_coe {d m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (Q : Finpartition (Finset.univ : Finset (Fin m))) {r : ℝ} (hr : r ≠ 0)
    (i : Fin Q.parts.card) :
    (dilateSchwartz (partPowSchwartz f Q i) hr : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card :=
  funext fun z ↦ by simp [partPowSchwartz]

private theorem iteratedConv_eq_one_apply {d k : ℕ} (hk : k = 1)
    (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedConv k g x = g ⟨0, hk ▸ zero_lt_one⟩ x := by
  subst hk; rw [iteratedConv_one]; rfl

private theorem norm_iteratedConv_le_sup_mul_prod_l1 {d : ℕ} :
    ∀ (k : ℕ) (g : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → ℂ) (M₀ : ℝ),
      (∀ y, ‖g 0 y‖ ≤ M₀) → (∀ j : Fin k, Integrable (g j.succ) volume) →
      ∀ x, ‖iteratedConv (k + 1) g x‖ ≤ max M₀ 0 * ∏ j : Fin k, ∫ y, ‖g j.succ y‖ := by
  intro k; induction k with
  | zero =>
    intro g M₀ h0 _ x
    rw [iteratedConv_one, Fin.prod_univ_zero, mul_one]
    exact (h0 x).trans (le_max_left M₀ 0)
  | succ k ih =>
    intro g M₀ h0 hint x
    rw [iteratedConv_succ_succ, MeasureTheory.convolution_mul]
    let B : ℝ := max M₀ 0 * ∏ j : Fin k, ∫ y, ‖(Fin.init g) j.succ y‖
    have hih : ∀ z, ‖iteratedConv (k + 1) (Fin.init g) z‖ ≤ B :=
      ih (Fin.init g) M₀ h0 (fun j ↦ hint j.castSucc)
    have hlast_int : Integrable (g (Fin.last (k + 1))) volume := by
      have heq : Fin.last (k + 1) = (Fin.last k).succ := (Fin.succ_last k).symm
      rw [heq]; exact hint (Fin.last k)
    by_cases hint_l : Integrable (fun t ↦ g (Fin.last (k + 1)) t *
        iteratedConv (k + 1) (Fin.init g) (x - t)) volume
    · calc ‖∫ t, g (Fin.last (k + 1)) t * iteratedConv (k + 1) (Fin.init g) (x - t)‖
          ≤ ∫ t, ‖g (Fin.last (k + 1)) t * iteratedConv (k + 1) (Fin.init g) (x - t)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t, ‖g (Fin.last (k + 1)) t‖ * B :=
            integral_mono hint_l.norm (hlast_int.norm.mul_const B) fun t ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hih (x - t)) (norm_nonneg _)
        _ = (∫ t, ‖g (Fin.last (k + 1)) t‖) * B := integral_mul_const B _
        _ = max M₀ 0 * ∏ j : Fin (k + 1), ∫ y, ‖g j.succ y‖ := by
            dsimp only [B]
            rw [Fin.prod_univ_castSucc]
            have hcast : ∀ j : Fin k, (Fin.init g) j.succ = g j.castSucc.succ := fun j ↦ by
              simp only [Fin.init_def]; rfl
            simp_rw [hcast, Fin.succ_last]; ring
    · rw [integral_undef hint_l, norm_zero]
      exact mul_nonneg (le_max_right M₀ 0)
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)

private theorem summable_finset_sum_indexed {ι α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → β → α} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun b ↦ ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact h1.add h2

/-! ### 2. Schwartz Perturbed-Lattice Poisson Summation and Non-Zero Tail Decay -/

/-- Commutation of dilation and positive integer powers on `SchwartzMap`. -/
theorem dilateSchwartz_powSchwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) {r : ℝ} (hr : r ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    dilateSchwartz (powSchwartz f k hk) hr = powSchwartz (dilateSchwartz f hr) k hk := by
  ext x; simp

/-- Perturbed-lattice Poisson summation formula for Schwartz functions. -/
theorem lemma_poisson_k_0 {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (hn : 1 ≤ n)
    (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    Summable (fun x : Fin d → ℤ ↦ ∏ i : Fin n, ∫ ω, f i (intLatticeVec x + ξ ω) ∂P) ∧
      Summable (fun x : Fin d → ℤ ↦
        iteratedConv n
          (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
          (intLatticeVec x)) ∧
      ((∑' x : Fin d → ℤ, ∏ i : Fin n, ∫ ω, f i (intLatticeVec x + ξ ω) ∂P : ℝ) : ℂ) =
        ∑' x : Fin d → ℤ,
          iteratedConv n
            (fun i y ↦ starRingEnd ℂ (fourierPaperReal (f i) y) * perturbationCharFun ξ P y)
            (intLatticeVec x) :=
  lemma_poisson_k hn (fun i ↦ isSmoothLocalized_schwartz (f i)) hξ

/-- Rapid $O(r^{-\beta})$ decay of the non-zero lattice Fourier-convolution tail for dilated
Schwartz functions. -/
theorem lemma_tail_0 {d n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (ξ : Ω → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r),
      Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) *
            perturbationCharFun ξ P y) (intLatticeVec x.1)‖) ∧
      (∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖iteratedConv n (fun i y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f i) hr.ne') y) *
            perturbationCharFun ξ P y) (intLatticeVec x.1)‖) ≤ C * r ^ (-β) :=
  lemma_tail hn f hβ

/-! ### 3. Cumulant Expansion of $T_r^0$ (`prop_kappa` and Eq. (6)) -/

private theorem zero_mem_interior_integrableExpSet_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) :
    0 ∈ interior (integrableExpSet X P) := by
  have huniv : integrableExpSet X P = Set.univ := by
    ext t; simp only [Set.mem_univ, iff_true]
    change Integrable (fun ω ↦ Real.exp (t * X ω)) P
    refine Integrable.of_bound
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.comp_aemeasurable hX)
      (Real.exp (|t| * max B 0)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmul : |t * X ω| ≤ |t| * max B 0 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hB ω).trans (le_max_left B 0)) (abs_nonneg t)
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hmul)
  rw [huniv, interior_univ]; exact Set.mem_univ 0

private theorem diagCumulant_finset_sum_singleSite {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (r : ℝ) (F : Finset (Fin d → ℤ)) :
    diagCumulant m (fun ω ↦ ∑ x ∈ F, f (r⁻¹ • (intLatticeVec x + ξ x ω))) P =
      ∑ x ∈ F, diagCumulant m (fun ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))) P := by
  classical
  let g : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ x ω))
  let g₀ : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hg_bdd : ∀ x ω, |g x ω| ≤ M := fun x ω ↦ by
    simpa [g, M, Real.norm_eq_abs] using
      SchwartzMap.le_seminorm ℝ 0 0 f (r⁻¹ • (intLatticeVec x + ξ x ω))
  have hφ_meas : ∀ x : Fin d → ℤ,
      Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ f (r⁻¹ • (intLatticeVec x + v))) :=
    fun x ↦ (f.continuous.comp ((continuous_const_smul r⁻¹).comp
      (continuous_const_add (intLatticeVec x)))).measurable
  have hg_aemeas : ∀ x, AEMeasurable (g x) P :=
    fun x ↦ (hφ_meas x).comp_aemeasurable (hξ_id x).aemeasurable_fst
  have hg₀_aemeas : ∀ x, AEMeasurable (g₀ x) P :=
    fun x ↦ (hφ_meas x).comp_aemeasurable (hξ_id 0).aemeasurable_snd
  have hg_indep : iIndepFun g P := hξ_indep.comp _ hφ_meas
  suffices hsum : ∀ S : Finset (Fin d → ℤ),
      diagCumulant m (fun ω ↦ ∑ x ∈ S, g x ω) P = ∑ x ∈ S, diagCumulant m (g x) P by
    rw [hsum F]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← PaperLib.ProbabilityTheory.diagCumulant_id_map (hg_aemeas x) m,
      ← PaperLib.ProbabilityTheory.diagCumulant_id_map (hg₀_aemeas x) m]
    change diagCumulant m id
      (Measure.map ((fun v ↦ f (r⁻¹ • (intLatticeVec x + v))) ∘ ξ x) P) = _
    rw [((hξ_id x).comp (hφ_meas x)).map_eq]; rfl
  intro S; induction S using Finset.induction_on with
  | empty =>
    have hz : (fun _ : Ω ↦ ∑ x ∈ (∅ : Finset (Fin d → ℤ)), g x ‹_›) =
        ((0 : ℝ) • fun _ : Ω ↦ (0 : ℝ)) := by ext ω; simp
    rw [hz, diagCumulant_smul, zero_pow (by omega), zero_mul, Finset.sum_empty]
  | insert a S ha ih =>
    have hind' : g a ⟂ᵢ[P] (fun ω ↦ ∑ x ∈ S, g x ω) := by
      convert (hg_indep.indepFun_finsetSum_of_notMem₀ hg_aemeas ha).symm using 1; ext ω; simp
    have hS_aemeas : AEMeasurable (fun ω ↦ ∑ x ∈ S, g x ω) P := by
      convert Finset.aemeasurable_sum S (fun x _ ↦ hg_aemeas x) using 1; ext ω; simp
    have hS_bdd : ∀ ω, |∑ x ∈ S, g x ω| ≤ (S.card : ℝ) * M := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun x _ ↦ hg_bdd x ω).trans_eq (by simp))
    have hadd := hind'.diagCumulant_add
      (zero_mem_interior_integrableExpSet_of_bdd (hg_aemeas a) (hg_bdd a))
      (zero_mem_interior_integrableExpSet_of_bdd hS_aemeas hS_bdd) hm
    simp_rw [Finset.sum_insert ha]; rw [hadd, ih]

private theorem poisson_part_summable_and_eq {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {ξ₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ₀ : AEMeasurable ξ₀ P) {r : ℝ} (hr : 0 < r)
    (Q : Finpartition (Finset.univ : Finset (Fin m))) :
    let g₀ : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ₀ ω))
    Summable (fun x : Fin d → ℤ ↦ ∏ B ∈ Q.parts, ∫ ω, (g₀ x ω) ^ B.card ∂P) ∧
    ((∑' x : Fin d → ℤ, ∏ B ∈ Q.parts, ∫ ω, (g₀ x ω) ^ B.card ∂P : ℝ) : ℂ) =
      ∑' x : Fin d → ℤ, iteratedConv Q.parts.card
        (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
          perturbationCharFun ξ₀ P y)
        (intLatticeVec x) := by
  intro g₀
  let f_Q := fun i ↦ dilateSchwartz (partPowSchwartz f Q i) hr.ne'
  rcases lemma_poisson_k_0 (finpartition_parts_pos hm Q) f_Q hξ₀ with ⟨hs1, _, hseq⟩
  have hprod_eq : ∀ x : Fin d → ℤ,
      (∏ B ∈ Q.parts, ∫ ω, (g₀ x ω) ^ B.card ∂P) =
        ∏ i : Fin Q.parts.card, ∫ ω, f_Q i (intLatticeVec x + ξ₀ ω) ∂P := fun x ↦ by
    rw [← Finset.prod_coe_sort Q.parts (fun B ↦ ∫ ω, (g₀ x ω) ^ B.card ∂P),
      ← Q.parts.equivFin.symm.prod_comp (fun b : Q.parts ↦ ∫ ω, (g₀ x ω) ^ b.1.card ∂P)]
    exact Finset.prod_congr rfl fun i _ ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [f_Q, partPowSchwartz, g₀])
  refine ⟨hs1.congr fun x ↦ (hprod_eq x).symm, ?_⟩
  simp_rw [hprod_eq]; rw [hseq]
  exact tsum_congr fun x ↦ congrFun (congrArg (iteratedConv Q.parts.card)
    (funext fun i ↦ funext fun y ↦ by dsimp only [f_Q]; rw [dilate_partPowSchwartz_coe])) _

/-- Single-site lattice series identity $\kappa_m(T_r^0) = \sum_{x \in \mathbb{Z}^d}
\kappa_m(f((x + \xi_0) / r))$ from the proof of Proposition 2.1. -/
theorem diagCumulant_nonStatLinearStat_eq_tsum_singleSite {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) :
    Summable (fun x : Fin d → ℤ ↦
      diagCumulant m (fun ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))) P) ∧
    diagCumulant m (nonStatLinearStat f ξ r) P =
      ∑' x : Fin d → ℤ, diagCumulant m (fun ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))) P := by
  let g : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ x ω))
  let g₀ : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))
  have hg_aemeas : ∀ x, AEMeasurable (g x) P := fun x ↦
    (f.continuous.comp ((continuous_const_smul r⁻¹).comp
      (continuous_const_add (intLatticeVec x)))).measurable.comp_aemeasurable
      (hξ_id x).aemeasurable_fst
  have hmom_lim : ∀ k : ℕ, Tendsto
      (fun F : Finset (Fin d → ℤ) ↦ ∫ ω, (∑ x ∈ F, g x ω) ^ k ∂P)
      atTop (𝓝 (∫ ω, nonStatLinearStat f ξ r ω ^ k ∂P)) := by
    intro k
    rcases lemma_moment_nonStat (dilateSchwartz f hr.ne') hξ_indep hξ_id k with ⟨h_ae, h_int⟩
    have h_ae' : ∀ᵐ ω ∂P, Summable fun x : Fin d → ℤ ↦ |g x ω| :=
      h_ae.mono fun _ hω ↦ hω.congr fun x ↦ by simp [g]
    have h_int' : Integrable (fun ω ↦ (∑' x : Fin d → ℤ, |g x ω|) ^ k) P :=
      h_int.congr (Eventually.of_forall fun ω ↦ by simp [g])
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ (∑' x : Fin d → ℤ, |g x ω|) ^ k) (Eventually.of_forall fun F ↦ ?_)
      (Eventually.of_forall fun F ↦ ?_) h_int' ?_
    · have hF : AEMeasurable (fun ω ↦ ∑ x ∈ F, g x ω) P := by
        convert Finset.aemeasurable_sum F (fun x _ ↦ hg_aemeas x) using 1; ext ω; simp
      exact (hF.pow_const k).aestronglyMeasurable
    · filter_upwards [h_ae'] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((Finset.abs_sum_le_sum_abs _ _).trans (hω.sum_le_tsum F fun _ _ ↦ abs_nonneg _)) k
    · filter_upwards [h_ae'] with ω hω
      rw [nonStatLinearStat_def]
      exact (hω.of_abs.hasSum.pow k).congr fun F ↦ by simp [g]
  have hcum_lim : Tendsto
      (fun F : Finset (Fin d → ℤ) ↦ diagCumulant m (fun ω ↦ ∑ x ∈ F, g x ω) P)
      atTop (𝓝 (diagCumulant m (nonStatLinearStat f ξ r) P)) := by
    simp_rw [diagCumulant_eq_sum_card_parts hm]
    exact tendsto_finsetSum _ fun n _ ↦ Tendsto.const_mul _
      (tendsto_finsetSum _ fun Q _ ↦ tendsto_finsetProd _ fun B _ ↦ hmom_lim B.card)
  have hsum_single : Summable (fun x : Fin d → ℤ ↦ diagCumulant m (g₀ x) P) := by
    rw [show (fun x : Fin d → ℤ ↦ diagCumulant m (g₀ x) P) =
        fun x ↦ ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
          ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
            (fun Q ↦ Q.parts.card = n),
            ∏ B ∈ Q.parts, ∫ ω, (g₀ x ω) ^ B.card ∂P
        from funext fun x ↦ diagCumulant_eq_sum_card_parts hm (g₀ x) P]
    exact summable_finset_sum_indexed _ fun n _ ↦
      (summable_finset_sum_indexed _ fun Q _ ↦
        (poisson_part_summable_and_eq hm f (hξ_id 0).aemeasurable_snd hr Q).1).mul_left _
  have hcum_lim' : Tendsto
      (fun F : Finset (Fin d → ℤ) ↦ diagCumulant m (fun ω ↦ ∑ x ∈ F, g x ω) P)
      atTop (𝓝 (∑' x : Fin d → ℤ, diagCumulant m (g₀ x) P)) := by
    rw [show (fun F : Finset (Fin d → ℤ) ↦ diagCumulant m (fun ω ↦ ∑ x ∈ F, g x ω) P) =
        fun F ↦ ∑ x ∈ F, diagCumulant m (g₀ x) P
        from funext fun F ↦ diagCumulant_finset_sum_singleSite hm f hξ_indep hξ_id r F]
    exact hsum_single.hasSum
  exact ⟨hsum_single, tendsto_nhds_unique hcum_lim hcum_lim'⟩

/-- Exact Fourier-convolution lattice series representation of $\kappa_m(T_r^0)$. -/
theorem diagCumulant_nonStatLinearStat_eq_tsum {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) :
    (diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) =
      ∑ n ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∑' x : Fin d → ℤ,
            iteratedConv Q.parts.card
              (fun i y ↦ starRingEnd ℂ
                (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
                perturbationCharFun (ξ 0) P y)
              (intLatticeVec x) := by
  let g₀ : (Fin d → ℤ) → Ω → ℝ := fun x ω ↦ f (r⁻¹ • (intLatticeVec x + ξ 0 ω))
  have hQ_pk := fun Q ↦ poisson_part_summable_and_eq hm f (hξ_id 0).aemeasurable_snd hr Q
  rw [(diagCumulant_nonStatLinearStat_eq_tsum_singleSite hm f hξ_indep hξ_id hr).2]
  have hexp : (∑' x : Fin d → ℤ, diagCumulant m (g₀ x) P) =
      ∑ n ∈ Finset.Icc 1 m, (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∑' x : Fin d → ℤ, ∏ B ∈ Q.parts, ∫ ω, (g₀ x ω) ^ B.card ∂P := by
    simp_rw [diagCumulant_eq_sum_card_parts hm _ P]
    rw [Summable.tsum_finsetSum fun n _ ↦
      (summable_finset_sum_indexed _ fun Q _ ↦ (hQ_pk Q).1).mul_left _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum fun Q _ ↦ (hQ_pk Q).1]
  rw [hexp, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  exact congrArg₂ (· * ·) (by push_cast; rfl) (Finset.sum_congr rfl fun Q _ ↦ (hQ_pk Q).2)

private theorem tsum_sub_zero_eq_tsum_ne_zero {d : ℕ} {s : (Fin d → ℤ) → ℂ} (hs : Summable s) :
    (∑' x : Fin d → ℤ, s x) - s 0 = ∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1 := by
  classical
  have hsub : (∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1) =
      ∑' x : Fin d → ℤ, ite (x = 0) 0 (s x) := by
    rw [show (∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1) =
        ∑' x : ({x : Fin d → ℤ | x ≠ 0} : Set (Fin d → ℤ)), s x.1 from rfl,
      tsum_subtype ({x : Fin d → ℤ | x ≠ 0}) s]
    refine tsum_congr fun x ↦ ?_; by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  rw [hs.tsum_eq_add_tsum_ite (0 : Fin d → ℤ), hsub, add_sub_cancel_left]

/-- Asymptotic expansion of the $m$-th cumulant $\kappa_m(T_r^0)$ up to $O(r^{-\beta})$ for every
$\beta > 0$. -/
theorem prop_kappa {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r →
      ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) -
        ∑ n ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
          ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
            (fun Q ↦ Q.parts.card = n),
            iteratedConv Q.parts.card
              (fun i y ↦ starRingEnd ℂ
                (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
                perturbationCharFun (ξ 0) P y)
              0‖ ≤ C * r ^ (-β) := by
  choose C_Q hCQ0 hCQ using fun Q : Finpartition (Finset.univ : Finset (Fin m)) ↦
    lemma_tail_0 (finpartition_parts_pos hm Q) (partPowSchwartz f Q) hβ
  let C_tot : ℝ := ∑ n ∈ Finset.Icc 1 m, ((n - 1).factorial : ℝ) *
    ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      (fun Q ↦ Q.parts.card = n), C_Q Q
  have hC_tot0 : 0 ≤ C_tot :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun Q _ ↦ hCQ0 Q)
  refine ⟨C_tot, hC_tot0, fun {r} hr ↦ ?_⟩
  rw [diagCumulant_nonStatLinearStat_eq_tsum hm f hξ_indep hξ_id hr, ← Finset.sum_sub_distrib]
  have hdiff_eq : ∀ n ∈ Finset.Icc 1 m,
      ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∑' x : Fin d → ℤ, iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y)
            (intLatticeVec x)) -
      ((-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y)
            0) =
      (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∑' x : {x : Fin d → ℤ // x ≠ 0}, iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y)
            (intLatticeVec x.1) := by
    intro n _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun Q _ ↦ ?_)
    have hsum_Q := (lemma_poisson_k_0 (finpartition_parts_pos hm Q)
      (fun i ↦ dilateSchwartz (partPowSchwartz f Q i) hr.ne')
      (hξ_id 0).aemeasurable_snd).2.1
    have hsum_Q' : Summable (fun x : Fin d → ℤ ↦ iteratedConv Q.parts.card
        (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
          perturbationCharFun (ξ 0) P y) (intLatticeVec x)) :=
      hsum_Q.congr fun x ↦ congrArg (fun g ↦ iteratedConv Q.parts.card g (intLatticeVec x))
        (funext fun i ↦ funext fun y ↦ congrArg
          (fun h ↦ starRingEnd ℂ (fourierPaperReal h y) * perturbationCharFun (ξ 0) P y)
          (dilate_partPowSchwartz_coe f Q hr.ne' i))
    conv_lhs => rhs; rw [← intLatticeVec_zero d]
    exact tsum_sub_zero_eq_tsum_ne_zero hsum_Q'
  rw [Finset.sum_congr rfl hdiff_eq]
  calc ‖∑ n ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          ∑' x : {x : Fin d → ℤ // x ≠ 0}, iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y)
            (intLatticeVec x.1)‖
      ≤ ∑ n ∈ Finset.Icc 1 m, ((n - 1).factorial : ℝ) *
          ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
            (fun Q ↦ Q.parts.card = n), (C_Q Q * r ^ (-β)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ ↦ ?_))
          (Nat.cast_nonneg _)
        have htail_Q := hCQ Q (P := P) (ξ 0) hr
        have h_rew : ∀ x : {x : Fin d → ℤ // x ≠ 0},
            iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y) (intLatticeVec x.1) =
            iteratedConv Q.parts.card (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (dilateSchwartz (partPowSchwartz f Q i) hr.ne') y) *
              perturbationCharFun (ξ 0) P y) (intLatticeVec x.1) := fun x ↦
          congrArg (fun g ↦ iteratedConv Q.parts.card g (intLatticeVec x.1)) (funext fun i ↦
            funext fun y ↦ congrArg (fun h ↦ starRingEnd ℂ (fourierPaperReal h y) *
              perturbationCharFun (ξ 0) P y) (dilate_partPowSchwartz_coe f Q hr.ne' i).symm)
        refine (norm_tsum_le_tsum_norm (htail_Q.1.congr fun x ↦ by rw [h_rew x])).trans ?_
        simpa only [h_rew] using htail_Q.2
    _ = C_tot * r ^ (-β) := by
        dsimp only [C_tot]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_assoc, ← Finset.sum_mul]

/-- `Asymptotics.IsBigO` formulation of `prop_kappa` as $r \to \infty$. -/
theorem prop_kappa_isBigO {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    (fun r : ℝ ↦ (diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) -
      ∑ n ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
          (fun Q ↦ Q.parts.card = n),
          iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y)
            0) =O[atTop] (fun r : ℝ ↦ r ^ (-β)) := by
  rcases prop_kappa hm f hξ_indep hξ_id hβ with ⟨C, _, hC⟩
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le (-β))]; exact hC hr

/-! ### 4. Expectation, Variance, and Polynomial Cumulant Bound -/

/-- Second cumulant of $T_r^0$ coincides with its variance for every scale $r > 0$. -/
theorem diagCumulant_two_nonStatLinearStat {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {r : ℝ} (hr : 0 < r) :
    diagCumulant 2 (nonStatLinearStat f ξ r) P = variance (nonStatLinearStat f ξ r) P := by
  have hint1 : Integrable (nonStatLinearStat f ξ r) P := by
    simpa using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
  have hmem : MemLp (nonStatLinearStat f ξ r) 2 P :=
    (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr
      (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 2)
  rw [variance_eq_sub hmem, diagCumulant_two]; rfl

/-- Asymptotic expansion of $\mathbb{E}[T_r^0]$ up to $O(r^{-\beta})$. -/
theorem cor_expec_var_mean {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r →
      |∫ ω, nonStatLinearStat f ξ r ω ∂P - r ^ d * ∫ x, f x| ≤ C * r ^ (-β) := by
  rcases prop_kappa (le_refl 1) f hξ_indep hξ_id hβ with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun {r} hr ↦ ?_⟩
  have hparts_top := finpartition_univ_parts_top (le_refl 1)
  have hcard_top : (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.card = 1 := by
    rw [hparts_top, Finset.card_singleton]
  have hmain_eq :
      (∑ n ∈ Finset.Icc 1 1, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))).filter
          (fun Q ↦ Q.parts.card = n),
          iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y) 0) = ((r ^ d * ∫ x, f x : ℝ) : ℂ) := by
    rw [Finset.Icc_self, Finset.sum_singleton, finpartition_filter_card_one (le_refl 1),
      Finset.sum_singleton]
    have hc1 : (-1 : ℂ) ^ (1 - 1) * ((1 - 1).factorial : ℂ) = 1 := by norm_num
    rw [hc1, one_mul, iteratedConv_eq_one_apply hcard_top]
    have hcard_mem : ∀ b ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts, b.card = 1 :=
      fun b hb ↦ by rw [hparts_top, Finset.mem_singleton] at hb; simp [hb]
    rw [hcard_mem _ ((⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.equivFin.symm _).2]
    have hpow1 : (fun z ↦ f (r⁻¹ • z) ^ 1) = fun z ↦ f (r⁻¹ • z) := funext fun z ↦ pow_one _
    have hcov := Measure.integral_comp_smul (f : EuclideanSpace ℝ (Fin d) → ℝ) r⁻¹ (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hr d), smul_eq_mul] at hcov
    rw [hpow1, perturbationCharFun_zero, mul_one, fourierPaperReal_zero,
      integral_complex_ofReal, Complex.conj_ofReal, hcov]
  have hb := hC hr
  rw [diagCumulant_one, hmain_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- Asymptotic expansion of $\mathrm{Var}[T_r^0]$ up to $O(r^{-\beta})$. -/
theorem cor_expec_var_variance {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r →
      |variance (nonStatLinearStat f ξ r) P -
        r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2)| ≤ C * r ^ (-β) := by
  rcases prop_kappa (by decide : 1 ≤ 2) f hξ_indep hξ_id hβ with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun {r} hr ↦ ?_⟩
  have hparts_top := finpartition_univ_parts_top (by decide : 1 ≤ 2)
  have h2_filter :
      ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).filter
        fun Q ↦ Q.parts.card = 2) = {⊥} := by
    ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, fun h ↦ h ▸ by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]⟩
    have hmem_card1 : ∀ T ∈ Q.parts, T.card = 1 := fun T hT ↦ by
      have hge1 : ∀ U ∈ Q.parts, 1 ≤ U.card :=
        fun U hU ↦ Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hU)
      have hsum := Q.sum_card_parts; rw [Finset.card_univ, Fintype.card_fin] at hsum
      have hrest : (Q.parts.erase T).card ≤ ∑ U ∈ Q.parts.erase T, U.card :=
        (by simp : (Q.parts.erase T).card = ∑ _U ∈ Q.parts.erase T, 1).trans_le
          (Finset.sum_le_sum fun U hU ↦ hge1 U (Finset.mem_of_mem_erase hU))
      rw [Finset.card_erase_of_mem hT, hcard] at hrest
      have hsplit := Finset.add_sum_erase Q.parts Finset.card hT
      have hT_pos := hge1 T hT; omega
    ext S; rw [Finpartition.mem_bot_iff]; constructor
    · intro hS; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hmem_card1 S hS)
      exact ⟨a, Finset.mem_univ a, rfl⟩
    · rintro ⟨a, _, rfl⟩
      obtain ⟨T, hT, haT⟩ := Q.exists_mem (Finset.mem_univ a)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hmem_card1 T hT)
      rwa [Finset.mem_singleton.mp haT]
  have hterm1 :
      iteratedConv (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card
        (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^
            ((⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).1.card) y) *
          perturbationCharFun (ξ 0) P y) 0 =
        ((r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 : ℝ) : ℂ) := by
    have hcard₁ : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card = 1 := by
      rw [hparts_top, Finset.card_singleton]
    rw [iteratedConv_eq_one_apply hcard₁]
    have hcard_mem1 : ∀ b ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        b.card = 2 := fun b hb ↦ by rw [hparts_top, Finset.mem_singleton] at hb; simp [hb]
    rw [hcard_mem1 _ ((⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm _).2]
    have hcov := Measure.integral_comp_smul
      (fun x : EuclideanSpace ℝ (Fin d) ↦ f x ^ 2) r⁻¹ (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hr d), smul_eq_mul, ← integral_norm_sq_fourierPaperReal] at hcov
    rw [perturbationCharFun_zero, mul_one, fourierPaperReal_zero, integral_complex_ofReal,
      Complex.conj_ofReal, hcov]
  have hterm2 :
      iteratedConv (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card
        (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^
            ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).1.card) y) *
          perturbationCharFun (ξ 0) P y) 0 =
        ((r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 *
          ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2 : ℝ) : ℂ) := by
    have hcard₂ : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card = 2 := by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
    let h_factor : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
      starRingEnd ℂ (fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y) * perturbationCharFun (ξ 0) P y
    have hiter2 : ∀ (k : ℕ) (hk : k = 2) (g : Fin k → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ i, g i = h_factor) →
        iteratedConv k g 0 = MeasureTheory.convolution h_factor h_factor
          (ContinuousLinearMap.mul ℂ ℂ) volume 0 := by
      rintro _ rfl g hg; rw [show g = fun _ ↦ h_factor from funext hg, iteratedConv_two]
    have hbot_card : ∀ b ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        b.card = 1 := fun b hb ↦ by
      rw [Finpartition.mem_bot_iff] at hb; obtain ⟨a, _, ha⟩ := hb; rw [← ha, Finset.card_singleton]
    rw [hiter2 (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card hcard₂ _ fun i ↦ by
      rw [hbot_card _ ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).2]
      ext y; simp [h_factor], MeasureTheory.convolution_mul]
    have hprod_pt : ∀ y : EuclideanSpace ℝ (Fin d), h_factor y * h_factor (0 - y) =
        ((r ^ d * (r ^ d * (‖fourierPaperReal f (r • y)‖ ^ 2 *
          ‖perturbationCharFun (ξ 0) P y‖ ^ 2)) : ℝ) : ℂ) := by
      intro y; rw [zero_sub]; dsimp only [h_factor]
      rw [fourierPaperReal_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
        perturbationCharFun_neg]
      have hmul_c :
          (starRingEnd ℂ (fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y) *
            perturbationCharFun (ξ 0) P y) *
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y *
            starRingEnd ℂ (perturbationCharFun (ξ 0) P y)) =
          ((‖fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y‖ ^ 2 *
            ‖perturbationCharFun (ξ 0) P y‖ ^ 2 : ℝ) : ℂ) := by
        calc _ = (fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y *
                  starRingEnd ℂ (fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y)) *
                (perturbationCharFun (ξ 0) P y *
                  starRingEnd ℂ (perturbationCharFun (ξ 0) P y)) := by ring
          _ = _ := by
                rw [Complex.mul_conj, Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
                  ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hmul_c]; congr 1
      have hcov := TauCeti.fourier_comp_smul (fun z : EuclideanSpace ℝ (Fin d) ↦ (f z : ℂ)) r⁻¹ y
      rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, abs_inv,
        abs_of_pos (pow_pos hr d), inv_inv, inv_inv] at hcov
      have hnorm_dil : ‖fourierPaperReal (fun z ↦ f (r⁻¹ • z)) y‖ =
          r ^ d * ‖fourierPaperReal f (r • y)‖ := by
        rw [norm_fourierPaperReal, hcov, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le d),
          ← norm_fourierPaperReal]
      rw [hnorm_dil]; ring
    simp_rw [hprod_pt]; rw [integral_complex_ofReal]; congr 1
    have hchg := Measure.integral_comp_smul
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierPaperReal f x‖ ^ 2 * ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) r (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos hr d),
      smul_eq_mul] at hchg
    simp_rw [inv_smul_smul₀ hr.ne'] at hchg
    rw [integral_const_mul, integral_const_mul, hchg]
    have hpow_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'; field_simp [hpow_ne]
  have hint_sq := integrable_norm_sq_fourierPaperReal f
  have hint_phi : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal f x‖ ^ 2 * ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) volume := by
    have hφ_cont := continuous_perturbationCharFun P (hξ_id 0).aemeasurable_snd
    have hF_cont := continuous_norm_fourierPaperReal_schwartz f
    refine hint_sq.mono' ((hF_cont.pow 2).mul
      ((hφ_cont.comp (continuous_const_smul r⁻¹)).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hle1 : ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_perturbationCharFun_le (ξ 0) P _) 2
    exact mul_le_of_le_one_right (sq_nonneg _) hle1
  have hmain2 :
      (∑ n ∈ Finset.Icc 1 2, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
        ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).filter
          (fun Q ↦ Q.parts.card = n),
          iteratedConv Q.parts.card
            (fun i y ↦ starRingEnd ℂ
              (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
              perturbationCharFun (ξ 0) P y) 0) =
      ((r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 *
        (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) : ℝ) : ℂ) := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), finpartition_filter_card_one (by decide : 1 ≤ 2),
      h2_filter, Finset.sum_singleton, Finset.sum_singleton, hterm1, hterm2]
    have hc1 : (-1 : ℂ) ^ (1 - 1) * ((1 - 1).factorial : ℂ) = 1 := by norm_num
    have hc2 : (-1 : ℂ) ^ (2 - 1) * ((2 - 1).factorial : ℂ) = -1 := by norm_num
    rw [hc1, hc2, one_mul, neg_one_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub, ← mul_sub,
      ← integral_sub hint_sq hint_phi]
    congr 2; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hb := hC hr
  rw [diagCumulant_two_nonStatLinearStat f hξ_indep hξ_id hr, hmain2, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- Bundled expectation and variance asymptotic expansions of $T_r^0$. -/
theorem cor_expec_var {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    (∃ C₁ ≥ 0, ∀ {r : ℝ}, 0 < r →
      |∫ ω, nonStatLinearStat f ξ r ω ∂P - r ^ d * ∫ x, f x| ≤ C₁ * r ^ (-β)) ∧
    (∃ C₂ ≥ 0, ∀ {r : ℝ}, 0 < r →
      |variance (nonStatLinearStat f ξ r) P -
        r ^ d * ∫ x, ‖fourierPaperReal f x‖ ^ 2 *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2)| ≤ C₂ * r ^ (-β)) :=
  ⟨cor_expec_var_mean f hξ_indep hξ_id hβ, cor_expec_var_variance f hξ_indep hξ_id hβ⟩

/-- Uniform $O(r^d)$ upper bound on $|\kappa_m(T_r^0)|$ for $m \ge 1$ and $r \ge 1$. -/
theorem abs_diagCumulant_nonStatLinearStat_le {d m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) :
    ∃ c ≥ 0, ∀ {r : ℝ}, 1 ≤ r →
      |diagCumulant m (nonStatLinearStat f ξ r) P| ≤ c * r ^ d := by
  rcases prop_kappa hm f hξ_indep hξ_id zero_lt_one with ⟨C_tail, hC_tail0, hC_tail⟩
  have hQ_zero_bound : ∀ Q : Finpartition (Finset.univ : Finset (Fin m)),
      ∃ B_Q ≥ 0, ∀ {r : ℝ}, 0 < r →
        ‖iteratedConv Q.parts.card
          (fun i y ↦ starRingEnd ℂ
            (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
            perturbationCharFun (ξ 0) P y) 0‖ ≤ B_Q * r ^ d := by
    intro Q
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (finpartition_parts_pos hm Q)
    let f_i : Fin (k + 1) → 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
      fun j ↦ partPowSchwartz f Q (Fin.cast hk.symm j)
    let F_i : Fin (k + 1) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun j ↦ fourierSchwartz (f_i j)
    let S₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 (F_i 0)
    have hS₀ : 0 ≤ S₀ := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (F_i 0)
    let P_l1 : ℝ := ∏ j : Fin k, ∫ u, ‖F_i j.succ u‖
    have hP_l1 : 0 ≤ P_l1 := Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨S₀ * P_l1, mul_nonneg hS₀ hP_l1, fun {r} hr ↦ ?_⟩
    let g_r : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → ℂ := fun j y ↦
      starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f_i j) hr.ne') y) *
        perturbationCharFun (ξ 0) P y
    have hgr_eq : ∀ (n' : ℕ) (hn' : n' = k + 1)
        (g' : Fin n' → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ j : Fin (k + 1), g' (Fin.cast hn'.symm j) = g_r j) →
        iteratedConv n' g' 0 = iteratedConv (k + 1) g_r 0 := by
      rintro _ rfl g' hg'; exact congrArg (fun h ↦ iteratedConv (k + 1) h 0) (funext hg')
    rw [hgr_eq Q.parts.card hk _ fun j ↦ funext fun y ↦
      congrArg (fun h ↦ starRingEnd ℂ (fourierPaperReal h y) * perturbationCharFun (ξ 0) P y)
        (dilate_partPowSchwartz_coe f Q hr.ne' (Fin.cast hk.symm j)).symm]
    have hg_dil : ∀ j y, ‖g_r j y‖ ≤ r ^ d * ‖F_i j (r • y)‖ := fun j y ↦ by
      dsimp only [g_r]; rw [norm_mul, RCLike.norm_conj, norm_fourierPaperReal]
      have hcov := TauCeti.fourier_comp_smul (fun z ↦ (f_i j z : ℂ)) r⁻¹ y
      rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, abs_inv,
        abs_of_pos (pow_pos hr d), inv_inv, inv_inv] at hcov
      have heq_dil : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (dilateSchwartz (f_i j) hr.ne' x : ℂ)) = fun x ↦ (f_i j (r⁻¹ • x) : ℂ) :=
        funext fun x ↦ congrArg Complex.ofReal (dilateSchwartz_apply (f_i j) hr.ne' x)
      rw [heq_dil, hcov, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le d),
        ← norm_fourierPaperReal, norm_fourierPaperReal_eq_fourierSchwartz]
      exact mul_le_of_le_one_right (by positivity) (norm_perturbationCharFun_le (ξ 0) P y)
    have hg0_sup : ∀ y, ‖g_r 0 y‖ ≤ r ^ d * S₀ := fun y ↦ by
      have hle : ‖F_i 0 (r • y)‖ ≤ S₀ := by
        simpa [S₀] using SchwartzMap.le_seminorm ℝ 0 0 (F_i 0) (r • y)
      exact (hg_dil 0 y).trans (mul_le_mul_of_nonneg_left hle (pow_nonneg hr.le d))
    have hgr_int : ∀ j : Fin k, Integrable (g_r j.succ) volume := fun j ↦
      (((F_i j.succ).integrable.norm.comp_smul hr.ne').const_mul (r ^ d)).mono'
        ((continuous_conj_fourierPaperReal_schwartz
          (dilateSchwartz (f_i j.succ) hr.ne')).mul
          (continuous_perturbationCharFun P (hξ_id 0).aemeasurable_snd)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ hg_dil j.succ y)
    have hyoung := norm_iteratedConv_le_sup_mul_prod_l1 k g_r (r ^ d * S₀) hg0_sup hgr_int 0
    rw [max_eq_left (mul_nonneg (pow_nonneg hr.le d) hS₀)] at hyoung
    refine hyoung.trans ?_
    have hprod_le : (∏ j : Fin k, ∫ y, ‖g_r j.succ y‖) ≤ P_l1 := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j _ ↦ ?_
      calc ∫ y, ‖g_r j.succ y‖
          ≤ ∫ y, r ^ d * ‖F_i j.succ (r • y)‖ :=
            integral_mono (hgr_int j).norm
              (((F_i j.succ).integrable.norm.comp_smul hr.ne').const_mul (r ^ d))
              (hg_dil j.succ)
        _ = ∫ u, ‖F_i j.succ u‖ := by
            rw [integral_const_mul]
            have hchg := Measure.integral_comp_smul
              (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖F_i j.succ u‖) r (μ := volume)
            rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos hr d),
              smul_eq_mul] at hchg
            rw [hchg, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
    calc (r ^ d * S₀) * ∏ j : Fin k, ∫ y, ‖g_r j.succ y‖
        ≤ (r ^ d * S₀) * P_l1 :=
          mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (pow_nonneg hr.le d) hS₀)
      _ = (S₀ * P_l1) * r ^ d := by ring
  choose B_Q hBQ0 hBQ using hQ_zero_bound
  let C_main : ℝ := ∑ n ∈ Finset.Icc 1 m, ((n - 1).factorial : ℝ) *
    ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      (fun Q ↦ Q.parts.card = n), B_Q Q
  have hC_main0 : 0 ≤ C_main :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun Q _ ↦ hBQ0 Q)
  refine ⟨C_main + C_tail, add_nonneg hC_main0 hC_tail0, fun {r} hr1 ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let mainTerm : ℂ := ∑ n ∈ Finset.Icc 1 m, (-1 : ℂ) ^ (n - 1) * ((n - 1).factorial : ℂ) *
    ∑ Q ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      (fun Q ↦ Q.parts.card = n),
      iteratedConv Q.parts.card
        (fun i y ↦ starRingEnd ℂ
          (fourierPaperReal (fun z ↦ f (r⁻¹ • z) ^ (Q.parts.equivFin.symm i).1.card) y) *
          perturbationCharFun (ξ 0) P y) 0
  have hmain_le : ‖mainTerm‖ ≤ C_main * r ^ d := by
    dsimp only [mainTerm, C_main]; rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      mul_assoc, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ ↦ hBQ Q hr_pos)) (Nat.cast_nonneg _)
  have hr_inv_le : r ^ (-(1 : ℝ)) ≤ r ^ d :=
    (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)).trans (one_le_pow₀ hr1)
  rw [show |diagCumulant m (nonStatLinearStat f ξ r) P| =
      ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs]]
  calc ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ)‖
      = ‖mainTerm + ((diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) - mainTerm)‖ := by
        congr 1; ring
    _ ≤ ‖mainTerm‖ + ‖(diagCumulant m (nonStatLinearStat f ξ r) P : ℂ) - mainTerm‖ :=
        norm_add_le _ _
    _ ≤ C_main * r ^ d + C_tail * r ^ (-(1 : ℝ)) := add_le_add hmain_le (hC_tail hr_pos)
    _ ≤ C_main * r ^ d + C_tail * r ^ d := by gcongr
    _ = (C_main + C_tail) * r ^ d := by ring

end Papers.arxiv_2503_02627
