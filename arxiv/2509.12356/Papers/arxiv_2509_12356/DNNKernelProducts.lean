module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.TDNNDefs
public import Papers.arxiv_2509_12356.DNNKernelCoupling

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Conditional Expectations of Coupled DNN Kernel Products

Exact conditional expectations of coupled nearest-neighbor selector kernel products
$\kappa(x; Z_i, D_{[s]}) \kappa(x; Z'_j, D'_{[s]})$ for shared ($i = j < c$), mixed
($i < c \le j$), and disjoint ($c \le i, j$) index configurations.

## Main declarations

- `condProdKernelA`, `condProdKernelB`, `condProdKernelC`: conditional product kernel profiles.
- `condExp_dnnSelector_mul_same_ae_eq`, `condExp_dnnSelector_mul_mixed_ae_eq`,
  `condExp_dnnSelector_mul_disjoint_ae_eq`: conditional expectation formulas
  (`lem:cond_expec_kernel_prod`).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_KernelResults.tex`,
Lemma 9) under standard Lean axioms.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 4. Conditional Expectations of Coupled Kernel Products (`lem:cond_expec_kernel_prod`) -/

section CondExpecKernelProd

section Profiles

variable {k : ℕ}

/-- Conditional expected product profile for a shared observation (`i < c`). -/
noncomputable def condProdKernelA (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s c : ℕ) (x u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 - φ.real (Metric.closedBall x (dist x u))) ^ (2 * s - c - 1)

lemma condProdKernelA_def (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    condProdKernelA φ s c x =
      fun u ↦ (1 - φ.real (Metric.closedBall x (dist x u))) ^ (2 * s - c - 1) := (rfl)

@[simp, grind =]
lemma condProdKernelA_apply (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x u : EuclideanSpace ℝ (Fin k)) :
    condProdKernelA φ s c x u =
      (1 - φ.real (Metric.closedBall x (dist x u))) ^ (2 * s - c - 1) := (rfl)

lemma condProdKernelA_eq_dnnSelectorProfile (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s c : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    condProdKernelA φ s c x u = dnnSelectorProfile φ (2 * s - c) x u := by
  rw [condProdKernelA_apply, dnnSelectorProfile_apply]

theorem measurable_condProdKernelA (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) : Measurable (condProdKernelA φ s c x) := by
  simpa only [condProdKernelA_def, dnnSelectorProfile_def] using
    measurable_dnnSelectorProfile φ (2 * s - c) x

lemma condProdKernelA_nonneg_le_one (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure φ] (s c : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ condProdKernelA φ s c x u ∧ condProdKernelA φ s c x u ≤ 1 := by
  simpa only [condProdKernelA_apply, dnnSelectorProfile_apply] using
    dnnSelectorProfile_nonneg_le_one φ (2 * s - c) x u

/-- Conditional expected product profile for mixed observations (`i < c ≤ j`). -/
noncomputable def condProdKernelB (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s c : ℕ) (x u v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  if dist x v ≤ dist x u then
    (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) *
      (1 - φ.real (Metric.closedBall x (dist x v))) ^ (s - c - 1)
  else 0

lemma condProdKernelB_def (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    condProdKernelB φ s c x = fun u v ↦
      if dist x v ≤ dist x u then
        (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) *
          (1 - φ.real (Metric.closedBall x (dist x v))) ^ (s - c - 1)
      else 0 := (rfl)

@[simp, grind =]
lemma condProdKernelB_apply (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x u v : EuclideanSpace ℝ (Fin k)) :
    condProdKernelB φ s c x u v =
      if dist x v ≤ dist x u then
        (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) *
          (1 - φ.real (Metric.closedBall x (dist x v))) ^ (s - c - 1)
      else 0 := (rfl)

theorem measurable_condProdKernelB (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (Function.uncurry (condProdKernelB φ s c x)) := by
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (1 - φ.real (Metric.closedBall x (dist x p.1))) ^ (s - 1)) := by
    simpa only [dnnSelectorProfile_def, Function.comp_def] using
      (measurable_dnnSelectorProfile φ s x).comp measurable_fst
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (1 - φ.real (Metric.closedBall x (dist x p.2))) ^ (s - c - 1)) := by
    simpa only [dnnSelectorProfile_def, Function.comp_def] using
      (measurable_dnnSelectorProfile φ (s - c) x).comp measurable_snd
  exact Measurable.ite (measurableSet_le (hdist.comp measurable_snd) (hdist.comp measurable_fst))
    (h1.mul h2) measurable_const

lemma condProdKernelB_nonneg_le_one (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure φ] (s c : ℕ) (x u v : EuclideanSpace ℝ (Fin k)) :
    0 ≤ condProdKernelB φ s c x u v ∧ condProdKernelB φ s c x u v ≤ 1 := by
  rw [condProdKernelB_apply]
  split_ifs
  · have hu := dnnSelectorProfile_nonneg_le_one φ s x u
    have hv := dnnSelectorProfile_nonneg_le_one φ (s - c) x v
    rw [dnnSelectorProfile_apply] at hu hv
    exact ⟨mul_nonneg hu.1 hv.1, (mul_le_mul_of_nonneg_right hu.2 hv.1).trans (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Conditional expected product profile for disjoint observations (`c ≤ i, j`). -/
noncomputable def condProdKernelC (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (s c : ℕ) (x u v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) *
    (1 - φ.real (Metric.closedBall x (max (dist x u) (dist x v)))) ^ (s - 1)

lemma condProdKernelC_def (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    condProdKernelC φ s c x = fun u v ↦
      (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) *
        (1 - φ.real (Metric.closedBall x (max (dist x u) (dist x v)))) ^ (s - 1) := (rfl)

@[simp, grind =]
lemma condProdKernelC_apply (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x u v : EuclideanSpace ℝ (Fin k)) :
    condProdKernelC φ s c x u v =
      (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) *
        (1 - φ.real (Metric.closedBall x (max (dist x u) (dist x v)))) ^ (s - 1) := (rfl)

theorem measurable_condProdKernelC (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (Function.uncurry (condProdKernelC φ s c x)) := by
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have hmono : Monotone (fun r : ℝ ↦ φ (Metric.closedBall x r)) :=
    fun _ _ h ↦ measure_mono (Metric.closedBall_subset_closedBall h)
  have hreal : Measurable (fun r : ℝ ↦ φ.real (Metric.closedBall x r)) :=
    ENNReal.measurable_toReal.comp hmono.measurable
  have hpow : ∀ n : ℕ, Measurable (fun t : ℝ ↦ (1 - t) ^ n) := fun n ↦
    ((continuous_const.sub continuous_id).pow n).measurable
  have hm_min := (hpow (s - c - 1)).comp
    (hreal.comp ((hdist.comp measurable_fst).min (hdist.comp measurable_snd)))
  have hm_max := (hpow (s - 1)).comp
    (hreal.comp ((hdist.comp measurable_fst).max (hdist.comp measurable_snd)))
  exact hm_min.mul hm_max

lemma condProdKernelC_nonneg_le_one (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure φ] (s c : ℕ) (x u v : EuclideanSpace ℝ (Fin k)) :
    0 ≤ condProdKernelC φ s c x u v ∧ condProdKernelC φ s c x u v ≤ 1 := by
  have h01 : ∀ r : ℝ, 0 ≤ 1 - φ.real (Metric.closedBall x r) ∧
      1 - φ.real (Metric.closedBall x r) ≤ 1 := fun r ↦
    ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self 1 measureReal_nonneg⟩
  have h1 := h01 (min (dist x u) (dist x v))
  have h2 := h01 (max (dist x u) (dist x v))
  have hp1 : 0 ≤ (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) ∧
      (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) ≤ 1 :=
    ⟨pow_nonneg h1.1 _, pow_le_one₀ h1.1 h1.2⟩
  have hp2 : 0 ≤ (1 - φ.real (Metric.closedBall x (max (dist x u) (dist x v)))) ^ (s - 1) ∧
      (1 - φ.real (Metric.closedBall x (max (dist x u) (dist x v)))) ^ (s - 1) ≤ 1 :=
    ⟨pow_nonneg h2.1 _, pow_le_one₀ h2.1 h2.2⟩
  rw [condProdKernelC_apply]
  exact ⟨mul_nonneg hp1.1 hp2.1, (mul_le_mul_of_nonneg_right hp1.2 hp2.1).trans (by linarith)⟩

lemma condProdKernelC_eq_add_of_dist_ne (φ : Measure (EuclideanSpace ℝ (Fin k))) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) {u v : EuclideanSpace ℝ (Fin k)}
    (huv : dist x u ≠ dist x v) :
    condProdKernelC φ s c x u v =
      condProdKernelB φ s c x u v + condProdKernelB φ s c x v u := by
  simp only [condProdKernelC_apply, condProdKernelB_apply]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h), zero_add, mul_comm]
  · rw [min_eq_right hgt.le, max_eq_left hgt.le,
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.not_ge), add_zero, mul_comm]

lemma condProdKernelC_ae_eq_add_condProdKernelB
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    (hM : IsNprModel φ f μ σSq P_XY) (s c : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        condProdKernelC φ s c x p.1 p.2) =ᵐ[φ.prod φ]
      fun p ↦ condProdKernelB φ s c x p.1 p.2 + condProdKernelB φ s c x p.2 p.1 := by
  have hae : ∀ᵐ p ∂(φ.prod φ), dist x p.1 ≠ dist x p.2 := by
    rw [ae_iff]
    convert hM.prod_measure_dist_eq_zero x using 2
    ext p; simp
  filter_upwards [hae] with p hp
  exact condProdKernelC_eq_add_of_dist_ne φ s c x hp

end Profiles

section CoupledIdentities

private lemma ite_one_zero_mul (P Q : Prop) {dP : Decidable P} {dQ : Decidable Q} :
    (@ite ℝ P dP 1 0) * (@ite ℝ Q dQ 1 0) = @ite ℝ (P ∧ Q) (Classical.propDecidable _) 1 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_one_zero_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) : (@ite ℝ P dP 1 0) = @ite ℝ Q dQ 1 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

private lemma prod_ite_one_zero {ι : Type*} (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ r ∈ S, if P r then (1 : ℝ) else 0) =
      @ite ℝ (∀ r ∈ S, P r) (Classical.propDecidable _) 1 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, ite_one_zero_mul]
    exact ite_one_zero_congr (by simp)

private lemma prod_ite_card_pow {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (v₁ v₂ : ℝ) :
    (∏ r : ι, if P r then v₁ else v₂) =
      v₁ ^ (Finset.univ.filter P).card * v₂ ^ (Finset.univ.filter fun r ↦ ¬ P r).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  have h1 : (∏ r ∈ Finset.univ with P r, if P r then v₁ else v₂) =
      v₁ ^ (Finset.univ.filter P).card := by
    have hp : (∏ r ∈ Finset.univ with P r, if P r then v₁ else v₂) =
        ∏ _ ∈ Finset.univ.filter P, v₁ :=
      Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hp, Finset.prod_const]
  have h2 : (∏ r ∈ Finset.univ with ¬ P r, if P r then v₁ else v₂) =
      v₂ ^ (Finset.univ.filter fun r ↦ ¬ P r).card := by
    have hp : (∏ r ∈ Finset.univ with ¬ P r, if P r then v₁ else v₂) =
        ∏ _ ∈ Finset.univ.filter (fun r ↦ ¬ P r), v₂ :=
      Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hp, Finset.prod_const]
  rw [h1, h2]

private lemma prod_ite3_card_pow {ι : Type*} [Fintype ι] (P₁ P₂ : ι → Prop)
    [DecidablePred P₁] [DecidablePred P₂] (v₁ v₂ v₃ : ℝ) :
    (∏ r : ι, if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
      v₁ ^ (Finset.univ.filter P₁).card *
        v₂ ^ (Finset.univ.filter fun r ↦ ¬ P₁ r ∧ P₂ r).card *
        v₃ ^ (Finset.univ.filter fun r ↦ ¬ P₁ r ∧ ¬ P₂ r).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P₁,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun r ↦ ¬ P₁ r) P₂]
  have h1 : (∏ r ∈ Finset.univ with P₁ r, if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
      v₁ ^ (Finset.univ.filter P₁).card := by
    have hp : (∏ r ∈ Finset.univ with P₁ r, if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
        ∏ _ ∈ Finset.univ.filter P₁, v₁ :=
      Finset.prod_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hp, Finset.prod_const]
  have h2 : (∏ r ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r) with P₂ r,
        if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
      v₂ ^ (Finset.univ.filter fun r ↦ ¬ P₁ r ∧ P₂ r).card := by
    have hp : (∏ r ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r) with P₂ r,
          if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
        ∏ _ ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r).filter P₂, v₂ :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_filter.mp hr
        simp [(Finset.mem_filter.mp hr'.1).2, hr'.2]
    rw [hp, Finset.prod_const, Finset.filter_filter]
  have h3 : (∏ r ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r) with ¬ P₂ r,
        if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
      v₃ ^ (Finset.univ.filter fun r ↦ ¬ P₁ r ∧ ¬ P₂ r).card := by
    have hp : (∏ r ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r) with ¬ P₂ r,
          if P₁ r then v₁ else if P₂ r then v₂ else v₃) =
        ∏ _ ∈ (Finset.univ.filter fun r ↦ ¬ P₁ r).filter (fun r ↦ ¬ P₂ r), v₃ :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_filter.mp hr
        simp [(Finset.mem_filter.mp hr'.1).2, hr'.2]
    rw [hp, Finset.prod_const, Finset.filter_filter]
  rw [h1, h2, h3, mul_assoc]

private lemma integral_coupled_pi_two_prod {ι α Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] [MeasurableSpace Ω] (ν : Measure α) [IsProbabilityMeasure ν]
    {P : Measure Ω}
    {W : ι → Ω → α} (hW_pi : HasLaw (fun ω r ↦ W r ω) (Measure.pi fun _ ↦ ν) P)
    {a b : ι} (hab : a ≠ b)
    {G : α × α → ℝ} (hG_meas : Measurable G) (hG_int : Integrable G (ν.prod ν))
    {g : {r : ι // ¬ (r = a ∨ r = b)} → α → α → α → ℝ}
    (hg_meas : ∀ r, Measurable (fun q : (α × α) × α ↦ g r q.1.1 q.1.2 q.2))
    (hg_bd : ∀ r u v w, 0 ≤ g r u v w ∧ g r u v w ≤ 1) :
    ∫ ω, G (W a ω, W b ω) *
        (∏ r : {r : ι // ¬ (r = a ∨ r = b)}, g r (W a ω) (W b ω) (W r.1 ω)) ∂P =
      ∫ p : α × α, G p *
        (∏ r : {r : ι // ¬ (r = a ∨ r = b)}, ∫ w, g r p.1 p.2 w ∂ν) ∂(ν.prod ν) := by
  classical
  have hab_m : Measurable (fun d : ι → α ↦ (d a, d b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hF_pi_meas : Measurable (fun d : ι → α ↦
      G (d a, d b) * ∏ r : {r : ι // ¬ (r = a ∨ r = b)}, g r (d a) (d b) (d r.1)) :=
    (hG_meas.comp hab_m).mul (Finset.measurable_prod _ fun r _ ↦
      (hg_meas r).comp (hab_m.prodMk (measurable_pi_apply r.1)))
  have hcomp0 : (fun ω ↦ G (W a ω, W b ω) *
        ∏ r : {r : ι // ¬ (r = a ∨ r = b)}, g r (W a ω) (W b ω) (W r.1 ω)) =
      (fun d : ι → α ↦ G (d a, d b) *
        ∏ r : {r : ι // ¬ (r = a ∨ r = b)}, g r (d a) (d b) (d r.1)) ∘ (fun ω r ↦ W r ω) := rfl
  rw [hcomp0, hW_pi.integral_comp hF_pi_meas.aestronglyMeasurable]
  let p : ι → Prop := fun r ↦ r = a ∨ r = b
  let e2 : Fin 2 ≃ {r : ι // p r} :=
    { toFun := fun i ↦ if i = 0 then ⟨a, Or.inl rfl⟩ else ⟨b, Or.inr rfl⟩
      invFun := fun r ↦ if r.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun r ↦ by rcases r with ⟨r, rfl | rfl⟩ <;> simp [hab.symm] }
  let eSplit : (ι → α) ≃ᵐ ((α × α) × ({r : ι // ¬ p r} → α)) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) p).trans
      (MeasurableEquiv.prodCongr
        ((MeasurableEquiv.piCongrLeft (fun _ : {r : ι // p r} ↦ α) e2).symm.trans
          MeasurableEquiv.finTwoArrow)
        (MeasurableEquiv.refl _))
  let π_rest : Measure ({r : ι // ¬ p r} → α) := Measure.pi fun _ ↦ ν
  have hmp : MeasurePreserving eSplit (Measure.pi fun _ : ι ↦ ν) ((ν.prod ν).prod π_rest) :=
    (((measurePreserving_finTwoArrow ν).comp
      (measurePreserving_piCongrLeft (fun _ : {r : ι // p r} ↦ ν) e2).symm).prod
      (MeasurePreserving.id _)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ ν) p)
  let F : (α × α) × ({r : ι // ¬ p r} → α) → ℝ :=
    fun q ↦ G q.1 * ∏ r : {r : ι // ¬ p r}, g r q.1.1 q.1.2 (q.2 r)
  have hF_meas : Measurable F :=
    (hG_meas.comp measurable_fst).mul (Finset.measurable_prod _ fun r _ ↦
      (hg_meas r).comp (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd)))
  have hF_int : Integrable F ((ν.prod ν).prod π_rest) := by
    refine (hG_int.abs.comp_fst π_rest).mono hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs]
    have hnn : 0 ≤ ∏ r : {r : ι // ¬ p r}, g r q.1.1 q.1.2 (q.2 r) :=
      Finset.prod_nonneg fun r _ ↦ (hg_bd r q.1.1 q.1.2 (q.2 r)).1
    have hle : (∏ r : {r : ι // ¬ p r}, g r q.1.1 q.1.2 (q.2 r)) ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ ↦ (hg_bd r q.1.1 q.1.2 (q.2 r)).1)
        (fun r _ ↦ (hg_bd r q.1.1 q.1.2 (q.2 r)).2)
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg hnn).symm ▸ hle)
  have heSplit : ∀ d : ι → α, eSplit d = ((d a, d b), fun r ↦ d r.1) := fun d ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change ((Equiv.piCongrLeft (fun _ : {r : ι // p r} ↦ α) e2).symm
        (fun r ↦ d r.1)) 0 = d a
      simp [e2]
    · change ((Equiv.piCongrLeft (fun _ : {r : ι // p r} ↦ α) e2).symm
        (fun r ↦ d r.1)) 1 = d b
      simp [e2]
  have hcomp : ∫ d : ι → α, G (d a, d b) *
        ∏ r : {r : ι // ¬ p r}, g r (d a) (d b) (d r.1) ∂(Measure.pi fun _ ↦ ν) =
      ∫ q, F q ∂((ν.prod ν).prod π_rest) := by
    rw [← hmp.hasLaw.integral_comp hF_meas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun d ↦ by simp [F, heSplit d])
  rw [hcomp, integral_prod _ hF_int]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only [F]; rw [integral_const_mul]; congr 1
  exact integral_fintype_prod_eq_prod fun r w ↦ g r q.1 q.2 w

private lemma card_sub_filter_eq {n : ℕ} {a b : Fin n} (P : ℕ → Prop) [DecidablePred P]
    (S : Finset ℕ) (hS : ∀ m : ℕ, m ∈ S ↔ m < n ∧ P m ∧ m ≠ a.1 ∧ m ≠ b.1) :
    (Finset.univ.filter fun r : {r : Fin n // ¬ (r = a ∨ r = b)} ↦ P r.1.1).card = S.card := by
  refine Finset.card_nbij (fun r ↦ r.1.1) (fun r hr ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) (fun m hm ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hr
    have hr_ne := r.2; rw [not_or] at hr_ne
    exact Finset.mem_coe.mpr ((hS r.1.1).mpr ⟨r.1.2, hr.2,
      fun h ↦ hr_ne.1 (Fin.ext h), fun h ↦ hr_ne.2 (Fin.ext h)⟩)
  · obtain ⟨hm_n, hPm, hma, hmb⟩ := (hS m).mp (Finset.mem_coe.mp hm)
    refine ⟨⟨⟨m, hm_n⟩, not_or.mpr ⟨fun h ↦ hma (Fin.val_eq_of_eq h),
      fun h ↦ hmb (Fin.val_eq_of_eq h)⟩⟩,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPm⟩), rfl⟩

private lemma integral_one_sub_lt_dist {k : ℕ}
    {φ : Measure (EuclideanSpace ℝ (Fin k))} {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)} (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin k) × ℝ, (if r < dist x w.1 then (1 : ℝ) else 0) ∂P_XY =
      1 - φ.real (Metric.closedBall x r) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have hm : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦ if r < dist x u then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hdist) measurable_const measurable_const
  rw [← Function.comp_def (fun u ↦ if r < dist x u then (1 : ℝ) else 0) Prod.fst,
    hM.measurePreserving_fst.hasLaw.integral_comp hm.aestronglyMeasurable]
  have hind : (fun u : EuclideanSpace ℝ (Fin k) ↦ if r < dist x u then (1 : ℝ) else 0) =
      (Metric.closedBall x r)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; by_cases hu : r < dist x u
    · simp [hu, Metric.mem_closedBall, dist_comm]
    · simp [hu, Metric.mem_closedBall, dist_comm, not_lt.mp hu]
  rw [hind, integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
    mul_one, probReal_compl_eq_one_sub measurableSet_closedBall]

theorem dnnSelector_coupled_mul_same {k c s : ℕ} (hcs : c ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) (W : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ)
    {i : Fin s} (hi : i.1 < c) :
    dnnSelector x (coupledLeftSample hcs W) i *
        dnnSelector x (coupledRightSample hcs W) i =
      dnnSelector x W (sharedLeftEmb c s hcs i) := by
  classical
  rw [dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt, ite_one_zero_mul]
  have hri : sharedRightEmb c s hcs i = sharedLeftEmb c s hcs i := sharedRightEmb_of_lt hcs hi
  refine ite_one_zero_congr ⟨?_, ?_⟩
  · rintro ⟨hL, hR⟩ m hm
    by_cases hms : m.1 < s
    · have hne : (⟨m.1, hms⟩ : Fin s) ≠ i := fun heq ↦
        hm (Fin.ext (by rw [sharedLeftEmb_apply]; exact congrArg (fun k : Fin s ↦ k.1) heq))
      have hm_eq : sharedLeftEmb c s hcs ⟨m.1, hms⟩ = m := by
        rw [sharedLeftEmb_apply]
      simpa only [coupledLeftSample_apply, hm_eq] using hL ⟨m.1, hms⟩ hne
    · let q : Fin s := ⟨m.1 - (s - c), by have := m.isLt; omega⟩
      have hqc : c ≤ q.1 := by simp only [q]; omega
      have hqi : q ≠ i := fun heq ↦ by have := Fin.val_eq_of_eq heq; simp only [q] at this; omega
      have hq_eq : sharedRightEmb c s hcs q = m := by
        rw [sharedRightEmb_of_le hcs hqc]; exact Fin.ext (by simp only [q]; omega)
      simpa only [coupledRightSample_apply, hri, hq_eq] using hR q hqi
  · intro hW
    refine ⟨fun q hqi ↦ ?_, fun q hqi ↦ ?_⟩
    · simpa only [coupledLeftSample_apply] using
        hW (sharedLeftEmb c s hcs q) (fun h ↦ hqi ((sharedLeftEmb c s hcs).injective h))
    · simpa only [coupledRightSample_apply, hri] using hW (sharedRightEmb c s hcs q)
        (fun h ↦ hqi ((sharedRightEmb c s hcs).injective (h.trans hri.symm)))

private lemma dnnSelector_coupled_mul_mixed {k c s : ℕ} (hcs : c ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) (d : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ)
    {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1) :
    dnnSelector x (coupledLeftSample hcs d) i *
        dnnSelector x (coupledRightSample hcs d) j =
      (if dist x (d (sharedRightEmb c s hcs j)).1 <
          dist x (d (sharedLeftEmb c s hcs i)).1 then (1 : ℝ) else 0) *
        ∏ r : {r : Fin (2 * s - c) //
            ¬ (r = sharedLeftEmb c s hcs i ∨ r = sharedRightEmb c s hcs j)},
          if (if r.1.1 < s then dist x (d (sharedLeftEmb c s hcs i)).1 < dist x (d r.1).1
            else dist x (d (sharedRightEmb c s hcs j)).1 < dist x (d r.1).1) then
            (1 : ℝ) else 0 := by
  classical
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  have ha_val : a.1 = i.1 := by simp [a]
  have hb_val : b.1 = j.1 + (s - c) := by simp [b, sharedRightEmb_of_le hcs hj]
  change dnnSelector x (coupledLeftSample hcs d) i *
      dnnSelector x (coupledRightSample hcs d) j =
    (if dist x (d b).1 < dist x (d a).1 then (1 : ℝ) else 0) *
      ∏ r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)},
        if (if r.1.1 < s then dist x (d a).1 < dist x (d r.1).1
          else dist x (d b).1 < dist x (d r.1).1) then (1 : ℝ) else 0
  rw [dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt, prod_ite_one_zero,
    ite_one_zero_mul, ite_one_zero_mul]
  refine ite_one_zero_congr ⟨?_, ?_⟩
  · rintro ⟨hL, hR⟩
    have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
    have hba : dist x (d b).1 < dist x (d a).1 := by
      simpa [sharedRightEmb_of_lt hcs hi, a, b] using hR i hij
    refine ⟨hba, fun r _ ↦ ?_⟩
    rcases r with ⟨r, hr⟩; rw [not_or] at hr; dsimp only
    have hr_lt := r.isLt
    split_ifs with hrs
    · let q : Fin s := ⟨r.1, hrs⟩
      have hqi : q ≠ i := fun h ↦ hr.1 (Fin.ext (by
        rw [ha_val]; exact congrArg (fun k : Fin s ↦ k.1) h))
      have hqa : sharedLeftEmb c s hcs q = r := by rw [sharedLeftEmb_apply]
      simpa [hqa, a] using hL q hqi
    · let q : Fin s := ⟨r.1 - (s - c), by omega⟩
      have hq_val : q.1 = r.1 - (s - c) := rfl
      have hqc : c ≤ q.1 := by rw [hq_val]; omega
      have hqj : q ≠ j := fun h ↦ hr.2 (Fin.ext (by
        rw [hb_val]; have hv := congrArg Fin.val h; rw [hq_val] at hv; omega))
      have hqr : sharedRightEmb c s hcs q = r := by
        rw [sharedRightEmb_of_le hcs hqc]; exact Fin.ext (by dsimp only; rw [hq_val]; omega)
      simpa [hqr, b] using hR q hqj
  · rintro ⟨hba, hAll⟩
    refine ⟨fun q hqi ↦ ?_, fun q hqj ↦ ?_⟩
    · rw [coupledLeftSample_apply, coupledLeftSample_apply]
      let m := sharedLeftEmb c s hcs q
      have hm_s : m.1 < s := by simp only [m, sharedLeftEmb_apply]; exact q.2
      have hm1 : m ≠ a := fun h ↦ hqi ((sharedLeftEmb c s hcs).injective h)
      have hm2 : m ≠ b := sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj
      have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
      simp only [hm_s, ↓reduceIte] at hmr
      simpa [m, a] using hmr
    · rw [coupledRightSample_apply, coupledRightSample_apply]
      have hq_lt := q.isLt
      by_cases hqc : q.1 < c
      · have hqm : sharedRightEmb c s hcs q = ⟨q.1, by omega⟩ := by
          rw [sharedRightEmb_of_lt hcs hqc, sharedLeftEmb_apply]
        by_cases hqi : q.1 = i.1
        · have hqa : (⟨q.1, by omega⟩ : Fin (2 * s - c)) = a :=
            Fin.ext (by dsimp only; rw [ha_val, hqi])
          simpa [b, hqm, hqa] using hba
        · let m := sharedRightEmb c s hcs q
          have hm1 : m ≠ a := fun h ↦ hqi (by
            have hv := congrArg Fin.val h
            dsimp only [m] at hv; rw [hqm] at hv; dsimp only at hv; exact hv.trans ha_val)
          have hm2 : m ≠ b := fun h ↦ hqj ((sharedRightEmb c s hcs).injective h)
          have hm_s : m.1 < s := by simp only [m, hqm]; exact hq_lt
          have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
          simp only [hm_s, ↓reduceIte] at hmr
          exact lt_trans hba (by simpa [m, b] using hmr)
      · rw [not_lt] at hqc
        let m := sharedRightEmb c s hcs q
        have hm_ge : s ≤ m.1 := by simp only [m, sharedRightEmb_of_le hcs hqc]; omega
        have hm1 : m ≠ a := fun h ↦ by
          have hv := congrArg Fin.val h; rw [ha_val] at hv
          dsimp only [m] at hv; rw [sharedRightEmb_of_le hcs hqc] at hv; dsimp only at hv; omega
        have hm2 : m ≠ b := fun h ↦ hqj ((sharedRightEmb c s hcs).injective h)
        have hms : ¬ m.1 < s := not_lt.mpr hm_ge
        have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
        simp only [hms, ↓reduceIte] at hmr
        simpa [m, b] using hmr

private lemma dnnSelector_coupled_mul_disjoint {k c s : ℕ} (hcs : c ≤ s)
    (x : EuclideanSpace ℝ (Fin k)) (d : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ)
    {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    dnnSelector x (coupledLeftSample hcs d) i *
        dnnSelector x (coupledRightSample hcs d) j =
      ∏ r : {r : Fin (2 * s - c) //
          ¬ (r = sharedLeftEmb c s hcs i ∨ r = sharedRightEmb c s hcs j)},
        if (if r.1.1 < c then
            max (dist x (d (sharedLeftEmb c s hcs i)).1)
              (dist x (d (sharedRightEmb c s hcs j)).1) < dist x (d r.1).1
          else if r.1.1 < s then dist x (d (sharedLeftEmb c s hcs i)).1 < dist x (d r.1).1
          else dist x (d (sharedRightEmb c s hcs j)).1 < dist x (d r.1).1) then
          (1 : ℝ) else 0 := by
  classical
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  have ha_val : a.1 = i.1 := by simp [a]
  have hb_val : b.1 = j.1 + (s - c) := by simp [b, sharedRightEmb_of_le hcs hj]
  change dnnSelector x (coupledLeftSample hcs d) i *
      dnnSelector x (coupledRightSample hcs d) j =
    ∏ r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)},
      if (if r.1.1 < c then max (dist x (d a).1) (dist x (d b).1) < dist x (d r.1).1
        else if r.1.1 < s then dist x (d a).1 < dist x (d r.1).1
        else dist x (d b).1 < dist x (d r.1).1) then (1 : ℝ) else 0
  rw [dnnSelector_eq_ite_lt, dnnSelector_eq_ite_lt, prod_ite_one_zero, ite_one_zero_mul]
  refine ite_one_zero_congr ⟨?_, ?_⟩
  · rintro ⟨hL, hR⟩ r _
    rcases r with ⟨r, hr⟩; rw [not_or] at hr; dsimp only
    have hr_lt := r.isLt
    split_ifs with hrc hrs
    · let q : Fin s := ⟨r.1, by omega⟩
      have hq_val : q.1 = r.1 := rfl
      have hqi : q ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hq_val] at hv; omega
      have hqj : q ≠ j := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hq_val] at hv; omega
      have hqrL : sharedLeftEmb c s hcs q = r := by rw [sharedLeftEmb_apply]
      have hqrR : sharedRightEmb c s hcs q = r := by
        rw [sharedRightEmb_of_lt hcs (by rw [hq_val]; exact hrc), sharedLeftEmb_apply]
      exact max_lt (by simpa [hqrL, a] using hL q hqi) (by simpa [hqrR, b] using hR q hqj)
    · let q : Fin s := ⟨r.1, hrs⟩
      have hqi : q ≠ i := fun h ↦ hr.1 (Fin.ext (by
        rw [ha_val]; exact congrArg (fun k : Fin s ↦ k.1) h))
      have hqa : sharedLeftEmb c s hcs q = r := by rw [sharedLeftEmb_apply]
      simpa [hqa, a] using hL q hqi
    · let q : Fin s := ⟨r.1 - (s - c), by omega⟩
      have hq_val : q.1 = r.1 - (s - c) := rfl
      have hqc : c ≤ q.1 := by rw [hq_val]; omega
      have hqj : q ≠ j := fun h ↦ hr.2 (Fin.ext (by
        rw [hb_val]; have hv := congrArg Fin.val h; rw [hq_val] at hv; omega))
      have hqr : sharedRightEmb c s hcs q = r := by
        rw [sharedRightEmb_of_le hcs hqc]; exact Fin.ext (by dsimp only; rw [hq_val]; omega)
      simpa [hqr, b] using hR q hqj
  · intro hAll
    refine ⟨fun q hqi ↦ ?_, fun q hqj ↦ ?_⟩
    · let m := sharedLeftEmb c s hcs q
      have hm1 : m ≠ a := fun h ↦ hqi ((sharedLeftEmb c s hcs).injective h)
      have hm2 : m ≠ b := sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj
      have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
      have hm_s : m.1 < s := by simp only [m, sharedLeftEmb_apply]; exact q.2
      by_cases hmc : m.1 < c
      · simp only [hmc, ↓reduceIte, max_lt_iff] at hmr
        simpa [m, a] using hmr.1
      · simp only [hmc, hm_s, ↓reduceIte] at hmr
        simpa [m, a] using hmr
    · let m := sharedRightEmb c s hcs q
      have hq_lt := q.isLt
      by_cases hqc : q.1 < c
      · have hqm : m = ⟨q.1, by omega⟩ := by
          simp only [m, sharedRightEmb_of_lt hcs hqc, sharedLeftEmb_apply]
        have hm1 : m ≠ a := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [hqm] at hv; dsimp only at hv; rw [ha_val] at hv; omega
        have hm2 : m ≠ b := fun h ↦ hqj ((sharedRightEmb c s hcs).injective h)
        have hmc : m.1 < c := by rw [hqm]; exact hqc
        have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
        simp only [hmc, ↓reduceIte, max_lt_iff] at hmr
        simpa [m, b] using hmr.2
      · rw [not_lt] at hqc
        have hm_ge : s ≤ m.1 := by simp only [m, sharedRightEmb_of_le hcs hqc]; omega
        have hm1 : m ≠ a := fun h ↦ by
          have hv := congrArg Fin.val h; rw [ha_val] at hv
          dsimp only [m] at hv; rw [sharedRightEmb_of_le hcs hqc] at hv; dsimp only at hv; omega
        have hm2 : m ≠ b := fun h ↦ hqj ((sharedRightEmb c s hcs).injective h)
        have hmc : ¬ m.1 < c := by omega
        have hms : ¬ m.1 < s := not_lt.mpr hm_ge
        have hmr := hAll ⟨m, not_or.mpr ⟨hm1, hm2⟩⟩ (Finset.mem_univ _)
        simp only [hmc, hms, ↓reduceIte] at hmr
        simpa [m, b] using hmr

end CoupledIdentities

variable {k c s : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin (2 * s - c) → Ω → EuclideanSpace ℝ (Fin k) × ℝ}

private lemma integrable_coupled_mul_dnnSelector (hcs : c ≤ s)
    (hW_law : ∀ m, HasLaw (W m) P_XY P) (x : EuclideanSpace ℝ (Fin k)) (i j : Fin s) :
    Integrable (fun ω ↦
      dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) P := by
  have hm : AEMeasurable (fun ω m ↦ W m ω) P :=
    AEMeasurable.of_eval fun m ↦ (hW_law m).aemeasurable
  have h1 : AEStronglyMeasurable
      (fun ω ↦ dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i) P :=
    ((measurable_dnnSelector x i).comp (measurable_coupledLeftSample hcs)).comp_aemeasurable hm
      |>.aestronglyMeasurable
  have h2 : AEStronglyMeasurable
      (fun ω ↦ dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) P :=
    ((measurable_dnnSelector x j).comp (measurable_coupledRightSample hcs)).comp_aemeasurable hm
      |>.aestronglyMeasurable
  refine Integrable.of_bound (h1.mul h2) 1 (Eventually.of_forall fun ω ↦ ?_)
  have h01 := dnnSelector_nonneg x (coupledLeftSample hcs (fun m ↦ W m ω)) i
  have h02 := dnnSelector_nonneg x (coupledRightSample hcs (fun m ↦ W m ω)) j
  have h11 := dnnSelector_le_one x (coupledLeftSample hcs (fun m ↦ W m ω)) i
  have h21 := dnnSelector_le_one x (coupledRightSample hcs (fun m ↦ W m ω)) j
  rw [Real.norm_of_nonneg (mul_nonneg h01 h02)]
  exact (mul_le_mul_of_nonneg_right h11 h02).trans ((one_mul _).trans_le h21)

private lemma measurable_ite_lt_dist (x : EuclideanSpace ℝ (Fin k)) {α : Type*}
    [MeasurableSpace α] {f₁ f₂ : α → EuclideanSpace ℝ (Fin k)}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun a ↦ if dist x (f₁ a) < dist x (f₂ a) then (1 : ℝ) else 0) :=
  have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  Measurable.ite (measurableSet_lt (hd.comp hf₁) (hd.comp hf₂)) measurable_const measurable_const

private lemma measurable_ite_max_lt_dist (x : EuclideanSpace ℝ (Fin k)) {α : Type*}
    [MeasurableSpace α] {f₁ f₂ f₃ : α → EuclideanSpace ℝ (Fin k)}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun a ↦
      if max (dist x (f₁ a)) (dist x (f₂ a)) < dist x (f₃ a) then (1 : ℝ) else 0) :=
  have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  Measurable.ite (measurableSet_lt ((hd.comp hf₁).max (hd.comp hf₂)) (hd.comp hf₃))
    measurable_const measurable_const

private lemma integral_coupled_pair_kernel
    (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hj : c ≤ j.1)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    {K₁ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hK₁_meas : Measurable K₁) (hK₁_bd : ∀ p, ‖K₁ p‖ ≤ 1)
    {g : {r : Fin (2 * s - c) // ¬ (r = sharedLeftEmb c s hcs i ∨
        r = sharedRightEmb c s hcs j)} →
      EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℝ →
      EuclideanSpace ℝ (Fin k) × ℝ → ℝ}
    (hg_meas : ∀ r, Measurable (fun q : ((EuclideanSpace ℝ (Fin k) × ℝ) ×
      (EuclideanSpace ℝ (Fin k) × ℝ)) × (EuclideanSpace ℝ (Fin k) × ℝ) ↦
      g r q.1.1 q.1.2 q.2))
    (hg_bd : ∀ r u v w, 0 ≤ g r u v w ∧ g r u v w ≤ 1)
    (hrew : ∀ d : Fin (2 * s - c) → EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelector x (coupledLeftSample hcs d) i *
        dnnSelector x (coupledRightSample hcs d) j =
        K₁ ((d (sharedLeftEmb c s hcs i)).1, (d (sharedRightEmb c s hcs j)).1) *
          ∏ r, g r (d (sharedLeftEmb c s hcs i)) (d (sharedRightEmb c s hcs j)) (d r.1))
    {K_eval K₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hK_eval_meas : Measurable (Function.uncurry K_eval))
    (hprod : ∀ p : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ),
      K₁ (p.1.1, p.2.1) * (∏ r, ∫ w, g r p.1 p.2 w ∂P_XY) = K_eval p.1.1 p.2.1)
    (hK_ae : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ K_eval p.1 p.2)
      =ᵐ[φ.prod φ] fun p ↦ K₂ p.1 p.2) :
    ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ p, G p.1 p.2 * K₂ p.1 p.2 ∂(φ.prod φ) := by
  classical
  have := hM.prob_φ; have := hM.prob_P_XY
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  have hab : a ≠ b := sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj
  let G₀ := hG_int.aestronglyMeasurable.mk (Function.uncurry G)
  have hG₀_meas : Measurable G₀ := hG_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG₀_ae : Function.uncurry G =ᵐ[φ.prod φ] G₀ := hG_int.aestronglyMeasurable.ae_eq_mk
  have hG₀_int : Integrable G₀ (φ.prod φ) := hG_int.congr hG₀_ae
  have hX_pair : HasLaw (fun ω ↦ ((W a ω).1, (W b ω).1)) (φ.prod φ) P :=
    (TauCeti.measurePreserving_eval_pair (fun _ ↦ φ) hab).hasLaw.comp
      (hasLaw_pi_fst hM hW_indep hW_law)
  have hae_P : (fun ω ↦ G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j)) =ᵐ[P]
      fun ω ↦ G₀ ((W a ω).1, (W b ω).1) *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) := by
    filter_upwards [ae_of_ae_map hX_pair.aemeasurable (hX_pair.map_eq.symm ▸ hG₀_ae)] with ω hω
    have hω' : G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1 = G₀ ((W a ω).1, (W b ω).1) := by
      simpa only [a, b, coupledLeftSample_apply, coupledRightSample_apply,
        Function.uncurry_apply_pair] using hω
    rw [hω']
  have hae_φ : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        G p.1 p.2 * K₂ p.1 p.2) =ᵐ[φ.prod φ] fun p ↦ G₀ p * K₂ p.1 p.2 := by
    filter_upwards [hG₀_ae] with p hp; rw [show G p.1 p.2 = G₀ p from hp]
  rw [integral_congr_ae hae_P, integral_congr_ae hae_φ]
  let G' : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun p ↦ G₀ (p.1.1, p.2.1) * K₁ (p.1.1, p.2.1)
  have hfst₂ : Measurable (fun p : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      (EuclideanSpace ℝ (Fin k) × ℝ) ↦ (p.1.1, p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hG'_meas : Measurable G' := (hG₀_meas.comp hfst₂).mul (hK₁_meas.comp hfst₂)
  have hG'_int : Integrable G' (P_XY.prod P_XY) :=
    ((hM.measurePreserving_fst.prod hM.measurePreserving_fst).integrable_comp_of_integrable
      hG₀_int).mul_bdd (c := (1 : ℝ)) (hK₁_meas.comp hfst₂).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hK₁_bd _)
  have hstep : (fun ω ↦ G₀ ((W a ω).1, (W b ω).1) *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j)) =
      fun ω ↦ G' (W a ω, W b ω) *
        ∏ r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)}, g r (W a ω) (W b ω) (W r.1 ω) := by
    ext ω; dsimp only [G']; rw [hrew (fun m ↦ W m ω), mul_assoc]
  rw [hstep, integral_coupled_pi_two_prod P_XY (hasLaw_pi_Z hW_indep hW_law) hab hG'_meas hG'_int
    hg_meas hg_bd]
  have hprod' : ∫ p : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ),
        G' p * (∏ r, ∫ w, g r p.1 p.2 w ∂P_XY) ∂(P_XY.prod P_XY) =
      ∫ p : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ),
        G₀ (p.1.1, p.2.1) * K_eval p.1.1 p.2.1 ∂(P_XY.prod P_XY) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only [G']; rw [mul_assoc, hprod p])
  have hpush : ∫ p : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ),
        G₀ (p.1.1, p.2.1) * K_eval p.1.1 p.2.1 ∂(P_XY.prod P_XY) =
      ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        G₀ p * K_eval p.1 p.2 ∂(φ.prod φ) := by
    let H : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
      fun p ↦ G₀ p * K_eval p.1 p.2
    have hH_meas : Measurable H := hG₀_meas.mul hK_eval_meas
    have hH_eq : (fun p : (EuclideanSpace ℝ (Fin k) × ℝ) × (EuclideanSpace ℝ (Fin k) × ℝ) ↦
        G₀ (p.1.1, p.2.1) * K_eval p.1.1 p.2.1) = H ∘ Prod.map Prod.fst Prod.fst := rfl
    rw [hH_eq]
    exact (hM.measurePreserving_fst.prod hM.measurePreserving_fst).hasLaw.integral_comp
      hH_meas.aestronglyMeasurable
  rw [hprod', hpush]
  exact integral_congr_ae (hK_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])

private lemma condExp_coupled_pair_ae_eq
    (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hj : c ≤ j.1)
    (hXi_meas : Measurable (fun ω ↦ (W (sharedLeftEmb c s hcs i) ω).1))
    (hXj_meas : Measurable (fun ω ↦ (W (sharedRightEmb c s hcs j) ω).1))
    {K : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bd : ∀ u v, 0 ≤ K u v ∧ K u v ≤ 1)
    (hpull : ∀ {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ},
      Integrable (Function.uncurry G) (φ.prod φ) →
      ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
            (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
          (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
            dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
        ∫ p, G p.1 p.2 * K p.1 p.2 ∂(φ.prod φ)) :
    P[(fun ω ↦ dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) |
      MeasurableSpace.comap (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
        (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] =ᵐ[P]
      fun ω ↦ K (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1 := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let T : Ω → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
    fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
      (coupledRightSample hcs (fun m ↦ W m ω) j).1)
  have hT_eq : T = fun ω ↦ ((W (sharedLeftEmb c s hcs i) ω).1,
      (W (sharedRightEmb c s hcs j) ω).1) := by
    ext1 ω; simp only [T, coupledLeftSample_apply, coupledRightSample_apply]
  have hT_meas : Measurable T := hT_eq ▸ hXi_meas.prodMk hXj_meas
  have hT_law : HasLaw T (φ.prod φ) P := by
    rw [hT_eq]
    exact (TauCeti.measurePreserving_eval_pair (fun _ ↦ φ)
      (sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj)).hasLaw.comp (hasLaw_pi_fst hM hW_indep hW_law)
  have hK_int : Integrable (fun ω ↦ Function.uncurry K (T ω)) P := by
    refine Integrable.of_bound (hK_meas.comp hT_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hbd := hK_bd (T ω).1 (T ω).2
    rw [Function.uncurry_def, Real.norm_of_nonneg hbd.1]; exact hbd.2
  exact condExp_eq_of_pullback hT_meas hT_law (integrable_coupled_mul_dnnSelector hcs hW_law x i j)
    hK_meas hK_int fun {G} _ hG_int ↦ by
    have hG_unc : Integrable (Function.uncurry fun u v ↦ G (u, v)) (φ.prod φ) := hG_int
    exact hpull hG_unc

theorem integral_mul_dnnSelector_mul_same (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i : Fin s} (hi : i.1 < c)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ) :
    ∫ ω, g (coupledLeftSample hcs (fun m ↦ W m ω) i).1 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) i) ∂P =
      ∫ u, g u * condProdKernelA φ s c x u ∂φ := by
  simp_rw [dnnSelector_coupled_mul_same hcs x _ hi, coupledLeftSample_apply,
    condProdKernelA_eq_dnnSelectorProfile]
  exact integral_mul_dnnSelector_eq_profile hM hW_indep hW_law x (sharedLeftEmb c s hcs i) hg_int

theorem condExp_dnnSelector_mul_same_ae_eq (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i : Fin s} (hi : i.1 < c)
    (hXi_meas : Measurable (fun ω ↦ (W (sharedLeftEmb c s hcs i) ω).1)) :
    P[(fun ω ↦ dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) i) |
      MeasurableSpace.comap (fun ω ↦ (coupledLeftSample hcs (fun m ↦ W m ω) i).1)
        inferInstance] =ᵐ[P]
      fun ω ↦ condProdKernelA φ s c x (coupledLeftSample hcs (fun m ↦ W m ω) i).1 := by
  simp_rw [dnnSelector_coupled_mul_same hcs x _ hi, coupledLeftSample_apply,
    condProdKernelA_eq_dnnSelectorProfile]
  exact condExp_dnnSelector_ae_eq_profile hM hW_indep hW_law x (sharedLeftEmb c s hcs i) hXi_meas

theorem integral_mul_dnnSelector_mul_mixed (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) :
    ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ p, G p.1 p.2 * condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) := by
  classical
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  have ha_val : a.1 = i.1 := by simp [a]
  have hb_val : b.1 = j.1 + (s - c) := congrArg Fin.val (sharedRightEmb_of_le hcs hj)
  let K₁ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ :=
    fun p ↦ if dist x p.2 < dist x p.1 then 1 else 0
  let gB : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)} →
      EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℝ →
      EuclideanSpace ℝ (Fin k) × ℝ → ℝ :=
    fun r z₁ z₂ w ↦
      if (if r.1.1 < s then dist x z₁.1 < dist x w.1 else dist x z₂.1 < dist x w.1) then 1 else 0
  let K_eval : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ := fun u v ↦
    if dist x v < dist x u then
      (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) *
        (1 - φ.real (Metric.closedBall x (dist x v))) ^ (s - c - 1)
    else 0
  have hK_eval_meas : Measurable (Function.uncurry K_eval) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        (1 - φ.real (Metric.closedBall x (dist x p.1))) ^ (s - 1)) := by
      simpa only [dnnSelectorProfile_def, Function.comp_def] using
        (measurable_dnnSelectorProfile φ s x).comp measurable_fst
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        (1 - φ.real (Metric.closedBall x (dist x p.2))) ^ (s - c - 1)) := by
      simpa only [dnnSelectorProfile_def, Function.comp_def] using
        (measurable_dnnSelectorProfile φ (s - c) x).comp measurable_snd
    have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
    exact Measurable.ite (measurableSet_lt (hd.comp measurable_snd) (hd.comp measurable_fst))
      (hm1.mul hm2) measurable_const
  refine integral_coupled_pair_kernel hM hcs hW_indep hW_law x hj hG_int (K₁ := K₁)
    (measurable_ite_lt_dist x measurable_snd measurable_fst)
    (fun p ↦ by dsimp [K₁]; split_ifs <;> norm_num) (g := gB) (fun r ↦ ?_)
    (fun _ _ _ _ ↦ by dsimp [gB]; split_ifs <;> norm_num)
    (fun d ↦ dnnSelector_coupled_mul_mixed hcs x d hi hj)
    hK_eval_meas ?_ ?_
  · dsimp only [gB]; by_cases hrs : r.1.1 < s
    · simp only [hrs, ↓reduceIte]
      exact measurable_ite_lt_dist x
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurable_fst.comp measurable_snd)
    · simp only [hrs, ↓reduceIte]
      exact measurable_ite_lt_dist x
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_snd)
  · intro p
    have hfac : ∀ r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)},
        ∫ w, gB r p.1 p.2 w ∂P_XY =
          if r.1.1 < s then 1 - φ.real (Metric.closedBall x (dist x p.1.1))
          else 1 - φ.real (Metric.closedBall x (dist x p.2.1)) := fun r ↦ by
      dsimp only [gB]; by_cases hrs : r.1.1 < s <;>
        simp only [hrs, ↓reduceIte, integral_one_sub_lt_dist hM x _]
    simp_rw [hfac]
    rw [prod_ite_card_pow (fun r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)} ↦ r.1.1 < s)]
    rw [card_sub_filter_eq (fun m ↦ m < s) ((Finset.range s).erase a.1)
        (fun m ↦ by simp only [Finset.mem_erase, Finset.mem_range]; omega),
      card_sub_filter_eq (fun m ↦ ¬ m < s) ((Finset.Ico s (2 * s - c)).erase b.1)
        (fun m ↦ by simp only [Finset.mem_erase, Finset.mem_Ico]; omega),
      Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_Ico.mpr (by omega)), Nat.card_Ico,
      show 2 * s - c - s - 1 = s - c - 1 by omega]
    dsimp only [K₁, K_eval]; split_ifs <;> ring
  · have hae_ne : ∀ᵐ p ∂(φ.prod φ), dist x p.1 ≠ dist x p.2 := by
      rw [ae_iff]; convert hM.prod_measure_dist_eq_zero x using 2; ext p; simp
    filter_upwards [hae_ne] with p hp
    dsimp only [K_eval]; rw [condProdKernelB_apply]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp [hlt.not_gt, hlt.not_ge]
    · simp [hgt, hgt.le]

theorem condExp_dnnSelector_mul_mixed_ae_eq (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1)
    (hXi_meas : Measurable (fun ω ↦ (W (sharedLeftEmb c s hcs i) ω).1))
    (hXj_meas : Measurable (fun ω ↦ (W (sharedRightEmb c s hcs j) ω).1)) :
    P[(fun ω ↦ dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) |
      MeasurableSpace.comap (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
        (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] =ᵐ[P]
      fun ω ↦ condProdKernelB φ s c x (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1 :=
  condExp_coupled_pair_ae_eq hM hcs hW_indep hW_law x hj hXi_meas hXj_meas
    (measurable_condProdKernelB φ s c x)
    (fun u v ↦ by have := hM.prob_φ; exact condProdKernelB_nonneg_le_one φ s c x u v)
    (fun hG ↦ integral_mul_dnnSelector_mul_mixed hM hcs hW_indep hW_law x hi hj hG)

theorem integral_mul_dnnSelector_mul_disjoint (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) :
    ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ p, G p.1 p.2 * condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ) := by
  classical
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  have ha_val : a.1 = i.1 := by simp [a]
  have hb_val : b.1 = j.1 + (s - c) := congrArg Fin.val (sharedRightEmb_of_le hcs hj)
  let gC : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)} →
      EuclideanSpace ℝ (Fin k) × ℝ → EuclideanSpace ℝ (Fin k) × ℝ →
      EuclideanSpace ℝ (Fin k) × ℝ → ℝ :=
    fun r z₁ z₂ w ↦
      if (if r.1.1 < c then max (dist x z₁.1) (dist x z₂.1) < dist x w.1
        else if r.1.1 < s then dist x z₁.1 < dist x w.1 else dist x z₂.1 < dist x w.1) then
        1 else 0
  refine integral_coupled_pair_kernel hM hcs hW_indep hW_law x hj hG_int
    (K₁ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num) (g := gC) (fun r ↦ ?_)
    (fun _ _ _ _ ↦ by dsimp [gC]; split_ifs <;> norm_num)
    (fun d ↦ by rw [one_mul]; exact dnnSelector_coupled_mul_disjoint hcs x d hi hj)
    (measurable_condProdKernelC φ s c x) ?_ EventuallyEq.rfl
  · dsimp only [gC]; by_cases hrc : r.1.1 < c
    · simp only [hrc, ↓reduceIte]
      exact measurable_ite_max_lt_dist x
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_snd)
    · by_cases hrs : r.1.1 < s
      · simp only [hrc, hrs, ↓reduceIte]
        exact measurable_ite_lt_dist x
          (measurable_fst.comp (measurable_fst.comp measurable_fst))
          (measurable_fst.comp measurable_snd)
      · simp only [hrc, hrs, ↓reduceIte]
        exact measurable_ite_lt_dist x
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
          (measurable_fst.comp measurable_snd)
  · intro p
    have hfac : ∀ r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)},
        ∫ w, gC r p.1 p.2 w ∂P_XY =
          if r.1.1 < c then 1 - φ.real (Metric.closedBall x (max (dist x p.1.1) (dist x p.2.1)))
          else if r.1.1 < s then 1 - φ.real (Metric.closedBall x (dist x p.1.1))
          else 1 - φ.real (Metric.closedBall x (dist x p.2.1)) := fun r ↦ by
      dsimp only [gC]; by_cases hrc : r.1.1 < c
      · simp only [hrc, ↓reduceIte, integral_one_sub_lt_dist hM x _]
      · by_cases hrs : r.1.1 < s <;>
          simp only [hrc, hrs, ↓reduceIte, integral_one_sub_lt_dist hM x _]
    simp_rw [hfac, one_mul]
    rw [prod_ite3_card_pow (fun r : {r : Fin (2 * s - c) // ¬ (r = a ∨ r = b)} ↦ r.1.1 < c)
        (fun r ↦ r.1.1 < s),
      card_sub_filter_eq (fun m ↦ m < c) (Finset.range c)
        (fun m ↦ by simp only [Finset.mem_range]; omega),
      card_sub_filter_eq (fun m ↦ ¬ m < c ∧ m < s) ((Finset.Ico c s).erase a.1)
        (fun m ↦ by simp only [Finset.mem_erase, Finset.mem_Ico]; omega),
      card_sub_filter_eq (fun m ↦ ¬ m < c ∧ ¬ m < s) ((Finset.Ico s (2 * s - c)).erase b.1)
        (fun m ↦ by simp only [Finset.mem_erase, Finset.mem_Ico]; omega),
      Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_Ico.mpr (by omega)), Nat.card_Ico,
      Finset.card_erase_of_mem (Finset.mem_Ico.mpr (by omega)), Nat.card_Ico,
      show 2 * s - c - s - 1 = s - c - 1 by omega, condProdKernelC_apply]
    have hexp : c + (s - c - 1) = s - 1 := by omega
    rcases le_total (dist x p.1.1) (dist x p.2.1) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, ← hexp, pow_add]; ring
    · rw [min_eq_right hle, max_eq_left hle, ← hexp, pow_add]; ring

theorem condExp_dnnSelector_mul_disjoint_ae_eq (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1)
    (hXi_meas : Measurable (fun ω ↦ (W (sharedLeftEmb c s hcs i) ω).1))
    (hXj_meas : Measurable (fun ω ↦ (W (sharedRightEmb c s hcs j) ω).1)) :
    P[(fun ω ↦ dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) |
      MeasurableSpace.comap (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
        (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] =ᵐ[P]
      fun ω ↦ condProdKernelC φ s c x (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1 :=
  condExp_coupled_pair_ae_eq hM hcs hW_indep hW_law x hj hXi_meas hXj_meas
    (measurable_condProdKernelC φ s c x)
    (fun u v ↦ by have := hM.prob_φ; exact condProdKernelC_nonneg_le_one φ s c x u v)
    (fun hG ↦ integral_mul_dnnSelector_mul_disjoint hM hcs hW_indep hW_law x hi hj hG)

end CondExpecKernelProd

end Papers.arxiv_2509_12356
