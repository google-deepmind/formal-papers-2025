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

public import Papers.arxiv_2509_12356.GenUStatDefs
public import Papers.arxiv_2509_12356.HoeffdingDecomp
public import Papers.arxiv_2509_12356.HoeffdingOrthogonality
public import Mathlib.Probability.Moments.Variance

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Hoeffding Variance Decomposition, Delete-`d` Second Moments, and HT Variance Transfer

Generalized Hoeffding variance decomposition `eq:Var_decomp`, equality $\zeta_{s,\omega}^1 =
V_{s,\omega}^1$, exact second moments $\mathbb{E}[\delta_{j,\ell}^2]$ (`rem:delete_d_overlap`),
and Horvitz--Thompson kernel variance transfer (`Supp_VarEst_incompl.tex`, lines 186--250).

## Main declarations

- `variance_completeGenUStat_eq_decomp`, `zetaFullVar_eq_sum_hoeffdingProjVar`,
  `zetaOverlapCov_one_eq_hoeffdingProjVar`: generalized Hoeffding variance decomposition and
  first-projection variance identity.
- `integral_hoeffdingProjDelDiff_sq`, `integral_hoeffdingTopDelDiff_sq`,
  `integral_groupedProjSum_one_zero_mul_one_one_eq_zero`,
  `integral_hoeffdingProjStat_sum_avoid_mul_delDiff_eq_zero`: delete-$d$ stratum second moments and
  cross-stratum orthogonality.
- `htKernel`, `genKernelMean_htKernel`, `hoeffdingCondProj_htKernel`, `hoeffdingKernel_htKernel`,
  `hoeffdingProjVar_htKernel`, `zetaFullVar_htKernel`, `hoeffdingTopVar_htKernel`:
  Horvitz--Thompson kernel variance transfer.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, `Parts/Supp_VarEst_JKD.tex`,
`Parts/Supp_VarEst_incompl.tex`):

- Eq. (2.13): `variance_completeGenUStat_eq_decomp`,
  `zetaFullVar_eq_sum_hoeffdingProjVar`.
- Eq. (2.8): `zetaOverlapCov_one_eq_hoeffdingProjVar`.
- Remark 7, `Supp_VarEst_JKD.tex` (130--156):
  `integral_hoeffdingProjDelDiff_sq`, `integral_hoeffdingTopDelDiff_sq`.
- `Supp_VarEst_incompl.tex` (186--250): `htKernel` and Horvitz--Thompson variance transfer.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2509_12356

section OrthogonalityAndVariance

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-! #### 4c. Variance Decomposition (`eq:Var_decomp`) and Delete-`d` Second Moments -/

private lemma memLp_hoeffdingKernel_design {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s n j : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ι : Fin j ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) 2 P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (hD.hasLaw_Z_comp ι).memLp_comp (memLp_hoeffdingKernel μ ν hh_meas hh2 j)

private lemma memLp_hoeffdingTopKernelZero_design {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (e : Fin s ↪o Fin n) :
    MemLp (fun ω ↦ hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω)) 2 P := by
  have := hD.prob_μ; have := hD.prob_ν
  exact (hD.hasLaw_ZW_comp e).memLp_comp (memLp_hoeffdingTopKernelZero μ ν hh_meas hh2)

private lemma integral_hoeffdingKernel_sq_design {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s n j : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ι : Fin j ↪o Fin n) :
    ∫ ω, (hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) ^ 2 ∂P = hoeffdingProjVar μ ν s h j := by
  have := hD.prob_μ; have := hD.prob_ν
  have hk2 := memLp_hoeffdingKernel μ ν hh_meas hh2 j
  have hcomp := integral_comp_hasLaw (hD.hasLaw_Z_comp ι) hk2.integrable_sq.aestronglyMeasurable
  have hvar := variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable
    (integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) j)
  rw [hcomp, ← hvar, hoeffdingProjVar_def]

private lemma integral_hoeffdingTopKernelZero_sq_design {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (e : Fin s ↪o Fin n) :
    ∫ ω, (hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω)) ^ 2 ∂P =
      hoeffdingTopVar μ ν s h := by
  have := hD.prob_μ; have := hD.prob_ν
  have htz2 := memLp_hoeffdingTopKernelZero μ ν hh_meas hh2
  have ht2 := memLp_hoeffdingTopKernel μ ν hh_meas hh2
  have hcomp := integral_comp_hasLaw (hD.hasLaw_ZW_comp e) htz2.integrable_sq.aestronglyMeasurable
  change ∫ ω, (hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω)) ^ 2 ∂P = _ at hcomp
  have hvar := variance_of_integral_eq_zero htz2.aestronglyMeasurable.aemeasurable
    (integral_hoeffdingTopKernelZero μ ν (hh2.integrable one_le_two))
  have hfn : (fun p : (Fin s → α) × β ↦ hoeffdingTopKernelZero μ ν s h p.1 p.2) =
      fun p ↦ Function.uncurry (hoeffdingTopKernel μ ν s h) p - genKernelMean μ ν s h :=
    funext fun p ↦ hoeffdingTopKernelZero_def μ ν s h p.1 p.2
  have hsub : Var[Function.uncurry (hoeffdingTopKernelZero μ ν s h);
      (Measure.pi fun _ : Fin s ↦ μ).prod ν] = hoeffdingTopVar μ ν s h := by
    change Var[fun p : (Fin s → α) × β ↦ hoeffdingTopKernelZero μ ν s h p.1 p.2;
      (Measure.pi fun _ : Fin s ↦ μ).prod ν] = _
    rw [hfn, variance_sub_const ht2.aestronglyMeasurable (genKernelMean μ ν s h),
      hoeffdingTopVar_def]; rfl
  rw [hcomp, ← hvar, hsub]

/-- Generalized Hoeffding variance decomposition (`eq:Var_decomp`) for `s ≤ n`. -/
theorem variance_completeGenUStat_eq_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hsn : s ≤ n)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    Var[fun ω ↦ completeGenUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω); P] =
      (∑ j ∈ Finset.Ico 1 s,
        (s.choose j : ℝ) ^ 2 * (n.choose j : ℝ)⁻¹ * hoeffdingProjVar μ ν s h j) +
        (n.choose s : ℝ)⁻¹ * hoeffdingTopVar μ ν s h := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let S : ℕ → Ω → ℝ := fun j ω ↦
    (s.choose j : ℝ) * hoeffdingProjStat μ ν s h j n (fun i ↦ Z i ω)
  let T : Ω → ℝ := fun ω ↦ (n.choose s : ℝ)⁻¹ * ∑ e : Fin s ↪o Fin n,
    hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω)
  have hS_eq : ∀ j, S j = fun ω ↦ (s.choose j : ℝ) * ((n.choose j : ℝ)⁻¹ *
      ∑ ι : Fin j ↪o Fin n, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) := fun j ↦
    funext fun ω ↦ by simp only [S, hoeffdingProjStat_def, Function.comp_def]
  have hS_mlp : ∀ j, MemLp (S j) 2 P := fun j ↦ by
    rw [hS_eq j]
    exact ((memLp_finset_sum_fun Finset.univ fun ι _ ↦
      memLp_hoeffdingKernel_design hD hh_meas hh2 ι).const_mul _).const_mul _
  have hT_mlp : MemLp T 2 P := (memLp_finset_sum_fun Finset.univ fun e _ ↦
    memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e).const_mul _
  have hsumS_mlp : MemLp (fun ω ↦ ∑ j ∈ Finset.Ico 1 s, S j ω) 2 P :=
    memLp_finset_sum_fun _ fun j _ ↦ hS_mlp j
  have hST_mlp : MemLp (fun ω ↦ (∑ j ∈ Finset.Ico 1 s, S j ω) + T ω) 2 P := hsumS_mlp.add hT_mlp
  have hdiff_eq : (fun ω ↦ completeGenUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω) -
      genKernelMean μ ν s h) = fun ω ↦ (∑ j ∈ Finset.Ico 1 s, S j ω) + T ω := funext fun ω ↦ by
    rw [completeGenUStat_eq_sum_hoeffding μ ν hsn h]
    have hns : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
    have htop : hoeffdingTopStat μ ν s h n (fun i ↦ Z i ω) (fun e ↦ W e ω) -
        genKernelMean μ ν s h = T ω := by
      simp only [hoeffdingTopStat_def, T, hoeffdingTopKernelZero_def, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul, mul_sub,
        Function.comp_def]
      field_simp [hns]
    rw [← htop]; simp only [S]; ring
  have hU_aesm : AEStronglyMeasurable
      (fun ω ↦ completeGenUStat s n h (fun i ↦ Z i ω) (fun e ↦ W e ω)) P := by
    have hadd : MemLp (fun ω ↦ (∑ j ∈ Finset.Ico 1 s, S j ω) + T ω +
        genKernelMean μ ν s h) 2 P := hST_mlp.add (memLp_const _)
    refine hadd.aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ ?_)
    have := congrFun hdiff_eq ω; dsimp only at this ⊢; linarith
  have hS_int0 : ∀ j ∈ Finset.Ico 1 s, ∫ ω, S j ω ∂P = 0 := fun j _ ↦ by
    simp only [S, hoeffdingProjStat_def, ← mul_assoc, integral_const_mul, Function.comp_def]
    rw [integral_finset_sum_fun Finset.univ fun ι _ ↦
      (memLp_hoeffdingKernel_design hD hh_meas hh2 ι).integrable one_le_two]
    simp [fun ι ↦ (integral_comp_hasLaw (hD.hasLaw_Z_comp ι)
      (memLp_hoeffdingKernel μ ν hh_meas hh2 j).aestronglyMeasurable).trans
        (integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) j)]
  have hT_e0 : ∀ e : Fin s ↪o Fin n,
      ∫ ω, hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω) ∂P = 0 := fun e ↦
    (integral_comp_hasLaw (hD.hasLaw_ZW_comp e)
      (memLp_hoeffdingTopKernelZero μ ν hh_meas hh2).aestronglyMeasurable).trans
        (integral_hoeffdingTopKernelZero μ ν (hh2.integrable one_le_two))
  have hT_int0 : ∫ ω, T ω ∂P = 0 := by
    simp only [T, integral_const_mul]
    rw [integral_finset_sum_fun Finset.univ fun e _ ↦
      (memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e).integrable one_le_two,
      Finset.sum_eq_zero fun e _ ↦ hT_e0 e, mul_zero]
  have hdiff_int0 : ∫ ω, (∑ j ∈ Finset.Ico 1 s, S j ω) + T ω ∂P = 0 := by
    rw [integral_add (hsumS_mlp.integrable one_le_two) (hT_mlp.integrable one_le_two),
      integral_finset_sum_fun _ fun j _ ↦ (hS_mlp j).integrable one_le_two,
      Finset.sum_eq_zero hS_int0, hT_int0, add_zero]
  rw [← variance_sub_const hU_aesm (genKernelMean μ ν s h), hdiff_eq,
    variance_of_integral_eq_zero hST_mlp.aestronglyMeasurable.aemeasurable hdiff_int0]
  have hST_int : Integrable (fun ω ↦ (∑ j ∈ Finset.Ico 1 s, S j ω) * T ω) P :=
    hsumS_mlp.integrable_mul hT_mlp
  have hsq_exp : (fun ω ↦ ((∑ j ∈ Finset.Ico 1 s, S j ω) + T ω) ^ 2) = fun ω ↦
      (∑ j ∈ Finset.Ico 1 s, S j ω) ^ 2 +
        (2 * ((∑ j ∈ Finset.Ico 1 s, S j ω) * T ω) + (T ω) ^ 2) := funext fun ω ↦ by ring
  have hST_zero : ∫ ω, (∑ j ∈ Finset.Ico 1 s, S j ω) * T ω ∂P = 0 := by
    simp_rw [Finset.sum_mul]
    rw [integral_finset_sum_fun (f := fun j ω ↦ S j ω * T ω) (Finset.Ico 1 s)
      fun j _ ↦ (hS_mlp j).integrable_mul hT_mlp]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hpull : (fun ω ↦ S j ω * T ω) = fun ω ↦
        ((s.choose j : ℝ) * (n.choose j : ℝ)⁻¹ * (n.choose s : ℝ)⁻¹) *
        ((∑ ι : Fin j ↪o Fin n, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) *
          ∑ e : Fin s ↪o Fin n,
            hoeffdingTopKernelZero μ ν s h (fun t ↦ Z (e t) ω) (W e ω)) := funext fun ω ↦ by
      simp only [S, T, hoeffdingProjStat_def, Function.comp_def]; ring
    rw [hpull, integral_const_mul, integral_sum_mul_sum_eq_zero Finset.univ Finset.univ
      (fun ι _ e _ ↦ (memLp_hoeffdingKernel_design hD hh_meas hh2 ι).integrable_mul
        (memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e))
      (fun ι _ e _ ↦ integral_hoeffdingKernel_mul_hoeffdingTopKernelZero_eq_zero hD
        (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hh_meas hh_sym hh2 ι e), mul_zero]
  have h2_int : Integrable (fun ω ↦ 2 * ((∑ j ∈ Finset.Ico 1 s, S j ω) * T ω) + (T ω) ^ 2) P :=
    (hST_int.const_mul 2).add hT_mlp.integrable_sq
  rw [hsq_exp, integral_add hsumS_mlp.integrable_sq h2_int,
    integral_add (hST_int.const_mul 2) hT_mlp.integrable_sq,
    integral_const_mul, hST_zero, mul_zero, zero_add]
  congr 1
  · rw [integral_sum_sq_eq (Finset.Ico 1 s) (fun j _ ↦ hS_mlp j) ?_]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnj : (n.choose j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos ((Finset.mem_Ico.mp hj).2.le.trans hsn)).ne'
      simp only [S, hoeffdingProjStat_def, ← mul_assoc, mul_pow, integral_const_mul,
        Function.comp_def]
      rw [integral_sum_sq_eq Finset.univ (fun ι _ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
        (fun _ _ _ _ hne ↦ integral_hoeffdingKernel_mul_eq_zero_of_ne hD
          (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le hh_meas hh_sym hh2 hne)]
      simp_rw [integral_hoeffdingKernel_sq_design hD hh_meas hh2]
      rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]
      field_simp [hnj]
    · intro j hj k hk hjk
      have hpull : (fun ω ↦ S j ω * S k ω) = fun ω ↦
          (((s.choose j : ℝ) * (n.choose j : ℝ)⁻¹) * ((s.choose k : ℝ) * (n.choose k : ℝ)⁻¹)) *
          ((∑ ι : Fin j ↪o Fin n, hoeffdingKernel μ ν s h j (fun t ↦ Z (ι t) ω)) *
          ∑ ι : Fin k ↪o Fin n, hoeffdingKernel μ ν s h k (fun t ↦ Z (ι t) ω)) :=
        funext fun ω ↦ by simp only [S, hoeffdingProjStat_def, Function.comp_def]; ring
      rw [hpull, integral_const_mul]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [integral_sum_mul_sum_eq_zero Finset.univ Finset.univ
          (fun ι₁ _ ι₂ _ ↦ (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₁).integrable_mul
            (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₂))
          (fun ι₁ _ ι₂ _ ↦ integral_hoeffdingKernel_mul_eq_zero_of_lt hD
            (Finset.mem_Ico.mp hj).1 hlt (Finset.mem_Ico.mp hk).2.le hh_meas hh_sym hh2 ι₁ ι₂),
          mul_zero]
      · simp_rw [mul_comm (∑ ι : Fin j ↪o Fin n, _)]
        rw [integral_sum_mul_sum_eq_zero Finset.univ Finset.univ
          (fun ι₁ _ ι₂ _ ↦ (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₁).integrable_mul
            (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₂))
          (fun ι₁ _ ι₂ _ ↦ integral_hoeffdingKernel_mul_eq_zero_of_lt hD
            (Finset.mem_Ico.mp hk).1 hgt (Finset.mem_Ico.mp hj).2.le hh_meas hh_sym hh2 ι₁ ι₂),
          mul_zero]
  · have hns : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
    simp only [T, mul_pow, integral_const_mul]
    rw [integral_sum_sq_eq Finset.univ
      (fun e _ ↦ memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e)
      (fun _ _ _ _ hne ↦ integral_hoeffdingTopKernelZero_mul_eq_zero_of_ne hD
        hh_meas hh_sym hh2 hne)]
    simp_rw [integral_hoeffdingTopKernelZero_sq_design hD hh_meas hh2]
    rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]; field_simp [hns]

/-- Full-kernel variance expansion
$\zeta_s^s = \sum_{j=1}^{s-1} \binom{s}{j} V_{s,\omega}^j + V_s^s$. -/
theorem zetaFullVar_eq_sum_hoeffdingProjVar (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℕ) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    zetaFullVar μ ν s h =
      (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * hoeffdingProjVar μ ν s h j) +
        hoeffdingTopVar μ ν s h := by
  let P_Z : Measure (Fin s → α) := Measure.pi fun _ ↦ μ
  let P_W : Measure ((Fin s ↪o Fin s) → β) := Measure.pi fun _ ↦ ν
  let Ω := (Fin s → α) × ((Fin s ↪o Fin s) → β); let P : Measure Ω := P_Z.prod P_W
  let Z : Fin s → Ω → α := fun i ω ↦ ω.1 i; let W : (Fin s ↪o Fin s) → Ω → β := fun e ω ↦ ω.2 e
  have hD : IsCompleteGenUStatDesign P μ ν s s Z W :=
    ⟨inferInstance, inferInstance, inferInstance,
      fun i ↦ ((measurePreserving_eval (fun _ ↦ μ) i).comp measurePreserving_fst).hasLaw,
      fun e ↦ ((measurePreserving_eval (fun _ ↦ ν) e).comp measurePreserving_snd).hasLaw,
      (iIndepFun_iff_hasLaw_pi_pi fun i ↦
        ((measurePreserving_eval (fun _ ↦ μ) i).comp measurePreserving_fst).hasLaw).mpr
        measurePreserving_fst.hasLaw,
      (iIndepFun_iff_hasLaw_pi_pi fun e ↦
        ((measurePreserving_eval (fun _ ↦ ν) e).comp measurePreserving_snd).hasLaw).mpr
        measurePreserving_snd.hasLaw,
      (indepFun_iff_hasLaw_prodMk_prod measurePreserving_fst.hasLaw
        measurePreserving_snd.hasLaw).mpr HasLaw.id⟩
  have hvd := variance_completeGenUStat_eq_decomp hD le_rfl hh_meas hh_sym hh2
  let e₀ : Fin s ↪o Fin s := RelEmbedding.refl (· ≤ ·)
  have hsub : Subsingleton (Fin s ↪o Fin s) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [card_orderEmbedding_fin, Nat.choose_self])
  have hU_eq : (fun ω : Ω ↦ completeGenUStat s s h (fun i ↦ Z i ω) (fun e ↦ W e ω)) =
      fun ω ↦ h ω.1 (ω.2 e₀) := funext fun ω ↦ by
    rw [completeGenUStat_def, Fintype.sum_eq_single e₀
      (fun e he ↦ absurd (Subsingleton.elim e e₀) he)]; simp [Z, W, e₀]
  have hvar_eq : Var[fun ω : Ω ↦ h ω.1 (ω.2 e₀); P] = zetaFullVar μ ν s h := by
    rw [zetaFullVar_def]; exact ((MeasurePreserving.id P_Z).prod
      (measurePreserving_eval (fun _ ↦ ν) e₀)).variance_fun_comp hh_meas.aemeasurable
  rw [hU_eq, hvar_eq] at hvd; rw [hvd]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsj : (s.choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_Ico.mp hj).2.le).ne'
    field_simp [hsj]
  · simp

/-- Equality $\zeta_{s,\omega}^1 = V_{s,\omega}^1$ for `2 ≤ s`
(`Main_GenUStat.tex`, eq. (112--116)). -/
theorem zetaOverlapCov_one_eq_hoeffdingProjVar (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℕ} (hs : 2 ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    zetaOverlapCov μ ν s 1 h = hoeffdingProjVar μ ν s h 1 := by
  have hc : 1 ≤ s := by omega
  let π₁ := Measure.pi fun _ : Fin 1 ↦ μ; let ρ := (Measure.pi fun _ : Fin (s - 1) ↦ μ).prod ν
  let F : (Fin 1 → α) → ((Fin (s - 1) → α) × β) → ℝ := fun x p ↦ h (joinTuple hc x p.1) p.2
  have hmp₁ := (measurePreserving_joinTuple_prod μ ν hc).comp
    ((MeasurePreserving.id π₁).prod (measurePreserving_fst (μ := ρ) (ν := ρ)))
  have hmp₂ := (measurePreserving_joinTuple_prod μ ν hc).comp
    ((MeasurePreserving.id π₁).prod (measurePreserving_snd (μ := ρ) (ν := ρ)))
  have hX₁ : MemLp (fun q ↦ F q.1 q.2.1) 2 (π₁.prod (ρ.prod ρ)) :=
    hh2.comp_measurePreserving hmp₁
  have hX₂ : MemLp (fun q ↦ F q.1 q.2.2) 2 (π₁.prod (ρ.prod ρ)) :=
    hh2.comp_measurePreserving hmp₂
  have hint₁ : ∫ q, F q.1 q.2.1 ∂(π₁.prod (ρ.prod ρ)) =
      ∫ p, Function.uncurry h p ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
    change ∫ q, Function.uncurry h (((fun r : (Fin 1 → α) × (Fin (s - 1) → α) × β ↦
      (joinTuple hc r.1 r.2.1, r.2.2)) ∘ Prod.map id Prod.fst) q) ∂(π₁.prod (ρ.prod ρ)) = _
    exact integral_comp_hasLaw hmp₁.hasLaw hh_meas.aestronglyMeasurable
  have hint₂ : ∫ q, F q.1 q.2.2 ∂(π₁.prod (ρ.prod ρ)) =
      ∫ p, Function.uncurry h p ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) := by
    change ∫ q, Function.uncurry h (((fun r : (Fin 1 → α) × (Fin (s - 1) → α) × β ↦
      (joinTuple hc r.1 r.2.1, r.2.2)) ∘ Prod.map id Prod.snd) q) ∂(π₁.prod (ρ.prod ρ)) = _
    exact integral_comp_hasLaw hmp₂.hasLaw hh_meas.aestronglyMeasurable
  rw [zetaOverlapCov_of_le μ ν hc, covariance_eq_sub hX₁ hX₂, hint₁, hint₂]
  simp_rw [Pi.mul_apply]; rw [integral_prod _ (memLp_mul_integrable hX₁ hX₂)]
  simp_rw [integral_prod_mul (α := (Fin (s - 1) → α) × β) (β := (Fin (s - 1) → α) × β)]
  let θ := genKernelMean μ ν s h; have hk2 := memLp_hoeffdingKernel μ ν hh_meas hh2 1
  have hk_int0 := integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) 1
  have hF_eq : ∀ x : Fin 1 → α,
      (∫ p : (Fin (s - 1) → α) × β, F x p ∂ρ) * (∫ p : (Fin (s - 1) → α) × β, F x p ∂ρ) =
        (hoeffdingKernel μ ν s h 1 x) ^ 2 + 2 * θ * hoeffdingKernel μ ν s h 1 x + θ ^ 2 :=
    fun x ↦ by
      have hx : ∫ p : (Fin (s - 1) → α) × β, F x p ∂ρ = hoeffdingKernel μ ν s h 1 x + θ := by
        rw [hoeffdingKernel_one, hoeffdingCondProj_of_le μ ν hc]; dsimp only [F, θ, ρ]; ring
      rw [hx]; ring
  simp_rw [hF_eq]
  have h1_int : Integrable (fun x ↦ (hoeffdingKernel μ ν s h 1 x) ^ 2 +
      2 * θ * hoeffdingKernel μ ν s h 1 x) π₁ :=
    hk2.integrable_sq.add ((hk2.integrable one_le_two).const_mul _)
  have hθ_eq : θ = ∫ p, Function.uncurry h p ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) :=
    genKernelMean_def μ ν s h
  rw [integral_add h1_int (integrable_const _),
    integral_add hk2.integrable_sq ((hk2.integrable one_le_two).const_mul _), integral_const_mul,
    hk_int0, mul_zero, add_zero, integral_const, probReal_univ, one_smul, add_sub_assoc,
    ← hθ_eq, show θ ^ 2 - θ * θ = 0 from by ring, add_zero, hoeffdingProjVar_def,
    variance_of_integral_eq_zero hk2.aestronglyMeasurable.aemeasurable hk_int0]

private lemma disjoint_avoidingTuples_hittingTuples {j d n : ℕ} (ℓ : Fin d ↪o Fin n) :
    Disjoint (avoidingTuples j d n ℓ) (hittingTuples j d n ℓ) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_hittingTuples_iff.mp h2) (mem_avoidingTuples_iff.mp h1)

private lemma sum_univ_eq_avoid_add_hit {j d n : ℕ} (ℓ : Fin d ↪o Fin n)
    (f : (Fin j ↪o Fin n) → ℝ) :
    ∑ ι : Fin j ↪o Fin n, f ι =
      (∑ ι ∈ avoidingTuples j d n ℓ, f ι) + ∑ ι ∈ hittingTuples j d n ℓ, f ι := by
  classical
  have hunion : avoidingTuples j d n ℓ ∪ hittingTuples j d n ℓ = Finset.univ := by
    ext ι; simp only [Finset.mem_union, mem_avoidingTuples_iff, mem_hittingTuples_iff,
      Finset.mem_univ, iff_true]; exact em _
  rw [← hunion, Finset.sum_union (disjoint_avoidingTuples_hittingTuples ℓ)]

private lemma hoeffdingProjDelDiff_eq_two_sums (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (j n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    hoeffdingProjDelDiff μ ν s d h j n Z ℓ =
      deleteDiffAvoidCoeff j n d *
          (∑ ι ∈ avoidingTuples j d n ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι)) +
        deleteDiffHitCoeff j n *
          ∑ ι ∈ hittingTuples j d n ℓ, hoeffdingKernel μ ν s h j (Z ∘ ι) := by
  rw [hoeffdingProjDelDiff_def, hoeffdingProjStat_def, hoeffdingProjStatDel_def,
    deleteDiffAvoidCoeff_def, deleteDiffHitCoeff_def, sum_univ_eq_avoid_add_hit ℓ]; ring

private lemma hoeffdingTopDelDiff_eq_two_sums (μ : Measure α) (ν : Measure β) {s d n : ℕ}
    (hsd : s + d ≤ n) (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ℓ : Fin d ↪o Fin n) :
    hoeffdingTopDelDiff μ ν s d h n Z W ℓ =
      deleteDiffAvoidCoeff s n d *
          (∑ e ∈ avoidingTuples s d n ℓ, hoeffdingTopKernelZero μ ν s h (Z ∘ e) (W e)) +
        deleteDiffHitCoeff s n *
          ∑ e ∈ hittingTuples s d n ℓ, hoeffdingTopKernelZero μ ν s h (Z ∘ e) (W e) := by
  have hns : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnds : ((n - d).choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hoeffdingTopDelDiff_def, hoeffdingTopStat_def, hoeffdingTopStatDel_def,
    deleteDiffAvoidCoeff_def, deleteDiffHitCoeff_def,
    sum_univ_eq_avoid_add_hit ℓ (fun e ↦ hoeffdingTopKernel μ ν s h (Z ∘ e) (W e))]
  simp only [hoeffdingTopKernelZero_def, Finset.sum_sub_distrib, Finset.sum_const,
    card_avoidingTuples, card_hittingTuples, nsmul_eq_mul]
  rw [Nat.cast_sub (Nat.choose_le_choose s (Nat.sub_le n d))]; field_simp [hns, hnds]; ring

private lemma delDiff_sq_coeff_two_sums {j d n : ℕ} (hjd : j + d ≤ n) :
    (deleteDiffAvoidCoeff j n d) ^ 2 * ((n - d).choose j : ℝ) +
      (deleteDiffHitCoeff j n) ^ 2 * (n.choose j - (n - d).choose j : ℕ) =
      ((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹ := by
  have hA : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hB : ((n - d).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [deleteDiffAvoidCoeff_def, deleteDiffHitCoeff_def,
    Nat.cast_sub (Nat.choose_le_choose j (Nat.sub_le n d))]
  field_simp [hA, hB]; ring

private lemma integral_two_sums_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A B : Finset ι) {f : ι → Ω → ℝ} (hf2 : ∀ i, MemLp (f i) 2 P)
    (hf0 : ∀ i, ∫ ω, f i ω ∂P = 0) (c₁ c₂ : ℝ) :
    ∫ ω, c₁ * ∑ i ∈ A, f i ω + c₂ * ∑ i ∈ B, f i ω ∂P = 0 := by
  have hS : ∀ S : Finset ι, Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := fun S ↦
    integrable_finset_sum_fun S fun i _ ↦ (hf2 i).integrable one_le_two
  have h0 : ∀ S : Finset ι, ∫ ω, ∑ i ∈ S, f i ω ∂P = 0 := fun S ↦ by
    rw [integral_finset_sum_fun S fun i _ ↦ (hf2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ hf0 i
  rw [integral_add ((hS A).const_mul _) ((hS B).const_mul _),
    integral_const_mul, integral_const_mul, h0 A, h0 B, mul_zero, mul_zero, add_zero]

private lemma integral_two_disjoint_sums_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Finset ι} (hdisj : Disjoint A B) {f : ι → Ω → ℝ}
    (hf2 : ∀ i, MemLp (f i) 2 P) (horth : ∀ i j, i ≠ j → ∫ ω, f i ω * f j ω ∂P = 0)
    {V : ℝ} (hsq : ∀ i, ∫ ω, (f i ω) ^ 2 ∂P = V) (cA cB : ℝ) :
    ∫ ω, (cA * ∑ i ∈ A, f i ω + cB * ∑ i ∈ B, f i ω) ^ 2 ∂P =
      (cA ^ 2 * (A.card : ℝ) + cB ^ 2 * (B.card : ℝ)) * V := by
  have hA2 : MemLp (fun ω ↦ ∑ i ∈ A, f i ω) 2 P := memLp_finset_sum_fun A fun i _ ↦ hf2 i
  have hB2 : MemLp (fun ω ↦ ∑ i ∈ B, f i ω) 2 P := memLp_finset_sum_fun B fun i _ ↦ hf2 i
  have hA_sq : ∫ ω, (∑ i ∈ A, f i ω) ^ 2 ∂P = (A.card : ℝ) * V := by
    rw [integral_sum_sq_eq A (fun i _ ↦ hf2 i) (fun i _ j _ hij ↦ horth i j hij)]; simp [hsq]
  have hB_sq : ∫ ω, (∑ i ∈ B, f i ω) ^ 2 ∂P = (B.card : ℝ) * V := by
    rw [integral_sum_sq_eq B (fun i _ ↦ hf2 i) (fun i _ j _ hij ↦ horth i j hij)]; simp [hsq]
  have hAB_int : Integrable (fun ω ↦ (∑ i ∈ A, f i ω) * ∑ j ∈ B, f j ω) P :=
    hA2.integrable_mul hB2
  have h2_int : Integrable (fun ω ↦ 2 * cA * cB * ((∑ i ∈ A, f i ω) * ∑ j ∈ B, f j ω) +
      cB ^ 2 * (∑ i ∈ B, f i ω) ^ 2) P :=
    (hAB_int.const_mul _).add (hB2.integrable_sq.const_mul _)
  have hAB : ∫ ω, (∑ i ∈ A, f i ω) * (∑ j ∈ B, f j ω) ∂P = 0 :=
    integral_sum_mul_sum_eq_zero A B (fun i _ j _ ↦ memLp_mul_integrable (hf2 i) (hf2 j))
      (fun i hi j hj ↦ horth i j fun hEq ↦ Finset.disjoint_left.mp hdisj hi (hEq ▸ hj))
  have hexp : (fun ω ↦ (cA * ∑ i ∈ A, f i ω + cB * ∑ i ∈ B, f i ω) ^ 2) = fun ω ↦
      cA ^ 2 * (∑ i ∈ A, f i ω) ^ 2 + (2 * cA * cB * ((∑ i ∈ A, f i ω) * (∑ j ∈ B, f j ω)) +
        cB ^ 2 * (∑ i ∈ B, f i ω) ^ 2) := funext fun ω ↦ by ring
  rw [hexp, integral_add (hA2.integrable_sq.const_mul _) h2_int,
    integral_add (hAB_int.const_mul _) (hB2.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hA_sq, hAB, hB_sq]; ring

private lemma integral_two_sums_mul_two_sums_eq_zero {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A₁ B₁ : Finset ι) (A₂ B₂ : Finset κ) {f : ι → Ω → ℝ} {g : κ → Ω → ℝ}
    (hf2 : ∀ i, MemLp (f i) 2 P) (hg2 : ∀ j, MemLp (g j) 2 P)
    (horth : ∀ i j, ∫ ω, f i ω * g j ω ∂P = 0) (c₁ d₁ c₂ d₂ : ℝ) :
    ∫ ω, (c₁ * ∑ i ∈ A₁, f i ω + d₁ * ∑ i ∈ B₁, f i ω) *
        (c₂ * ∑ j ∈ A₂, g j ω + d₂ * ∑ j ∈ B₂, g j ω) ∂P = 0 := by
  have hmul : ∀ (S : Finset ι) (T : Finset κ),
      Integrable (fun ω ↦ (∑ i ∈ S, f i ω) * (∑ j ∈ T, g j ω)) P := fun S T ↦
    (memLp_finset_sum_fun S fun i _ ↦ hf2 i).integrable_mul
      (memLp_finset_sum_fun T fun j _ ↦ hg2 j)
  have h0 : ∀ (S : Finset ι) (T : Finset κ),
      ∫ ω, (∑ i ∈ S, f i ω) * (∑ j ∈ T, g j ω) ∂P = 0 := fun S T ↦
    integral_sum_mul_sum_eq_zero S T (fun i _ j _ ↦ memLp_mul_integrable (hf2 i) (hg2 j))
      (fun i _ j _ ↦ horth i j)
  have h34 : Integrable (fun ω ↦ d₁ * c₂ * ((∑ i ∈ B₁, f i ω) * ∑ j ∈ A₂, g j ω) +
      d₁ * d₂ * ((∑ i ∈ B₁, f i ω) * ∑ j ∈ B₂, g j ω)) P :=
    ((hmul _ _).const_mul _).add ((hmul _ _).const_mul _)
  have h234 : Integrable (fun ω ↦ c₁ * d₂ * ((∑ i ∈ A₁, f i ω) * ∑ j ∈ B₂, g j ω) +
      (d₁ * c₂ * ((∑ i ∈ B₁, f i ω) * ∑ j ∈ A₂, g j ω) +
        d₁ * d₂ * ((∑ i ∈ B₁, f i ω) * ∑ j ∈ B₂, g j ω))) P :=
    ((hmul _ _).const_mul _).add h34
  have hexp : (fun ω ↦ (c₁ * ∑ i ∈ A₁, f i ω + d₁ * ∑ i ∈ B₁, f i ω) *
      (c₂ * ∑ j ∈ A₂, g j ω + d₂ * ∑ j ∈ B₂, g j ω)) = fun ω ↦
      c₁ * c₂ * ((∑ i ∈ A₁, f i ω) * (∑ j ∈ A₂, g j ω)) +
        (c₁ * d₂ * ((∑ i ∈ A₁, f i ω) * (∑ j ∈ B₂, g j ω)) +
          (d₁ * c₂ * ((∑ i ∈ B₁, f i ω) * (∑ j ∈ A₂, g j ω)) +
            d₁ * d₂ * ((∑ i ∈ B₁, f i ω) * (∑ j ∈ B₂, g j ω)))) := funext fun ω ↦ by ring
  rw [hexp, integral_add ((hmul _ _).const_mul _) h234, integral_add ((hmul _ _).const_mul _) h34,
    integral_add ((hmul _ _).const_mul _) ((hmul _ _).const_mul _)]
  simp only [integral_const_mul, h0, mul_zero, add_zero]

theorem integral_hoeffdingProjDelDiff_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d j n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ ∂P = 0 := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  simp_rw [hoeffdingProjDelDiff_eq_two_sums, Function.comp_def]
  exact integral_two_sums_eq_zero _ _ (fun ι ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
    (fun ι ↦ (integral_comp_hasLaw (hD.hasLaw_Z_comp ι)
      (memLp_hoeffdingKernel μ ν hh_meas hh2 j).aestronglyMeasurable).trans
        (integral_hoeffdingKernel_eq_zero μ ν (hh2.integrable one_le_two) j)) _ _

theorem integral_hoeffdingTopDelDiff_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ ∂P = 0 := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  simp_rw [hoeffdingTopDelDiff_eq_two_sums μ ν hsd, Function.comp_def]
  exact integral_two_sums_eq_zero _ _
    (fun e ↦ memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e)
    (fun e ↦ (integral_comp_hasLaw (hD.hasLaw_ZW_comp e)
      (memLp_hoeffdingTopKernelZero μ ν hh_meas hh2).aestronglyMeasurable).trans
        (integral_hoeffdingTopKernelZero μ ν (hh2.integrable one_le_two))) _ _

/-- Second moment $\mathbb{E}[\delta_{j,\ell}^2] = (\binom{n-d}{j}^{-1} - \binom{n}{j}^{-1})
V_{s,\omega}^j$ (`Supp_VarEst_JKD.tex`, eq. (130--146)). -/
theorem integral_hoeffdingProjDelDiff_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d j n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) (hjd : j + d ≤ n) {h : (Fin s → α) → β → ℝ}
    (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, (hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) ^ 2 ∂P =
      (((n - d).choose j : ℝ)⁻¹ - (n.choose j : ℝ)⁻¹) * hoeffdingProjVar μ ν s h j := by
  simp_rw [hoeffdingProjDelDiff_eq_two_sums, Function.comp_def]
  rw [integral_two_disjoint_sums_sq (disjoint_avoidingTuples_hittingTuples ℓ)
    (fun ι ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
    (fun _ _ hne ↦ integral_hoeffdingKernel_mul_eq_zero_of_ne hD hj1 hjs hh_meas hh_sym hh2 hne)
    (fun ι ↦ integral_hoeffdingKernel_sq_design hD hh_meas hh2 ι),
    card_avoidingTuples, card_hittingTuples, delDiff_sq_coeff_two_sums hjd]

/-- Second moment $\mathbb{E}[\delta_{s,\ell}^2] = (\binom{n-d}{s}^{-1} - \binom{n}{s}^{-1})
V_s^s$ (`Supp_VarEst_JKD.tex`, eq. (149--156)). -/
theorem integral_hoeffdingTopDelDiff_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, (hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) ^ 2 ∂P =
      (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) * hoeffdingTopVar μ ν s h := by
  simp_rw [hoeffdingTopDelDiff_eq_two_sums μ ν hsd, Function.comp_def]
  rw [integral_two_disjoint_sums_sq (disjoint_avoidingTuples_hittingTuples ℓ)
    (fun e ↦ memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e)
    (fun _ _ hne ↦ integral_hoeffdingTopKernelZero_mul_eq_zero_of_ne hD hh_meas hh_sym hh2 hne)
    (fun e ↦ integral_hoeffdingTopKernelZero_sq_design hD hh_meas hh2 e),
    card_avoidingTuples, card_hittingTuples, delDiff_sq_coeff_two_sums hsd]

theorem integral_hoeffdingProjDelDiff_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d j k n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W)
    (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hjs : j ≤ s) (hks : k ≤ s) (hne : j ≠ k)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ *
        hoeffdingProjDelDiff μ ν s d h k n (fun i ↦ Z i ω) ℓ ∂P = 0 := by
  simp_rw [hoeffdingProjDelDiff_eq_two_sums, Function.comp_def]
  refine integral_two_sums_mul_two_sums_eq_zero _ _ _ _
    (fun ι₁ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι₁)
    (fun ι₂ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι₂) (fun ι₁ ι₂ ↦ ?_) _ _ _ _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact integral_hoeffdingKernel_mul_eq_zero_of_lt hD hj1 hlt hks hh_meas hh_sym hh2 ι₁ ι₂
  · simp_rw [mul_comm (hoeffdingKernel μ ν s h j _)]
    exact integral_hoeffdingKernel_mul_eq_zero_of_lt hD hk1 hgt hjs hh_meas hh_sym hh2 ι₂ ι₁

theorem integral_hoeffdingProjDelDiff_mul_hoeffdingTopDelDiff_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d j n : ℕ}
    {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hj1 : 1 ≤ j) (hjs : j < s) (hsd : s + d ≤ n)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ *
        hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ ∂P = 0 := by
  simp_rw [hoeffdingProjDelDiff_eq_two_sums, hoeffdingTopDelDiff_eq_two_sums μ ν hsd,
    Function.comp_def]
  exact integral_two_sums_mul_two_sums_eq_zero _ _ _ _
    (fun ι ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
    (fun e ↦ memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e)
    (fun ι e ↦ integral_hoeffdingKernel_mul_hoeffdingTopKernelZero_eq_zero hD
      hj1 hjs hh_meas hh_sym hh2 ι e) _ _ _ _

lemma groupedProjSum_one_zero (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    groupedProjSum μ ν s d h 1 0 n Z ℓ =
      ∑ ι ∈ avoidingTuples 1 d n ℓ, hoeffdingKernel μ ν s h 1 (Z ∘ ι) := by
  rw [groupedProjSum_def, avoidingTuples_def]

lemma groupedProjSum_one_one (μ : Measure α) (ν : Measure β) (s d : ℕ)
    (h : (Fin s → α) → β → ℝ) (n : ℕ) (Z : Fin n → α) (ℓ : Fin d ↪o Fin n) :
    groupedProjSum μ ν s d h 1 1 n Z ℓ =
      ∑ ι ∈ hittingTuples 1 d n ℓ, hoeffdingKernel μ ν s h 1 (Z ∘ ι) := by
  rw [groupedProjSum_def]; congr 1; ext ι
  simp only [mem_overlapStratum_iff, hittingTuples_def, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hle := overlapCard_le_left ι ℓ; omega

theorem integral_groupedProjSum_one_zero_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hs : 1 ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, (groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ) ^ 2 ∂P =
      ((n - d : ℕ) : ℝ) * hoeffdingProjVar μ ν s h 1 := by
  simp_rw [groupedProjSum_one_zero, Function.comp_def]
  rw [integral_sum_sq_eq (avoidingTuples 1 d n ℓ)
    (fun ι _ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
    (fun _ _ _ _ hne ↦ integral_hoeffdingKernel_mul_eq_zero_of_ne hD le_rfl hs
      hh_meas hh_sym hh2 hne)]
  simp_rw [integral_hoeffdingKernel_sq_design hD hh_meas hh2]
  rw [Finset.sum_const, card_avoidingTuples, Nat.choose_one_right, nsmul_eq_mul]

theorem integral_groupedProjSum_one_zero_mul_one_one_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hs : 1 ≤ s)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
        groupedProjSum μ ν s d h 1 1 n (fun i ↦ Z i ω) ℓ ∂P = 0 := by
  simp_rw [groupedProjSum_one_zero, groupedProjSum_one_one, Function.comp_def]
  refine integral_sum_mul_sum_eq_zero (avoidingTuples 1 d n ℓ) (hittingTuples 1 d n ℓ)
    (fun ι₁ _ ι₂ _ ↦ (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₁).integrable_mul
      (memLp_hoeffdingKernel_design hD hh_meas hh2 ι₂))
    (fun ι₁ h1 ι₂ h2 ↦ integral_hoeffdingKernel_mul_eq_zero_of_ne hD le_rfl hs hh_meas hh_sym hh2
      fun hEq ↦ (mem_hittingTuples_iff.mp h2) (hEq ▸ mem_avoidingTuples_iff.mp h1))

theorem integral_groupedProjSum_one_zero_mul_projDelDiff_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d j n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hj2 : 2 ≤ j)
    (hjs : j ≤ s) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
        hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ ∂P = 0 := by
  simp_rw [groupedProjSum_one_zero, hoeffdingProjDelDiff_eq_two_sums, Function.comp_def]
  simpa only [one_mul, zero_mul, add_zero] using integral_two_sums_mul_two_sums_eq_zero
    (avoidingTuples 1 d n ℓ) ∅ (avoidingTuples j d n ℓ) (hittingTuples j d n ℓ)
    (fun ι₁ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι₁)
    (fun ι₂ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι₂)
    (fun ι₁ ι₂ ↦ integral_hoeffdingKernel_mul_eq_zero_of_lt hD le_rfl (by omega) hjs
      hh_meas hh_sym hh2 ι₁ ι₂) 1 0 _ _

theorem integral_groupedProjSum_one_zero_mul_topDelDiff_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hs : 2 ≤ s)
    (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
        hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ ∂P = 0 := by
  simp_rw [groupedProjSum_one_zero, hoeffdingTopDelDiff_eq_two_sums μ ν hsd, Function.comp_def]
  simpa only [one_mul, zero_mul, add_zero] using integral_two_sums_mul_two_sums_eq_zero
    (avoidingTuples 1 d n ℓ) ∅ (avoidingTuples s d n ℓ) (hittingTuples s d n ℓ)
    (fun ι ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι)
    (fun e ↦ memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e)
    (fun ι e ↦ integral_hoeffdingKernel_mul_hoeffdingTopKernelZero_eq_zero hD
      le_rfl (by omega) hh_meas hh_sym hh2 ι e) 1 0 _ _

theorem integral_hoeffdingProjStat_sum_avoid_mul_delDiff_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure α} {ν : Measure β} {s d n : ℕ} {Z : Fin n → Ω → α}
    {W : (Fin s ↪o Fin n) → Ω → β} (hD : IsCompleteGenUStatDesign P μ ν s n Z W) (hs : 2 ≤ s)
    (hsd : s + d ≤ n) {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (ℓ : Fin d ↪o Fin n) :
    ∫ ω, groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
        ((∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) *
            hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) +
          hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) ∂P = 0 := by
  have hG2 : MemLp (fun ω ↦ groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ) 2 P := by
    simp_rw [groupedProjSum_one_zero, Function.comp_def]
    exact memLp_finset_sum_fun _ fun ι _ ↦ memLp_hoeffdingKernel_design hD hh_meas hh2 ι
  have hδj2 : ∀ j, MemLp (fun ω ↦ hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) 2 P :=
    fun j ↦ by
      simp_rw [hoeffdingProjDelDiff_eq_two_sums, Function.comp_def]
      exact ((memLp_finset_sum_fun _ fun ι _ ↦
        memLp_hoeffdingKernel_design hD hh_meas hh2 ι).const_mul _).add
        ((memLp_finset_sum_fun _ fun ι _ ↦
          memLp_hoeffdingKernel_design hD hh_meas hh2 ι).const_mul _)
  have hδs2 : MemLp
      (fun ω ↦ hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) 2 P := by
    simp_rw [hoeffdingTopDelDiff_eq_two_sums μ ν hsd, Function.comp_def]
    exact ((memLp_finset_sum_fun _ fun e _ ↦
      memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e).const_mul _).add
      ((memLp_finset_sum_fun _ fun e _ ↦
        memLp_hoeffdingTopKernelZero_design hD hh_meas hh2 e).const_mul _)
  have hsum2 : MemLp (fun ω ↦ ∑ j ∈ Finset.Ico 2 s,
      (s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) 2 P :=
    memLp_finset_sum_fun _ fun j _ ↦ (hδj2 j).const_mul _
  have h1_int : Integrable (fun ω ↦ groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
      ∑ j ∈ Finset.Ico 2 s, (s.choose j : ℝ) *
        hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ) P := hG2.integrable_mul hsum2
  have h2_int : Integrable (fun ω ↦ groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
      hoeffdingTopDelDiff μ ν s d h n (fun i ↦ Z i ω) (fun e ↦ W e ω) ℓ) P :=
    hG2.integrable_mul hδs2
  have hterm : ∀ j, Integrable (fun ω ↦ groupedProjSum μ ν s d h 1 0 n (fun i ↦ Z i ω) ℓ *
      ((s.choose j : ℝ) * hoeffdingProjDelDiff μ ν s d h j n (fun i ↦ Z i ω) ℓ)) P := fun j ↦
    hG2.integrable_mul ((hδj2 j).const_mul _)
  simp_rw [mul_add]; rw [integral_add h1_int h2_int]; simp_rw [Finset.mul_sum]
  rw [integral_finset_sum_fun _ (fun j _ ↦ hterm j),
    integral_groupedProjSum_one_zero_mul_topDelDiff_eq_zero hD hs hsd hh_meas hh_sym hh2 ℓ,
    add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_; simp_rw [mul_left_comm _ (s.choose j : ℝ)]
  rw [integral_const_mul, integral_groupedProjSum_one_zero_mul_projDelDiff_eq_zero hD
    (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2.le hh_meas hh_sym hh2 ℓ, mul_zero]

end

end OrthogonalityAndVariance

/-! ### 5. Horvitz--Thompson Kernel Variance Transfer -/

section HorvitzThompson

/-- Horvitz--Thompson rescaled kernel
$\hbar_s(y; b, w) = \mathbf{1}_{b = \mathrm{true}} \, p^{-1} h_s(y; w)$. -/
noncomputable def htKernel {α β : Type*} {s : ℕ} (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (y : Fin s → α) (bw : Bool × β) : ℝ :=
  if bw.1 then p⁻¹ * h y bw.2 else 0

/-- Unfolding lemma for `htKernel`. -/
lemma htKernel_def {α β : Type*} {s : ℕ} (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (y : Fin s → α) (bw : Bool × β) :
    htKernel p h y bw = if bw.1 then p⁻¹ * h y bw.2 else 0 := (rfl)

@[simp]
lemma htKernel_true {α β : Type*} {s : ℕ} (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (y : Fin s → α) (w : β) :
    htKernel p h y (true, w) = p⁻¹ * h y w := by simp [htKernel_def]

@[simp]
lemma htKernel_false {α β : Type*} {s : ℕ} (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (y : Fin s → α) (w : β) :
    htKernel p h y (false, w) = 0 := by simp [htKernel_def]

theorem isSymmetricKernel_htKernel {α β : Type*} {s : ℕ} (p : ℝ) {h : (Fin s → α) → β → ℝ}
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w)) (bw : Bool × β) :
    IsSymmetricKernel (fun y ↦ htKernel p h y bw) := by
  intro perm x; rcases bw with ⟨b, w⟩; cases b <;> simp [htKernel_def, hh_sym w perm x]

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem measurable_htKernel {s : ℕ} (p : ℝ) {h : (Fin s → α) → β → ℝ}
    (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (htKernel p h)) := by
  change Measurable
    (fun q : (Fin s → α) × (Bool × β) ↦ if q.2.1 = true then p⁻¹ * h q.1 q.2.2 else 0)
  exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    (measurable_const.mul (hh.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    measurable_const

theorem memLp_htKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} (p : unitInterval) {h : (Fin s → α) → β → ℝ}
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν)) :
    MemLp (Function.uncurry (htKernel (p : ℝ) h)) 2
      ((Measure.pi fun _ : Fin s ↦ μ).prod ((bernoulliMeasure true false p).prod ν)) := by
  let π_s := Measure.pi fun _ : Fin s ↦ μ
  let ρ_B := bernoulliMeasure true false p
  have hmp : MeasurePreserving (fun q : (Fin s → α) × (Bool × β) ↦ (q.1, q.2.2))
      (π_s.prod (ρ_B.prod ν)) (π_s.prod ν) :=
    (MeasurePreserving.id π_s).prod measurePreserving_snd
  have hbase : MemLp (fun q : (Fin s → α) × (Bool × β) ↦ (p : ℝ)⁻¹ * h q.1 q.2.2) 2
      (π_s.prod (ρ_B.prod ν)) :=
    (hh2.comp_measurePreserving hmp).const_mul _
  have hset : NullMeasurableSet {q : (Fin s → α) × (Bool × β) | q.2.1 = true}
      (π_s.prod (ρ_B.prod ν)) :=
    ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true)).nullMeasurableSet
  have hind : Function.uncurry (htKernel (p : ℝ) h) =
      {q : (Fin s → α) × (Bool × β) | q.2.1 = true}.indicator
        fun q ↦ (p : ℝ)⁻¹ * h q.1 q.2.2 := by
    ext ⟨y, b, w⟩; cases b <;> simp [htKernel_def]
  rw [hind]; exact hbase.indicator hset

private lemma integral_prod_bernoulli_ite (ν : Measure β) [SFinite ν] {γ : Type*}
    [MeasurableSpace γ] (μγ : Measure γ) [SFinite μγ] (p : unitInterval) (c : ℝ)
    (f : γ → β → ℝ) :
    ∫ q : γ × (Bool × β), (if q.2.1 then c * f q.1 q.2.2 else 0)
      ∂(μγ.prod ((bernoulliMeasure true false p).prod ν)) =
    ((p : ℝ) * c) * ∫ u : γ × β, f u.1 u.2 ∂(μγ.prod ν) := by
  let ρ_B := bernoulliMeasure true false p
  let e : γ × (Bool × β) ≃ᵐ Bool × (γ × β) :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl β))).trans
      MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving e (μγ.prod (ρ_B.prod ν)) (ρ_B.prod (μγ.prod ν)) :=
    ((measurePreserving_prodAssoc ρ_B μγ ν).comp
      ((Measure.measurePreserving_swap (μ := μγ) (ν := ρ_B)).prod (MeasurePreserving.id ν))).comp
        (measurePreserving_prodAssoc μγ ρ_B ν).symm
  have he_eq : ∀ (x : γ) (b : Bool) (w : β), e (x, b, w) = (b, x, w) := fun _ _ _ ↦ rfl
  have heq : (fun q : γ × (Bool × β) ↦ if q.2.1 then c * f q.1 q.2.2 else 0) =
      fun q ↦ ((fun b : Bool ↦ if b then c else 0) (e q).1) * f (e q).2.1 (e q).2.2 := by
    ext ⟨x, b, w⟩; cases b <;> simp [he_eq]
  rw [heq, hmp.integral_comp' (g := fun r : Bool × (γ × β) ↦
      (if r.1 then c else 0) * f r.2.1 r.2.2),
    integral_prod_mul (fun b : Bool ↦ if b then c else 0) (fun u : γ × β ↦ f u.1 u.2),
    integral_bernoulliMeasure]
  simp

theorem genKernelMean_htKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0) (h : (Fin s → α) → β → ℝ) :
    genKernelMean μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) =
      genKernelMean μ ν s h := by
  simp_rw [genKernelMean_def, htKernel_def]
  rw [integral_prod_bernoulli_ite ν (Measure.pi fun _ : Fin s ↦ μ) p (p : ℝ)⁻¹ h,
    mul_inv_cancel₀ hp, one_mul]

theorem hoeffdingCondProj_htKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0) (h : (Fin s → α) → β → ℝ) (i : ℕ) :
    hoeffdingCondProj μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) i =
      hoeffdingCondProj μ ν s h i := by
  ext x
  by_cases hi : i ≤ s
  · rw [hoeffdingCondProj_of_le _ _ hi, hoeffdingCondProj_of_le _ _ hi,
      genKernelMean_htKernel μ ν hp h]
    simp_rw [htKernel_def]
    rw [integral_prod_bernoulli_ite ν (Measure.pi fun _ : Fin (s - i) ↦ μ) p (p : ℝ)⁻¹
      (fun y w ↦ h (joinTuple hi x y) w), mul_inv_cancel₀ hp, one_mul]
  · simp [hoeffdingCondProj_of_gt _ _ (not_le.mp hi)]

theorem hoeffdingKernel_htKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0) (h : (Fin s → α) → β → ℝ) (i : ℕ) :
    hoeffdingKernel μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) i =
      hoeffdingKernel μ ν s h i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    ext x
    rcases i with _ | m
    · simp [hoeffdingKernel_zero]
    · simp_rw [hoeffdingKernel_succ]
      rw [hoeffdingCondProj_htKernel μ ν hp h (m + 1)]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun e _ ↦ by
        rw [ih j (Finset.mem_Ico.mp hj).2]

theorem hoeffdingProjVar_htKernel (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SFinite ν]
    {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0) (h : (Fin s → α) → β → ℝ) (j : ℕ) :
    hoeffdingProjVar μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) j =
      hoeffdingProjVar μ ν s h j := by
  rw [hoeffdingProjVar_def, hoeffdingProjVar_def, hoeffdingKernel_htKernel μ ν hp h j]

theorem zetaFullVar_htKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh0 : genKernelMean μ ν s h = 0) :
    zetaFullVar μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) =
      (p : ℝ)⁻¹ * zetaFullVar μ ν s h := by
  have hht_meas : Measurable (fun q : (Fin s → α) × (Bool × β) ↦ htKernel (p : ℝ) h q.1 q.2) :=
    measurable_htKernel (p : ℝ) hh_meas
  have hh_meas' : Measurable (fun u : (Fin s → α) × β ↦ h u.1 u.2) := hh_meas
  have hh_mean0 : ∫ u : (Fin s → α) × β, h u.1 u.2 ∂((Measure.pi fun _ : Fin s ↦ μ).prod ν) =
      0 := (genKernelMean_def μ ν s h).symm.trans hh0
  have hht_mean0 : ∫ q : (Fin s → α) × (Bool × β), htKernel (p : ℝ) h q.1 q.2
      ∂((Measure.pi fun _ : Fin s ↦ μ).prod ((bernoulliMeasure true false p).prod ν)) = 0 :=
    (genKernelMean_def _ _ _ _).symm.trans ((genKernelMean_htKernel μ ν hp h).trans hh0)
  rw [zetaFullVar_def, zetaFullVar_def,
    variance_of_integral_eq_zero hht_meas.aemeasurable hht_mean0,
    variance_of_integral_eq_zero hh_meas'.aemeasurable hh_mean0]
  have hsq : ∀ (y : Fin s → α) (bw : Bool × β),
      (htKernel (p : ℝ) h y bw) ^ 2 = if bw.1 then ((p : ℝ)⁻¹) ^ 2 * (h y bw.2) ^ 2 else 0 :=
    fun y ⟨b, w⟩ ↦ by cases b <;> simp [htKernel_def, mul_pow]
  simp_rw [hsq]
  rw [integral_prod_bernoulli_ite ν (Measure.pi fun _ : Fin s ↦ μ) p (((p : ℝ)⁻¹) ^ 2)
    (fun y w ↦ (h y w) ^ 2)]
  congr 1; field_simp [hp]

theorem hoeffdingTopVar_htKernel (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℕ} {p : unitInterval} (hp : (p : ℝ) ≠ 0)
    {h : (Fin s → α) → β → ℝ} (hh_meas : Measurable (Function.uncurry h))
    (hh_sym : ∀ w, IsSymmetricKernel (fun y ↦ h y w))
    (hh2 : MemLp (Function.uncurry h) 2 ((Measure.pi fun _ : Fin s ↦ μ).prod ν))
    (hh0 : genKernelMean μ ν s h = 0) :
    hoeffdingTopVar μ ((bernoulliMeasure true false p).prod ν) s (htKernel (p : ℝ) h) =
      hoeffdingTopVar μ ν s h + (1 - (p : ℝ)) / (p : ℝ) * zetaFullVar μ ν s h := by
  let ν' := (bernoulliMeasure true false p).prod ν
  have hz_ht := zetaFullVar_eq_sum_hoeffdingProjVar μ ν' s (measurable_htKernel (p : ℝ) hh_meas)
    (isSymmetricKernel_htKernel (p : ℝ) hh_sym) (memLp_htKernel μ ν p hh2)
  have hz_h := zetaFullVar_eq_sum_hoeffdingProjVar μ ν s hh_meas hh_sym hh2
  have hproj : ∀ j, hoeffdingProjVar μ ν' s (htKernel (p : ℝ) h) j = hoeffdingProjVar μ ν s h j :=
    fun j ↦ hoeffdingProjVar_htKernel μ ν hp h j
  simp_rw [hproj] at hz_ht
  change zetaFullVar μ ν' s (htKernel (p : ℝ) h) =
    (∑ j ∈ Finset.Ico 1 s, (s.choose j : ℝ) * hoeffdingProjVar μ ν s h j) +
      hoeffdingTopVar μ ν' s (htKernel (p : ℝ) h) at hz_ht
  dsimp only [ν'] at hz_ht
  have hzf := zetaFullVar_htKernel μ ν hp hh_meas hh0
  have hdiff : (p : ℝ)⁻¹ * zetaFullVar μ ν s h - zetaFullVar μ ν s h =
      (1 - (p : ℝ)) / (p : ℝ) * zetaFullVar μ ν s h := by
    rw [← sub_one_mul, show (p : ℝ)⁻¹ - 1 = (1 - (p : ℝ)) / (p : ℝ) by field_simp [hp]]
  linarith

end

end HorvitzThompson

end Papers.arxiv_2509_12356
