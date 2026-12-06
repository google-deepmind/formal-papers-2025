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

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2509_12356.CompleteJackknife
public import Papers.arxiv_2509_12356.TDNNDefs
public import Papers.arxiv_2509_12356.TDNNHajekDominance
public import Papers.arxiv_2509_12356.TDNNProjectionAndLr

import Papers.arxiv_2509_12356.HoeffdingDecomp

/-!
# Jackknife Variance Consistency and Studentized Inference for the TDNN Estimator

Application of the complete-case generalized $U$-statistic jackknife variance consistency theorem
(Theorem 3.1) and scale-ratio Slutsky transfer to the two-scale distributional nearest-neighbor
(TDNN) regression estimator (`Parts/Main_TDNN.tex`, lines 195--229) under standard Lean axioms.

## Main declarations

- `tdnnEst_variance_pos_and_scale`: eventual positivity and $O(s_2(n)/n)$ variance scaling of
  the TDNN estimator (`Parts/Main_TDNN.tex`, line 209).
- `tdnnJkdVarEst_ratio_consistency`, `tdnnJkVarEst_ratio_consistency`: delete-$d_n$ and
  delete-$1$ jackknife variance ratio consistency for the TDNN estimator (Theorem 4.2).
- `tdnnJkd_studentized_tendstoInDistribution`, `tdnnJk_studentized_tendstoInDistribution`:
  feasible studentized asymptotic normality from TDNN asymptotic normality on the $\sigma_n(x)$
  scale (Theorem 4.3).

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_TDNN.tex`, lines 195--229) under standard Lean axioms:

- `Parts/Main_TDNN.tex` (209): `tdnnEst_variance_pos_and_scale`.
- Theorem 4.2: `tdnnJkdVarEst_ratio_consistency`,
  `tdnnJkVarEst_ratio_consistency`.
- Theorem 4.3: `tdnnJkd_studentized_tendstoInDistribution`,
  `tdnnJk_studentized_tendstoInDistribution`.

## Formalization notes

- `IsResponseMomentCondition` corresponds to Assumption 8 (`Parts/Main_TDNN.tex:181-188`) and
  `hCLT` in Theorem 4.3 corresponds to the explicit CLT hypothesis in `Parts/Main_TDNN.tex:215-229`
  (see Remark 4, `Parts/Main_TDNN.tex:93-97`) of the `2026-06-11` revision.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Internal Helpers -/

section Helpers

private lemma two_le_s₂_of_isKernelOrderRatio {s₁ s₂ : ℕ → ℕ}
    (hK : IsKernelOrderRatio s₁ s₂) (n : ℕ) : 2 ≤ s₂ n := by
  have := hK.pos_s₁ n
  have := hK.lt_s₁₂ n
  omega

private lemma eventually_s₂_add_one_le {s₂ : ℕ → ℕ}
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, s₂ n + 1 ≤ n := by
  filter_upwards [eventually_ge_atTop 2,
    (Metric.tendsto_nhds.mp hs₂_o) (1 / 2) (by norm_num)] with n hn2 hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2s : 2 * s₂ n ≤ n := by
    exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 2 * (s₂ n : ℝ) ≤ n)
  omega

private lemma completeJkdVarEst_nonneg {α β : Type*} (s d n : ℕ)
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) :
    0 ≤ completeJkdVarEst s d n h Z W := by
  rw [completeJkdVarEst_def, jkdVarEst_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma aemeasurable_tdnnEst {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    {s₁ s₂ n : ℕ} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin k) × ℝ}
    (hZ : IsCompleteGenUStatDesign P P_XY (Measure.dirac ()) s₂ n Z (fun _ _ ↦ ()))
    (x : EuclideanSpace ℝ (Fin k)) :
    AEMeasurable (fun ω ↦ tdnnEst (k := k) s₁ s₂ n x (fun i ↦ Z i ω)) P := by
  have hsingle (s : ℕ) :
      AEMeasurable (fun ω ↦ dnnEst (k := k) s n x (fun i ↦ Z i ω)) P := by
    simp_rw [dnnEst_def, completeGenUStat_def]
    refine (Finset.aemeasurable_fun_sum Finset.univ fun e _ ↦ ?_).const_mul _
    exact (measurable_dnnKernel x).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hZ.hasLaw_Z (e j)).aemeasurable)
  simp_rw [tdnnEst_def]
  exact ((hsingle s₁).const_mul _).add ((hsingle s₂).const_mul _)

private lemma aemeasurable_completeJkdVarEst_tdnn {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    {s₁ s₂ d n : ℕ} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin k) × ℝ}
    (hZ : IsCompleteGenUStatDesign P P_XY (Measure.dirac ()) s₂ n Z (fun _ _ ↦ ()))
    (x : EuclideanSpace ℝ (Fin k)) :
    AEMeasurable (fun ω ↦
      completeJkdVarEst s₂ d n (tdnnKernel (k := k) s₁ s₂ x)
        (fun i ↦ Z i ω) (fun _ ↦ ())) P := by
  have hk_aem (e : Fin s₂ ↪o Fin n) :
      AEMeasurable (fun ω ↦ tdnnKernel (k := k) s₁ s₂ x ((fun i ↦ Z i ω) ∘ e) ()) P :=
    (measurable_tdnnKernel (k := k) s₁ s₂ x).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hZ.hasLaw_Z (e j)).aemeasurable)
  have hu_aem : AEMeasurable (fun ω ↦
      genUStat s₂ n (tdnnKernel (k := k) s₁ s₂ x) (fun i ↦ Z i ω) (fun _ ↦ ()) (fun _ ↦ true))
      P := by
    simp_rw [genUStat_def]
    split_ifs with h0
    · exact aemeasurable_const
    · refine (Finset.aemeasurable_fun_sum Finset.univ fun e _ ↦ ?_).const_mul _
      simpa only [↓reduceIte] using hk_aem e
  have hdel_aem (ℓ : Fin d ↪o Fin n) : AEMeasurable (fun ω ↦
      genUStatDel s₂ d n (tdnnKernel (k := k) s₁ s₂ x)
        (fun i ↦ Z i ω) (fun _ ↦ ()) (fun _ ↦ true) ℓ) P := by
    simp_rw [genUStatDel_def]
    split_ifs with h0
    · exact aemeasurable_const
    · refine (Finset.aemeasurable_fun_sum (avoidingTuples s₂ d n ℓ) fun e _ ↦ ?_).const_mul _
      simpa only [↓reduceIte] using hk_aem e
  simp_rw [completeJkdVarEst_def, jkdVarEst_def, genUStatDeleteDiff_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun ℓ _ ↦
    (hu_aem.sub (hdel_aem ℓ)).pow_const 2).const_mul _

private lemma tendstoInDistribution_of_eventually_eq {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ∀ n, Ω n → ℝ} {W : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop W P P')
    (hY : ∀ n, AEMeasurable (Y n) (P n))
    (hXY : ∀ᶠ n in atTop, ∀ ω, X n ω = Y n ω) :
    TendstoInDistribution Y atTop W P P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hX hY fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' (hXY.mono fun n hn ↦ ?_)
  dsimp only
  have hempty : {ω : Ω n | ε ≤ dist (Y n ω) (X n ω)} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, hn ω, dist_self]
    exact hε
  rw [hempty, measureReal_empty]

end Helpers

/-! ### 2. Variance Positivity and $O(s_2(n)/n)$ Scaling -/

section VarianceScale

/-- Eventual positivity and $O(s_2(n)/n)$ upper scaling of the TDNN estimator variance
$\sigma_n^2(x) = \mathrm{Var}[\hat{\mu}_{\mathfrak{S}}(x; D_{[n]})]$ (`Parts/Main_TDNN.tex`,
line 209). -/
theorem tdnnEst_variance_pos_and_scale {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    (P : ∀ n, Measure (Ω n)) (s₁ s₂ : ℕ → ℕ)
    (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin k) × ℝ)
    (x : EuclideanSpace ℝ (Fin k))
    (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq)
    (hK : IsKernelOrderRatio s₁ s₂)
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop,
      IsCompleteGenUStatDesign (P n) P_XY (Measure.dirac ()) (s₂ n) n (Z n) (fun _ _ ↦ ())) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      0 < Var[fun ω ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω); P n] ∧
      Var[fun ω ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω); P n] ≤
        C * ((s₂ n : ℝ) / (n : ℝ)) := by
  have hs2 : ∀ᶠ n in atTop, 2 ≤ s₂ n :=
    Eventually.of_forall (two_le_s₂_of_isKernelOrderRatio hK)
  have hH := tdnn_hajek_dominance hM hD hK x hs₂_o
  have ⟨_, _, hζ₁_pos, hrem_tend⟩ := (isAsymptoticHajekDominance_iff _ _ _ _).mp hH
  have hsn := hH.eventually_le_sampleSize
  have hb := eventually_variance_completeGenUStat_bounds P (fun _ ↦ P_XY)
    (fun _ ↦ Measure.dirac ()) s₂ Z (fun _ _ _ ↦ ())
    (fun n ↦ tdnnKernel (k := k) (s₁ n) (s₂ n) x) hZ hs2 hsn
    (Eventually.of_forall fun n ↦
      (measurable_tdnnKernel (k := k) (s₁ n) (s₂ n) x).comp measurable_fst)
    (Eventually.of_forall fun n w ↦ isSymmetricKernel_iff.mpr fun e y ↦
      congrFun (isSymmetricKernel_iff.mp (isSymmetricKernel_tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        e y) w)
    (Eventually.of_forall fun n ↦ memLp_tdnnKernel hM x (s₁ n) (s₂ n))
    hζ₁_pos
  obtain ⟨c₁, C₁, _, hC₁_pos, hζ₁_bds⟩ := hoeffdingProjVar_one_tdnnKernel_bounds hM hD hK x
  refine ⟨2 * C₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hs2, hsn, hb, hζ₁_pos,
    (Metric.tendsto_nhds.mp hrem_tend) 1 zero_lt_one] with n hn1 hs2n hsn_n hbn hζ1n hrem_lt
  have hvar_eq :
      Var[fun ω ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω); P n] =
      Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        (fun i ↦ Z n i ω) (fun _ ↦ ()); P n] := by
    congr 1; funext ω
    exact tdnnEst_eq_completeGenUStat (hK.lt_s₁₂ n).le hsn_n x (fun i ↦ Z n i ω)
  rw [hvar_eq]
  refine ⟨hbn.1, ?_⟩
  have hrem_le : ((s₂ n : ℝ) / (n : ℝ)) *
      (zetaFullVar P_XY (Measure.dirac ()) (s₂ n) (tdnnKernel (k := k) (s₁ n) (s₂ n) x) /
        ((s₂ n : ℝ) *
          hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) - 1) ≤ 1 := by
    rw [Real.dist_eq, sub_zero] at hrem_lt
    exact (le_abs_self _).trans hrem_lt.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hs_pos : (0 : ℝ) < s₂ n := Nat.cast_pos.mpr (by omega)
  have hratio_le : (n : ℝ) / (s₂ n : ℝ) ^ 2 *
      (Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        (fun i ↦ Z n i ω) (fun _ ↦ ()); P n] /
        hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1) ≤ 2 := by
    linarith [hbn.2.2]
  have hvar_le_2 :
      Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        (fun i ↦ Z n i ω) (fun _ ↦ ()); P n] ≤
      2 * ((s₂ n : ℝ) ^ 2 / (n : ℝ)) *
        hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 := by
    have hmul := mul_le_mul_of_nonneg_left hratio_le
      (mul_nonneg (div_nonneg (sq_nonneg (s₂ n : ℝ)) (Nat.cast_nonneg n)) hζ1n.le)
    refine le_trans ?_ (hmul.trans_eq (by ring))
    have heq_lhs : ((s₂ n : ℝ) ^ 2 / (n : ℝ)) *
        hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
          (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 *
        ((n : ℝ) / (s₂ n : ℝ) ^ 2 *
          (Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
            (fun i ↦ Z n i ω) (fun _ ↦ ()); P n] /
            hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
              (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1)) =
        Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()); P n] := by
      field_simp [hn_pos.ne', hs_pos.ne', hζ1n.ne']
    exact le_of_eq heq_lhs.symm
  calc Var[fun ω ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        (fun i ↦ Z n i ω) (fun _ ↦ ()); P n]
      ≤ 2 * ((s₂ n : ℝ) ^ 2 / (n : ℝ)) *
          hoeffdingProjVar P_XY (Measure.dirac ()) (s₂ n)
            (tdnnKernel (k := k) (s₁ n) (s₂ n) x) 1 := hvar_le_2
    _ ≤ 2 * ((s₂ n : ℝ) ^ 2 / (n : ℝ)) * (C₁ / (s₂ n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hζ₁_bds n).2 (by positivity)
    _ = (2 * C₁) * ((s₂ n : ℝ) / (n : ℝ)) := by
          field_simp [hn_pos.ne', hs_pos.ne']

end VarianceScale

/-! ### 3. Jackknife Variance Consistency (`thm:JK_Consistency_TDNN`) -/

section JackknifeConsistency

/-- Delete-$d_n$ jackknife variance ratio consistency for the TDNN regression estimator
(`thm:JK_Consistency_TDNN`):
$\hat{\sigma}_{JKD}^2(x, D_{[n]}; d_n) / \sigma_n^2(x) \xrightarrow{\mathbb{P}} 1$. -/
theorem tdnnJkdVarEst_ratio_consistency {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    (P : ∀ n, Measure (Ω n)) (s₁ s₂ d : ℕ → ℕ)
    (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin k) × ℝ)
    (x : EuclideanSpace ℝ (Fin k))
    (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq)
    (hR : IsResponseMomentCondition φ P_XY)
    (hK : IsKernelOrderRatio s₁ s₂)
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hs₂d : ∀ᶠ n in atTop, s₂ n + d n ≤ n)
    (hs₂d_o : Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop,
      IsCompleteGenUStatDesign (P n) P_XY (Measure.dirac ()) (s₂ n) n (Z n) (fun _ _ ↦ ())) :
    TendstoInProbAtTop P (fun n ω ↦
      completeJkdVarEst (s₂ n) (d n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()) /
        Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]) 1 := by
  have hs2 : ∀ᶠ n in atTop, 2 ≤ s₂ n :=
    Eventually.of_forall (two_le_s₂_of_isKernelOrderRatio hK)
  have hH := tdnn_hajek_dominance hM hD hK x hs₂_o
  have hLr := tdnn_row_Lr hM hD hR hK x hs₂_o
  have hcons := completeJkdVarEst_ratio_consistency P (fun _ ↦ P_XY)
    (fun _ ↦ Measure.dirac ()) s₂ d Z (fun _ _ _ ↦ ())
    (fun n ↦ tdnnKernel (k := k) (s₁ n) (s₂ n) x) hZ hs2 hd1 hs₂d hs₂d_o
    (Eventually.of_forall fun n ↦
      (measurable_tdnnKernel (k := k) (s₁ n) (s₂ n) x).comp measurable_fst)
    (Eventually.of_forall fun n w ↦ isSymmetricKernel_iff.mpr fun e y ↦
      congrFun (isSymmetricKernel_iff.mp (isSymmetricKernel_tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        e y) w)
    (Eventually.of_forall fun n ↦ memLp_tdnnKernel hM x (s₁ n) (s₂ n))
    hH hLr
  refine hcons.congr ?_
  filter_upwards [hH.eventually_le_sampleSize] with n hsn ω
  have hvar_eq :
      Var[fun ω' ↦ completeGenUStat (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
        (fun i ↦ Z n i ω') (fun _ ↦ ()); P n] =
      Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n] := by
    congr 1; funext ω'
    exact (tdnnEst_eq_completeGenUStat (hK.lt_s₁₂ n).le hsn x (fun i ↦ Z n i ω')).symm
  rw [hvar_eq]

/-- Ordinary ($d = 1$) jackknife variance ratio consistency for the TDNN regression estimator
(`thm:JK_Consistency_TDNN`):
$\hat{\sigma}_{JK}^2(x, D_{[n]}) / \sigma_n^2(x) \xrightarrow{\mathbb{P}} 1$. -/
theorem tdnnJkVarEst_ratio_consistency {k : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
    (P : ∀ n, Measure (Ω n)) (s₁ s₂ : ℕ → ℕ)
    (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin k) × ℝ)
    (x : EuclideanSpace ℝ (Fin k))
    (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq)
    (hR : IsResponseMomentCondition φ P_XY)
    (hK : IsKernelOrderRatio s₁ s₂)
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop,
      IsCompleteGenUStatDesign (P n) P_XY (Measure.dirac ()) (s₂ n) n (Z n) (fun _ _ ↦ ())) :
    TendstoInProbAtTop P (fun n ω ↦
      jkVarEst (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()) (fun _ ↦ true) /
        Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]) 1 := by
  refine (tdnnJkdVarEst_ratio_consistency P s₁ s₂ (fun _ ↦ 1) Z x hM hD hR hK hs₂_o
    (Eventually.of_forall fun _ ↦ le_rfl) (eventually_s₂_add_one_le hs₂_o)
    (hs₂_o.congr fun n ↦ by simp) hZ).congr ?_
  filter_upwards with n ω
  rw [completeJkdVarEst_def, jkdVarEst_one_eq_jkVarEst]

end JackknifeConsistency

/-! ### 4. Studentized Pointwise Inference (`thm:Inference_TDNN`) -/

section StudentizedInference

/-- Studentized asymptotic normality for the TDNN regression estimator with delete-$d_n$
jackknife standard error (`thm:Inference_TDNN`). -/
theorem tdnnJkd_studentized_tendstoInDistribution {k : ℕ} {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)} (s₁ s₂ d : ℕ → ℕ)
    (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin k) × ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (W : Ω' → ℝ)
    (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq)
    (hR : IsResponseMomentCondition φ P_XY)
    (hK : IsKernelOrderRatio s₁ s₂)
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hs₂d : ∀ᶠ n in atTop, s₂ n + d n ≤ n)
    (hs₂d_o : Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hZ : ∀ n,
      IsCompleteGenUStatDesign (P n) P_XY (Measure.dirac ()) (s₂ n) n (Z n) (fun _ _ ↦ ()))
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hCLT : TendstoInDistribution
      (fun n ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]))
      atTop W P P') :
    TendstoInDistribution
      (fun n ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (completeJkdVarEst (s₂ n) (d n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ())))
      atTop W P P' := by
  let v : ℕ → ℝ := fun n ↦
    Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]
  let s : ∀ n, Ω n → ℝ := fun n ω ↦
    Real.sqrt (completeJkdVarEst (s₂ n) (d n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
      (fun i ↦ Z n i ω) (fun _ ↦ ()) / v n)
  have hRatio := tdnnJkdVarEst_ratio_consistency P s₁ s₂ d Z x hM hD hR hK hs₂_o hd1 hs₂d
    hs₂d_o (Eventually.of_forall hZ)
  have hSqrt : TendstoInProbAtTop P s 1 := Real.sqrt_one ▸ hRatio.sqrt zero_le_one
  have hs_aem : ∀ n, AEMeasurable (s n) (P n) := fun n ↦
    ((aemeasurable_completeJkdVarEst_tdnn (hZ n) x).div_const (v n)).sqrt
  have hW1 : HasLaw W (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P' := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rwa [hv]
  have hDiv := ProbabilityTheory.tendstoInDistribution_div_gaussianReal_std zero_lt_one hCLT
    hW1 hW hs_aem ((tendstoInProbAtTop_iff P s 1).mp hSqrt)
  have hY_aem : ∀ n, AEMeasurable
      (fun ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (completeJkdVarEst (s₂ n) (d n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()))) (P n) := fun n ↦
    ((aemeasurable_tdnnEst (hZ n) x).sub aemeasurable_const).div
      (aemeasurable_completeJkdVarEst_tdnn (hZ n) x).sqrt
  obtain ⟨_, _, hvar_pos⟩ := tdnnEst_variance_pos_and_scale P s₁ s₂ Z x hM hD hK hs₂_o
    (Eventually.of_forall hZ)
  refine tendstoInDistribution_of_eventually_eq hDiv hY_aem ?_
  filter_upwards [hvar_pos] with n hvn ω
  have hsqv_ne : Real.sqrt (v n) ≠ 0 := (Real.sqrt_pos.mpr hvn.1).ne'
  dsimp only [s]
  rw [Real.sqrt_div (completeJkdVarEst_nonneg _ _ _ _ _ _), div_div_div_cancel_right₀ hsqv_ne]

/-- Studentized asymptotic normality for the TDNN regression estimator with ordinary ($d = 1$)
jackknife standard error (`thm:Inference_TDNN`). -/
theorem tdnnJk_studentized_tendstoInDistribution {k : ℕ} {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {φ : Measure (EuclideanSpace ℝ (Fin k))}
    {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
    {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)} (s₁ s₂ : ℕ → ℕ)
    (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin k) × ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (W : Ω' → ℝ)
    (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq)
    (hR : IsResponseMomentCondition φ P_XY)
    (hK : IsKernelOrderRatio s₁ s₂)
    (hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hZ : ∀ n,
      IsCompleteGenUStatDesign (P n) P_XY (Measure.dirac ()) (s₂ n) n (Z n) (fun _ _ ↦ ()))
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hCLT : TendstoInDistribution
      (fun n ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (Var[fun ω' ↦ tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]))
      atTop W P P') :
    TendstoInDistribution
      (fun n ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (jkVarEst (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()) (fun _ ↦ true)))
      atTop W P P' := by
  have hJkd := tdnnJkd_studentized_tendstoInDistribution s₁ s₂ (fun _ ↦ 1) Z x W hM hD hR hK
    hs₂_o (Eventually.of_forall fun _ ↦ le_rfl) (eventually_s₂_add_one_le hs₂_o)
    (hs₂_o.congr fun n ↦ by simp) hZ hW hCLT
  have hY_aem : ∀ n, AEMeasurable
      (fun ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (jkVarEst (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()) (fun _ ↦ true))) (P n) := fun n ↦ by
    have heq : (fun ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
        Real.sqrt (jkVarEst (s₂ n) n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
          (fun i ↦ Z n i ω) (fun _ ↦ ()) (fun _ ↦ true))) =
        fun ω ↦ (tdnnEst (k := k) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω) - μ x) /
          Real.sqrt (completeJkdVarEst (s₂ n) 1 n (tdnnKernel (k := k) (s₁ n) (s₂ n) x)
            (fun i ↦ Z n i ω) (fun _ ↦ ())) := by
      ext ω; rw [completeJkdVarEst_def, jkdVarEst_one_eq_jkVarEst]
    rw [heq]
    exact ((aemeasurable_tdnnEst (hZ n) x).sub aemeasurable_const).div
      (aemeasurable_completeJkdVarEst_tdnn (hZ n) x).sqrt
  refine tendstoInDistribution_of_eventually_eq hJkd hY_aem ?_
  filter_upwards with n ω
  rw [completeJkdVarEst_def, jkdVarEst_one_eq_jkVarEst]

end StudentizedInference

end Papers.arxiv_2509_12356
