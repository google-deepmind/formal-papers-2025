module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2510_06505.HuberMixture

/-! # Outlier Misclassification Bound

High-probability upper bound on `outlierRetentionRate` of an ideal `coordinateSampleMedian` filter
under the Huber contamination model with separated sub-Gaussian out-of-distribution gradients.

## Source correspondence
- `main.tex`, lines 488–540, 1236–1294: Assumption 4.3,
  Theorem 4.4 (`\label{thm:outlier_misclassification_bound}`), Appendix C.2, Assumption C.1.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory

variable {m d : ℕ} {Ω : Type*} (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
  (μ_out : EuclideanSpace ℝ (Fin d)) (r : ℝ) (O : Finset (Fin m)) (ω : Ω)

/-- Subset of `O` with `L∞` deviation from `μ_out` exceeding `r`. -/
noncomputable def irregularOutlierSet : Finset (Fin m) :=
  O.filter fun i ↦ ∃ j : Fin d, r < |(G_out i ω).ofLp j - μ_out.ofLp j|
/-- Unfolding lemma for `irregularOutlierSet`. -/
lemma irregularOutlierSet_def : irregularOutlierSet G_out μ_out r O ω =
    O.filter fun i ↦ ∃ j : Fin d, r < |(G_out i ω).ofLp j - μ_out.ofLp j| := by rfl
/-- `irregularOutlierSet` is a subset of `O`. -/
theorem irregularOutlierSet_subset : irregularOutlierSet G_out μ_out r O ω ⊆ O :=
  Finset.filter_subset _ O
/-- Number of elements of `O` with `L∞` deviation from `μ_out` exceeding `r`. -/
noncomputable def irregularOutlierCount : ℕ := (irregularOutlierSet G_out μ_out r O ω).card
/-- Unfolding lemma for `irregularOutlierCount`. -/
lemma irregularOutlierCount_def :
    irregularOutlierCount G_out μ_out r O ω = (irregularOutlierSet G_out μ_out r O ω).card := by rfl
/-- `irregularOutlierCount` never exceeds `O.card`. -/
theorem irregularOutlierCount_le : irregularOutlierCount G_out μ_out r O ω ≤ O.card :=
  Finset.card_le_card (irregularOutlierSet_subset G_out μ_out r O ω)
/-- Membership characterization for `irregularOutlierSet`. -/
@[simp, grind =]
lemma mem_irregularOutlierSet {G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {μ_out : EuclideanSpace ℝ (Fin d)} {r : ℝ} {O : Finset (Fin m)} {ω : Ω} {i : Fin m} :
    i ∈ irregularOutlierSet G_out μ_out r O ω ↔
      i ∈ O ∧ ∃ j, r < |(G_out i ω).ofLp j - μ_out.ofLp j| := by simp [irregularOutlierSet_def]

/-- Each vector `G_out i` in a separated sub-Gaussian outlier family is `P`-a.e. measurable. -/
theorem IsSeparatedSubgaussianOutlierFamily.aemeasurable [MeasurableSpace Ω]
    {G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar μ_out : EuclideanSpace ℝ (Fin d)}
    {σ_out Δ : ℝ} {P : Measure Ω}
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P) (i : Fin m) :
    AEMeasurable (G_out i) P :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable <| aemeasurable_pi_iff.mpr fun j ↦ by
    simpa using (hOut.subgaussian i j).aemeasurable.add_const (μ_out.ofLp j)

private lemma measurableSet_irregularVector (μ_out : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ∃ j, r < |v.ofLp j - μ_out.ofLp j|} := by
  rw [Set.ofPred_exists]; exact .iUnion fun j ↦ measurableSet_lt measurable_const <|
    continuous_abs.measurable.comp
      (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _)).sub_const _)
private def boolSetEq (O : Finset (Fin m)) : Set (Fin m → Bool) :=
  {b | Finset.univ.filter (fun i ↦ b i = true) = O}
private noncomputable def irregRatioGt (μ_out : EuclideanSpace ℝ (Fin d)) (r c : ℝ)
    (O : Finset (Fin m)) : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
  {G | c < ((O.filter fun i ↦ ∃ j, r < |(G i).ofLp j - μ_out.ofLp j|).card : ℝ) / (O.card : ℝ)}
private lemma measurableSet_boolSetEq (O : Finset (Fin m)) : MeasurableSet (boolSetEq O) := by
  rw [show boolSetEq O = ⋂ i : Fin m, (fun b : Fin m → Bool ↦ b i) ⁻¹' {decide (i ∈ O)} by
    ext b; simp only [boolSetEq, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun i ↦ by cases b i <;> simp]
  exact .iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton _)
private lemma measurableSet_irregRatioGt (μ_out : EuclideanSpace ℝ (Fin d)) (r c : ℝ)
    (O : Finset (Fin m)) : MeasurableSet (irregRatioGt μ_out r c O) := by
  refine measurableSet_lt measurable_const ?_
  rw [show (fun G : Fin m → EuclideanSpace ℝ (Fin d) ↦ ((O.filter fun i ↦ ∃ j,
      r < |(G i).ofLp j - μ_out.ofLp j|).card : ℝ) / (O.card : ℝ)) = fun G ↦ (∑ i ∈ O, if ∃ j,
        r < |(G i).ofLp j - μ_out.ofLp j| then (1 : ℝ) else 0) / (O.card : ℝ) by
    ext G; rw [Finset.card_filter]; push_cast; rfl]
  exact (Finset.measurable_sum O fun i _ ↦ Measurable.ite ((measurableSet_irregularVector
    μ_out r).preimage (measurable_pi_apply i)) measurable_const measurable_const).div_const _
private lemma irregularDivGtEvent_eq_biUnion (isOutlier : Fin m → Ω → Bool)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (μ_out : EuclideanSpace ℝ (Fin d))
    (p_out r δ : ℝ) :
    {ω | 0 < outlierCount isOutlier ω ∧ p_out + √(Real.log (2 / δ) /
        (2 * (outlierCount isOutlier ω : ℝ))) < (irregularOutlierCount G_out μ_out r
          (outlierSet isOutlier ω) ω : ℝ) / (outlierCount isOutlier ω : ℝ)} =
      ⋃ O ∈ Finset.univ.filter Finset.Nonempty, ((fun ω i ↦ isOutlier i ω) ⁻¹' boolSetEq O ∩
        (fun ω i ↦ G_out i ω) ⁻¹' irregRatioGt μ_out r
          (p_out + √(Real.log (2 / δ) / (2 * (O.card : ℝ)))) O) := by
  ext ω; simp only [boolSetEq, irregRatioGt, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hlt⟩ ↦ ⟨outlierSet isOutlier ω, Finset.card_pos.mp (by rwa [← outlierCount_def]),
    by rw [outlierSet_def], by simpa [irregularOutlierCount_def, irregularOutlierSet_def,
      outlierCount_def] using hlt⟩, fun ⟨O, hO, hAO, hBO⟩ ↦ ?_⟩
  have hOeq : outlierSet isOutlier ω = O := by rw [outlierSet_def]; exact hAO
  exact ⟨by rw [outlierCount_def, hOeq]; exact hO.card_pos,
    by simpa [irregularOutlierCount_def, irregularOutlierSet_def, outlierCount_def, hOeq] using hBO⟩

/-- High-probability event combining Binomial and Hoeffding outlier concentration. -/
def outlierGoodEvent (isOutlier : Fin m → Ω → Bool) (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (μ_out : EuclideanSpace ℝ (Fin d)) (π σ_out Δ ε δ : ℝ) : Set Ω :=
  {ω | (m : ℝ) * (π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (outlierCount isOutlier ω : ℝ)} ∩
    {ω | 0 < outlierCount isOutlier ω → (irregularOutlierCount G_out μ_out (Δ - ε)
      (outlierSet isOutlier ω) ω : ℝ) / (outlierCount isOutlier ω : ℝ) ≤ 2 * (d : ℝ) *
      Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + √(Real.log (2 / δ) /
        (2 * (outlierCount isOutlier ω : ℝ)))}
/-- Unfolding lemma for `outlierGoodEvent`. -/
lemma outlierGoodEvent_def (isOutlier : Fin m → Ω → Bool)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (μ_out : EuclideanSpace ℝ (Fin d))
    (π σ_out Δ ε δ : ℝ) : outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ =
      {ω | (m : ℝ) * (π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (outlierCount isOutlier ω : ℝ)} ∩
      {ω | 0 < outlierCount isOutlier ω → (irregularOutlierCount G_out μ_out (Δ - ε)
        (outlierSet isOutlier ω) ω : ℝ) / (outlierCount isOutlier ω : ℝ) ≤ 2 * (d : ℝ) *
        Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + √(Real.log (2 / δ) /
          (2 * (outlierCount isOutlier ω : ℝ)))} := by rfl
private lemma compl_outlierGoodEvent_eq (isOutlier : Fin m → Ω → Bool)
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (μ_out : EuclideanSpace ℝ (Fin d))
    (π σ_out Δ ε δ : ℝ) : (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ)ᶜ =
      {ω | (outlierCount isOutlier ω : ℝ) < (m : ℝ) *
        (π - √(Real.log (2 / δ) / (2 * (m : ℝ))))} ∪ {ω | 0 < outlierCount isOutlier ω ∧
          2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + √(Real.log (2 / δ) /
            (2 * (outlierCount isOutlier ω : ℝ))) < (irregularOutlierCount G_out μ_out (Δ - ε)
              (outlierSet isOutlier ω) ω : ℝ) / (outlierCount isOutlier ω : ℝ)} := by
  ext ω; simp [outlierGoodEvent_def, Classical.not_imp]
/-- Membership characterization for `outlierGoodEvent`. -/
@[simp, grind =]
lemma mem_outlierGoodEvent {isOutlier : Fin m → Ω → Bool}
    {G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {μ_out : EuclideanSpace ℝ (Fin d)}
    {π σ_out Δ ε δ : ℝ} {ω : Ω} :
    ω ∈ outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ ↔
      (m : ℝ) * (π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ (outlierCount isOutlier ω : ℝ) ∧
        (0 < outlierCount isOutlier ω → (irregularOutlierCount G_out μ_out (Δ - ε)
          (outlierSet isOutlier ω) ω : ℝ) / (outlierCount isOutlier ω : ℝ) ≤ 2 * (d : ℝ) *
          Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + √(Real.log (2 / δ) /
            (2 * (outlierCount isOutlier ω : ℝ)))) := Iff.rfl

/-- `outlierGoodEvent` is measurable when `isOutlier` and `G_out` are measurable. -/
theorem measurableSet_outlierGoodEvent [MeasurableSpace Ω] {isOutlier : Fin m → Ω → Bool}
    {G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (μ_out : EuclideanSpace ℝ (Fin d))
    (π σ_out Δ ε δ : ℝ) (hMeasInd : ∀ i, Measurable (isOutlier i))
    (hMeasOut : ∀ i, Measurable (G_out i)) :
    MeasurableSet (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ) := by
  rw [← MeasurableSet.compl_iff, compl_outlierGoodEvent_eq]
  refine .union (measurableSet_lt ?_ measurable_const) ?_
  · rw [show (fun ω ↦ (outlierCount isOutlier ω : ℝ)) = fun ω ↦ ∑ i : Fin m,
        if isOutlier i ω = true then (1 : ℝ) else 0 by
      ext ω; rw [outlierCount_def, outlierSet_def, Finset.card_filter]; push_cast; rfl]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      (hMeasInd i (measurableSet_singleton true)) measurable_const measurable_const
  · rw [irregularDivGtEvent_eq_biUnion]; exact Finset.measurableSet_biUnion _ fun O _ ↦ .inter
      ((measurable_pi_iff.mpr hMeasInd) (measurableSet_boolSetEq O))
      ((measurable_pi_iff.mpr hMeasOut) (measurableSet_irregRatioGt μ_out (Δ - ε) _ O))

/-- `outlierGoodEvent` is `P`-null-measurable when `isOutlier` is measurable and `G_out` is
`P`-a.e. measurable. -/
theorem nullMeasurableSet_outlierGoodEvent [MeasurableSpace Ω] {isOutlier : Fin m → Ω → Bool}
    {G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (μ_out : EuclideanSpace ℝ (Fin d))
    (π σ_out Δ ε δ : ℝ) {P : Measure Ω} (hMeasInd : ∀ i, Measurable (isOutlier i))
    (hAEMeasOut : ∀ i, AEMeasurable (G_out i) P) :
    NullMeasurableSet (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ) P := by
  let G' : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun i ↦ (hAEMeasOut i).mk (G_out i)
  have hSet := measurableSet_outlierGoodEvent μ_out π σ_out Δ ε δ hMeasInd
    fun i ↦ (hAEMeasOut i).measurable_mk
  have hdiff : ∀ᵐ ω ∂P, (ω ∈ outlierGoodEvent isOutlier G' μ_out π σ_out Δ ε δ) ↔
      (ω ∈ outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hAEMeasOut i).ae_eq_mk] with ω hω
    have hirr : irregularOutlierCount G' μ_out (Δ - ε) (outlierSet isOutlier ω) ω =
        irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω := by
      simp only [irregularOutlierCount_def, irregularOutlierSet_def]
      congr 1; exact Finset.filter_congr fun i _ ↦ by dsimp only [G']; simp [hω i]
    simp only [mem_outlierGoodEvent, hirr]
  exact hSet.nullMeasurableSet.congr hdiff

/-- Numerical inequality `√(2 / π) ≤ 1 / π^2` for `π ∈ (0, 1 / 2]`. -/
theorem sqrt_two_div_le_inv_sq {π : ℝ} (hπ : π ∈ Set.Ioc 0 (1 / 2)) : √(2 / π) ≤ 1 / π ^ 2 := by
  have hcube : 2 * π ^ 3 ≤ 1 := by linarith [pow_le_pow_left₀ hπ.1.le hπ.2 3]
  have hdiv : 2 / π ≤ (1 / π ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ hπ.1 (pow_pos hπ.1 _)]
    exact (by ring : 2 * π ^ (2 * 2) = (2 * π ^ 3) * π).trans_le
      (mul_le_mul_of_nonneg_right hcube hπ.1.le)
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))

private lemma outlier_algebraic_bounds {m : ℕ} {π δ M_in M_out : ℝ} (hπ_pos : 0 < π)
    (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) (hM_in_nn : 0 ≤ M_in)
    (hpart : M_in + M_out = (m : ℝ))
    (hM_out : (m : ℝ) * (π - √(Real.log (2 / δ) / (2 * (m : ℝ)))) ≤ M_out) :
    0 < M_out ∧ √(Real.log (2 / δ) / (2 * M_out)) ≤ √(2 / π) * √(Real.log (2 / δ) / (2 * (m : ℝ))) ∧
      M_in / (2 * M_out) ≤ (1 - π) / (2 * π) + √(Real.log (2 / δ) / (2 * (m : ℝ))) / π ^ 2 := by
  set u := √(Real.log (2 / δ) / (2 * (m : ℝ)))
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    (div_pos (mul_pos two_pos hlog) (sq_pos_of_pos hπ_pos)).trans_le hm
  have hu_le : u ≤ π / 2 := (Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr <| by
    linarith [(div_le_iff₀ (sq_pos_of_pos hπ_pos)).mp hm]).trans_eq (Real.sqrt_sq (by positivity))
  have hpi_u : 0 < π - u := (half_pos hπ_pos).trans_le (by linarith)
  have hM_half : (m : ℝ) * (π / 2) ≤ M_out :=
    (mul_le_mul_of_nonneg_left (by linarith) hm_pos.le).trans hM_out
  have h1 : Real.log (2 / δ) / (2 * M_out) ≤ Real.log (2 / δ) / (2 * ((m : ℝ) * (π / 2))) :=
    div_le_div_of_nonneg_left hlog.le (by positivity) (by linarith)
  have h2 : M_in / (2 * M_out) ≤ ((m : ℝ) * (1 - π + u)) / (2 * ((m : ℝ) * (π - u))) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  have h5 : u / (2 * π * (π - u)) ≤ u / π ^ 2 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sq_pos_of_pos hπ_pos) (by nlinarith)
  refine ⟨(mul_pos hm_pos hpi_u).trans_le hM_out, (Real.sqrt_le_sqrt (h1.trans_eq (by
    field_simp [hπ_pos.ne', hm_pos.ne']))).trans_eq (Real.sqrt_mul (by positivity) _), ?_⟩
  linarith [show ((m : ℝ) * (1 - π + u)) / (2 * ((m : ℝ) * (π - u))) - (1 - π) / (2 * π) =
    u / (2 * π * (π - u)) by field_simp [hm_pos.ne', hπ_pos.ne', hpi_u.ne']; ring]

section PointwiseBounds
variable {isOutlier : Fin m → Ω → Bool} {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
  {g_bar μ_out : EuclideanSpace ℝ (Fin d)} {π σ_out Δ ε δ : ℝ} {ω : Ω} {S_star : Finset (Fin m)}

/-- Median-displacement bound on retained outliers on `referenceEWMAccurateEvent`. -/
theorem card_retained_outliers_le (hIdeal : IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in
      G_out i ω) g_bar (inlierCount isOutlier ω) S_star) (hAcc : ω ∈ referenceEWMAccurateEvent
      isOutlier G_in G_out g_bar ε) (hε : ε ∈ Set.Ioo 0 Δ)
    (hSep : Δ * √(d : ℝ) ≤ ‖μ_out - g_bar‖) :
    ((S_star ∩ outlierSet isOutlier ω).card : ℝ) ≤ (irregularOutlierCount G_out μ_out (Δ - ε)
      (outlierSet isOutlier ω) ω : ℝ) + (inlierCount isOutlier ω : ℝ) / 2 := by
  rw [isIdealEWMFilter_iff] at hIdeal; rcases hIdeal with ⟨hCard, hOpt⟩
  by_cases hMin0 : inlierCount isOutlier ω = 0
  · simp only [Finset.card_eq_zero.mp (hCard.trans hMin0), Finset.empty_inter, Finset.card_empty,
      Nat.cast_zero]; positivity
  have hOpt_S := (hOpt (inlierSet isOutlier ω) (inlierCount_def isOutlier ω).symm).trans_lt
    ((mem_referenceEWMAccurateEvent.mp hAcc) (Finset.card_pos.mp (Nat.pos_of_ne_zero
      (by rwa [← inlierCount_def]))))
  by_contra hgt; push Not at hgt; classical
  let p : Fin m → Prop := fun i ↦ ∀ j : Fin d, |(G_out i ω).ofLp j - μ_out.ofLp j| ≤ Δ - ε
  let R_S := (S_star ∩ outlierSet isOutlier ω).filter p
  have hpart : (R_S.card : ℝ) + (((S_star ∩ outlierSet isOutlier ω).filter fun i ↦ ¬ p i).card :
      ℝ) = ((S_star ∩ outlierSet isOutlier ω).card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S_star ∩ outlierSet isOutlier ω) p
  have hI_le : (((S_star ∩ outlierSet isOutlier ω).filter fun i ↦ ¬ p i).card : ℝ) ≤
      (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) := by
    exact_mod_cast Finset.card_le_card fun i hi ↦ by
      simp only [p, Finset.mem_filter, Finset.mem_inter, not_forall, not_le] at hi
      exact mem_irregularOutlierSet.mpr ⟨hi.1.2, hi.2⟩
  have hR_sub : R_S ⊆ S_star.filter fun i ↦ ∀ j : Fin d, |(wildGradient isOutlier G_in G_out i
      ω).ofLp j - μ_out.ofLp j| ≤ Δ - ε := fun i hi ↦ by
    simp only [R_S, p, Finset.mem_filter, Finset.mem_inter] at hi
    exact Finset.mem_filter.mpr ⟨hi.1.1, fun j ↦ by
      rw [wildGradient_of_mem_outlierSet hi.1.2]; exact hi.2 j⟩
  have hScard : (S_star.card : ℝ) = (inlierCount isOutlier ω : ℝ) := by exact_mod_cast hCard
  have hmed := norm_coordinateSampleMedian_sub_le_of_majority (by linarith [hε.2] : 0 ≤ Δ - ε)
    ((by linarith : (S_star.card : ℝ) / 2 < (R_S.card : ℝ)).trans_le
      (by exact_mod_cast Finset.card_le_card hR_sub))
  have htri : ‖μ_out - g_bar‖ ≤
      ‖coordinateSampleMedian S_star (fun i ↦ wildGradient isOutlier G_in G_out i ω) - μ_out‖ +
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar S_star := by
    rw [ewmDeviation_def, norm_sub_rev (coordinateSampleMedian S_star _) μ_out]
    simpa [sub_add_sub_cancel] using norm_add_le (μ_out - coordinateSampleMedian S_star (fun i ↦
      wildGradient isOutlier G_in G_out i ω)) (coordinateSampleMedian S_star (fun i ↦
      wildGradient isOutlier G_in G_out i ω) - g_bar)
  linarith

/-- Pointwise outlier retention bound on `outlierGoodEvent ∩ referenceEWMAccurateEvent`. -/
theorem outlierRetentionRate_le_of_mem_outlierGoodEvent
    (hIdeal : IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) S_star) (hGood : ω ∈ outlierGoodEvent isOutlier G_out μ_out π
      σ_out Δ ε δ) (hAcc : ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)
    (hπ : π ∈ Set.Ioc 0 (1 / 2)) (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1)
    (hSep : Δ * √(d : ℝ) ≤ ‖μ_out - g_bar‖) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) :
    outlierRetentionRate (outlierSet isOutlier ω) S_star ≤ 2 * (d : ℝ) *
        Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + (2 / π ^ 2) *
        √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π) := by
  rcases mem_outlierGoodEvent.mp hGood with ⟨hM_out, hIrreg⟩
  rcases outlier_algebraic_bounds hπ.1 hδ hm (Nat.cast_nonneg _)
    (by exact_mod_cast inlierCount_add_outlierCount isOutlier ω) hM_out with
    ⟨hM_out_pos, hsqrt_le, hratio_le⟩
  have hY_le := hIrreg (Nat.cast_pos.mp hM_out_pos)
  have hrate : outlierRetentionRate (outlierSet isOutlier ω) S_star ≤
      (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) /
        (outlierCount isOutlier ω : ℝ) + (inlierCount isOutlier ω : ℝ) /
        (2 * (outlierCount isOutlier ω : ℝ)) := by
    rw [outlierRetentionRate_apply, ← outlierCount_def]
    exact (div_le_div_of_nonneg_right (card_retained_outliers_le hIdeal hAcc hε hSep)
      hM_out_pos.le).trans_eq (by ring)
  have hcollapse := mul_le_mul_of_nonneg_right (sqrt_two_div_le_inv_sq hπ)
    (Real.sqrt_nonneg (Real.log (2 / δ) / (2 * (m : ℝ))))
  linarith [show (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) = (1 / π ^ 2) *
    √(Real.log (2 / δ) / (2 * (m : ℝ))) + √(Real.log (2 / δ) / (2 * (m : ℝ))) / π ^ 2 by ring]
end PointwiseBounds

section ProbabilisticBounds
variable [MeasurableSpace Ω] {isOutlier : Fin m → Ω → Bool}
  {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar μ_out : EuclideanSpace ℝ (Fin d)}
  {π σ_out Δ ε δ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Sub-Gaussian `L∞` union bound for the coordinatewise deviation of `G_out i` from `μ_out`. -/
theorem measureReal_irregular_outlier_le (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar
      μ_out σ_out Δ P) (hε : ε ∈ Set.Ioo 0 Δ) (i : Fin m) :
    P.real {ω | ∃ j : Fin d, Δ - ε < |(G_out i ω).ofLp j - μ_out.ofLp j|} ≤
      2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) := by
  have hcoord (j : Fin d) : P.real {ω | Δ - ε < |(G_out i ω).ofLp j - μ_out.ofLp j|} ≤
      2 * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) := by
    have hr : 0 ≤ Δ - ε := by linarith [hε.2]
    have hp : P.real {ω | Δ - ε ≤ (G_out i ω).ofLp j - μ_out.ofLp j} ≤
        Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) := (hOut.subgaussian i j).measure_ge_le hr
    have hn : P.real {ω | Δ - ε ≤ -((G_out i ω).ofLp j - μ_out.ofLp j)} ≤
        Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) := (hOut.subgaussian i j).neg.measure_ge_le hr
    refine (measureReal_mono (s₂ := {ω | Δ - ε ≤ (G_out i ω).ofLp j - μ_out.ofLp j} ∪
      {ω | Δ - ε ≤ -((G_out i ω).ofLp j - μ_out.ofLp j)}) fun _ hω ↦ ?_).trans
      ((measureReal_union_le _ _).trans (by linarith))
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢; exact le_abs.mp hω.le
  rw [Set.ofPred_exists]; exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq (by simp; ring))

private lemma hoeffding_unit_sum_gt_le {S : Finset (Fin m)} (hS : S.Nonempty) {Z : Fin m → Ω → ℝ}
    (hZ_ae : ∀ i, AEMeasurable (Z i) P) (hZ_01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1)
    (hW_indep : iIndepFun (fun i ω ↦ Z i ω - P[Z i]) P) {μ_ub : ℝ} (hEZ : ∀ i, P[Z i] ≤ μ_ub)
    (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | (S.card : ℝ) * (μ_ub + √(Real.log (2 / δ) / (2 * (S.card : ℝ)))) <
      ∑ i ∈ S, Z i ω} ≤ δ / 2 := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set u := √(Real.log (2 / δ) / (2 * (S.card : ℝ)))
  have hsub : {ω | (S.card : ℝ) * (μ_ub + u) < ∑ i ∈ S, Z i ω} ⊆
      {ω | (S.card : ℝ) * u ≤ ∑ i ∈ S, (Z i ω - P[Z i])} := fun ω hω ↦ by
    have hEZs : ∑ i ∈ S, P[Z i] ≤ (S.card : ℝ) * μ_ub :=
      (Finset.sum_le_sum fun i _ ↦ hEZ i).trans_eq (by simp [nsmul_eq_mul])
    change (S.card : ℝ) * (μ_ub + u) < ∑ i ∈ S, Z i ω at hω
    change (S.card : ℝ) * u ≤ ∑ i ∈ S, (Z i ω - P[Z i]); rw [Finset.sum_sub_distrib]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := S)
    (fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (hZ_ae i) (ae_of_all P (hZ_01 i)))
    (ε := (S.card : ℝ) * u) (mul_nonneg hS_pos.le (Real.sqrt_nonneg _))
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ.1]; linarith [hδ.2])
  have hden : ((∑ _i ∈ S, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ) = (S.card : ℝ) *
      (1 / 4 : ℝ) := by rw [Finset.sum_const, NNReal.coe_nsmul, nsmul_eq_mul]; norm_num
  have harg : -((S.card : ℝ) * u) ^ 2 / (2 * ((S.card : ℝ) * (1 / 4 : ℝ))) = -Real.log (2 / δ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog.le (by positivity))]
    field_simp [hS_pos.ne']; norm_num
  exact (measureReal_mono hsub).trans (hhoeff.trans_eq <| by
    rw [hden, harg, Real.exp_neg, Real.exp_log (div_pos two_pos hδ.1), inv_div])

/-- Hoeffding upper-tail bound on the irregular outlier fraction over a fixed nonempty `O`. -/
theorem measureReal_irregularOutlierCount_div_gt_le_of_nonempty
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) {O : Finset (Fin m)} (hO : O.Nonempty) :
    P.real {ω | 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
        √(Real.log (2 / δ) / (2 * (O.card : ℝ))) <
      (irregularOutlierCount G_out μ_out (Δ - ε) O ω : ℝ) / (O.card : ℝ)} ≤ δ / 2 := by
  classical
  set p_out := 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2))
  let U := {v : EuclideanSpace ℝ (Fin d) | ∃ j : Fin d, Δ - ε < |v.ofLp j - μ_out.ofLp j|}
  have hU := measurableSet_irregularVector μ_out (Δ - ε)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ if v ∈ U then 1 else 0
  have hg : Measurable g := Measurable.ite hU measurable_const measurable_const
  let Z : Fin m → Ω → ℝ := fun i ω ↦ g (G_out i ω)
  have hW_indep : iIndepFun (fun i ω ↦ Z i ω - P[Z i]) P := by
    change iIndepFun (fun i ↦ (fun v ↦ g v - P[Z i]) ∘ G_out i) P
    exact hOut.indep.comp (fun i v ↦ g v - P[Z i]) fun _ ↦ hg.sub_const _
  have hEZ (i : Fin m) : P[Z i] ≤ p_out := by
    rw [show Z i = (G_out i ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) by ext ω; simp [Z, g, Set.indicator],
      integral_indicator₀ ((hOut.aemeasurable i).nullMeasurableSet_preimage hU), setIntegral_const,
      smul_eq_mul, mul_one]; exact measureReal_irregular_outlier_le hOut hε i
  rw [show {ω | p_out + √(Real.log (2 / δ) / (2 * (O.card : ℝ))) < (irregularOutlierCount G_out
        μ_out (Δ - ε) O ω : ℝ) / (O.card : ℝ)} = {ω | (O.card : ℝ) * (p_out + √(Real.log (2 / δ) /
        (2 * (O.card : ℝ)))) < ∑ i ∈ O, Z i ω} by
    ext ω; simp only [Set.mem_ofPred_eq, lt_div_iff₀ (Nat.cast_pos.mpr hO.card_pos : (0 : ℝ) < _)]
    rw [show (irregularOutlierCount G_out μ_out (Δ - ε) O ω : ℝ) = ∑ i ∈ O, Z i ω by
      rw [irregularOutlierCount_def, irregularOutlierSet_def, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Z, g, U], mul_comm]]
  exact hoeffding_unit_sum_gt_le hO (fun i ↦ hg.comp_aemeasurable (hOut.aemeasurable i))
    (fun i ω ↦ by change (if G_out i ω ∈ U then (1 : ℝ) else 0) ∈ _; split_ifs <;> norm_num)
    hW_indep hEZ hδ

/-- Unconditional upper-tail bound on the irregular outlier fraction over random `outlierSet`. -/
theorem measureReal_irregularOutlierCount_div_gt_le (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | 0 < outlierCount isOutlier ω ∧ 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 /
          (2 * σ_out ^ 2)) + √(Real.log (2 / δ) / (2 * (outlierCount isOutlier ω : ℝ))) <
        (irregularOutlierCount G_out μ_out (Δ - ε) (outlierSet isOutlier ω) ω : ℝ) /
          (outlierCount isOutlier ω : ℝ)} ≤ δ / 2 := by
  classical
  set p_out := 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2))
  let S_ne : Finset (Finset (Fin m)) := Finset.univ.filter Finset.Nonempty
  rw [irregularDivGtEvent_eq_biUnion]
  have hterm (O : Finset (Fin m)) (hO : O ∈ S_ne) :
      P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolSetEq O ∩ (fun ω i ↦ G_out i ω) ⁻¹'
        irregRatioGt μ_out (Δ - ε) (p_out + √(Real.log (2 / δ) / (2 * (O.card : ℝ)))) O) ≤
      P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolSetEq O) * (δ / 2) := by
    have hmul := hIndep.measure_inter_preimage_eq_mul (boolSetEq O)
      (irregRatioGt μ_out (Δ - ε) (p_out + √(Real.log (2 / δ) / (2 * (O.card : ℝ)))) O)
      (measurableSet_boolSetEq O) (measurableSet_irregRatioGt μ_out (Δ - ε) _ O)
    change (P _).toReal ≤ (P _).toReal * (δ / 2); rw [hmul, ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (measureReal_irregularOutlierCount_div_gt_le_of_nonempty hOut
      hε hδ (Finset.mem_filter.mp hO).2) ENNReal.toReal_nonneg
  have hdisj : Set.PairwiseDisjoint (↑S_ne : Set (Finset (Fin m)))
      (fun O ↦ (fun ω i ↦ isOutlier i ω) ⁻¹' boolSetEq O) := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne ((h1 : Finset.univ.filter _ = _).symm.trans h2)
  have hsum_prob : ∑ O ∈ S_ne, P.real ((fun ω i ↦ isOutlier i ω) ⁻¹' boolSetEq O) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj fun O _ ↦
      (measurable_pi_iff.mpr hHuber.measurable_apply) (measurableSet_boolSetEq O)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact (measureReal_biUnion_finset_le S_ne _).trans
    (((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans (by nlinarith [hδ.1]))

/-- Binomial Hoeffding lower-tail bound on `outlierCount`. -/
theorem measureReal_outlierCount_lt_le (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hδ : δ ∈ Set.Ioo 0 1) : P.real {ω | (outlierCount isOutlier ω : ℝ) < (m : ℝ) *
      (π - √(Real.log (2 / δ) / (2 * (m : ℝ))))} ≤ δ / 2 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [outlierCount_def, outlierSet_def]; linarith [hδ.1]
  let Y : Fin m → Ω → ℝ := fun i ω ↦ if isOutlier i ω then 0 else 1
  have hW_indep : iIndepFun (fun i ω ↦ Y i ω - P[Y i]) P := by
    change iIndepFun (fun i ↦ (fun b ↦ (if b then (0 : ℝ) else 1) - P[Y i]) ∘ isOutlier i) P
    exact hHuber.indep.comp _ fun _ ↦ measurable_from_top
  have hEY (i : Fin m) : P[Y i] ≤ 1 - π := by
    have hm_f : MeasurableSet {ω | isOutlier i ω = false} :=
      hHuber.measurable_apply i (measurableSet_singleton false)
    rw [show Y i = ({ω | isOutlier i ω = false}).indicator (fun _ ↦ (1 : ℝ)) by
        ext ω; cases hb : isOutlier i ω <;> simp [Y, hb, Set.indicator],
      integral_indicator hm_f, setIntegral_const, smul_eq_mul, mul_one, hHuber.prob_false i]
  have hsub : {ω | (outlierCount isOutlier ω : ℝ) <
        (m : ℝ) * (π - √(Real.log (2 / δ) / (2 * (m : ℝ))))} ⊆
      {ω | ((Finset.univ : Finset (Fin m)).card : ℝ) * ((1 - π) + √(Real.log (2 / δ) /
        (2 * ((Finset.univ : Finset (Fin m)).card : ℝ)))) < ∑ i : Fin m, Y i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Finset.card_univ, Fintype.card_fin] at hω ⊢
    have hsum_Y : ∑ i : Fin m, Y i ω = (inlierCount isOutlier ω : ℝ) := by
      rw [inlierCount_def, inlierSet_def, Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by cases hb : isOutlier i ω <;> simp [Y, hb]
    have hpart : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
      exact_mod_cast inlierCount_add_outlierCount isOutlier ω
    linarith
  exact (measureReal_mono hsub).trans (hoeffding_unit_sum_gt_le
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩)
    (fun i ↦ (Measurable.ite (hHuber.measurable_apply i (measurableSet_singleton true))
      measurable_const measurable_const).aemeasurable)
    (fun i ω ↦ by change (if isOutlier i ω then (0 : ℝ) else 1) ∈ _; split_ifs <;> norm_num)
    hW_indep hEY hδ)

/-- Complement probability bound `P.real outlierGoodEventᶜ ≤ δ`. -/
theorem measureReal_compl_outlierGoodEvent_le (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) :
    P.real (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ)ᶜ ≤ δ := by
  rw [compl_outlierGoodEvent_eq]; exact (measureReal_union_le _ _).trans (by
    linarith [measureReal_outlierCount_lt_le hHuber hδ,
      measureReal_irregularOutlierCount_div_gt_le hHuber hOut hIndep hε hδ])

/-- Lower probability bound `1 - δ ≤ P.real outlierGoodEvent`. -/
theorem measureReal_outlierGoodEvent_ge (hHuber : IsHuberIndicatorFamily isOutlier π P)
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ P.real (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ) := by
  have hcompl := measureReal_compl_outlierGoodEvent_le hHuber hOut hIndep hε hδ
  rw [measureReal_compl₀ (nullMeasurableSet_outlierGoodEvent μ_out π σ_out Δ ε δ
    hHuber.measurable_apply hOut.aemeasurable), probReal_univ] at hcompl; linarith

/-- Event-level tail bound on `outlierRetentionRate` on `referenceEWMAccurateEvent`. -/
theorem measureReal_outlierRetentionRate_gt_inter_accurate_le
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π ∈ Set.Ioc 0 (1 / 2))
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1) (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ))
    (S_star : Ω → Finset (Fin m)) (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier
      G_in G_out i ω) g_bar (inlierCount isOutlier ω) (S_star ω)) :
    P.real ({ω | 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
          (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π) <
          outlierRetentionRate (outlierSet isOutlier ω) (S_star ω)} ∩
        referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε) ≤ δ := by
  have hsub : {ω | 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
        (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π) <
        outlierRetentionRate (outlierSet isOutlier ω) (S_star ω)} ∩
      referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε ⊆
      (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ)ᶜ := fun ω ⟨hgt, hacc⟩ hgood ↦
    (not_le_of_gt hgt) (outlierRetentionRate_le_of_mem_outlierGoodEvent (hIdeal ω) hgood hacc hπ
      hε hδ hOut.separated hm)
  exact (measureReal_mono hsub).trans
    (measureReal_compl_outlierGoodEvent_le hHuber hOut hIndep hε hδ)

/-- High-probability outlier misclassification bound for any ideal `coordinateSampleMedian` filter
under a Huber indicator family, independent separated sub-Gaussian outliers, and `ε`-accurate
reference median on `inlierSet`. -/
theorem outlier_misclassification_bound
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π ∈ Set.Ioc 0 (1 / 2))
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1)
    (hAcc : ∀ᵐ ω ∂P, ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)
    (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) (S_star : Ω → Finset (Fin m))
    (hIdeal : ∀ ω, IsIdealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
      (inlierCount isOutlier ω) (S_star ω)) :
    1 - δ ≤ P.real {ω | outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤ 2 * (d : ℝ) *
        Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + (2 / π ^ 2) *
        √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} := by
  let A := referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε
  let T := {ω | outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤ 2 * (d : ℝ) *
      Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) + (2 / π ^ 2) *
      √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)}
  have hcov : outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ ⊆ T ∪ Aᶜ := fun ω hgood ↦ by
    by_cases hacc : ω ∈ A
    · exact Or.inl (outlierRetentionRate_le_of_mem_outlierGoodEvent (hIdeal ω) hgood hacc hπ hε hδ
        hOut.separated hm)
    · exact Or.inr hacc
  have hP_Ac : P.real Aᶜ = 0 := by rw [Measure.real, show P Aᶜ = 0 from ae_iff.mp hAcc]; simp
  have hmono : P.real (outlierGoodEvent isOutlier G_out μ_out π σ_out Δ ε δ) ≤
      P.real T + P.real Aᶜ := (measureReal_mono hcov).trans (measureReal_union_le T Aᶜ)
  linarith [measureReal_outlierGoodEvent_ge hHuber hOut hIndep hε hδ]

/-- Specialization of `outlier_misclassification_bound` to `idealEWMFilter`. -/
theorem outlier_misclassification_bound_idealEWMFilter
    (hHuber : IsHuberIndicatorFamily isOutlier π P) (hπ : π ∈ Set.Ioc 0 (1 / 2))
    (hOut : IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out σ_out Δ P)
    (hIndep : IndepFun (fun ω (i : Fin m) ↦ isOutlier i ω) (fun ω (i : Fin m) ↦ G_out i ω) P)
    (hε : ε ∈ Set.Ioo 0 Δ) (hδ : δ ∈ Set.Ioo 0 1)
    (hAcc : ∀ᵐ ω ∂P, ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε)
    (hm : 2 * Real.log (2 / δ) / π ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ P.real {ω | outlierRetentionRate (outlierSet isOutlier ω)
        (idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
          (inlierCount isOutlier ω)) ≤ 2 * (d : ℝ) * Real.exp (-(Δ - ε) ^ 2 / (2 * σ_out ^ 2)) +
        (2 / π ^ 2) * √(Real.log (2 / δ) / (2 * (m : ℝ))) + (1 - π) / (2 * π)} :=
  outlier_misclassification_bound hHuber hπ hOut hIndep hε hδ hAcc hm _
    (fun ω ↦ isIdealEWMFilter_idealEWMFilter _ g_bar (inlierCount_le isOutlier ω))
end ProbabilisticBounds

end Papers.arxiv_2510_06505
