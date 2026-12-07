module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.Defs
public import TauCeti.Probability.Exchangeability.Basic

import PaperLib.Statistics.Resampling.PermutationTest

/-!
# Marginal, Model-Free Functional, Risk-Minimizer, and Conformal Predictive Inferential Models

Possibility-theoretic and finite-sample calibration properties for nuisance-parameter elimination,
model-free functional inference, empirical risk minimization, and conformal prediction
(`imreview.tex`, `arXiv:2507.09007v2`):
- **Extension-based marginal IMs** (Section 5, Eq. (12), `imreview.tex:708-719`):
  `isPossibilityContour_extensionMarginalContour`, `image_imStrongCut_eq_extensionMarginal`,
  `stronglyValid_extensionMarginalContour`.
- **Profile-based marginal IMs** (Section 5, Eq. (13) and Trick 2,
  `imreview.tex:722-731`, `758-774`):
  `relativeProfileLikelihood_mem_Icc`, `isPossibilityContour_profileMarginalContour`,
  `profileMarginalContour_eq_of_pivot`, `stronglyValid_profileMarginalContour`,
  `stronglyValid_oracleProfileContourFull`, `stronglyValid_oracleProfileContourSplit`.
- **Model-free functional & risk-minimizer IMs** (Section 6.1–6.2, Eq. (14),
  `imreview.tex:797-831`):
  `negResidualSumOfSquares`, `stronglyValid_functionalIMContour`, `squaredErrorLoss`, `zeroOneLoss`,
  `checkLoss`, `populationRisk_checkLoss_min_at_quantile`,
  `bootstrapRiskContour_empiricalMinimizer_eq_one`, `isPossibilityContour_bootstrapRiskContour`.
- **Conformal predictive IMs** (Section 6.3, Eq. (15), `imreview.tex:837-859`):
  `stronglyValid_supPredictiveContour`, `permPredictiveContour_eq_conformalPredictiveContour`,
  `distToSampleMeanRanking`, `isPossibilityContour_conformal_distToSampleMean`,
  `measureReal_conformalPredictiveContour_le_div_natFloor`,
  `measureReal_conformalPredictiveContour_le`, `measureReal_conformalPredictiveContour_pi_le`.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Extension-Based Marginal Inferential Models -/

section ExtensionMarginal

variable {Z TT Phi : Type*}

/-- Pointwise domination of `π z θ` by its extension-based marginal contour at `g θ` whenever
`π z` is bounded above. -/
theorem le_extensionMarginalContour {π : Z → TT → ℝ} {z : Z}
    (hbdd : BddAbove (Set.range (π z))) (g : TT → Phi) (θ : TT) :
    π z θ ≤ extensionMarginalContour π g z (g θ) := by
  rw [extensionMarginalContour_eq_possibilityMeasure]
  exact apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd _) rfl

/-- Nonnegativity of `extensionMarginalContour` for nonnegative `π z`. -/
lemma extensionMarginalContour_nonneg {π : Z → TT → ℝ} {z : Z} (hnn : ∀ θ, 0 ≤ π z θ)
    (g : TT → Phi) (φ : Phi) : 0 ≤ extensionMarginalContour π g z φ := by
  rw [extensionMarginalContour_eq_possibilityMeasure]; exact possibilityMeasure_nonneg hnn _

/-- Upper bound `extensionMarginalContour π g z φ ≤ 1` when `π z ≤ 1`. -/
lemma extensionMarginalContour_le_one {π : Z → TT → ℝ} {z : Z} (hle : ∀ θ, π z θ ≤ 1)
    (g : TT → Phi) (φ : Phi) : extensionMarginalContour π g z φ ≤ 1 := by
  rw [extensionMarginalContour_eq_possibilityMeasure]; exact possibilityMeasure_le_one hle _

/-- Extension-based marginalization preserves possibility contour normality for every feature map
`g : TT → Phi` (assigning `0` outside `Set.range g`). -/
theorem isPossibilityContour_extensionMarginalContour {π : Z → TT → ℝ} {z : Z}
    (hπ : IsPossibilityContour (π z)) (g : TT → Phi) :
    IsPossibilityContour (extensionMarginalContour π g z) := by
  obtain ⟨θ₀⟩ := hπ.nonempty
  have : Nonempty TT := ⟨θ₀⟩
  have : Nonempty Phi := ⟨g θ₀⟩
  have h01 : ∀ φ, 0 ≤ extensionMarginalContour π g z φ ∧ extensionMarginalContour π g z φ ≤ 1 :=
    fun φ ↦ ⟨extensionMarginalContour_nonneg hπ.nonneg g φ,
      extensionMarginalContour_le_one hπ.le_one g φ⟩
  refine ⟨h01, le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨φ, rfl⟩; exact (h01 φ).2)) ?_⟩
  rw [← hπ.sSup_eq_one]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨θ, rfl⟩
  exact (le_extensionMarginalContour hπ.bddAbove g θ).trans
    (le_csSup ⟨1, by rintro _ ⟨φ, rfl⟩; exact (h01 φ).2⟩ (mem_range_self (g θ)))

/-- Consistency of the possibility measure induced by `extensionMarginalContour` with preimage
evaluation under `possibilityMeasure (π z)`. -/
theorem possibilityMeasure_extensionMarginalContour {π : Z → TT → ℝ} {z : Z}
    (hnn : ∀ θ, 0 ≤ π z θ) (hbdd : BddAbove (Set.range (π z))) (g : TT → Phi) (A : Set Phi) :
    possibilityMeasure (extensionMarginalContour π g z) A =
      possibilityMeasure (π z) (g ⁻¹' A) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_ext : BddAbove (Set.range (extensionMarginalContour π g z)) := ⟨max M 0, by
    rintro _ ⟨φ, rfl⟩; rw [extensionMarginalContour_def]
    exact Real.sSup_le
      (by rintro _ ⟨θ, _, rfl⟩; exact (hM (mem_range_self θ)).trans (le_max_left M 0))
      (le_max_right M 0)⟩
  refine le_antisymm ?_ ?_
  · rw [possibilityMeasure_def]
    refine Real.sSup_le ?_ (possibilityMeasure_nonneg hnn _)
    rintro _ ⟨φ, hφA, rfl⟩; rw [extensionMarginalContour_def]
    refine Real.sSup_le ?_ (possibilityMeasure_nonneg hnn _)
    rintro _ ⟨θ, hθφ, rfl⟩
    exact apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range ⟨M, hM⟩ _)
      (show g θ ∈ A by rwa [hθφ])
  · rw [possibilityMeasure_def]
    refine Real.sSup_le ?_ (possibilityMeasure_nonneg (extensionMarginalContour_nonneg hnn g) A)
    rintro _ ⟨θ, hθA, rfl⟩
    exact (le_extensionMarginalContour ⟨M, hM⟩ g θ).trans
      (apply_le_possibilityMeasure (bddAbove_image_of_bddAbove_range hbdd_ext A) hθA)

/-- For any threshold `α ≥ 0` and bounded contour `π z`, the image under `g` of `imStrongCut π α z`
equals `imStrongCut (extensionMarginalContour π g) α z`. -/
theorem image_imStrongCut_eq_extensionMarginal {π : Z → TT → ℝ} {z : Z}
    (hbdd : BddAbove (Set.range (π z))) (g : TT → Phi) {α : ℝ} (hα : 0 ≤ α) :
    g '' imStrongCut π α z = imStrongCut (extensionMarginalContour π g) α z := by
  ext φ; simp only [mem_image, mem_imStrongCut_iff]
  refine ⟨by rintro ⟨θ, hθ, rfl⟩; exact hθ.trans_le (le_extensionMarginalContour hbdd g θ),
    fun hlt ↦ ?_⟩
  rw [extensionMarginalContour_def] at hlt
  have hne : (π z '' (g ⁻¹' {φ})).Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hlt
    exact not_lt_of_ge hα hlt
  obtain ⟨_, ⟨θ, hθφ, rfl⟩, hαθ⟩ :=
    (lt_csSup_iff (bddAbove_image_of_bddAbove_range hbdd _) hne).mp hlt
  exact ⟨θ, hαθ, hθφ⟩

/-- Image inclusion for weak upper `α`-level confidence sets under extension marginalization. -/
theorem image_imConfidenceSet_subset_extensionMarginal {π : Z → TT → ℝ} {z : Z}
    (hbdd : BddAbove (Set.range (π z))) (g : TT → Phi) (α : ℝ) :
    g '' imConfidenceSet π α z ⊆ imConfidenceSet (extensionMarginalContour π g) α z := by
  rintro _ ⟨θ, hθ, rfl⟩
  rw [mem_imConfidenceSet_iff] at hθ ⊢
  exact hθ.trans (le_extensionMarginalContour hbdd g θ)

/-- Preservation of strong validity under extension-based marginalization: if `π` is strongly valid
under probability measures `P` and each `π z` is bounded above, then for every `g : TT → Phi` and
`α ∈ [0, 1]`, `sup_{θ ∈ TT} P_θ{ π_Z^{ex, g}(g(θ)) ≤ α } ≤ α`. -/
theorem stronglyValid_extensionMarginalContour [MeasurableSpace Z] {P : TT → Measure Z}
    [∀ θ, IsProbabilityMeasure (P θ)] {π : Z → TT → ℝ} (hvalid : IsStronglyValidContour P π)
    (hbdd : ∀ z : Z, BddAbove (Set.range (π z))) (g : TT → Phi) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : TT ↦
      (P θ).real {z : Z | extensionMarginalContour π g z (g θ) ≤ α}) ≤ α := by
  rw [← isStronglyValidContour_def, isStronglyValidContour_iff_forall]
  intro α hα θ
  exact (measureReal_mono fun z hz ↦ (le_extensionMarginalContour (hbdd z) g θ).trans hz).trans
    (isStronglyValidContour_iff_forall.mp hvalid α hα θ)

end ExtensionMarginal

/-! ### 2. Profile-Based Marginal IMs, Pivots, and Oracle Contours -/

section ProfileMarginal

variable {Z TT Phi Lam : Type*}

private lemma relativeLikelihood_mem_Icc {p : TT → Z → ℝ} {z : Z} (hnn : ∀ θ, 0 ≤ p θ z)
    (hbdd : BddAbove (Set.range fun ϑ ↦ p ϑ z)) (θ : TT) :
    relativeLikelihood p z θ ∈ Icc (0 : ℝ) 1 := by
  rw [relativeLikelihood_def]
  rcases (Real.sSup_nonneg (s := Set.range fun ϑ ↦ p ϑ z)
    (by rintro _ ⟨ϑ, rfl⟩; exact hnn ϑ)).eq_or_lt with hs0 | hs_pos
  · simp [← hs0]
  · exact ⟨div_nonneg (hnn θ) hs_pos.le, (div_le_one hs_pos).mpr (le_csSup hbdd (mem_range_self θ))⟩

/-- For any nonnegative bounded likelihood `ϑ ↦ p ϑ z`, `relativeProfileLikelihood p g z φ` takes
values in `[0, 1]`. -/
theorem relativeProfileLikelihood_mem_Icc {p : TT → Z → ℝ} {z : Z} (hnn : ∀ θ, 0 ≤ p θ z)
    (hbdd : BddAbove (Set.range fun ϑ ↦ p ϑ z)) (g : TT → Phi) (φ : Phi) :
    relativeProfileLikelihood p g z φ ∈ Icc (0 : ℝ) 1 := by
  rw [relativeProfileLikelihood_eq_possibilityMeasure]
  exact ⟨possibilityMeasure_nonneg (fun θ ↦ (relativeLikelihood_mem_Icc hnn hbdd θ).1) _,
    possibilityMeasure_le_one (fun θ ↦ (relativeLikelihood_mem_Icc hnn hbdd θ).2) _⟩

/-- At a positive global MLE `θHat` of `ϑ ↦ p ϑ z`, `relativeProfileLikelihood p g z (g θHat) = 1`.
-/
theorem relativeProfileLikelihood_mle_eq_one {p : TT → Z → ℝ} {z : Z} (hnn : ∀ θ, 0 ≤ p θ z)
    {θHat : TT} (hpos : 0 < p θHat z) (hmle : ∀ ϑ : TT, p ϑ z ≤ p θHat z) (g : TT → Phi) :
    relativeProfileLikelihood p g z (g θHat) = 1 := by
  have : Nonempty TT := ⟨θHat⟩
  have hbdd : BddAbove (Set.range fun ϑ ↦ p ϑ z) := ⟨p θHat z, by rintro _ ⟨ϑ, rfl⟩; exact hmle ϑ⟩
  have hsSup : sSup (Set.range fun ϑ ↦ p ϑ z) = p θHat z :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ϑ, rfl⟩; exact hmle ϑ))
      (le_csSup hbdd (mem_range_self θHat))
  have hR_one : relativeLikelihood p z θHat = 1 := by
    rw [relativeLikelihood_def, hsSup, div_self hpos.ne']
  refine le_antisymm (relativeProfileLikelihood_mem_Icc hnn hbdd g (g θHat)).2 ?_
  rw [relativeProfileLikelihood_eq_possibilityMeasure, ← hR_one]
  exact apply_le_possibilityMeasure
    ⟨1, by rintro _ ⟨ϑ, _, rfl⟩; exact (relativeLikelihood_mem_Icc hnn hbdd ϑ).2⟩ rfl

/-- When `ϑ ↦ p ϑ w` is nonnegative and bounded above for every sample `w` and attains a strictly
positive maximum at `z`, `profileMarginalContour P p g z` is a possibility contour. -/
theorem isPossibilityContour_profileMarginalContour [MeasurableSpace Z] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] {p : TT → Z → ℝ} (g : TT → Phi) {z : Z}
    (hnn : ∀ w θ, 0 ≤ p θ w) (hbdd : ∀ w, BddAbove (Set.range fun ϑ ↦ p ϑ w))
    (hmle : ∃ θHat : TT, 0 < p θHat z ∧ ∀ ϑ : TT, p ϑ z ≤ p θHat z) :
    IsPossibilityContour (profileMarginalContour P p g z) := by
  obtain ⟨θHat, hpos, hmax⟩ := hmle
  have h01 : ∀ φ, 0 ≤ profileMarginalContour P p g z φ ∧ profileMarginalContour P p g z φ ≤ 1 :=
    fun φ ↦ by
      rw [profileMarginalContour_def]
      exact ⟨Real.sSup_nonneg (by rintro _ ⟨θ, _, rfl⟩; exact measureReal_nonneg),
        Real.sSup_le (by rintro _ ⟨θ, _, rfl⟩; exact measureReal_le_one) zero_le_one⟩
  refine isPossibilityContour_of_exists_eq_one h01 ⟨g θHat, le_antisymm (h01 _).2 ?_⟩
  have hpr_one := relativeProfileLikelihood_mle_eq_one (hnn z) hpos hmax g
  have huniv : {w : Z | relativeProfileLikelihood p g w (g θHat) ≤
      relativeProfileLikelihood p g z (g θHat)} = univ := by
    ext w; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, hpr_one]
    exact (relativeProfileLikelihood_mem_Icc (hnn w) (hbdd w) g (g θHat)).2
  rw [profileMarginalContour_def]
  refine le_csSup ⟨1, by rintro _ ⟨θ, _, rfl⟩; exact measureReal_le_one⟩ ⟨θHat, rfl, ?_⟩
  dsimp only; rw [huniv, probReal_univ]

/-- Pivotal collapse of `profileMarginalContour`: when the pushforward law of
`w ↦ relativeProfileLikelihood p g w φ` under `P θ` is constant across `θ ∈ g ⁻¹' {φ}`, the outer
supremum in `profileMarginalContour P p g z φ` collapses to evaluation at `θ₀`. -/
theorem profileMarginalContour_eq_of_pivot [MeasurableSpace Z] (P : TT → Measure Z)
    (p : TT → Z → ℝ) (g : TT → Phi) (z : Z) {φ : Phi} {θ₀ : TT} (hθ₀ : g θ₀ = φ)
    (hmeas : ∀ θ ∈ g ⁻¹' {φ}, AEMeasurable (fun w ↦ relativeProfileLikelihood p g w φ) (P θ))
    (hpiv : ∀ θ ∈ g ⁻¹' {φ}, (P θ).map (fun w ↦ relativeProfileLikelihood p g w φ) =
      (P θ₀).map (fun w ↦ relativeProfileLikelihood p g w φ)) :
    profileMarginalContour P p g z φ =
      (P θ₀).real {w : Z |
        relativeProfileLikelihood p g w φ ≤ relativeProfileLikelihood p g z φ} := by
  let f : Z → ℝ := fun w ↦ relativeProfileLikelihood p g w φ
  let t : ℝ := relativeProfileLikelihood p g z φ
  have hconst : ∀ θ ∈ g ⁻¹' {φ},
      (P θ).real {w : Z | f w ≤ t} = (P θ₀).real {w : Z | f w ≤ t} := fun θ hθ ↦ by
    change (P θ).real (f ⁻¹' Iic t) = (P θ₀).real (f ⁻¹' Iic t)
    rw [← map_measureReal_apply_of_aemeasurable (hmeas θ hθ) measurableSet_Iic,
      ← map_measureReal_apply_of_aemeasurable (hmeas θ₀ hθ₀) measurableSet_Iic, hpiv θ hθ]
  have himg : ((fun θ : TT ↦ (P θ).real {w : Z | f w ≤ t}) '' (g ⁻¹' {φ})) =
      {(P θ₀).real {w : Z | f w ≤ t}} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨θ, hθ, rfl⟩; exact hconst θ hθ, fun hy ↦ ⟨θ₀, hθ₀, hy.symm⟩⟩
  rw [profileMarginalContour_def]
  change sSup ((fun θ : TT ↦ (P θ).real {w : Z | f w ≤ t}) '' (g ⁻¹' {φ})) = _
  rw [himg, csSup_singleton]

/-- Strong validity of the profile-based marginal IM: if each `P θ` is a probability measure and
`w ↦ relativeProfileLikelihood p g w (g θ)` is `P θ`-a.e. measurable, then for all `α ∈ [0, 1]`,
`sup_{θ ∈ TT} P_θ{ π_Z^{pr}(g(θ)) ≤ α } ≤ α`. -/
theorem stronglyValid_profileMarginalContour [MeasurableSpace Z] {P : TT → Measure Z}
    [∀ θ, IsProbabilityMeasure (P θ)] {p : TT → Z → ℝ} {g : TT → Phi}
    (hmeas : ∀ θ : TT, AEMeasurable (fun w ↦ relativeProfileLikelihood p g w (g θ)) (P θ)) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup (Set.range fun θ : TT ↦
      (P θ).real {z : Z | profileMarginalContour P p g z (g θ) ≤ α}) ≤ α := by
  rw [← isStronglyValidContour_def, isStronglyValidContour_iff_forall]; intro α hα θ
  have hle_pt : ∀ z : Z, (P θ).real {w : Z |
      relativeProfileLikelihood p g w (g θ) ≤ relativeProfileLikelihood p g z (g θ)} ≤
        profileMarginalContour P p g z (g θ) := fun z ↦ by
    rw [profileMarginalContour_def]
    exact le_csSup ⟨1, by rintro _ ⟨ϑ, _, rfl⟩; exact measureReal_le_one⟩ ⟨θ, rfl, rfl⟩
  exact (measureReal_mono fun z hz ↦ (hle_pt z).trans hz).trans
    (measureReal_sublevel_score_le (P θ) (hmeas θ) hα.1)

/-- Strong validity of `oracleProfileContourFull` at the true feature value `g θ_true`. -/
theorem stronglyValid_oracleProfileContourFull [MeasurableSpace Z] (P : TT → Measure Z)
    (p : TT → Z → ℝ) (g : TT → Phi) (θ_true : TT) [IsProbabilityMeasure (P θ_true)]
    (hmeas : AEMeasurable (fun w ↦ relativeProfileLikelihood p g w (g θ_true)) (P θ_true))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (P θ_true).real {z : Z | oracleProfileContourFull P p g θ_true z (g θ_true) ≤ α} ≤ α := by
  simp_rw [oracleProfileContourFull_def]; exact measureReal_sublevel_score_le (P θ_true) hmeas hα.1

/-- Strong validity of `oracleProfileContourSplit` under known nuisance parameter `lam_true`. -/
theorem stronglyValid_oracleProfileContourSplit [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lam_true : Lam) [∀ φ, IsProbabilityMeasure (P (φ, lam_true))]
    (hmeas : ∀ φ : Phi,
      AEMeasurable (fun w ↦ relativeProfileLikelihood p Prod.fst w φ) (P (φ, lam_true))) :
    IsStronglyValidContour (fun φ : Phi ↦ P (φ, lam_true))
      (oracleProfileContourSplit P p lam_true) := by
  rw [isStronglyValidContour_iff_forall]; intro α hα φ; simp_rw [oracleProfileContourSplit_def]
  exact measureReal_sublevel_score_le (P (φ, lam_true)) (hmeas φ) hα.1

end ProfileMarginal

/-! ### 3. Model-Free Functional IMs and Inference on Risk Minimizers -/

section FunctionalAndRisk

variable {Z X Y TT : Type*}

/-- Negative residual sum of squares `ρ(z, θ) = -∑_{i=1}^n (y_i - m_θ(x_i))^2` ranking candidate
regression parameters `θ` without positing a parametric data-generating model. -/
def negResidualSumOfSquares {n : ℕ} (m : TT → X → ℝ) (z : Fin n → X × ℝ) (θ : TT) : ℝ :=
  -∑ i : Fin n, ((z i).2 - m θ (z i).1) ^ 2

lemma negResidualSumOfSquares_def {n : ℕ} (m : TT → X → ℝ) (z : Fin n → X × ℝ) (θ : TT) :
    negResidualSumOfSquares m z θ = -∑ i : Fin n, ((z i).2 - m θ (z i).1) ^ 2 := by rfl

/-- Nonpositivity of `negResidualSumOfSquares`. -/
lemma negResidualSumOfSquares_nonpos {n : ℕ} (m : TT → X → ℝ) (z : Fin n → X × ℝ) (θ : TT) :
    negResidualSumOfSquares m z θ ≤ 0 := by
  rw [negResidualSumOfSquares_def, neg_nonpos]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `negResidualSumOfSquares m z θ` vanishes if and only if `m θ` interpolates every sample pair. -/
theorem negResidualSumOfSquares_eq_zero_iff {n : ℕ} (m : TT → X → ℝ) (z : Fin n → X × ℝ)
    (θ : TT) : negResidualSumOfSquares m z θ = 0 ↔ ∀ i : Fin n, (z i).2 = m θ (z i).1 := by
  rw [negResidualSumOfSquares_def, neg_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Strong validity of the model-free functional IM contour `functionalIMContour`: for any model
class `𝓜 : Set (ProbabilityMeasure Z)`, functional `τ : ProbabilityMeasure Z → TT`, and ranking
`ρ : Z → TT → ℝ` with `w ↦ ρ w (τ P)` `P`-a.e. measurable for every `P ∈ 𝓜`,
`sup_{P ∈ 𝓜} P{ π_Z(τ(P)) ≤ α } ≤ α` for all `α ∈ [0, 1]`. -/
theorem stronglyValid_functionalIMContour [MeasurableSpace Z] (𝓜 : Set (ProbabilityMeasure Z))
    (τ : ProbabilityMeasure Z → TT) (ρ : Z → TT → ℝ)
    (hmeas : ∀ P ∈ 𝓜, AEMeasurable (fun w ↦ ρ w (τ P)) (P : Measure Z)) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup ((fun P : ProbabilityMeasure Z ↦
      (P : Measure Z).real {z : Z | functionalIMContour 𝓜 τ ρ z (τ P) ≤ α}) '' 𝓜) ≤ α := by
  intro α hα
  rcases 𝓜.eq_empty_or_nonempty with rfl | h𝓜_ne
  · simp [hα.1]
  · refine csSup_le (h𝓜_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle_pt : ∀ z : Z,
        (P : Measure Z).real {w : Z | ρ w (τ P) ≤ ρ z (τ P)} ≤
          functionalIMContour 𝓜 τ ρ z (τ P) := fun z ↦ by
      rw [functionalIMContour_def]
      exact le_csSup ⟨1, by rintro _ ⟨Q, _, rfl⟩; exact measureReal_le_one⟩ ⟨P, ⟨hP, rfl⟩, rfl⟩
    exact (measureReal_mono fun z hz ↦ (hle_pt z).trans hz).trans
      (measureReal_sublevel_score_le (P : Measure Z) (hmeas P hP) hα.1)

/-- Squared-error regression loss `ℓ_θ(x, y) = (y - m_θ(x))^2`. -/
def squaredErrorLoss (m : TT → X → ℝ) (θ : TT) (z : X × ℝ) : ℝ := (z.2 - m θ z.1) ^ 2

lemma squaredErrorLoss_def (m : TT → X → ℝ) (z : X × ℝ) (θ : TT) :
    squaredErrorLoss m θ z = (z.2 - m θ z.1) ^ 2 := by rfl

/-- Relating `negResidualSumOfSquares` to `empiricalRisk` under `squaredErrorLoss`. -/
theorem negResidualSumOfSquares_eq_neg_mul_empiricalRisk {n : ℕ} [NeZero n] (m : TT → X → ℝ)
    (z : Fin n → X × ℝ) (θ : TT) :
    negResidualSumOfSquares m z θ = -(n : ℝ) * empiricalRisk (squaredErrorLoss m) z θ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [negResidualSumOfSquares_def, empiricalRisk_def]
  simp only [squaredErrorLoss_def]; field_simp [hn]

/-- Population risk minimization of scalar squared-error loss at the mean `∫ y, y ∂P`. -/
theorem populationRisk_squaredErrorLoss_const_ge (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (c : ℝ) :
    populationRisk P (fun μ y ↦ (y - μ) ^ 2) (∫ y, y ∂P) ≤
      populationRisk P (fun μ y ↦ (y - μ) ^ 2) c := by
  set m : ℝ := ∫ y, y ∂P
  have hint_id : Integrable (fun y : ℝ ↦ y) P := h2.integrable one_le_two
  have hint_sq : ∀ a : ℝ, Integrable (fun y : ℝ ↦ (y - a) ^ 2) P := fun a ↦ by
    have hmem : MemLp (fun y : ℝ ↦ y - a) 2 P := h2.sub (memLp_const a)
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hint_lin : Integrable (fun y : ℝ ↦ 2 * (m - c) * (y - m)) P :=
    (hint_id.sub (integrable_const m)).const_mul (2 * (m - c))
  have hsub : populationRisk P (fun μ y ↦ (y - μ) ^ 2) c -
      populationRisk P (fun μ y ↦ (y - μ) ^ 2) m = (m - c) ^ 2 := by
    rw [populationRisk_def, populationRisk_def, ← integral_sub (hint_sq c) (hint_sq m)]
    simp_rw [show ∀ y : ℝ, (y - c) ^ 2 - (y - m) ^ 2 = 2 * (m - c) * (y - m) + (m - c) ^ 2
      from fun _ ↦ by ring]
    rw [integral_add hint_lin (integrable_const _), integral_const_mul,
      integral_sub hint_id (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self, mul_zero, zero_add, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg (m - c)]

/-- Zero-one classification loss `ℓ_θ(x, y) = 1{y ≠ c_θ(x)}`. -/
def zeroOneLoss (c : TT → X → Y) (θ : TT) (z : X × Y) : ℝ :=
  by classical exact if z.2 = c θ z.1 then 0 else 1

lemma zeroOneLoss_def (c : TT → X → Y) (θ : TT) (z : X × Y) :
    zeroOneLoss c θ z = (by classical exact if z.2 = c θ z.1 then 0 else 1) := by rfl

/-- `[0, 1]` range bound for `zeroOneLoss`. -/
lemma zeroOneLoss_mem_Icc (c : TT → X → Y) (θ : TT) (z : X × Y) :
    zeroOneLoss c θ z ∈ Icc (0 : ℝ) 1 := by
  classical rw [zeroOneLoss_def]; split_ifs <;> constructor <;> norm_num

/-- Check (pinball) loss `ℓ_θ(x, y) = (y - q_θ(x)) (u - 1{y < q_θ(x)})` for quantile regression. -/
def checkLoss (u : ℝ) (q : TT → X → ℝ) (θ : TT) (z : X × ℝ) : ℝ :=
  (z.2 - q θ z.1) * (u - if z.2 < q θ z.1 then 1 else 0)

lemma checkLoss_def (u : ℝ) (q : TT → X → ℝ) (θ : TT) (z : X × ℝ) :
    checkLoss u q θ z = (z.2 - q θ z.1) * (u - if z.2 < q θ z.1 then 1 else 0) := by rfl

/-- Nonnegativity of `checkLoss` for every quantile level `u ∈ [0, 1]`. -/
theorem checkLoss_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (q : TT → X → ℝ) (θ : TT)
    (z : X × ℝ) : 0 ≤ checkLoss u q θ z := by
  rw [checkLoss_def]; split_ifs with hlt
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hu.2])
  · exact mul_nonneg (by linarith) (by linarith [hu.1])

private lemma integrable_scalarCheckLoss {P : Measure ℝ} [IsProbabilityMeasure P]
    (hint : Integrable (fun y : ℝ ↦ y) P) (u c : ℝ) :
    Integrable (fun y : ℝ ↦ (y - c) * (u - if y < c then 1 else 0)) P := by
  have hm : Measurable fun y : ℝ ↦ (y - c) * (u - if y < c then 1 else 0) :=
    (measurable_id.sub_const c).mul
      (measurable_const.sub (Measurable.ite measurableSet_Iio measurable_const measurable_const))
  refine Integrable.mono' ((hint.norm.add (integrable_const |c|)).mul_const (|u| + 1))
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul (by simpa [Real.norm_eq_abs] using abs_sub (y : ℝ) c) ?_
    (abs_nonneg _) (add_nonneg (norm_nonneg y) (abs_nonneg c))
  split_ifs; exacts [by simpa using abs_sub u (1 : ℝ), by simp]

/-- Exact population risk minimization of scalar check loss at any `u`-quantile `q_star` satisfying
`P((-∞, q_star)) ≤ u ≤ P((-∞, q_star])` (`cdf P q_star`). -/
theorem populationRisk_checkLoss_min_at_quantile (P : Measure ℝ) [IsProbabilityMeasure P]
    (hint : Integrable (fun y : ℝ ↦ y) P) {u q_star : ℝ}
    (hq_low : P.real (Iio q_star) ≤ u) (hq_high : u ≤ cdf P q_star) (c : ℝ) :
    populationRisk P (fun θ y ↦ checkLoss u (fun a _ ↦ a) θ ((), y)) q_star ≤
      populationRisk P (fun θ y ↦ checkLoss u (fun a _ ↦ a) θ ((), y)) c := by
  rw [populationRisk_def, populationRisk_def]; simp only [checkLoss_def]
  rw [← sub_nonneg, ← integral_sub (integrable_scalarCheckLoss hint u c)
    (integrable_scalarCheckLoss hint u q_star)]
  rcases le_or_gt q_star c with hqc | hcq
  · have h1_int : Integrable ((Iic q_star).indicator (1 : ℝ → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hpt : ∀ y : ℝ, (c - q_star) * ((Iic q_star).indicator (1 : ℝ → ℝ) y - u) ≤
        (y - c) * (u - if y < c then 1 else 0) -
          (y - q_star) * (u - if y < q_star then 1 else 0) := fun y ↦ by
      by_cases hyq : y ≤ q_star
      · rw [indicator_of_mem hyq, Pi.one_apply]; split_ifs <;> linarith
      · rw [indicator_of_notMem hyq]; split_ifs <;> linarith
    have hval : ∫ y, (c - q_star) * ((Iic q_star).indicator (1 : ℝ → ℝ) y - u) ∂P =
        (c - q_star) * (cdf P q_star - u) := by
      rw [integral_const_mul, integral_sub h1_int (integrable_const u),
        integral_indicator_one measurableSet_Iic, ← cdf_eq_real, integral_const, probReal_univ,
        one_smul]
    exact (mul_nonneg (sub_nonneg.mpr hqc) (sub_nonneg.mpr hq_high)).trans
      (hval ▸ integral_mono ((h1_int.sub (integrable_const u)).const_mul (c - q_star))
        ((integrable_scalarCheckLoss hint u c).sub (integrable_scalarCheckLoss hint u q_star)) hpt)
  · have h1_int : Integrable ((Iio q_star).indicator (1 : ℝ → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have hpt : ∀ y : ℝ, (q_star - c) * (u - (Iio q_star).indicator (1 : ℝ → ℝ) y) ≤
        (y - c) * (u - if y < c then 1 else 0) -
          (y - q_star) * (u - if y < q_star then 1 else 0) := fun y ↦ by
      by_cases hyq : y < q_star
      · rw [indicator_of_mem (show y ∈ Iio q_star from hyq), Pi.one_apply]; split_ifs <;> linarith
      · rw [indicator_of_notMem (show y ∉ Iio q_star from hyq)]; split_ifs <;> linarith
    have hval : ∫ y, (q_star - c) * (u - (Iio q_star).indicator (1 : ℝ → ℝ) y) ∂P =
        (q_star - c) * (u - P.real (Iio q_star)) := by
      rw [integral_const_mul, integral_sub (integrable_const u) h1_int,
        integral_indicator_one measurableSet_Iio, integral_const, probReal_univ, one_smul]
    exact (mul_nonneg (sub_nonneg.mpr hcq.le) (sub_nonneg.mpr hq_low)).trans
      (hval ▸ integral_mono (((integrable_const u).sub h1_int).const_mul (q_star - c))
        ((integrable_scalarCheckLoss hint u c).sub (integrable_scalarCheckLoss hint u q_star)) hpt)

/-- When `θHat` is an empirical risk minimizer on every sample `w : Fin n → Z`,
`bootstrapRiskContour ℓ θHat z (θHat z) = 1`. -/
theorem bootstrapRiskContour_empiricalMinimizer_eq_one [MeasurableSpace Z] {n : ℕ} [NeZero n]
    (ℓ : TT → Z → ℝ) {θHat : (Fin n → Z) → TT}
    (hmin : ∀ (w : Fin n → Z) (θ : TT), empiricalRisk ℓ w (θHat w) ≤ empiricalRisk ℓ w θ)
    (z : Fin n → Z) : bootstrapRiskContour ℓ θHat z (θHat z) = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [bootstrapRiskContour_def, empiricalRiskRanking_self]
  have huniv : {w : Fin n → Z | empiricalRiskRanking ℓ θHat w (θHat z) ≤ 0} = univ := by
    ext w; simp only [Set.mem_ofPred_eq, mem_univ, iff_true, empiricalRiskRanking_def]
    linarith [hmin w (θHat z)]
  rw [huniv, probReal_univ]

/-- Whenever `θHat` is an empirical risk minimizer on every sample `w : Fin n → Z`,
`bootstrapRiskContour ℓ θHat z` is a possibility contour on `TT`. -/
theorem isPossibilityContour_bootstrapRiskContour [MeasurableSpace Z] {n : ℕ} [NeZero n]
    (ℓ : TT → Z → ℝ) {θHat : (Fin n → Z) → TT}
    (hmin : ∀ (w : Fin n → Z) (θ : TT), empiricalRisk ℓ w (θHat w) ≤ empiricalRisk ℓ w θ)
    (z : Fin n → Z) : IsPossibilityContour (bootstrapRiskContour ℓ θHat z) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  refine isPossibilityContour_of_exists_eq_one (fun θ ↦ ?_)
    ⟨θHat z, bootstrapRiskContour_empiricalMinimizer_eq_one ℓ hmin z⟩
  rw [bootstrapRiskContour_def]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

end FunctionalAndRisk

/-! ### 4. Conformal Prediction via Possibilistic Inferential Models -/

section ConformalPrediction

variable {Z : Type*} {n : ℕ}

/-- Unconditional finite-sample strong validity of `supPredictiveContour 𝓜 ρ` across any
collection `𝓜` of joint probability distributions on `Fin (n + 1) → Z`. -/
theorem stronglyValid_supPredictiveContour [MeasurableSpace Z]
    (𝓜 : Set (ProbabilityMeasure (Fin (n + 1) → Z))) (ρ : (Fin n → Z) → Z → ℝ)
    (hmeas : ∀ P ∈ 𝓜, AEMeasurable (fun w : Fin (n + 1) → Z ↦ ρ (Fin.init w) (w (Fin.last n)))
      (P : Measure (Fin (n + 1) → Z))) :
    ∀ α ∈ Icc (0 : ℝ) 1, sSup ((fun P : ProbabilityMeasure (Fin (n + 1) → Z) ↦
      (P : Measure (Fin (n + 1) → Z)).real {w : Fin (n + 1) → Z |
        supPredictiveContour 𝓜 ρ (Fin.init w) (w (Fin.last n)) ≤ α}) '' 𝓜) ≤ α := by
  intro α hα
  rcases 𝓜.eq_empty_or_nonempty with rfl | h𝓜
  · simpa using hα.1
  · refine csSup_le (h𝓜.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    have hle_pt : ∀ w : Fin (n + 1) → Z,
        (P : Measure (Fin (n + 1) → Z)).real {w' : Fin (n + 1) → Z |
          ρ (Fin.init w') (w' (Fin.last n)) ≤ ρ (Fin.init w) (w (Fin.last n))} ≤
          supPredictiveContour 𝓜 ρ (Fin.init w) (w (Fin.last n)) := fun w ↦ by
      rw [supPredictiveContour_def]
      exact le_csSup ⟨1, by rintro _ ⟨Q, _, rfl⟩; exact measureReal_le_one⟩ ⟨P, hP, rfl⟩
    exact (measureReal_mono fun w hw ↦ (hle_pt w).trans hw).trans
      (measureReal_sublevel_score_le (P : Measure (Fin (n + 1) → Z)) (hmeas P hP) hα.1)

private def succAboveNeEquiv (i : Fin (n + 1)) : Fin n ≃ {x : Fin (n + 1) // x ≠ i} :=
  Equiv.ofBijective (fun j : Fin n ↦ ⟨i.succAbove j, Fin.succAbove_ne i j⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ h ↦ i.succAbove_right_injective (Subtype.ext_iff.mp h), ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq i, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel]

private lemma removeNth_comp_perm_eq {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (w : Fin (n + 1) → Z) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ρ (i.removeNth (w ∘ σ)) ((w ∘ σ) i) = ρ ((σ i).removeNth w) (w (σ i)) := by
  let eSub : {x : Fin (n + 1) // x ≠ i} ≃ {y : Fin (n + 1) // y ≠ σ i} :=
    { toFun := fun x ↦ ⟨σ x.1, fun heq ↦ x.2 (σ.injective heq)⟩
      invFun := fun y ↦ ⟨σ.symm y.1, fun heq ↦ y.2 (by simpa using congrArg σ heq)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  let π : Equiv.Perm (Fin n) :=
    (succAboveNeEquiv i).trans (eSub.trans (succAboveNeEquiv (σ i)).symm)
  have hcomp : i.removeNth (w ∘ σ) = ((σ i).removeNth w) ∘ π := by
    ext j
    have hj : ((succAboveNeEquiv (σ i)) (π j)).1 = σ (i.succAbove j) := by
      simp [succAboveNeEquiv, Equiv.ofBijective_apply, eSub, π]
    simp only [succAboveNeEquiv, Equiv.ofBijective_apply] at hj
    change w (σ (i.succAbove j)) = w ((σ i).succAbove (π j))
    rw [hj]
  rw [hcomp]; exact isFirstArgSymmetric_iff.mp hρ π ((σ i).removeNth w) (w (σ i))

private lemma init_eq_removeNth_last (w : Fin (n + 1) → Z) :
    Fin.init w = (Fin.last n).removeNth w := by ext j; simp [Fin.init, Fin.removeNth]

/-- Symmetry reduction of conditional conformal IM contours: under `IsFirstArgSymmetric ρ`,
`permPredictiveContour` equals `conformalPredictiveContour`. -/
theorem permPredictiveContour_eq_conformalPredictiveContour {ρ : (Fin n → Z) → Z → ℝ}
    (hρ : IsFirstArgSymmetric ρ) (z : Fin n → Z) (z_next : Z) :
    permPredictiveContour ρ z z_next = conformalPredictiveContour ρ z z_next := by
  classical
  let z_aug : Fin (n + 1) → Z := Fin.snoc (α := fun _ ↦ Z) z z_next
  let pred : Fin (n + 1) → Prop := fun i ↦ ρ (i.removeNth z_aug) (z_aug i) ≤ ρ z z_next
  have hterm : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (ρ (Fin.init (z_aug ∘ σ)) ((z_aug ∘ σ) (Fin.last n)) ≤ ρ z z_next) ↔
        pred (σ (Fin.last n)) := fun σ ↦ by
    rw [init_eq_removeNth_last, removeNth_comp_perm_eq hρ z_aug σ (Fin.last n)]
  let e : Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
    (Equiv.mulRight (Equiv.swap 0 (Fin.last n))).trans Equiv.Perm.decomposeFin
  have he_fst : ∀ σ : Equiv.Perm (Fin (n + 1)), (e σ).1 = σ (Fin.last n) := fun σ ↦ by
    have hsymm := Equiv.Perm.decomposeFin_symm_apply_zero (e σ).1 (e σ).2
    rw [Prod.mk.eta] at hsymm
    change (Equiv.Perm.decomposeFin.symm
      (Equiv.Perm.decomposeFin (σ * Equiv.swap 0 (Fin.last n)))) 0 = (e σ).1 at hsymm
    rw [Equiv.symm_apply_apply] at hsymm; simpa [Equiv.Perm.mul_apply] using hsymm.symm
  have hcard :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ pred (σ (Fin.last n))).card =
        (Finset.univ.filter pred).card * Nat.factorial n := by
    have hbij : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
          pred (σ (Fin.last n))).card =
        (Finset.univ.filter fun q : Fin (n + 1) × Equiv.Perm (Fin n) ↦ pred q.1).card := by
      refine Finset.card_bij (fun σ _ ↦ e σ) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; rwa [he_fst]
      · intro q hq; refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; simpa [← he_fst] using hq
    have hprod : (Finset.univ.filter fun q : Fin (n + 1) × Equiv.Perm (Fin n) ↦ pred q.1) =
        (Finset.univ.filter pred) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n))) := by
      ext ⟨i, π⟩; simp
    rw [hbij, hprod, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [permPredictiveContour_def, conformalPredictiveContour_def]
  change (((Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
      ρ (Fin.init (z_aug ∘ σ)) ((z_aug ∘ σ) (Fin.last n)) ≤ ρ z z_next).card : ℕ) : ℝ) /
      (Nat.factorial (n + 1) : ℝ) =
    (((Finset.univ.filter pred).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  simp_rw [hterm]; rw [hcard, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Negative distance-to-sample-mean conformity ranking
`ρ(z^n, y) = -dist(n⁻¹ • ∑_{j=1}^n z_j, y)` on a real seminormed module. -/
def distToSampleMeanRanking {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (z : Fin n → E) (y : E) : ℝ := -dist ((n : ℝ)⁻¹ • ∑ j : Fin n, z j) y

lemma distToSampleMeanRanking_def {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (z : Fin n → E) (y : E) :
    distToSampleMeanRanking z y = -dist ((n : ℝ)⁻¹ • ∑ j : Fin n, z j) y := by rfl

/-- `distToSampleMeanRanking` is symmetric under all permutations of its first `n`-tuple
argument. -/
theorem isFirstArgSymmetric_distToSampleMeanRanking {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] : IsFirstArgSymmetric (distToSampleMeanRanking (E := E) (n := n)) := by
  rw [isFirstArgSymmetric_iff]; intro σ z y
  simp only [distToSampleMeanRanking_def, Function.comp_apply, Equiv.sum_comp σ z]

/-- Evaluated at the sample mean `n⁻¹ • ∑ j, z j`, `conformalPredictiveContour` under
`distToSampleMeanRanking` equals `1`, hence forms a possibility contour on `E`. -/
theorem isPossibilityContour_conformal_distToSampleMean {E : Type*} [SeminormedAddCommGroup E]
    [Module ℝ E] (z : Fin n → E) :
    conformalPredictiveContour distToSampleMeanRanking z ((n : ℝ)⁻¹ • ∑ j : Fin n, z j) = 1 ∧
      IsPossibilityContour (conformalPredictiveContour distToSampleMeanRanking z) := by
  classical
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h01 : ∀ y : E, 0 ≤ conformalPredictiveContour distToSampleMeanRanking z y ∧
      conformalPredictiveContour distToSampleMeanRanking z y ≤ 1 := fun y ↦ by
    rw [conformalPredictiveContour_def]; dsimp only
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
  set y₀ : E := (n : ℝ)⁻¹ • ∑ j : Fin n, z j
  let z_aug : Fin (n + 1) → E := Fin.snoc (α := fun _ ↦ E) z y₀
  have hy₀ : conformalPredictiveContour distToSampleMeanRanking z y₀ = 1 := by
    rw [conformalPredictiveContour_def]
    change (((Finset.univ.filter fun i : Fin (n + 1) ↦
      distToSampleMeanRanking (i.removeNth z_aug) (z_aug i) ≤
        distToSampleMeanRanking z y₀).card : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1
    have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦
        distToSampleMeanRanking (i.removeNth z_aug) (z_aug i) ≤
          distToSampleMeanRanking z y₀) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, distToSampleMeanRanking_def, y₀,
        dist_self, neg_zero, neg_nonpos, dist_nonneg]
    rw [hfilt, Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne']
  exact ⟨hy₀, isPossibilityContour_of_exists_eq_one h01 ⟨y₀, hy₀⟩⟩

private lemma card_sublevel_self_rank_le {ι : Type*} [Fintype ι] (s : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    (by classical exact (Finset.univ.filter fun m : ι ↦
        ((Finset.univ.filter fun k : ι ↦ s k ≤ s m).card : ℝ) ≤ c).card) ≤ ⌊c⌋₊ := by
  classical
  let S := Finset.univ.filter fun m : ι ↦
    ((Finset.univ.filter fun k : ι ↦ s k ≤ s m).card : ℝ) ≤ c
  refine Nat.le_floor ?_; change (S.card : ℝ) ≤ c
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hc
  · obtain ⟨m₀, hm₀S, hm₀_max⟩ := S.exists_max_image s hS
    have hsub : S ⊆ Finset.univ.filter fun k : ι ↦ s k ≤ s m₀ := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm₀_max k hk
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (Finset.mem_filter.mp hm₀S).2

/-- Finite-sample discrete-grid strong validity of conformal prediction under any exchangeable
joint probability distribution `P` on `Fin (n + 1) → Z` (`⌊α (n + 1)⌋₊ / (n + 1)` bound). -/
theorem measureReal_conformalPredictiveContour_le_div_natFloor [MeasurableSpace Z]
    {P : Measure (Fin (n + 1) → Z)} [IsProbabilityMeasure P]
    (hexch : ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun w ↦ w ∘ σ) = P)
    {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (hmeas : Measurable fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {w : Fin (n + 1) → Z |
        conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α} ≤
      (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  let s : (Fin (n + 1) → Z) → Fin (n + 1) → ℝ := fun w i ↦ ρ (i.removeNth w) (w i)
  have hs_meas : ∀ i : Fin (n + 1), Measurable fun w : Fin (n + 1) → Z ↦ s w i := fun i ↦ by
    change Measurable ((fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2) ∘
      fun w : Fin (n + 1) → Z ↦ (i.removeNth w, w i))
    exact hmeas.comp ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)).prodMk
      (measurable_pi_apply i))
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  let E : Set (Fin (n + 1) → Z) :=
    {w | conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α}
  have hE_eq : ∀ w : Fin (n + 1) → Z, w ∈ E ↔
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ s w i ≤ s w (Fin.last n)).card : ℝ) ≤
        α * ((n + 1 : ℕ) : ℝ) := fun w ↦ by
    simp only [E, Set.mem_ofPred_eq, conformalPredictiveContour_def, Fin.snoc_init_self,
      ← init_eq_removeNth_last, s]
    exact div_le_iff₀ hn_pos
  have hE_meas : MeasurableSet E := by
    have hcard_eq : (fun w : Fin (n + 1) → Z ↦
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ s w i ≤ s w (Fin.last n)).card : ℝ)) =
        fun w ↦ ∑ i : Fin (n + 1), if s w i ≤ s w (Fin.last n) then (1 : ℝ) else 0 := by
      ext w; simp [Finset.sum_boole]
    have hcm : Measurable fun w : Fin (n + 1) → Z ↦
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ s w i ≤ s w (Fin.last n)).card : ℝ) := by
      rw [hcard_eq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite (measurableSet_le (hs_meas i) (hs_meas (Fin.last n)))
          measurable_const measurable_const
    have hEq : E = {w : Fin (n + 1) → Z |
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ s w i ≤ s w (Fin.last n)).card : ℝ) ≤
          α * ((n + 1 : ℕ) : ℝ)} := Set.ext hE_eq
    rw [hEq]; exact measurableSet_le hcm measurable_const
  let τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)) := fun m ↦ Fin.cycleIcc m (Fin.last n)
  have hτ_last : ∀ m : Fin (n + 1), τ m (Fin.last n) = m := fun m ↦
    Fin.cycleIcc_of_last (Fin.le_last m)
  have hτ_meas : ∀ m : Fin (n + 1), Measurable fun w : Fin (n + 1) → Z ↦ w ∘ τ m := fun m ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ m i)
  have hτ_real : ∀ m : Fin (n + 1), P.real ((fun w ↦ w ∘ τ m) ⁻¹' E) = P.real E := fun m ↦ by
    rw [Measure.real, ← Measure.map_apply (hτ_meas m) hE_meas, hexch (τ m), ← Measure.real]
  have hpt : ∀ w : Fin (n + 1) → Z,
      (Finset.univ.filter fun m : Fin (n + 1) ↦ w ∘ τ m ∈ E).card ≤
        ⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ := fun w ↦ by
    have hmem_iff : ∀ m : Fin (n + 1), w ∘ τ m ∈ E ↔
        ((Finset.univ.filter fun k : Fin (n + 1) ↦ s w k ≤ s w m).card : ℝ) ≤
          α * ((n + 1 : ℕ) : ℝ) := fun m ↦ by
      rw [hE_eq (w ∘ τ m)]
      have hcard_perm :
          (Finset.univ.filter fun i : Fin (n + 1) ↦
              s (w ∘ τ m) i ≤ s (w ∘ τ m) (Fin.last n)).card =
            (Finset.univ.filter fun k : Fin (n + 1) ↦ s w k ≤ s w m).card := by
        simp_rw [s, removeNth_comp_perm_eq hρ w (τ m), hτ_last m]
        exact Finset.card_bij (fun i _ ↦ τ m i) (fun i hi ↦ by simpa using hi)
          (fun _ _ _ _ h ↦ (τ m).injective h)
          (fun k hk ↦ ⟨(τ m).symm k, by simpa using hk, (τ m).apply_symm_apply k⟩)
      rw [hcard_perm]
    simp_rw [hmem_iff]; exact card_sublevel_self_rank_le (s w) (mul_nonneg hα.1 hn_pos.le)
  have hint : ∀ m : Fin (n + 1),
      Integrable (((fun w ↦ w ∘ τ m) ⁻¹' E).indicator (1 : (Fin (n + 1) → Z) → ℝ)) P :=
    fun m ↦ (integrable_const (1 : ℝ)).indicator (hE_meas.preimage (hτ_meas m))
  have hsum : ((n + 1 : ℕ) : ℝ) * P.real E =
      ∫ w, (∑ m : Fin (n + 1),
        ((fun w' ↦ w' ∘ τ m) ⁻¹' E).indicator (1 : (Fin (n + 1) → Z) → ℝ) w) ∂P := by
    rw [show ((n + 1 : ℕ) : ℝ) * P.real E =
          ∑ m : Fin (n + 1), P.real ((fun w ↦ w ∘ τ m) ⁻¹' E) by simp [hτ_real],
      Finset.sum_congr rfl fun m _ ↦
        (integral_indicator_one (hE_meas.preimage (hτ_meas m))).symm,
      ← integral_finsetSum Finset.univ fun m _ ↦ hint m]
  have hle : ∫ w, (∑ m : Fin (n + 1),
      ((fun w' ↦ w' ∘ τ m) ⁻¹' E).indicator (1 : (Fin (n + 1) → Z) → ℝ) w) ∂P ≤
      (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) := by
    simpa using integral_mono (integrable_finsetSum Finset.univ fun m _ ↦ hint m)
      (integrable_const _) fun w ↦ by
        simpa [Set.indicator_apply, Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr (hpt w)
  rw [le_div_iff₀ hn_pos, mul_comm]; linarith

/-- Finite-sample conformal strong validity `P{ π_{Z^n}(Z_{n+1}) ≤ α } ≤ α` under any exchangeable
joint probability distribution `P` on `Fin (n + 1) → Z`. -/
theorem measureReal_conformalPredictiveContour_le [MeasurableSpace Z]
    {P : Measure (Fin (n + 1) → Z)} [IsProbabilityMeasure P]
    (hexch : ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun w ↦ w ∘ σ) = P)
    {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (hmeas : Measurable fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {w : Fin (n + 1) → Z |
        conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α} ≤ α := by
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  exact (measureReal_conformalPredictiveContour_le_div_natFloor hexch hρ hmeas hα).trans
    ((div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hα.1 hn_pos.le)))

/-- Finite-sample conformal strong validity under any independent identically distributed product
law `Measure.pi (fun _ : Fin (n + 1) ↦ P₀)`. -/
theorem measureReal_conformalPredictiveContour_pi_le [MeasurableSpace Z] (P₀ : Measure Z)
    [IsProbabilityMeasure P₀] {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (hmeas : Measurable fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin (n + 1) ↦ P₀).real {w : Fin (n + 1) → Z |
        conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α} ≤
      (⌊α * ((n + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ) ∧
      (Measure.pi fun _ : Fin (n + 1) ↦ P₀).real {w : Fin (n + 1) → Z |
        conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α} ≤ α := by
  have hexch : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (Measure.pi fun _ : Fin (n + 1) ↦ P₀).map (fun w ↦ w ∘ σ) =
        Measure.pi fun _ : Fin (n + 1) ↦ P₀ :=
    fun σ ↦ isGroupInvariantLaw_domMulAct_pi P₀ (DomMulAct.mk σ)
  exact ⟨measureReal_conformalPredictiveContour_le_div_natFloor hexch hρ hmeas hα,
    measureReal_conformalPredictiveContour_le hexch hρ hmeas hα⟩

/-- Bridge from `TauCeti.Probability.ExchangeableAt` to finite-sample conformal strong validity on
`TauCeti.Probability.prefixLaw`. -/
theorem measureReal_conformalPredictiveContour_prefixLaw_le [MeasurableSpace Z]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → Z} (hexch : TauCeti.Probability.ExchangeableAt μ X (n + 1))
    (hX : ∀ i : Fin (n + 1), AEMeasurable (X i.val) μ)
    {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (hmeas : Measurable fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (TauCeti.Probability.prefixLaw μ X (n + 1)).real {w : Fin (n + 1) → Z |
        conformalPredictiveContour ρ (Fin.init w) (w (Fin.last n)) ≤ α} ≤ α := by
  have : IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X (n + 1)) := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hX) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hinv : ∀ σ : Equiv.Perm (Fin (n + 1)),
      (TauCeti.Probability.prefixLaw μ X (n + 1)).map (fun w ↦ w ∘ σ) =
        TauCeti.Probability.prefixLaw μ X (n + 1) :=
    fun σ ↦ isGroupInvariantLaw_domMulAct_prefixLaw hexch hX (DomMulAct.mk σ)
  exact measureReal_conformalPredictiveContour_le hinv hρ hmeas hα

end ConformalPrediction

end Papers.arxiv_2507_09007
