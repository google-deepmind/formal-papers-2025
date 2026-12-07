module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ObstacleOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semismooth Newton Differentiability for the Geodesic Obstacle Problem

Formalization under standard Lean axioms of semismooth Newton differentiability
(`IsNewtonDifferentiableAt`) for the Moreau–Yosida penalized obstacle geodesic problem in Section
6.2 of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`) on `H1Curve T d = H¹((0, T); ℝ^d)` and
`TangentH1Curve T d hT P γStar`.

## Main declarations

- **Euclidean and covariantly back-transported semismoothness**:
  `isNewtonDifferentiableAt_obstaclePenaltyDerivCLM`,
  `isNewtonDifferentiableAt_obstacleTransportedDerivCLM`.
- **North-pole spherical cap semismoothness & transverse cap-crossing `S²` witness**:
  `isNewtonDifferentiableAt_northPoleCap_transported`, `capCrossingCurve`,
  `capCrossingCurve_mem_sphere`, `contDiff_capCrossingCurve`, `capCrossingCurve_zero`,
  `capCrossingCurve_one`, `capCrossingCurve_half`, `capCrossingCurve_contact`,
  `isNewtonDifferentiableAt_northPoleCap_capCrossing`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.2 (lines 846–893).

## Formalization Notes

- Both `isNewtonDifferentiableAt_obstaclePenaltyDerivCLM` and
  `isNewtonDifferentiableAt_obstacleTransportedDerivCLM` hold unconditionally on `H1Curve T d`
  (`0 < T`) without active-set measure restrictions, using compact active-shell volume decay for
  the pointwise constraint terms and `L²` Cauchy–Schwarz velocity bounds
  (`integral_norm_h1CurveVel_mul_le`) for the connection terms.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

section ObstacleSemismoothCLM

/-! ### Semismooth Newton differentiability on `H1Curve T d` (Section 6.2) -/

private lemma ae_uIoc_of_ae_Ioo_semi {T : ℝ} (hT : 0 < T) {E : Type*} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → f t = g t := by
  have h1 : ∀ᵐ t ∂volume.restrict (Set.uIoc (0 : ℝ) T), f t = g t := by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact h
  exact (ae_restrict_iff' measurableSet_uIoc).mp h1

private theorem fderiv2_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P) (x v w : E) :
    fderiv ℝ (fderiv ℝ P) x v w = fderiv ℝ (fderiv ℝ P) x w v :=
  ((hP.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w

private theorem norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hy : y ∈ segment ℝ x z) : ‖y - x‖ ≤ ‖z - x‖ := by
  rcases hy with ⟨a, b, _, hb, hab, rfl⟩
  have ha1 : a = 1 - b := by linarith
  subst ha1
  have hEq : (1 - b) • x + b • z - x = b • (z - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hEq, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem mvt_diff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) {x₀ x : E}
    {M : ℝ} (hbd : ∀ y ∈ segment ℝ x₀ x, ‖fderiv ℝ g y‖ ≤ M) :
    ‖g x - g x₀‖ ≤ M * ‖x - x₀‖ :=
  (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    hbd (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)

private theorem mvt_fderiv_rem_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) {x₀ x : E}
    {ε : ℝ} (hmod : ∀ y ∈ segment ℝ x₀ x, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ ε) :
    ‖g x - g x₀ - fderiv ℝ g x (x - x₀)‖ ≤ ε * ‖x - x₀‖ :=
  (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fderiv ℝ g) (φ := fderiv ℝ g x)
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    hmod (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)

private theorem exists_uniform_modulus_on_h1Curve {T : ℝ} (hT : 0 < T) {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] (G : EuclideanSpace ℝ (Fin d) → F) (hG : Continuous G)
    (γStar : H1Curve T d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : Set.Icc (0 : ℝ) T, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < δ →
      ‖G (h1CurveVal hT γStar t + v) - G (h1CurveVal hT γStar t)‖ < ε := by
  let H : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖G (h1CurveVal hT γStar q.1 + q.2) - G (h1CurveVal hT γStar q.1)‖
  have hH : Continuous H :=
    ((hG.comp ((h1CurveVal hT γStar).continuous.comp continuous_fst |>.add continuous_snd)).sub
      (hG.comp ((h1CurveVal hT γStar).continuous.comp continuous_fst))).norm
  have h0 : ∀ t : Set.Icc (0 : ℝ) T, ∃ r > 0, ∃ s ∈ 𝓝 t,
      ∀ t' ∈ s, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < r → H (t', v) < ε := fun t ↦ by
    have hMem : H ⁻¹' Set.Iio ε ∈ 𝓝 (t, (0 : EuclideanSpace ℝ (Fin d))) :=
      hH.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [H] using hε))
    rw [nhds_prod_eq] at hMem
    obtain ⟨s, hs, u, hu, hsu⟩ := Filter.mem_prod_iff.mp hMem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨r, hr, s, hs, fun t' ht' v hv ↦ hsu ⟨ht', hball (by simpa [dist_zero_right] using hv)⟩⟩
  choose r hr s hs hbound using h0
  let : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨I, hI⟩ := isCompact_univ.elim_nhds_subcover s (fun t _ ↦ hs t)
  by_cases hIne : I.Nonempty
  · refine ⟨I.inf' hIne r, (Finset.lt_inf'_iff hIne).mpr fun t _ ↦ hr t, fun t' v hv ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hI.2 (Set.mem_univ t')) with ⟨t, htI, hts⟩
    exact hbound t t' hts v (hv.trans_le (Finset.inf'_le r htI))
  · refine ⟨1, one_pos, fun t' _ _ ↦ ?_⟩
    exfalso
    rcases Set.mem_iUnion₂.mp (hI.2 (Set.mem_univ t')) with ⟨t, htI, _⟩
    exact hIne ⟨t, htI⟩

private theorem exists_uniform_bound_near_h1Curve {T : ℝ} (hT : 0 < T) {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] (G : EuclideanSpace ℝ (Fin d) → F) (hG : Continuous G)
    (γStar : H1Curve T d) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Set.Icc (0 : ℝ) T, ∀ v : EuclideanSpace ℝ (Fin d),
      ‖v‖ < δ → ‖G (h1CurveVal hT γStar t + v)‖ ≤ M := by
  obtain ⟨δ, hδ, hmod⟩ := exists_uniform_modulus_on_h1Curve hT G hG γStar one_pos
  let : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcomp : IsCompact
      ((fun t : Set.Icc (0 : ℝ) T ↦ G (h1CurveVal hT γStar t)) '' Set.univ) :=
    isCompact_univ.image (hG.comp (h1CurveVal hT γStar).continuous)
  obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
  refine ⟨δ, hδ, max C 0 + 1, by positivity, fun t v hv ↦ ?_⟩
  have hbase : ‖G (h1CurveVal hT γStar t)‖ ≤ max C 0 :=
    (hC _ (Set.mem_image_of_mem _ (Set.mem_univ t))).trans (le_max_left _ _)
  calc ‖G (h1CurveVal hT γStar t + v)‖
      = ‖(G (h1CurveVal hT γStar t + v) - G (h1CurveVal hT γStar t)) +
          G (h1CurveVal hT γStar t)‖ := by congr 1; abel
    _ ≤ ‖G (h1CurveVal hT γStar t + v) - G (h1CurveVal hT γStar t)‖ +
          ‖G (h1CurveVal hT γStar t)‖ := norm_add_le _ _
    _ ≤ 1 + max C 0 := add_le_add (hmod t v hv).le hbase
    _ = max C 0 + 1 := add_comm _ _

private theorem abs_posPart_sub_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  simp_rw [posPart_def]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private theorem posPart_newtonRemainder_eq_zero (s u uStar : ℝ)
    (h : uStar = 0 ∨ (0 < u ∧ 0 < uStar) ∨ (u < 0 ∧ uStar < 0)) :
    posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar) = 0 := by
  rcases h with rfl | ⟨hu, huStar⟩ | ⟨hu, huStar⟩
  · simp only [sub_zero, posPart_def, max_self, posPartNewtonDeriv_def]
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · simp [hlt, max_eq_left hlt.le]
    · simp
    · simp [not_lt.mpr hgt.le, hgt, max_eq_right hgt.le]
  · simp [posPartNewtonDeriv_def, posPart_def, not_lt.mpr hu.le, hu,
      max_eq_right hu.le, max_eq_right huStar.le]
  · simp [posPartNewtonDeriv_def, posPart_def, hu, max_eq_left hu.le, max_eq_left huStar.le]

private theorem abs_le_sub_of_posPart_newtonRemainder_ne_zero (s u uStar : ℝ)
    (hne : posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar) ≠ 0) :
    0 < |uStar| ∧ |uStar| ≤ |u - uStar| := by
  have huStar_ne : uStar ≠ 0 := fun h0 ↦
    hne (posPart_newtonRemainder_eq_zero s u uStar (Or.inl h0))
  refine ⟨abs_pos.mpr huStar_ne, ?_⟩
  rcases lt_or_gt_of_ne huStar_ne with huStar_neg | huStar_pos
  · have hu_nonneg : 0 ≤ u := by
      by_contra hu_neg
      exact hne (posPart_newtonRemainder_eq_zero s u uStar
        (Or.inr (Or.inr ⟨not_le.mp hu_neg, huStar_neg⟩)))
    rw [abs_of_neg huStar_neg, abs_of_nonneg (by linarith)]; linarith
  · have hu_nonpos : u ≤ 0 := by
      by_contra hu_pos
      exact hne (posPart_newtonRemainder_eq_zero s u uStar
        (Or.inr (Or.inl ⟨not_le.mp hu_pos, huStar_pos⟩)))
    rw [abs_of_pos huStar_pos, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

private theorem abs_posPart_newtonRemainder_le (s u uStar : ℝ) :
    |posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar)| ≤
      (max 1 |s| + 1) * |u - uStar| := by
  have h1 : |posPartNewtonDeriv s u * (u - uStar)| ≤ max 1 |s| * |u - uStar| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_posPartNewtonDeriv_le s u) (abs_nonneg _)
  calc |posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar)|
      ≤ |posPartNewtonDeriv s u * (u - uStar)| + |posPart u - posPart uStar| := abs_sub _ _
    _ ≤ max 1 |s| * |u - uStar| + 1 * |u - uStar| :=
        add_le_add h1 (by simpa only [one_mul] using abs_posPart_sub_le u uStar)
    _ = (max 1 |s| + 1) * |u - uStar| := (add_mul _ _ _).symm

private theorem measurableSet_activeShell (T : ℝ) (g : C(Set.Icc (0 : ℝ) T, ℝ)) (η : ℝ) :
    MeasurableSet
      {t ∈ Set.Ioc (0 : ℝ) T |
        ∃ ht : t ∈ Set.Icc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η} := by
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ |g t|) := g.continuous.abs
  have hOpen : IsOpen {t : Set.Icc (0 : ℝ) T | 0 < |g t|} :=
    (isOpen_Ioi (a := (0 : ℝ))).preimage hcont
  have hClosed : IsClosed {t : Set.Icc (0 : ℝ) T | |g t| ≤ η} := isClosed_Iic.preimage hcont
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp hOpen
  have hEq :
      {t ∈ Set.Ioc (0 : ℝ) T | ∃ ht : t ∈ Set.Icc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η} =
        Set.Ioc (0 : ℝ) T ∩ ((U ∩ Set.Icc 0 T) ∩ ((Subtype.val : Set.Icc (0 : ℝ) T → ℝ) ''
          {t : Set.Icc (0 : ℝ) T | |g t| ≤ η})) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨htIoc, htIcc, hpos, hle⟩
      have hmemU : (⟨t, htIcc⟩ : Set.Icc (0 : ℝ) T) ∈ Subtype.val ⁻¹' U := by rwa [hU]
      exact ⟨htIoc, ⟨hmemU, htIcc⟩, t, htIcc, hle, rfl⟩
    · rintro ⟨htIoc, ⟨htU, _⟩, s, hsIcc, hle, rfl⟩
      have hpos : 0 < |g ⟨s, hsIcc⟩| := by
        change (⟨s, hsIcc⟩ : Set.Icc (0 : ℝ) T) ∈ {t : Set.Icc (0 : ℝ) T | 0 < |g t|}
        rw [← hU]; exact htU
      exact ⟨htIoc, hsIcc, hpos, hle⟩
  rw [hEq]
  have hClosedR : IsClosed ((Subtype.val : Set.Icc (0 : ℝ) T → ℝ) ''
      {t : Set.Icc (0 : ℝ) T | |g t| ≤ η}) :=
    (Topology.IsClosedEmbedding.subtypeVal isClosed_Icc).isClosed_iff_image_isClosed.mp hClosed
  exact measurableSet_Ioc.inter
    ((hUo.measurableSet.inter measurableSet_Icc).inter hClosedR.measurableSet)

private theorem tendsto_volume_activeShell (T : ℝ) (g : C(Set.Icc (0 : ℝ) T, ℝ)) :
    Tendsto
      (fun η : ℝ ↦ (volume
        {t ∈ Set.Ioc (0 : ℝ) T |
          ∃ ht : t ∈ Set.Icc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η}).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S : ℝ → Set ℝ := fun η ↦
    {t ∈ Set.Ioc (0 : ℝ) T | ∃ ht : t ∈ Set.Icc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η}
  let Sn : ℕ → Set ℝ := fun n ↦ S (1 / ((n : ℝ) + 1))
  have hSn_anti : Antitone Sn := fun m n hmn t ht ↦ by
    rcases ht.2 with ⟨htIcc, hpos, hle⟩
    exact ⟨ht.1, htIcc, hpos, hle.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩
  have hSn_fin : ∀ n : ℕ, volume (Sn n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun t ht ↦ ht.1)
  have hInter_empty : (⋂ n : ℕ, Sn n) = ∅ := by
    ext t; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hAll
    obtain ⟨_, _, hpos, _⟩ := hAll 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨_, _, _, hle⟩ := hAll n
    linarith
  have hLim : Tendsto (fun n : ℕ ↦ (volume (Sn n)).toReal) atTop (𝓝 0) := by
    have hMeas := tendsto_measure_iInter_atTop (s := Sn)
      (fun n ↦ (measurableSet_activeShell T g (1 / ((n : ℝ) + 1))).nullMeasurableSet)
      hSn_anti ⟨0, hSn_fin 0⟩
    rw [hInter_empty, measure_empty] at hMeas
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMeas
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim) ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun η hη_pos hη_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hη_lt
  have hsub : S η ⊆ Sn N := fun t ht ↦ by
    rcases ht.2 with ⟨htIcc, hpos, hle⟩
    exact ⟨ht.1, htIcc, hpos, hle.trans hη_lt.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (hSn_fin N) (measure_mono hsub)).trans_lt ?_
  have hdist := hN N le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist

private theorem norm_integral_Ioc_split_shell {T C : ℝ} (hT : 0 < T) {S : Set ℝ} {f : ℝ → ℝ}
    (hfInt : IntervalIntegrable f volume 0 T) (hS : MeasurableSet S)
    (hSsub : S ⊆ Set.Ioc (0 : ℝ) T)
    (hZero : ∀ t ∈ Set.Ioc (0 : ℝ) T, t ∉ S → f t = 0)
    (hBound : ∀ t ∈ Set.Ioc (0 : ℝ) T, t ∈ S → |f t| ≤ C) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ C * (volume S).toReal := by
  have hf : IntegrableOn f (Set.Ioc (0 : ℝ) T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hfInt
  have hfu : IntegrableOn f (Set.uIoc (0 : ℝ) T) volume := by rwa [Set.uIoc_of_le hT.le]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
  rw [Set.uIoc_of_le hT.le]
  have hVol : volume (Set.Ioc (0 : ℝ) T) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hgInt : IntegrableOn (S.indicator fun _ ↦ C) (Set.Ioc (0 : ℝ) T) volume :=
    (integrableOn_const (hs := hVol)).indicator hS
  have hle : (fun t ↦ ‖f t‖) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T)] S.indicator fun _ ↦ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases htS : t ∈ S
    · simpa [Set.indicator_of_mem htS, Real.norm_eq_abs] using hBound t ht htS
    · simp [Set.indicator_of_notMem htS, hZero t ht htS]
  calc ∫ t in Set.Ioc (0 : ℝ) T, ‖f t‖
      ≤ ∫ t in Set.Ioc (0 : ℝ) T, S.indicator (fun _ ↦ C) t :=
        setIntegral_mono_ae_restrict hf.norm hgInt hle
    _ = ∫ t in Set.Ioc (0 : ℝ) T ∩ S, C := setIntegral_indicator hS
    _ = C * (volume S).toReal := by
        rw [Set.inter_eq_self_of_subset_right hSsub, setIntegral_const, smul_eq_mul, mul_comm,
          Measure.real]

private theorem isNewtonDifferentiableAt_of_apply_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : X → StrongDual ℝ Y} {W' : X → X →L[ℝ] StrongDual ℝ Y} {xStar : X}
    (h : ∀ ε > 0, ∀ᶠ x in 𝓝 xStar, ∀ y : Y,
      |W' x (x - xStar) y - (W x y - W xStar y)| ≤ ε * ‖x - xStar‖ * ‖y‖) :
    IsNewtonDifferentiableAt W W' xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h ε hε] with x hx
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _)) fun y ↦ by
    simpa [Real.norm_eq_abs, mul_assoc] using hx y

private theorem single_obstacle_semismooth_bound {T : ℝ} (hT : 0 < T) (s : ℝ) {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 2 g) (γStar : H1Curve T d) :
    ∀ ε > 0, ∀ᶠ γ : H1Curve T d in 𝓝 γStar, ∀ φ : H1Curve T d,
      |∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        posPart (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t) -
        (posPart (g (h1CurveExtVal hT γ t)) *
            fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
          posPart (g (h1CurveExtVal hT γStar t)) *
            fderiv ℝ g (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)))| ≤
        ε * ‖γ - γStar‖ * ‖φ‖ := by
  intro ε hε
  let E := EuclideanSpace ℝ (Fin d)
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) le_rfl
  obtain ⟨δ₁, hδ₁, Mg, hMg0, hMg⟩ := exists_uniform_bound_near_h1Curve hT g hg.continuous γStar
  obtain ⟨δ₂, hδ₂, MDg, hMDg0, hMDg⟩ :=
    exists_uniform_bound_near_h1Curve hT (fderiv ℝ g) (hg.continuous_fderiv (by simp)) γStar
  obtain ⟨δ₃, hδ₃, MD2g, hMD2g0, hMD2g⟩ :=
    exists_uniform_bound_near_h1Curve hT (fderiv ℝ (fderiv ℝ g))
      (hDg.continuous_fderiv one_ne_zero) γStar
  let CS : ℝ := max (TauCeti.sobolevIntervalConst T) 1
  have hCS_pos : 0 < CS := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hExt_bd : ∀ (u : H1Curve T d) (t : ℝ), ‖h1CurveExtVal hT u t‖ ≤ CS * ‖u‖ := fun u t ↦
    (norm_h1CurveExtVal_le hT u t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hVal_bd : ∀ (u : H1Curve T d) (t : Set.Icc (0 : ℝ) T), ‖h1CurveVal hT u t‖ ≤ CS * ‖u‖ :=
    fun u t ↦ by simpa [h1CurveExtVal_of_mem hT u t.2] using hExt_bd u t.1
  let C_T : ℝ := max T 1
  have hCT : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ε / (4 * C_T * ((max 1 |s| + 1) * MDg * CS ^ 2 * 2 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₄, hδ₄, hmod1⟩ := exists_uniform_modulus_on_h1Curve hT (fderiv ℝ g)
    (hg.continuous_fderiv (by simp)) γStar hη
  let η₂ : ℝ := ε / (4 * C_T * (2 * Mg * CS ^ 2 + 1))
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨δ₅, hδ₅, hmod2⟩ :=
    exists_uniform_modulus_on_h1Curve hT (fderiv ℝ (fderiv ℝ g))
      (hDg.continuous_fderiv one_ne_zero) γStar hη₂
  let gStarC : C(Set.Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ g (h1CurveVal hT γStar t),
    hg.continuous.comp (h1CurveVal hT γStar).continuous⟩
  have hShellLim := tendsto_volume_activeShell T gStarC
  let C_shell : ℝ := (max 1 |s| + 1) * MDg * MDg * CS ^ 2 + 1
  have hCS0 : 0 < C_shell := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds] at hShellLim
  obtain ⟨δ_shell, hδ_shell, hShell⟩ := hShellLim (ε / (4 * C_shell)) (by positivity)
  let δ_main : ℝ := min (min (δ₁ / CS) (min (δ₂ / CS) (δ₃ / CS)))
    (min (min (δ₄ / CS) (δ₅ / CS))
      (min (δ_shell / ((MDg + 1) * CS)) (ε / (4 * C_T * (MDg * MD2g * CS ^ 3 + 1)))))
  have hδ_main : 0 < δ_main := by positivity
  filter_upwards [Metric.ball_mem_nhds γStar hδ_main] with γ hγ_ball φ
  rw [Metric.mem_ball, dist_eq_norm] at hγ_ball
  have hγ_δ1 : CS * ‖γ - γStar‖ < δ₁ := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hγ_δ2 : CS * ‖γ - γStar‖ < δ₂ := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ_δ3 : CS * ‖γ - γStar‖ < δ₃ := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hγ_δ4 : CS * ‖γ - γStar‖ < δ₄ := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hγ_δ5 : CS * ‖γ - γStar‖ < δ₅ := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hγ_shell : ‖γ - γStar‖ < δ_shell / ((MDg + 1) * CS) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_quad : ‖γ - γStar‖ < ε / (4 * C_T * (MDg * MD2g * CS ^ 3 + 1)) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  by_cases hEqγ : γ = γStar
  · subst hEqγ; simp
  have hDistPos : 0 < ‖γ - γStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEqγ)
  have hγVal_dist : ∀ t : Set.Icc (0 : ℝ) T,
      ‖h1CurveVal hT γ t - h1CurveVal hT γStar t‖ ≤ CS * ‖γ - γStar‖ := fun t ↦ by
    simpa only [h1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
      hVal_bd (γ - γStar) t
  have hSeg_bound : ∀ t : Set.Icc (0 : ℝ) T,
      ∀ y ∈ segment ℝ (h1CurveVal hT γStar t) (h1CurveVal hT γ t),
      ‖fderiv ℝ g y‖ ≤ MDg ∧ ‖fderiv ℝ g y - fderiv ℝ g (h1CurveVal hT γ t)‖ ≤ 2 * η ∧
        ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γ t)‖ ≤ 2 * η₂ := by
    intro t y hy
    have hySub := norm_sub_le_of_mem_segment hy
    refine ⟨?_, ?_, ?_⟩
    · simpa [add_sub_cancel] using hMDg t (y - h1CurveVal hT γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ2))
    · have h1 := hmod1 t (y - h1CurveVal hT γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ4))
      have h2 := hmod1 t (h1CurveVal hT γ t - h1CurveVal hT γStar t)
        ((hγVal_dist t).trans_lt hγ_δ4)
      simp only [add_sub_cancel] at h1 h2
      calc _ = ‖(fderiv ℝ g y - fderiv ℝ g (h1CurveVal hT γStar t)) -
              (fderiv ℝ g (h1CurveVal hT γ t) - fderiv ℝ g (h1CurveVal hT γStar t))‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ g y - fderiv ℝ g (h1CurveVal hT γStar t)‖ +
              ‖fderiv ℝ g (h1CurveVal hT γ t) - fderiv ℝ g (h1CurveVal hT γStar t)‖ :=
            norm_sub_le _ _
        _ ≤ η + η := add_le_add h1.le h2.le
        _ = 2 * η := (two_mul η).symm
    · have h1 := hmod2 t (y - h1CurveVal hT γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ5))
      have h2 := hmod2 t (h1CurveVal hT γ t - h1CurveVal hT γStar t)
        ((hγVal_dist t).trans_lt hγ_δ5)
      simp only [add_sub_cancel] at h1 h2
      calc _ = ‖(fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γStar t)) -
              (fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γ t) -
                fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γStar t))‖ := by congr 1; abel
        _ ≤ ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γStar t)‖ +
              ‖fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γ t) -
                fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γStar t)‖ := norm_sub_le _ _
        _ ≤ η₂ + η₂ := add_le_add h1.le h2.le
        _ = 2 * η₂ := (two_mul η₂).symm
  let P1 : ℝ → ℝ := fun t ↦
    (posPartNewtonDeriv s (g (h1CurveExtVal hT γ t)) *
        (g (h1CurveExtVal hT γ t) - g (h1CurveExtVal hT γStar t)) -
      (posPart (g (h1CurveExtVal hT γ t)) - posPart (g (h1CurveExtVal hT γStar t)))) *
      fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)
  let P2 : ℝ → ℝ := fun t ↦
    posPartNewtonDeriv s (g (h1CurveExtVal hT γ t)) *
      (fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
        (g (h1CurveExtVal hT γ t) - g (h1CurveExtVal hT γStar t))) *
      fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)
  let P3 : ℝ → ℝ := fun t ↦
    posPart (g (h1CurveExtVal hT γStar t)) *
      (fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t)
          (h1CurveExtVal hT φ t) -
        (fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
          fderiv ℝ g (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)))
  let P4 : ℝ → ℝ := fun t ↦
    (posPart (g (h1CurveExtVal hT γ t)) - posPart (g (h1CurveExtVal hT γStar t))) *
      fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t)
        (h1CurveExtVal hT φ t)
  have hContValγ := continuous_h1CurveExtVal hT γ
  have hContValS := continuous_h1CurveExtVal hT γStar
  have hContValδ := continuous_h1CurveExtVal hT (γ - γStar)
  have hContValφ := continuous_h1CurveExtVal hT φ
  have hPosCont : Continuous posPart := continuous_posPart
  have hDfγ : ContinuousOn (fun t ↦ fderiv ℝ g (h1CurveExtVal hT γ t)
      (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
    (((hg.continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValφ).continuousOn
  have hP1Int : IntervalIntegrable P1 volume 0 T := by
    have hh : ContinuousOn (fun t ↦
        (g (h1CurveExtVal hT γ t) - g (h1CurveExtVal hT γStar t)) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((hg.continuous.comp hContValγ).sub (hg.continuous.comp hContValS)).continuousOn).mul hDfγ
    have hA := intervalIntegrable_posPartNewtonDeriv_mul hT s hg.continuous γ hh
    have hB : ContinuousOn (fun t ↦ (posPart (g (h1CurveExtVal hT γ t)) -
        posPart (g (h1CurveExtVal hT γStar t))) *
        fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      ((((hPosCont.comp hg.continuous).comp hContValγ).sub
        ((hPosCont.comp hg.continuous).comp hContValS)).continuousOn).mul hDfγ
    simpa only [P1, sub_mul, mul_assoc] using hA.sub hB.intervalIntegrable
  have hP2Int : IntervalIntegrable P2 volume 0 T := by
    have hh : ContinuousOn (fun t ↦
        (fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
          (g (h1CurveExtVal hT γ t) - g (h1CurveExtVal hT γStar t))) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((((hg.continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValδ).sub
        ((hg.continuous.comp hContValγ).sub (hg.continuous.comp hContValS))).continuousOn).mul hDfγ
    simpa only [P2, mul_assoc] using
      intervalIntegrable_posPartNewtonDeriv_mul hT s hg.continuous γ hh
  have hD2Cont : ContinuousOn (fun t ↦ fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t)
      (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
    ((((hDg.continuous_fderiv one_ne_zero).comp hContValγ).clm_apply
      hContValδ).clm_apply hContValφ).continuousOn
  have hP3Int : IntervalIntegrable P3 volume 0 T :=
    ((((hPosCont.comp hg.continuous).comp hContValS).continuousOn).mul
      (hD2Cont.sub (hDfγ.sub
        ((((hg.continuous_fderiv (by simp)).comp hContValS).clm_apply
          hContValφ).continuousOn)))).intervalIntegrable
  have hP4Int : IntervalIntegrable P4 volume 0 T :=
    (((((hPosCont.comp hg.continuous).comp hContValγ).sub
      ((hPosCont.comp hg.continuous).comp hContValS)).continuousOn).mul hD2Cont).intervalIntegrable
  have hIntEq : (∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        posPart (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t) -
        (posPart (g (h1CurveExtVal hT γ t)) *
            fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
          posPart (g (h1CurveExtVal hT γStar t)) *
            fderiv ℝ g (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)))) =
      (∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t) +
        (∫ t in (0 : ℝ)..T, P3 t) + (∫ t in (0 : ℝ)..T, P4 t) := by
    have hCongr : (∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
          fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        posPart (g (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ g) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t) -
        (posPart (g (h1CurveExtVal hT γ t)) *
            fderiv ℝ g (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
          posPart (g (h1CurveExtVal hT γStar t)) *
            fderiv ℝ g (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)))) =
        ∫ t in (0 : ℝ)..T, ((P1 t + P2 t) + P3 t) + P4 t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [P1, P2, P3, P4]; ring
    rw [hCongr, intervalIntegral.integral_add ((hP1Int.add hP2Int).add hP3Int) hP4Int,
      intervalIntegral.integral_add (hP1Int.add hP2Int) hP3Int,
      intervalIntegral.integral_add hP1Int hP2Int]
  let ηShell : ℝ := (MDg + 1) * CS * ‖γ - γStar‖
  have hηShell_pos : 0 < ηShell := mul_pos (by positivity) hDistPos
  have hηShell_lt : ηShell < δ_shell := by
    calc (MDg + 1) * CS * ‖γ - γStar‖
        < ((MDg + 1) * CS) * (δ_shell / ((MDg + 1) * CS)) :=
          mul_lt_mul_of_pos_left hγ_shell (by positivity)
      _ = δ_shell := mul_div_cancel₀ _ (by positivity)
  let S_act : Set ℝ := {t ∈ Set.Ioc (0 : ℝ) T |
    ∃ ht : t ∈ Set.Icc (0 : ℝ) T, 0 < |gStarC ⟨t, ht⟩| ∧ |gStarC ⟨t, ht⟩| ≤ ηShell}
  have hS_vol : (volume S_act).toReal < ε / (4 * C_shell) := by
    have hη_dist : dist ηShell 0 = ηShell := by rw [Real.dist_eq, sub_zero, abs_of_pos hηShell_pos]
    have hs := hShell hηShell_pos (hη_dist.trans_lt hηShell_lt)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hs
  have hDfγ_bd : ∀ t : Set.Icc (0 : ℝ) T, ‖fderiv ℝ g (h1CurveVal hT γ t)‖ ≤ MDg := fun t ↦ by
    simpa [add_sub_cancel] using hMDg t _ ((hγVal_dist t).trans_lt hγ_δ2)
  have hD2gγ_bd : ∀ t : Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γ t)‖ ≤ MD2g := fun t ↦ by
    simpa [add_sub_cancel] using hMD2g t _ ((hγVal_dist t).trans_lt hγ_δ3)
  have hP1_bound : |∫ t in (0 : ℝ)..T, P1 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hZero : ∀ t ∈ Set.Ioc (0 : ℝ) T, t ∉ S_act → P1 t = 0 := fun t ht hnS ↦ by
      have htIcc := Set.Ioc_subset_Icc_self ht
      by_contra hne
      simp only [P1, h1CurveExtVal_of_mem hT _ htIcc] at hne
      obtain ⟨hpos, hle⟩ := abs_le_sub_of_posPart_newtonRemainder_ne_zero _ _ _
        (left_ne_zero_of_mul hne)
      have hdiff : |g (h1CurveVal hT γ ⟨t, htIcc⟩) - g (h1CurveVal hT γStar ⟨t, htIcc⟩)| ≤
          ηShell :=
        (mvt_diff_le (hg.of_le one_le_two) (fun y hy ↦ (hSeg_bound ⟨t, htIcc⟩ y hy).1)).trans
          ((mul_le_mul (le_add_of_nonneg_right zero_le_one) (hγVal_dist ⟨t, htIcc⟩)
            (norm_nonneg _) (by positivity)).trans_eq (by ring))
      exact hnS ⟨ht, htIcc, hpos, hle.trans hdiff⟩
    have hB : ∀ t ∈ Set.Ioc (0 : ℝ) T, t ∈ S_act →
        |P1 t| ≤ C_shell * ‖γ - γStar‖ * ‖φ‖ := fun t ht _ ↦ by
      have htIcc := Set.Ioc_subset_Icc_self ht
      simp only [P1, h1CurveExtVal_of_mem hT _ htIcc]
      rw [abs_mul]
      have hmvt : |g (h1CurveVal hT γ ⟨t, htIcc⟩) - g (h1CurveVal hT γStar ⟨t, htIcc⟩)| ≤
          MDg * CS * ‖γ - γStar‖ :=
        ((mvt_diff_le (hg.of_le one_le_two) (fun y hy ↦ (hSeg_bound ⟨t, htIcc⟩ y hy).1)).trans
          (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, htIcc⟩) hMDg0)).trans_eq (by ring)
      have hφt : |fderiv ℝ g (h1CurveVal hT γ ⟨t, htIcc⟩) (h1CurveVal hT φ ⟨t, htIcc⟩)| ≤
          MDg * CS * ‖φ‖ :=
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDfγ_bd ⟨t, htIcc⟩)
          (hVal_bd φ ⟨t, htIcc⟩) (norm_nonneg _) hMDg0)).trans_eq (by ring)
      have hrem := (abs_posPart_newtonRemainder_le s (g (h1CurveVal hT γ ⟨t, htIcc⟩))
        (g (h1CurveVal hT γStar ⟨t, htIcc⟩))).trans (mul_le_mul_of_nonneg_left hmvt (by positivity))
      calc _ ≤ ((max 1 |s| + 1) * (MDg * CS * ‖γ - γStar‖)) * (MDg * CS * ‖φ‖) :=
            mul_le_mul hrem hφt (abs_nonneg _) (by positivity)
        _ ≤ C_shell * (‖γ - γStar‖ * ‖φ‖) := by
            rw [show ((max 1 |s| + 1) * (MDg * CS * ‖γ - γStar‖)) * (MDg * CS * ‖φ‖) =
              ((max 1 |s| + 1) * MDg * MDg * CS ^ 2) * (‖γ - γStar‖ * ‖φ‖) by ring]
            exact mul_le_mul_of_nonneg_right (by simp [C_shell])
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C_shell * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hsplit := norm_integral_Ioc_split_shell hT (C := C_shell * ‖γ - γStar‖ * ‖φ‖) hP1Int
      (measurableSet_activeShell T gStarC ηShell) (fun _ ht ↦ ht.1) hZero hB
    rw [Real.norm_eq_abs] at hsplit
    calc |∫ t in (0 : ℝ)..T, P1 t|
        ≤ (C_shell * ‖γ - γStar‖ * ‖φ‖) * (volume S_act).toReal := hsplit
      _ ≤ (C_shell * ‖γ - γStar‖ * ‖φ‖) * (ε / (4 * C_shell)) :=
          mul_le_mul_of_nonneg_left hS_vol.le (by positivity)
      _ = (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by have := hCS0.ne'; field_simp
  have hP2_bound : |∫ t in (0 : ℝ)..T, P2 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P2 t| ≤
        (max 1 |s| * (2 * η) * MDg * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        dsimp only [P2]
        simp only [h1CurveExtVal_of_mem hT _ ht, h1CurveVal_sub, ContinuousMap.coe_sub,
          Pi.sub_apply]
        rw [abs_mul, abs_mul]
        have hmvt : |fderiv ℝ g (h1CurveVal hT γ ⟨t, ht⟩) (h1CurveVal hT γ ⟨t, ht⟩ -
              h1CurveVal hT γStar ⟨t, ht⟩) -
              (g (h1CurveVal hT γ ⟨t, ht⟩) - g (h1CurveVal hT γStar ⟨t, ht⟩))| ≤
            (2 * η) * (CS * ‖γ - γStar‖) := by
          rw [abs_sub_comm]
          exact (mvt_fderiv_rem_le (hg.of_le one_le_two)
            (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).2.1)).trans
            (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) (by positivity))
        have hφt : |fderiv ℝ g (h1CurveVal hT γ ⟨t, ht⟩) (h1CurveVal hT φ ⟨t, ht⟩)| ≤
            MDg * (CS * ‖φ‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDfγ_bd ⟨t, ht⟩) (hVal_bd φ ⟨t, ht⟩) (norm_nonneg _) hMDg0)
        calc _ ≤ max 1 |s| * ((2 * η) * (CS * ‖γ - γStar‖)) * (MDg * (CS * ‖φ‖)) :=
              mul_le_mul (mul_le_mul (abs_posPartNewtonDeriv_le s _) hmvt (abs_nonneg _)
                (by positivity)) hφt (abs_nonneg _) (by positivity)
          _ = (max 1 |s| * (2 * η) * MDg * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : max 1 |s| * (2 * η) * MDg * CS ^ 2 * |T| ≤ ε / 4 := by
      have hDen : 0 < (max 1 |s| + 1) * MDg * CS ^ 2 * 2 + 1 := by positivity
      calc max 1 |s| * (2 * η) * MDg * CS ^ 2 * |T|
          = max 1 |s| * (2 * η) * MDg * CS ^ 2 * T := by rw [abs_of_pos hT]
        _ ≤ max 1 |s| * (2 * η) * MDg * CS ^ 2 * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = η * C_T * ((max 1 |s| * MDg * CS ^ 2) * 2) := by ring
        _ ≤ η * C_T * ((max 1 |s| + 1) * MDg * CS ^ 2 * 2) := by gcongr; linarith
        _ ≤ η * C_T * ((max 1 |s| + 1) * MDg * CS ^ 2 * 2 + 1) := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp
    calc _ ≤ (max 1 |s| * (2 * η) * MDg * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (max 1 |s| * (2 * η) * MDg * CS ^ 2 * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hP3_bound : |∫ t in (0 : ℝ)..T, P3 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P3 t| ≤
        (Mg * (2 * η₂) * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        dsimp only [P3]
        simp only [h1CurveExtVal_of_mem hT _ ht, h1CurveVal_sub, ContinuousMap.coe_sub,
          Pi.sub_apply]
        rw [abs_mul]
        have hpos_bd : |posPart (g (h1CurveVal hT γStar ⟨t, ht⟩))| ≤ Mg := by
          have h1 : |posPart (g (h1CurveVal hT γStar ⟨t, ht⟩))| ≤
              |g (h1CurveVal hT γStar ⟨t, ht⟩)| := by
            simpa [posPart_def] using abs_posPart_sub_le (g (h1CurveVal hT γStar ⟨t, ht⟩)) 0
          have h2 : |g (h1CurveVal hT γStar ⟨t, ht⟩)| ≤ Mg := by
            simpa using hMg ⟨t, ht⟩ 0 (by simpa using hδ₁)
          exact h1.trans h2
        have hOp := (mvt_fderiv_rem_le hDg (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).2.2)).trans
          (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) (by positivity))
        have hEval := (ContinuousLinearMap.le_opNorm _ (h1CurveVal hT φ ⟨t, ht⟩)).trans
          (mul_le_mul hOp (hVal_bd φ ⟨t, ht⟩) (norm_nonneg _) (by positivity))
        rw [Real.norm_eq_abs, ← abs_neg] at hEval
        simp only [sub_apply, neg_sub] at hEval
        calc _ ≤ Mg * ((2 * η₂) * (CS * ‖γ - γStar‖) * (CS * ‖φ‖)) :=
              mul_le_mul hpos_bd hEval (abs_nonneg _) hMg0
          _ = (Mg * (2 * η₂) * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : Mg * (2 * η₂) * CS ^ 2 * |T| ≤ ε / 4 := by
      calc Mg * (2 * η₂) * CS ^ 2 * |T|
          = Mg * (2 * η₂) * CS ^ 2 * T := by rw [abs_of_pos hT]
        _ ≤ Mg * (2 * η₂) * CS ^ 2 * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = η₂ * C_T * (2 * Mg * CS ^ 2) := by ring
        _ ≤ η₂ * C_T * (2 * Mg * CS ^ 2 + 1) := by gcongr; linarith
        _ = ε / 4 := by simp only [η₂]; field_simp
    calc _ ≤ (Mg * (2 * η₂) * CS ^ 2) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (Mg * (2 * η₂) * CS ^ 2 * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hP4_bound : |∫ t in (0 : ℝ)..T, P4 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P4 t| ≤
        (MDg * MD2g * CS ^ 3 * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        rw [Set.uIcc_of_le hT.le] at ht
        dsimp only [P4]
        simp only [h1CurveExtVal_of_mem hT _ ht, h1CurveVal_sub, ContinuousMap.coe_sub,
          Pi.sub_apply]
        rw [abs_mul]
        have hpos_lip : |posPart (g (h1CurveVal hT γ ⟨t, ht⟩)) -
              posPart (g (h1CurveVal hT γStar ⟨t, ht⟩))| ≤ MDg * (CS * ‖γ - γStar‖) :=
          (abs_posPart_sub_le _ _).trans ((mvt_diff_le (hg.of_le one_le_two)
            (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).1)).trans
            (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) hMDg0))
        have hD2_bd : |fderiv ℝ (fderiv ℝ g) (h1CurveVal hT γ ⟨t, ht⟩)
              (h1CurveVal hT γ ⟨t, ht⟩ - h1CurveVal hT γStar ⟨t, ht⟩)
              (h1CurveVal hT φ ⟨t, ht⟩)| ≤
            MD2g * (CS * ‖γ - γStar‖) * (CS * ‖φ‖) :=
          (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
            (mul_le_mul (hD2gγ_bd ⟨t, ht⟩) (hγVal_dist ⟨t, ht⟩) (norm_nonneg _) hMD2g0)
            (hVal_bd φ ⟨t, ht⟩) (norm_nonneg _) (by positivity))
        calc _ ≤ (MDg * (CS * ‖γ - γStar‖)) * (MD2g * (CS * ‖γ - γStar‖) * (CS * ‖φ‖)) :=
              mul_le_mul hpos_lip hD2_bd (abs_nonneg _) (by positivity)
          _ = (MDg * MD2g * CS ^ 3 * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : MDg * MD2g * CS ^ 3 * ‖γ - γStar‖ * |T| ≤ ε / 4 := by
      have h1 : MDg * MD2g * CS ^ 3 + 1 ≠ 0 := by positivity
      have h2 : C_T ≠ 0 := hCT.ne'
      calc MDg * MD2g * CS ^ 3 * ‖γ - γStar‖ * |T|
          = MDg * MD2g * CS ^ 3 * ‖γ - γStar‖ * T := by rw [abs_of_pos hT]
        _ ≤ MDg * MD2g * CS ^ 3 * ‖γ - γStar‖ * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ (MDg * MD2g * CS ^ 3 + 1) * ‖γ - γStar‖ * C_T := by gcongr; linarith
        _ ≤ (MDg * MD2g * CS ^ 3 + 1) * (ε / (4 * C_T * (MDg * MD2g * CS ^ 3 + 1))) * C_T := by
            gcongr
        _ = ε / 4 := by field_simp
    calc _ ≤ (MDg * MD2g * CS ^ 3 * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (MDg * MD2g * CS ^ 3 * ‖γ - γStar‖ * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hIntEq]
  have hTri1 := abs_add_le
    ((∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t) + (∫ t in (0 : ℝ)..T, P3 t))
    (∫ t in (0 : ℝ)..T, P4 t)
  have hTri2 := abs_add_le
    ((∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t)) (∫ t in (0 : ℝ)..T, P3 t)
  have hTri3 := abs_add_le (∫ t in (0 : ℝ)..T, P1 t) (∫ t in (0 : ℝ)..T, P2 t)
  linarith [hP1_bound, hP2_bound, hP3_bound, hP4_bound]

/-- Semismooth Newton differentiability of the Euclidean obstacle first variation
`obstaclePenaltyDerivCLM` wrt `obstaclePenaltySecondDerivCLM` on `H1Curve T d` (`0 < T`) for
arbitrary `s : ℝ` and without any active-set measure hypothesis. -/
theorem isNewtonDifferentiableAt_obstaclePenaltyDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (s : ℝ) (γStar : H1Curve T d) :
    IsNewtonDifferentiableAt (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two))
      (obstaclePenaltySecondDerivCLM hT p c hc s) γStar := by
  refine isNewtonDifferentiableAt_of_apply_bound fun ε hε ↦ ?_
  by_cases hpl : p = 0 ∨ l = 0
  · refine Eventually.of_forall fun γ φ ↦ ?_
    have hDiff : obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) φ -
        (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ -
          obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ) = 0 := by
      have hInt : ∀ u : H1Curve T d, IntervalIntegrable
          (fun t ↦ ⟪h1CurveVel u t, h1CurveVel φ t⟫_ℝ) volume 0 T := fun u ↦
        intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel u) (memLp_h1CurveVel φ)
      rcases hpl with rfl | rfl <;>
        simp only [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltyDerivCLM_apply,
          Finset.univ_eq_empty, Finset.sum_empty, zero_mul, mul_zero, add_zero]
      all_goals
        rw [← intervalIntegral.integral_sub (hInt γ) (hInt γStar),
          ← intervalIntegral.integral_sub (hInt (γ - γStar)) ((hInt γ).sub (hInt γStar))]
        trans (∫ _ in (0 : ℝ)..T, (0 : ℝ))
        · refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [ae_uIoc_of_ae_Ioo_semi hT (h1CurveVel_sub γ γStar)] with t ht htmem
          simp [ht htmem, inner_sub_left]
        · exact intervalIntegral.integral_zero
    rw [hDiff, abs_zero]; positivity
  push Not at hpl; obtain ⟨hp, hl⟩ := hpl
  let εi : ℝ := ε / (|p| * (l : ℝ))
  have hεi : 0 < εi := by positivity
  have hAll : ∀ᶠ γ : H1Curve T d in 𝓝 γStar, ∀ i : Fin l, ∀ φ : H1Curve T d,
      |∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
        posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
            (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t) -
        (posPart (c i (h1CurveExtVal hT γ t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
          posPart (c i (h1CurveExtVal hT γStar t)) *
            fderiv ℝ (c i) (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)))| ≤
        εi * ‖γ - γStar‖ * ‖φ‖ :=
    Filter.eventually_all.mpr fun i ↦
      single_obstacle_semismooth_bound hT s (c i) (hc i) γStar εi hεi
  filter_upwards [hAll] with γ hγ φ
  let Fi : Fin l → ℝ → ℝ := fun i t ↦
    posPartNewtonDeriv s (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) +
    posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t) -
    (posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t) -
      posPart (c i (h1CurveExtVal hT γStar t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t))
  have hPosCont : Continuous posPart := continuous_posPart
  have hContValγ := continuous_h1CurveExtVal hT γ
  have hContValS := continuous_h1CurveExtVal hT γStar
  have hContValδ := continuous_h1CurveExtVal hT (γ - γStar)
  have hContValφ := continuous_h1CurveExtVal hT φ
  have hFiInt : ∀ i : Fin l, IntervalIntegrable (Fi i) volume 0 T := fun i ↦ by
    have hDci : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
    have hh : ContinuousOn (fun t ↦
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((((hc i).continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValδ).mul
        ((((hc i).continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValφ)).continuousOn
    have hA1 := intervalIntegrable_posPartNewtonDeriv_mul hT s (hc i).continuous γ hh
    have hA2 : ContinuousOn (fun t ↦ posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (fderiv ℝ (c i)) (h1CurveExtVal hT γ t)
          (h1CurveExtVal hT (γ - γStar) t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((hPosCont.comp ((hc i).continuous.comp hContValγ)).mul
        ((((hDci.continuous_fderiv one_ne_zero).comp hContValγ).clm_apply
          hContValδ).clm_apply hContValφ))).continuousOn
    have hB1 : ContinuousOn (fun t ↦ posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((hPosCont.comp ((hc i).continuous.comp hContValγ)).mul
        ((((hc i).continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValφ))).continuousOn
    have hB2 : ContinuousOn (fun t ↦ posPart (c i (h1CurveExtVal hT γStar t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ t)) (Set.uIcc 0 T) :=
      (((hPosCont.comp ((hc i).continuous.comp hContValS)).mul
        ((((hc i).continuous_fderiv (by simp)).comp hContValS).clm_apply hContValφ))).continuousOn
    simpa only [Fi, mul_assoc, Pi.sub_apply] using (hA1.add hA2.intervalIntegrable).sub
      (hB1.sub hB2).intervalIntegrable
  have hDiffEq : obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) φ -
      (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ -
        obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ) =
      p * ∑ i : Fin l, ∫ t in (0 : ℝ)..T, Fi i t := by
    simp only [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltyDerivCLM_apply]
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_obstaclePenaltyDeriv hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ)
      (intervalIntegrable_obstaclePenaltyDeriv hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ),
      ← intervalIntegral.integral_sub
      (intervalIntegrable_obstaclePenaltySecondDeriv hT p s c hc γ (γ - γStar) φ)
      ((intervalIntegrable_obstaclePenaltyDeriv hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ).sub
        (intervalIntegrable_obstaclePenaltyDeriv hT p c (fun i ↦ (hc i).of_le one_le_two)
          γStar φ)),
      ← intervalIntegral.integral_finsetSum (fun i _ ↦ hFiInt i),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Ioo_semi hT (h1CurveVel_sub γ γStar)] with t ht htmem
    have hteq : h1CurveVel (γ - γStar) t = h1CurveVel γ t - h1CurveVel γStar t := ht htmem
    dsimp only [Fi]
    rw [hteq]
    simp only [inner_sub_left, mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [hDiffEq, abs_mul]
  calc |p| * |∑ i : Fin l, ∫ t in (0 : ℝ)..T, Fi i t|
      ≤ |p| * ∑ i : Fin l, |∫ t in (0 : ℝ)..T, Fi i t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg p)
    _ ≤ |p| * ∑ _i : Fin l, (εi * ‖γ - γStar‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hγ i φ) (abs_nonneg p)
    _ = ε * ‖γ - γStar‖ * ‖φ‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, εi]
        have hp0 : |p| ≠ 0 := abs_ne_zero.mpr hp
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
        field_simp

private lemma obstacleTransported_real_split {a1 a2 b1 b2 c1 c2 r1 r2 : ℝ}
    (h1 : a1 - (b1 - c1) = r1) (h2 : a2 - (b2 - c2) = r2) :
    (a1 + a2) - ((b1 + b2) - (c1 + c2)) = r1 + r2 := by linarith

private lemma obstacleTransported_innerPt_eq {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (D2P : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (DP DPs : E →L[ℝ] E →L[ℝ] E) (P0 Ps : E →L[ℝ] E)
    (v w dv d φ φ' : E) (hSplit : v = w + dv)
    (hSymm : D2P v d φ = D2P d v φ) (hTanVel : DPs w φ + Ps φ' = φ') :
    ⟪v, D2P v d φ + DP dv φ + DP d φ'⟫_ℝ - (⟪v, DP v φ + P0 φ'⟫_ℝ - ⟪v, φ'⟫_ℝ) =
      ⟪v, (D2P d - (DP - DPs)) w φ + D2P d dv φ + (DP d - (P0 - Ps)) φ'⟫_ℝ := by
  rw [← inner_sub_right, ← inner_sub_right]; congr 1
  have h1 : D2P v d φ = D2P d w φ + D2P d dv φ := by rw [hSymm, hSplit, map_add, add_apply]
  have h2 : DP v φ = DP w φ + DP dv φ := by rw [hSplit, map_add, add_apply]
  rw [h1, h2]
  conv_lhs => rhs; rhs; rw [← hTanVel]
  simp only [sub_apply]; abel

private theorem obstacleTransported_connDiff_eq {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar γ : H1Curve T d)
    (φ : TangentH1Curve T d hT P γStar) :
    obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar γ (γ - γStar) φ -
      (obstacleTransportedDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) P
        (hP.of_le one_le_two) γStar γ φ -
        obstacleTransportedDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) P
          (hP.of_le one_le_two) γStar γStar φ) =
      (obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) φ.1 -
        (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1 -
          obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)) +
      (∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
          (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
            (fderiv ℝ P (h1CurveExtVal hT γ t) - fderiv ℝ P (h1CurveExtVal hT γStar t)))
              (h1CurveVel γStar t) (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t)
            (h1CurveVel (γ - γStar) t) (h1CurveExtVal hT φ.1 t) +
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
            (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
              (h1CurveVel φ.1 t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            ((fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
              (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
                (h1CurveExtVal hT φ.1 t)))) := by
  let δγ : H1Curve T d := γ - γStar
  change obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar γ δγ φ - _ = _
  rw [obstacleTransportedDerivCLM_self, obstacleCovariantSecondDerivCLM_apply,
    obstacleTransportedDerivCLM_apply]
  have hI1 := intervalIntegrable_covariantConn hT p c (fun i ↦ (hc i).of_le one_le_two) P hP
    γ δγ φ.1
  have hI2 := intervalIntegrable_transportedDeriv hT p c (fun i ↦ (hc i).of_le one_le_two) P
    (hP.of_le one_le_two) γ φ.1
  have hI3 := intervalIntegrable_obstaclePenaltyDeriv hT p c (fun i ↦ (hc i).of_le one_le_two)
    γ φ.1
  let Iconn : ℝ := ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
      fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t) +
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t) +
        fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ.1 t)⟫_ℝ +
    p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
          (h1CurveExtVal hT φ.1 t)))
  let Itrans : ℝ := ∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
      fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) +
        P (h1CurveExtVal hT γ t) (h1CurveVel φ.1 t)⟫_ℝ +
    p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t)
        (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)))
  let Ieuc : ℝ := obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1
  have hAb : (obstaclePenaltySecondDerivCLM hT p c hc s γ δγ φ.1 + Iconn) -
      (Itrans - obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1) =
      (obstaclePenaltySecondDerivCLM hT p c hc s γ δγ φ.1 -
        (Ieuc - obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)) +
      (Iconn - (Itrans - Ieuc)) := by abel
  rw [hAb]; congr 1
  dsimp only [Iconn, Itrans, Ieuc]
  rw [obstaclePenaltyDerivCLM_apply, ← intervalIntegral.integral_sub hI2 hI3,
    ← intervalIntegral.integral_sub hI1 (hI2.sub hI3)]
  refine intervalIntegral.integral_congr_ae ?_
  obtain ⟨hTanVal, hTanVel⟩ := tangentH1Curve_deriv_ae_eq hT P (hP.of_le one_le_two) γStar φ
  filter_upwards [ae_uIoc_of_ae_Ioo_semi hT hTanVel,
    ae_uIoc_of_ae_Ioo_semi hT (h1CurveVel_sub γ γStar)] with t hTanVel_t hSubVel_t htmem
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
  have hSplitVel : h1CurveVel γ t = h1CurveVel γStar t + h1CurveVel δγ t := by
    have hsub : h1CurveVel δγ t = h1CurveVel γ t - h1CurveVel γStar t := hSubVel_t htmem
    rw [hsub]; abel
  have hSymm : fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveVel γ t)
        (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t) =
      fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
        (h1CurveVel γ t) (h1CurveExtVal hT φ.1 t) :=
    congrArg (· (h1CurveExtVal hT φ.1 t)) (fderiv2_comm P hP _ _ _)
  have hInnerPt := obstacleTransported_innerPt_eq
    (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t))
    (fderiv ℝ P (h1CurveExtVal hT γ t)) (fderiv ℝ P (h1CurveExtVal hT γStar t))
    (P (h1CurveExtVal hT γ t)) (P (h1CurveExtVal hT γStar t))
    (h1CurveVel γ t) (h1CurveVel γStar t) (h1CurveVel δγ t) (h1CurveExtVal hT δγ t)
    (h1CurveExtVal hT φ.1 t) (h1CurveVel φ.1 t) hSplitVel hSymm (hTanVel_t htmem)
  have hPenPt : (p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
            (h1CurveExtVal hT φ.1 t))) -
      (p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          (P (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)) -
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ.1 t)) =
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          ((fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
            (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
              (h1CurveExtVal hT φ.1 t)) := by
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← mul_sub]; congr 1
    rw [← ContinuousLinearMap.map_sub, ← ContinuousLinearMap.map_sub]; congr 1
    simp only [sub_apply, hTanVal t htIcc]
  exact obstacleTransported_real_split hInnerPt hPenPt

private theorem obstacleTransported_rem_bound {T : ℝ} (hT : 0 < T) {d : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : EuclideanSpace ℝ (Fin d) → F) (hG : ContDiff ℝ 1 G) (γStar γ : H1Curve T d)
    {CS ηG δG : ℝ} (hηG : 0 ≤ ηG)
    (hVal_bd : ∀ (u : H1Curve T d) (t : Set.Icc (0 : ℝ) T), ‖h1CurveVal hT u t‖ ≤ CS * ‖u‖)
    (hγ_G : CS * ‖γ - γStar‖ < δG)
    (hmodG : ∀ t : Set.Icc (0 : ℝ) T, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < δG →
      ‖fderiv ℝ G (h1CurveVal hT γStar t + v) - fderiv ℝ G (h1CurveVal hT γStar t)‖ < ηG)
    (t : Set.Icc (0 : ℝ) T) :
    ‖fderiv ℝ G (h1CurveExtVal hT γ t.1) (h1CurveExtVal hT (γ - γStar) t.1) -
      (G (h1CurveExtVal hT γ t.1) - G (h1CurveExtVal hT γStar t.1))‖ ≤
      (2 * ηG) * (CS * ‖γ - γStar‖) := by
  rw [norm_sub_rev]
  have hγVal_dist : ‖h1CurveVal hT γ t - h1CurveVal hT γStar t‖ ≤ CS * ‖γ - γStar‖ := by
    simpa only [h1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using hVal_bd (γ - γStar) t
  have hmvt := (mvt_fderiv_rem_le hG fun y hy ↦ by
    have hySub := norm_sub_le_of_mem_segment hy
    have h1 := hmodG t (y - h1CurveVal hT γStar t) (hySub.trans_lt (hγVal_dist.trans_lt hγ_G))
    have h2 := hmodG t (h1CurveVal hT γ t - h1CurveVal hT γStar t) (hγVal_dist.trans_lt hγ_G)
    simp only [add_sub_cancel] at h1 h2
    calc _ = ‖(fderiv ℝ G y - fderiv ℝ G (h1CurveVal hT γStar t)) -
            (fderiv ℝ G (h1CurveVal hT γ t) - fderiv ℝ G (h1CurveVal hT γStar t))‖ := by
          congr 1; abel
      _ ≤ ‖fderiv ℝ G y - fderiv ℝ G (h1CurveVal hT γStar t)‖ +
            ‖fderiv ℝ G (h1CurveVal hT γ t) - fderiv ℝ G (h1CurveVal hT γStar t)‖ :=
          norm_sub_le _ _
      _ ≤ ηG + ηG := add_le_add h1.le h2.le
      _ = 2 * ηG := (two_mul ηG).symm).trans
    (mul_le_mul_of_nonneg_left hγVal_dist (by positivity))
  simpa only [h1CurveExtVal_of_mem hT _ t.2, h1CurveVal_sub, ContinuousMap.coe_sub,
    Pi.sub_apply] using hmvt

private theorem obstacleTransported_hcSumBd {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (γStar : H1Curve T d) {CS : ℝ} (hCS_pos : 0 < CS)
    (hVal_bd : ∀ (u : H1Curve T d) (t : Set.Icc (0 : ℝ) T), ‖h1CurveVal hT u t‖ ≤ CS * ‖u‖) :
    ∃ δc > 0, ∃ Mc : ℝ, 0 ≤ Mc ∧
      ∀ γ : H1Curve T d, ‖γ - γStar‖ < δc → ∀ t ∈ Set.Icc (0 : ℝ) T,
        |p| * ∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t))| *
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ ≤ Mc := by
  let E := EuclideanSpace ℝ (Fin d)
  have hEach : ∀ i : Fin l, ∃ δi > 0, ∃ Mi ≥ 0, ∀ t : Set.Icc (0 : ℝ) T, ∀ v : E,
      ‖v‖ < δi → |posPart (c i (h1CurveVal hT γStar t + v))| *
        ‖fderiv ℝ (c i) (h1CurveVal hT γStar t + v)‖ ≤ Mi := fun i ↦ by
    obtain ⟨da, hda, A, hA0, hA⟩ := exists_uniform_bound_near_h1Curve hT
      (fun x ↦ posPart (c i x)) (continuous_posPart.comp (hc i).continuous) γStar
    obtain ⟨db, hdb, B, hB0, hB⟩ := exists_uniform_bound_near_h1Curve hT (fderiv ℝ (c i))
      ((hc i).continuous_fderiv (by simp)) γStar
    exact ⟨min da db, lt_min hda hdb, A * B, mul_nonneg hA0 hB0, fun t v hv ↦ by
      simpa only [Real.norm_eq_abs] using mul_le_mul
        (hA t v (lt_of_lt_of_le hv (min_le_left _ _)))
        (hB t v (lt_of_lt_of_le hv (min_le_right _ _))) (norm_nonneg _) hA0⟩
  choose δi hδi Mi hMi0 hMi using hEach
  by_cases hl0 : l = 0
  · subst hl0; exact ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  · have hne : (Finset.univ : Finset (Fin l)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hl0⟩, Finset.mem_univ _⟩
    refine ⟨((Finset.univ : Finset (Fin l)).inf' hne δi) / CS,
      div_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδi i) hCS_pos,
      |p| * ∑ i : Fin l, Mi i, mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hMi0 i),
      fun γ hγ t ht ↦ ?_⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg p)
    have hv : ‖h1CurveVal hT γ ⟨t, ht⟩ - h1CurveVal hT γStar ⟨t, ht⟩‖ < δi i := by
      have h1 : ‖h1CurveVal hT γ ⟨t, ht⟩ - h1CurveVal hT γStar ⟨t, ht⟩‖ ≤ CS * ‖γ - γStar‖ := by
        simpa only [h1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
          hVal_bd (γ - γStar) ⟨t, ht⟩
      exact h1.trans_lt (((lt_div_iff₀' hCS_pos).mp hγ).trans_le
        (Finset.inf'_le δi (Finset.mem_univ i)))
    simpa only [h1CurveExtVal_of_mem hT _ ht, add_sub_cancel] using hMi i ⟨t, ht⟩ _ hv

private lemma obstacleTransported_memLp_clm {T : ℝ} {d : ℕ}
    (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : H1Curve T d) (hA : Continuous A) :
    MemLp (fun t ↦ A t (h1CurveVel u t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  refine memLp_Ioo_of_norm_le_sum 0 MA 0
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable (μ := μ0)).prodMk (memLp_h1CurveVel u).aestronglyMeasurable))
    (memLp_h1CurveVel u) (memLp_h1CurveVel u) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (hMA t (Ioo_subset_Icc_self ht)) (norm_nonneg _))).trans_eq (by ring)

private theorem obstacleTransported_mulBound {T : ℝ} (hT : 0 < T) {d : ℕ}
    (γ u : H1Curve T d) (A : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hAi : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t, A t (h1CurveVel u t)⟫_ℝ) volume 0 T)
    (hMA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖A t‖ ≤ M) :
    |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A t (h1CurveVel u t)⟫_ℝ| ≤ M * (‖γ‖ * ‖u‖) := by
  have habs : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A t (h1CurveVel u t)⟫_ℝ| ≤
      ∫ t in (0 : ℝ)..T, |⟪h1CurveVel γ t, A t (h1CurveVel u t)⟫_ℝ| := by
    rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hT.le
  have hmul : IntervalIntegrable (fun t ↦ M * (‖h1CurveVel γ t‖ * ‖h1CurveVel u t‖))
      volume 0 T := by
    refine IntervalIntegrable.const_mul ?_ M
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae
      ((memLp_h1CurveVel γ).norm.integrable_mul (memLp_h1CurveVel u).norm) Ioo_ae_eq_Ioc.symm
  refine habs.trans ((intervalIntegral.integral_mono_on hT.le hAi.abs hmul fun t ht ↦ ?_).trans ?_)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    have hAu := (ContinuousLinearMap.le_opNorm (A t) (h1CurveVel u t)).trans
      (mul_le_mul_of_nonneg_right (hMA t ht) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hAu (norm_nonneg _)).trans_eq (by ring)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_norm_h1CurveVel_mul_le hT.le γ u) hM0

private lemma obstacleTransported_combine4 {a b c d ε M3 M4 K : ℝ} (hK : 0 ≤ K)
    (ha : |a| ≤ (ε / 8) * K) (hb : |b| ≤ (ε / 8) * K)
    (hc : |c| ≤ M3 * K) (hd : |d| ≤ M4 * K) (hM : M3 + M4 ≤ ε / 4) :
    |a + b + c + d| ≤ (ε / 2) * K := by
  have h1 : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
      le_rfl)) le_rfl)
  have h2 : M3 * K + M4 * K ≤ (ε / 4) * K :=
    (add_mul M3 M4 K).symm ▸ mul_le_mul_of_nonneg_right hM hK
  linarith

private theorem obstacleTransported_connDiff_B4 {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (A3 : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γ φ1 : H1Curve T d) {Mc ηP CS C_T r φn : ℝ}
    (hMc0 : 0 ≤ Mc) (hηP0 : 0 ≤ ηP) (hCS0 : 0 ≤ CS) (hr0 : 0 ≤ r) (hφn0 : 0 ≤ φn)
    (hTCT : T ≤ C_T) (hExtφ : ∀ t, ‖h1CurveExtVal hT φ1 t‖ ≤ CS * φn)
    (hModP : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖A3 t‖ ≤ 2 * ηP * CS * r)
    (hMc : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |p| * ∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t))| *
        ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ ≤ Mc) :
    |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ1 t))| ≤
      (Mc * 2 * ηP * CS ^ 2 * C_T) * r * φn := by
  have hInt4 : |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ1 t))| ≤
      (Mc * (2 * ηP * CS ^ 2) * r * φn) * |T| := by
    refine norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht; rw [abs_mul]
    have hArg : ‖A3 t (h1CurveExtVal hT φ1 t)‖ ≤ 2 * ηP * CS ^ 2 * r * φn :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hModP t ht) (hExtφ t) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hSum : ∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ1 t))| ≤
        (∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t))| *
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖) * (2 * ηP * CS ^ 2 * r * φn) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
      have hci : |fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ1 t))| ≤
          ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖ * (2 * ηP * CS ^ 2 * r * φn) := by
        simpa only [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hArg (norm_nonneg (fderiv ℝ (c i) (h1CurveExtVal hT γ t))))
      exact (mul_le_mul_of_nonneg_left hci (abs_nonneg _)).trans_eq (by ring)
    calc _ ≤ |p| * ∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t)) * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg p)
      _ ≤ |p| * ((∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t))| *
              ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖) * (2 * ηP * CS ^ 2 * r * φn)) :=
          mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
      _ = (|p| * ∑ i : Fin l, |posPart (c i (h1CurveExtVal hT γ t))| *
              ‖fderiv ℝ (c i) (h1CurveExtVal hT γ t)‖) * (2 * ηP * CS ^ 2 * r * φn) := by ring
      _ ≤ Mc * (2 * ηP * CS ^ 2 * r * φn) :=
          mul_le_mul_of_nonneg_right (hMc t ht) (by positivity)
      _ = Mc * (2 * ηP * CS ^ 2) * r * φn := by ring
  calc _ ≤ (Mc * (2 * ηP * CS ^ 2) * r * φn) * |T| := hInt4
    _ = (Mc * 2 * ηP * CS ^ 2 * T) * r * φn := by rw [abs_of_pos hT]; ring
    _ ≤ (Mc * 2 * ηP * CS ^ 2 * C_T) * r * φn := by gcongr

private theorem obstacleTransported_connDiff_bound {T : ℝ} (hT : 0 < T) (p : ℝ) {d l : ℕ}
    (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (γStar : H1Curve T d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ : H1Curve T d in 𝓝 γStar, ∀ φ : TangentH1Curve T d hT P γStar,
      |∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
          (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
            (fderiv ℝ P (h1CurveExtVal hT γ t) - fderiv ℝ P (h1CurveExtVal hT γStar t)))
              (h1CurveVel γStar t) (h1CurveExtVal hT φ.1 t) +
          fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t)
            (h1CurveVel (γ - γStar) t) (h1CurveExtVal hT φ.1 t) +
          (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
            (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
              (h1CurveVel φ.1 t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
          fderiv ℝ (c i) (h1CurveExtVal hT γ t)
            ((fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT (γ - γStar) t) -
              (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
                (h1CurveExtVal hT φ.1 t)))| ≤ (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  let CS : ℝ := max (TauCeti.sobolevIntervalConst T) 1
  have hCS_pos : 0 < CS := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hExt_bd : ∀ (u : H1Curve T d) (t : ℝ), ‖h1CurveExtVal hT u t‖ ≤ CS * ‖u‖ := fun u t ↦
    (norm_h1CurveExtVal_le hT u t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hVal_bd : ∀ (u : H1Curve T d) (t : Set.Icc (0 : ℝ) T), ‖h1CurveVal hT u t‖ ≤ CS * ‖u‖ :=
    fun u t ↦ by simpa [h1CurveExtVal_of_mem hT u t.2] using hExt_bd u t.1
  let C_T : ℝ := max T 1
  have hCT : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δc, hδc, Mc, hMc0, hMc⟩ := obstacleTransported_hcSumBd hT p c hc γStar hCS_pos hVal_bd
  let ηP : ℝ := ε / (16 * ((‖γStar‖ + 1) * CS + Mc * CS ^ 2 * C_T + 1))
  have hηP : 0 < ηP := by positivity
  obtain ⟨δP, hδP, hmodP⟩ :=
    exists_uniform_modulus_on_h1Curve hT (fderiv ℝ P) (hP.continuous_fderiv (by simp)) γStar hηP
  let ηD2P : ℝ := ε / (16 * CS ^ 2 * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1)
  have hηD2P : 0 < ηD2P := by positivity
  obtain ⟨δD2P, hδD2P, hmodD2P⟩ :=
    exists_uniform_modulus_on_h1Curve hT (fderiv ℝ (fderiv ℝ P))
      (hDP.continuous_fderiv one_ne_zero) γStar hηD2P
  obtain ⟨δ2P, hδ2P, MD2P, hMD2P0, hMD2P⟩ :=
    exists_uniform_bound_near_h1Curve hT (fderiv ℝ (fderiv ℝ P))
      (hDP.continuous_fderiv one_ne_zero) γStar
  let δ_main : ℝ := min (min δc (min (δP / CS) (δD2P / CS)))
    (min (δ2P / CS) (min 1 (ε / (8 * CS ^ 2 * (‖γStar‖ + 1) * (MD2P + 1)))))
  have hδ_main : 0 < δ_main := by positivity
  filter_upwards [Metric.ball_mem_nhds γStar hδ_main] with γ hγ_ball φ
  rw [Metric.mem_ball, dist_eq_norm] at hγ_ball
  have hγ_δc : ‖γ - γStar‖ < δc := hγ_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hγ_δP : CS * ‖γ - γStar‖ < δP := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ_δD2P : CS * ‖γ - γStar‖ < δD2P := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hγ_δ2P : CS * ‖γ - γStar‖ < δ2P := (lt_div_iff₀' hCS_pos).mp
    (hγ_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_one : ‖γ - γStar‖ < 1 :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_quad : ‖γ - γStar‖ < ε / (8 * CS ^ 2 * (‖γStar‖ + 1) * (MD2P + 1)) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let δγ : H1Curve T d := γ - γStar
  have hγNorm : ‖γ‖ ≤ ‖γStar‖ + 1 :=
    (by simpa [add_sub_cancel] using norm_add_le γStar (γ - γStar) :
      ‖γ‖ ≤ ‖γStar‖ + ‖γ - γStar‖).trans (add_le_add le_rfl hγ_one.le)
  have hModP : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
        (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t))‖ ≤
        (2 * ηP) * (CS * ‖γ - γStar‖) := fun t ht ↦
    obstacleTransported_rem_bound hT P (hP.of_le one_le_two) γStar γ hηP.le hVal_bd
      hγ_δP hmodP ⟨t, ht⟩
  have hModD2P : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
        (fderiv ℝ P (h1CurveExtVal hT γ t) - fderiv ℝ P (h1CurveExtVal hT γStar t))‖ ≤
        (2 * ηD2P) * (CS * ‖γ - γStar‖) := fun t ht ↦
    obstacleTransported_rem_bound hT (fderiv ℝ P) hDP γStar γ hηD2P.le hVal_bd
      hγ_δD2P hmodD2P ⟨t, ht⟩
  have hD2P_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)‖ ≤ MD2P := fun t ht ↦ by
    have hγVal_dist : ‖h1CurveVal hT γ ⟨t, ht⟩ - h1CurveVal hT γStar ⟨t, ht⟩‖ ≤
        CS * ‖γ - γStar‖ := by
      simpa only [h1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
        hVal_bd (γ - γStar) ⟨t, ht⟩
    simpa [h1CurveExtVal_of_mem hT _ ht, add_sub_cancel] using
      hMD2P ⟨t, ht⟩ _ (hγVal_dist.trans_lt hγ_δ2P)
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hContValγ := continuous_h1CurveExtVal hT γ
  have hContValS := continuous_h1CurveExtVal hT γStar
  have hContValδ := continuous_h1CurveExtVal hT δγ
  have hContValφ := continuous_h1CurveExtVal hT φ.1
  let A1 : ℝ → E →L[ℝ] E := fun t ↦
    ((fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
      (fderiv ℝ P (h1CurveExtVal hT γ t) - fderiv ℝ P (h1CurveExtVal hT γStar t))).flip
      (h1CurveExtVal hT φ.1 t))
  let A2 : ℝ → E →L[ℝ] E := fun t ↦
    ((fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)).flip
      (h1CurveExtVal hT φ.1 t))
  let A3 : ℝ → E →L[ℝ] E := fun t ↦
    fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
      (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t))
  have hA1_cont : Continuous A1 :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      ((((hDP.continuous_fderiv one_ne_zero).comp hContValγ).clm_apply hContValδ).sub
        (((hP.continuous_fderiv (by simp)).comp hContValγ).sub
          ((hP.continuous_fderiv (by simp)).comp hContValS))) |>.clm_apply hContValφ
  have hA2_cont : Continuous A2 :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      (((hDP.continuous_fderiv one_ne_zero).comp hContValγ).clm_apply
        hContValδ)).clm_apply hContValφ
  have hA3_cont : Continuous A3 :=
    (((hP.continuous_fderiv (by simp)).comp hContValγ).clm_apply hContValδ).sub
      ((hP.continuous.comp hContValγ).sub (hP.continuous.comp hContValS))
  have hJ1_int : IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t, A1 t (h1CurveVel γStar t)⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ)
      (obstacleTransported_memLp_clm A1 γStar hA1_cont)
  have hJ2_int : IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t, A2 t (h1CurveVel δγ t)⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ)
      (obstacleTransported_memLp_clm A2 δγ hA2_cont)
  have hJ3_int : IntervalIntegrable
      (fun t ↦ ⟪h1CurveVel γ t, A3 t (h1CurveVel φ.1 t)⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ)
      (obstacleTransported_memLp_clm A3 φ.1 hA3_cont)
  have hJ4_cont : Continuous (fun t ↦ p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
      fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ.1 t))) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_posPart.comp ((hc i).continuous.comp hContValγ)).mul
        ((((hc i).continuous_fderiv (by simp)).comp hContValγ).clm_apply
          (hA3_cont.clm_apply hContValφ)))
  have hJ4_int := hJ4_cont.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := T)
  have hSplitJ : (∫ t in (0 : ℝ)..T, (⟪h1CurveVel γ t,
        (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
          (fderiv ℝ P (h1CurveExtVal hT γ t) - fderiv ℝ P (h1CurveExtVal hT γStar t)))
            (h1CurveVel γStar t) (h1CurveExtVal hT φ.1 t) +
        fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)
          (h1CurveVel δγ t) (h1CurveExtVal hT φ.1 t) +
        (fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
          (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
            (h1CurveVel φ.1 t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t)
          ((fderiv ℝ P (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) -
            (P (h1CurveExtVal hT γ t) - P (h1CurveExtVal hT γStar t)))
              (h1CurveExtVal hT φ.1 t)))) =
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A1 t (h1CurveVel γStar t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A2 t (h1CurveVel δγ t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A3 t (h1CurveVel φ.1 t)⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ.1 t))) := by
    rw [← intervalIntegral.integral_add hJ1_int hJ2_int,
      ← intervalIntegral.integral_add (hJ1_int.add hJ2_int) hJ3_int,
      ← intervalIntegral.integral_add ((hJ1_int.add hJ2_int).add hJ3_int) hJ4_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [A1, A2, A3, ContinuousLinearMap.flip_apply, inner_add_right, add_assoc]
  have hφnorm : ‖φ.1‖ = ‖φ‖ := rfl
  have hB1 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A1 t (h1CurveVel γStar t)⟫_ℝ| ≤
      (ε / 8) * (‖γ - γStar‖ * ‖φ‖) := by
    have hA1_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖A1 t‖ ≤ (2 * ηD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) := fun t ht ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ((ContinuousLinearMap.le_opNorm₂ _ v (h1CurveExtVal hT φ.1 t)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (hModD2P t ht) (norm_nonneg v))
          (hExt_bd φ.1 t) (norm_nonneg _) (by positivity))).trans_eq
          (by rw [hφnorm]; ring)
    have hI := obstacleTransported_mulBound hT γ γStar A1
      (2 * ηD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) (by positivity) hJ1_int hA1_bd
    have hCoeff : 2 * ηD2P * CS ^ 2 * (‖γ‖ * ‖γStar‖) ≤ ε / 8 := by
      have hDen : 0 < 16 * CS ^ 2 * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1 := by positivity
      calc 2 * ηD2P * CS ^ 2 * (‖γ‖ * ‖γStar‖)
          ≤ 2 * ηD2P * CS ^ 2 * ((‖γStar‖ + 1) * (‖γStar‖ + 1)) := by gcongr; linarith
        _ = ηD2P * (2 * CS ^ 2 * (‖γStar‖ + 1) * (‖γStar‖ + 1)) := by ring
        _ ≤ ηD2P * ((16 * CS ^ 2 * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1) / 8) := by
            gcongr; nlinarith [hCS_pos]
        _ = (ηD2P * (16 * CS ^ 2 * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1)) / 8 :=
            (mul_div_assoc _ _ 8).symm
        _ = ε / 8 := by rw [show ηD2P * _ = ε from div_mul_cancel₀ ε hDen.ne']
    calc _ ≤ (2 * ηD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) * (‖γ‖ * ‖γStar‖) := hI
      _ = (2 * ηD2P * CS ^ 2 * (‖γ‖ * ‖γStar‖)) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 8) * (‖γ - γStar‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hB2 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A2 t (h1CurveVel δγ t)⟫_ℝ| ≤
      (ε / 8) * (‖γ - γStar‖ * ‖φ‖) := by
    have hA2_bd : ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖A2 t‖ ≤ (MD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) := fun t ht ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        have hD := (ContinuousLinearMap.le_opNorm
          (fderiv ℝ (fderiv ℝ P) (h1CurveExtVal hT γ t)) (h1CurveExtVal hT δγ t)).trans
          (mul_le_mul (hD2P_bd t ht) (hExt_bd δγ t) (norm_nonneg _) hMD2P0)
        exact ((ContinuousLinearMap.le_opNorm₂ _ v (h1CurveExtVal hT φ.1 t)).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
          (hExt_bd φ.1 t) (norm_nonneg _) (by positivity))).trans_eq
          (by dsimp only [δγ]; rw [hφnorm]; ring)
    have hI := obstacleTransported_mulBound hT γ δγ A2
      (MD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) (by positivity) hJ2_int hA2_bd
    have hCoeff : MD2P * CS ^ 2 * ‖γ‖ * ‖γ - γStar‖ ≤ ε / 8 := by
      have hC1 : CS ≠ 0 := hCS_pos.ne'
      have hG1 : ‖γStar‖ + 1 ≠ 0 := by positivity
      have hM1 : MD2P + 1 ≠ 0 := by positivity
      calc MD2P * CS ^ 2 * ‖γ‖ * ‖γ - γStar‖
          ≤ (MD2P + 1) * CS ^ 2 * (‖γStar‖ + 1) * ‖γ - γStar‖ := by gcongr; linarith
        _ ≤ (MD2P + 1) * CS ^ 2 * (‖γStar‖ + 1) *
              (ε / (8 * CS ^ 2 * (‖γStar‖ + 1) * (MD2P + 1))) := by gcongr
        _ = ε / 8 := by field_simp
    calc _ ≤ (MD2P * CS ^ 2 * ‖γ - γStar‖ * ‖φ‖) * (‖γ‖ * ‖δγ‖) := hI
      _ = (MD2P * CS ^ 2 * ‖γ‖ * ‖γ - γStar‖) * (‖γ - γStar‖ * ‖φ‖) := by
          dsimp only [δγ]; ring
      _ ≤ (ε / 8) * (‖γ - γStar‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hB3 : |∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, A3 t (h1CurveVel φ.1 t)⟫_ℝ| ≤
      (2 * ηP * CS * (‖γStar‖ + 1)) * (‖γ - γStar‖ * ‖φ‖) := by
    have hI := obstacleTransported_mulBound hT γ φ.1 A3
      (2 * ηP * CS * ‖γ - γStar‖) (by positivity) hJ3_int
      (fun t ht ↦ (hModP t ht).trans_eq (by ring))
    rw [hφnorm] at hI
    calc _ ≤ (2 * ηP * CS * ‖γ - γStar‖) * (‖γ‖ * ‖φ‖) := hI
      _ ≤ (2 * ηP * CS * ‖γ - γStar‖) * ((‖γStar‖ + 1) * ‖φ‖) := by gcongr
      _ = (2 * ηP * CS * (‖γStar‖ + 1)) * (‖γ - γStar‖ * ‖φ‖) := by ring
  have hB4 : |∫ t in (0 : ℝ)..T, p * ∑ i : Fin l, posPart (c i (h1CurveExtVal hT γ t)) *
        fderiv ℝ (c i) (h1CurveExtVal hT γ t) (A3 t (h1CurveExtVal hT φ.1 t))| ≤
      (Mc * 2 * ηP * CS ^ 2 * C_T) * (‖γ - γStar‖ * ‖φ‖) :=
    (obstacleTransported_connDiff_B4 hT p c A3 γ φ.1 (C_T := C_T)
      (r := ‖γ - γStar‖) (φn := ‖φ‖) hMc0 hηP.le hCS_pos.le (norm_nonneg _) (norm_nonneg _)
      (le_max_left _ _) (fun t ↦ (hExt_bd φ.1 t).trans_eq (by rw [hφnorm]))
      (fun t ht ↦ (hModP t ht).trans_eq (by ring)) (hMc γ hγ_δc)).trans_eq (by ring)
  have hB34 : 2 * ηP * CS * (‖γStar‖ + 1) + Mc * 2 * ηP * CS ^ 2 * C_T ≤ ε / 4 := by
    have hDen : 0 < 16 * ((‖γStar‖ + 1) * CS + Mc * CS ^ 2 * C_T + 1) := by positivity
    calc 2 * ηP * CS * (‖γStar‖ + 1) + Mc * 2 * ηP * CS ^ 2 * C_T
        = ηP * (2 * ((‖γStar‖ + 1) * CS + Mc * CS ^ 2 * C_T)) := by ring
      _ ≤ ηP * ((16 * ((‖γStar‖ + 1) * CS + Mc * CS ^ 2 * C_T + 1)) / 4) := by gcongr; linarith
      _ = (ηP * (16 * ((‖γStar‖ + 1) * CS + Mc * CS ^ 2 * C_T + 1))) / 4 :=
          (mul_div_assoc _ _ 4).symm
      _ = ε / 4 := by rw [show ηP * _ = ε from div_mul_cancel₀ ε hDen.ne']
  rw [hSplitJ]
  exact (obstacleTransported_combine4 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    hB1 hB2 hB3 hB4 hB34).trans_eq (by ring)

/-- Semismooth Newton differentiability of the covariantly back-transported obstacle first
variation `obstacleTransportedDerivCLM` wrt `obstacleCovariantSecondDerivCLM` on
`TangentH1Curve T d hT P γStar` (`0 < T`) for arbitrary `s : ℝ` and without any active-set measure
hypothesis. -/
theorem isNewtonDifferentiableAt_obstacleTransportedDerivCLM {T : ℝ} (hT : 0 < T) (p : ℝ)
    {d l : ℕ} (c : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : H1Curve T d) :
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) P
        (hP.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM hT p c hc P hP s γStar) γStar := by
  have hEuc := isNewtonDifferentiableAt_obstaclePenaltyDerivCLM hT p c hc s γStar
  rw [isNewtonDifferentiableAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hEuc
  refine isNewtonDifferentiableAt_of_apply_bound fun ε hε ↦ ?_
  filter_upwards [@hEuc (ε / 2) (by positivity),
    obstacleTransported_connDiff_bound hT p c hc P hP γStar hε] with γ hEucγ hConnγ φ
  have hEucApply : |obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) φ.1 -
      (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1 -
        obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)| ≤
      (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by
    have h1 := ContinuousLinearMap.le_opNorm
      (obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) -
        (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ -
          obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar)) φ.1
    have hφnorm : ‖φ.1‖ = ‖φ‖ := rfl
    calc _ ≤ ‖obstaclePenaltySecondDerivCLM hT p c hc s γ (γ - γStar) -
            (obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γ -
              obstaclePenaltyDerivCLM hT p c (fun i ↦ (hc i).of_le one_le_two) γStar)‖ *
            ‖φ‖ := by simpa only [sub_apply, Real.norm_eq_abs, hφnorm] using h1
      _ ≤ ((ε / 2) * ‖γ - γStar‖) * ‖φ‖ := mul_le_mul_of_nonneg_right hEucγ (norm_nonneg _)
      _ = (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by ring
  rw [obstacleTransported_connDiff_eq hT p c hc P hP s γStar γ φ]
  calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (ε / 2) * ‖γ - γStar‖ * ‖φ‖ + (ε / 2) * ‖γ - γStar‖ * ‖φ‖ :=
        add_le_add hEucApply (hConnγ φ)
    _ = ε * ‖γ - γStar‖ * ‖φ‖ := by ring

end ObstacleSemismoothCLM

section NorthPoleCapSemismooth

/-- Smoothness of `northPoleCapConstraint`. -/
theorem contDiff_northPoleCapConstraint {n : WithTop ℕ∞} (hRef : ℝ) :
    ContDiff ℝ n (northPoleCapConstraint hRef) := by
  rw [show northPoleCapConstraint hRef = fun y ↦ EuclideanSpace.proj 2 y - 1 + hRef from
    funext (northPoleCapConstraint_def hRef)]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
    contDiff_const

/-- Covariant semismooth Newton differentiability for the north-pole spherical cap obstacle
problem (`northPoleCapConstraint hRef`, `sphereOrthProj`) on `TangentH1Curve` (`0 < T`) for
every `s : ℝ` without active-set measure restrictions. -/
theorem isNewtonDifferentiableAt_northPoleCap_transported {T : ℝ} (hT : 0 < T) (p hRef s : ℝ)
    (γStar : H1Curve T 3) :
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM hT p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
        (fun _ ↦ contDiff_northPoleCapConstraint hRef)
        sphereOrthProj (contDiff_sphereOrthProj.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM hT p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
        (fun _ ↦ contDiff_northPoleCapConstraint hRef)
        sphereOrthProj contDiff_sphereOrthProj s γStar) γStar :=
  isNewtonDifferentiableAt_obstacleTransportedDerivCLM hT p
    (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
    (fun _ ↦ contDiff_northPoleCapConstraint hRef)
    sphereOrthProj contDiff_sphereOrthProj s γStar

/-- Smooth meridian arc on `S² ⊂ ℝ³` crossing the north-pole spherical cap boundary `c = 0`:
feasible at endpoints `t = 0, 1` (`c < 0`) and penetrating the cap at `t = 1 / 2` (`c > 0`). -/
noncomputable def capCrossingCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * (t - 1 / 2)), 0, Real.cos (Real.pi * (t - 1 / 2))]

theorem capCrossingCurve_mem_sphere (t : ℝ) :
    capCrossingCurve t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [capCrossingCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact Real.sin_sq_add_cos_sq _

theorem contDiff_capCrossingCurve {n : WithTop ℕ∞} : ContDiff ℝ n capCrossingCurve := by
  have hVec : ContDiff ℝ n (fun t : ℝ ↦ ![Real.sin (Real.pi * (t - 1 / 2)), 0,
      Real.cos (Real.pi * (t - 1 / 2))]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    · exact contDiff_const
    · exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hVec

theorem capCrossingCurve_zero :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 0) = -4 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((0 : ℝ) - 1 / 2)) = 0 := by
    rw [show Real.pi * ((0 : ℝ) - 1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
  rw [hcos]; norm_num

theorem capCrossingCurve_one :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 1) = -4 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((1 : ℝ) - 1 / 2)) = 0 := by
    rw [show Real.pi * ((1 : ℝ) - 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [hcos]; norm_num

theorem capCrossingCurve_half :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve (1 / 2)) = 1 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((1 / 2 : ℝ) - 1 / 2)) = 1 := by
    rw [show Real.pi * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, Real.cos_zero]
  rw [hcos]; norm_num

/-- `capCrossingCurve` attains the obstacle boundary `c = 0` on `[0, 1]`. -/
theorem capCrossingCurve_contact :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve t) = 0 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve t))
      (Set.Icc 0 (1 / 2)) :=
    ((contDiff_northPoleCapConstraint (n := 0) (1 / 5)).continuous.comp
      (contDiff_capCrossingCurve (n := 0)).continuous).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 0))
      (northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve (1 / 2))) := by
    rw [capCrossingCurve_zero, capCrossingCurve_half]; norm_num
  obtain ⟨t, ht, hEq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, hEq⟩

/-- The transported north-pole cap operator is `IsNewtonDifferentiableAt` at `capCrossingCurve`
in `H1Curve 1 3` for every `s : ℝ`, even though `capCrossingCurve` crosses `c = 0` transversely. -/
theorem isNewtonDifferentiableAt_northPoleCap_capCrossing (p s : ℝ) :
    let γStar := h1CurveOfContDiff zero_lt_one (contDiff_capCrossingCurve (n := 1))
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM zero_lt_one p
        (fun _ : Fin 1 ↦ northPoleCapConstraint (1 / 5 : ℝ))
        (fun _ ↦ contDiff_northPoleCapConstraint (1 / 5 : ℝ))
        sphereOrthProj (contDiff_sphereOrthProj.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM zero_lt_one p
        (fun _ : Fin 1 ↦ northPoleCapConstraint (1 / 5 : ℝ))
        (fun _ ↦ contDiff_northPoleCapConstraint (1 / 5 : ℝ))
        sphereOrthProj contDiff_sphereOrthProj s γStar) γStar :=
  isNewtonDifferentiableAt_northPoleCap_transported zero_lt_one p (1 / 5 : ℝ) s
    (h1CurveOfContDiff zero_lt_one (contDiff_capCrossingCurve (n := 1)))

end NorthPoleCapSemismooth

end Papers.arxiv_2507_13836
