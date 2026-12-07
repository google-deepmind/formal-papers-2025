module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.AreaBoundaryIntegral

/-!
# Boundary Arc Slice Integrals, Antiderivatives, and Branch-Wrap Counts

Formalization of the horizontal-slice circular boundary integral representations for
`possiblePos a v r` and `nonEmptyPos a r`, the symmetric angular antiderivative `A_k(t; r)`,
endpoint orientation signs `c_v(x_{ij±})`, closed-form `A(x_{ij±}; r)` (`prior.tex:988-1003`),
and open-interval constant `2π` branch-wrap / full-circle counts on `(r_l, r_{l+1})`.

## Main declarations

* `volume_possiblePos_eq_sliceIntegral`, `volume_nonEmptyPos_eq_sliceIntegral`: horizontal-slice
  circular boundary integral representations for `possiblePos a v r` and `nonEmptyPos a r`.
* `arcSymmetricAntideriv`, `hasDerivAt_arcSymmetricAntideriv`, `integral_arcAreaIntegrand_eq_sub`,
  `arcSymmetricAntideriv_add_two_pi_mul_int`: symmetric angular antiderivative `A_k(t; r)` and its
  `2π`-shift law.
* `boundaryOrientSign`, `nonEmptyBoundaryOrientSign`, `arcAreaAntideriv`,
  `arcSymmetricAntideriv_interAngle_eq_arcAreaAntideriv`: endpoint orientation sign `c_v(x_{ij±})`
  and closed-form boundary antiderivative `A(x_{ij±}; r)`.
* `arcStartWrapShift`, `arcEndWrapShift`, `possiblePosWrapCount`, `nonEmptyPosWrapCount`,
  `possiblePosWrapCount_const_on_Ioo`, `nonEmptyPosWrapCount_const_on_Ioo`: open-interval
  constant integer counts tracking `2π` angular branch wraps and isolated full circles.

## Source correspondence

* Section 3.1.2 (`prior.tex`): Theorem 2 (`prior.tex:818-835`) and Proposition 1
  (`prior.tex:947-1003`, `1053-1056`, `1142`).
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace

/-! ### Verification of Fubini slice hypotheses for `possiblePos` and `nonEmptyPos` -/

section SphereBoundaryHypotheses

lemma measurableSet_isRelevantPoint (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | IsRelevantPoint a v r p} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | IsRelevantPoint a v r p} := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | IsRelevantPoint a v r p} =
        (⋂ x ∈ v, {p : EuclideanSpace ℝ (Fin 2) | dist p x ≤ r}) ∩
          (⋂ x ∈ a \ v, {p : EuclideanSpace ℝ (Fin 2) | r ≤ dist p x}) := by
      ext p; simp [isRelevantPoint_iff]
    rw [heq]
    exact (isClosed_biInter fun _ _ ↦ isClosed_le (continuous_id.dist continuous_const)
      continuous_const).inter
      (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const
        (continuous_id.dist continuous_const))
  exact hclosed.measurableSet

lemma measurableSet_isNonEmptyRelevantPoint (a : Finset (EuclideanSpace ℝ (Fin 2)))
    (r : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | IsNonEmptyRelevantPoint a r p} := by
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 2) | IsNonEmptyRelevantPoint a r p} := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | IsNonEmptyRelevantPoint a r p} =
        ⋂ x ∈ a, {p : EuclideanSpace ℝ (Fin 2) | r ≤ dist p x} := by
      ext p; simp [isNonEmptyRelevantPoint_iff]
    rw [heq]
    exact isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  exact hclosed.measurableSet

private lemma possiblePos_hlocal_off {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    (r : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ ⋃ x ∈ a, Metric.sphere x r) :
    ∃ δ > 0, Metric.ball p δ ⊆ possiblePos a v r ∨
      Disjoint (Metric.ball p δ) (possiblePos a v r) := by
  simp only [Set.mem_iUnion, Metric.mem_sphere, not_exists] at hp
  by_cases hcore : (∀ x ∈ v, dist p x < r) ∧ (∀ x ∈ a \ v, r < dist p x)
  · let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      (⋂ x ∈ v, Metric.ball x r) ∩ (⋂ x ∈ a \ v, (Metric.closedBall x r)ᶜ)
    have hU_open : IsOpen U :=
      (v.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball).inter
        ((a \ v).finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl)
    have hpU : p ∈ U := by
      refine ⟨Set.mem_iInter₂.mpr fun x hx ↦ Metric.mem_ball.mpr (hcore.1 x hx),
        Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
      simpa [Metric.mem_closedBall] using hcore.2 x hx
    rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, Or.inl (hball.trans fun q hq ↦ ?_)⟩
    refine mem_possiblePos_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (Metric.mem_ball.mp (Set.mem_iInter₂.mp hq.1 x hx)).le
    · simpa [Metric.mem_closedBall] using Set.mem_iInter₂.mp hq.2 x hx
  · rw [not_and_or, not_forall, not_forall] at hcore
    rcases hcore with ⟨x, hx⟩ | ⟨x, hx⟩
    · rcases not_imp.mp hx with ⟨hxv, hle⟩
      have hgt : r < dist p x := lt_of_le_of_ne (not_lt.mp hle) (Ne.symm (hp x (hva hxv)))
      have hpU : p ∈ (Metric.closedBall x r)ᶜ := by simpa [Metric.mem_closedBall] using hgt
      rcases Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl p hpU with
        ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun q hqb hqp ↦ ?_)⟩
      exact hball hqb (Metric.mem_closedBall.mpr ((mem_possiblePos_iff.mp hqp).1 x hxv))
    · rcases not_imp.mp hx with ⟨hxav, hle⟩
      have hlt : dist p x < r :=
        lt_of_le_of_ne (not_lt.mp hle) (hp x (Finset.mem_sdiff.mp hxav).1)
      rcases Metric.isOpen_iff.mp Metric.isOpen_ball p (Metric.mem_ball.mpr hlt) with
        ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun q hqb hqp ↦ ?_)⟩
      exact not_lt.mpr (Metric.mem_ball.mp (hball hqb)).le ((mem_possiblePos_iff.mp hqp).2 x hxav)

private lemma possiblePos_hlocal_sphere {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {r : ℝ} {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (_hpx : dist p x = r)
    (hother : ∀ z ∈ a, z ≠ x → dist p z ≠ r) :
    (¬ IsRelevantPoint a v r p →
      ∃ δ > 0, Metric.ball p δ ⊆ possiblePos a v r ∨
        Disjoint (Metric.ball p δ) (possiblePos a v r)) ∧
    (IsRelevantPoint a v r p →
      ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
        q ∈ possiblePos a v r ↔
          (if outwardNormalSign v x = 1 then dist q x ≤ r else r < dist q x)) := by
  classical
  constructor
  · intro hnot
    rw [isRelevantPoint_iff, not_and_or, not_forall, not_forall] at hnot
    rcases hnot with ⟨z, hz⟩ | ⟨z, hz⟩
    · rcases not_imp.mp hz with ⟨hzv, hgt⟩
      have hgt' : r < dist p z := not_le.mp hgt
      have hpU : p ∈ (Metric.closedBall z r)ᶜ := by simpa [Metric.mem_closedBall] using hgt'
      rcases Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl p hpU with
        ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun q hqb hqp ↦ ?_)⟩
      exact hball hqb (Metric.mem_closedBall.mpr ((mem_possiblePos_iff.mp hqp).1 z hzv))
    · rcases not_imp.mp hz with ⟨hzav, hlt⟩
      have hlt' : dist p z < r := not_le.mp hlt
      rcases Metric.isOpen_iff.mp Metric.isOpen_ball p (Metric.mem_ball.mpr hlt') with
        ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun q hqb hqp ↦ ?_)⟩
      exact not_lt.mpr (Metric.mem_ball.mp (hball hqb)).le ((mem_possiblePos_iff.mp hqp).2 z hzav)
  · intro hrel
    rw [isRelevantPoint_iff] at hrel
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      (⋂ z ∈ v.erase x, Metric.ball z r) ∩ (⋂ z ∈ (a \ v).erase x, (Metric.closedBall z r)ᶜ)
    have hU_open : IsOpen U :=
      ((v.erase x).finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball).inter
        (((a \ v).erase x).finite_toSet.isOpen_biInter fun _ _ ↦
          Metric.isClosed_closedBall.isOpen_compl)
    have hpU : p ∈ U := by
      refine ⟨Set.mem_iInter₂.mpr fun z hz ↦ ?_, Set.mem_iInter₂.mpr fun z hz ↦ ?_⟩
      · rcases Finset.mem_erase.mp hz with ⟨hzx, hzv⟩
        exact Metric.mem_ball.mpr (lt_of_le_of_ne (hrel.1 z hzv) (hother z (hva hzv) hzx))
      · rcases Finset.mem_erase.mp hz with ⟨hzx, hzav⟩
        have hgt : r < dist p z :=
          lt_of_le_of_ne (hrel.2 z hzav) (hother z (Finset.mem_sdiff.mp hzav).1 hzx).symm
        simpa [Metric.mem_closedBall] using hgt
    rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    have hqU := hball hq
    have hq_v : ∀ z ∈ v, z ≠ x → dist q z < r := fun z hzv hzx ↦
      Metric.mem_ball.mp (Set.mem_iInter₂.mp hqU.1 z (Finset.mem_erase.mpr ⟨hzx, hzv⟩))
    have hq_av : ∀ z ∈ a \ v, z ≠ x → r < dist q z := fun z hzav hzx ↦ by
      simpa [Metric.mem_closedBall] using
        Set.mem_iInter₂.mp hqU.2 z (Finset.mem_erase.mpr ⟨hzx, hzav⟩)
    rw [mem_possiblePos_iff]
    by_cases hxv : x ∈ v
    · rw [outwardNormalSign_of_mem hxv, ite_eq_left rfl]
      refine ⟨fun h ↦ h.1 x hxv, fun hqx ↦ ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩⟩
      · rcases eq_or_ne z x with rfl | hzx
        · exact hqx
        · exact (hq_v z hzv hzx).le
      · exact hq_av z hzav (fun heq ↦ (Finset.mem_sdiff.mp hzav).2 (heq ▸ hxv))
    · have hne1 : outwardNormalSign v x ≠ 1 := by
        rw [outwardNormalSign_of_notMem hxv]; norm_num
      rw [ite_eq_right hne1]
      have hxav : x ∈ a \ v := Finset.mem_sdiff.mpr ⟨hx, hxv⟩
      refine ⟨fun h ↦ h.2 x hxav, fun hqx ↦ ⟨fun z hzv ↦ ?_, fun z hzav ↦ ?_⟩⟩
      · exact (hq_v z hzv (fun heq ↦ hxv (heq ▸ hzv))).le
      · rcases eq_or_ne z x with rfl | hzx
        · exact hqx
        · exact hq_av z hzav hzx

private lemma nonEmptyPos_hlocal_off (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ ⋃ x ∈ a, Metric.sphere x r) :
    ∃ δ > 0, Metric.ball p δ ⊆ nonEmptyPos a r ∨ Disjoint (Metric.ball p δ) (nonEmptyPos a r) := by
  simp only [Set.mem_iUnion, Metric.mem_sphere, not_exists] at hp
  by_cases hex : ∃ x ∈ a, dist p x < r
  · rcases hex with ⟨x, hxa, hlt⟩
    rcases Metric.isOpen_iff.mp Metric.isOpen_ball p (Metric.mem_ball.mpr hlt) with ⟨δ, hδ, hball⟩
    exact ⟨δ, hδ, Or.inl (hball.trans fun q hq ↦
      mem_nonEmptyPos_iff.mpr ⟨x, hxa, (Metric.mem_ball.mp hq).le⟩)⟩
  · push Not at hex
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ x ∈ a, (Metric.closedBall x r)ᶜ
    have hU_open : IsOpen U :=
      a.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl
    have hpU : p ∈ U := Set.mem_iInter₂.mpr fun x hxa ↦ by
      simpa [Metric.mem_closedBall] using lt_of_le_of_ne (hex x hxa) (Ne.symm (hp x hxa))
    rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, Or.inr (Set.disjoint_left.mpr fun q hqb hqp ↦ ?_)⟩
    rcases mem_nonEmptyPos_iff.mp hqp with ⟨x, hxa, hle⟩
    exact Set.mem_iInter₂.mp (hball hqb) x hxa (Metric.mem_closedBall.mpr hle)

private lemma nonEmptyPos_hlocal_sphere (a : Finset (EuclideanSpace ℝ (Fin 2))) {r : ℝ}
    {x p : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) (_hpx : dist p x = r)
    (hother : ∀ z ∈ a, z ≠ x → dist p z ≠ r) :
    (¬ IsNonEmptyRelevantPoint a r p →
      ∃ δ > 0, Metric.ball p δ ⊆ nonEmptyPos a r ∨
        Disjoint (Metric.ball p δ) (nonEmptyPos a r)) ∧
    (IsNonEmptyRelevantPoint a r p →
      ∃ δ > 0, ∀ q ∈ Metric.ball p δ,
        q ∈ nonEmptyPos a r ↔ (if (1 : ℝ) = 1 then dist q x ≤ r else r < dist q x)) := by
  constructor
  · intro hnot
    rw [isNonEmptyRelevantPoint_iff, not_forall] at hnot
    rcases hnot with ⟨z, hz⟩
    rcases not_imp.mp hz with ⟨hza, hlt⟩
    rcases Metric.isOpen_iff.mp Metric.isOpen_ball p (Metric.mem_ball.mpr (not_le.mp hlt)) with
      ⟨δ, hδ, hball⟩
    exact ⟨δ, hδ, Or.inl (hball.trans fun q hq ↦
      mem_nonEmptyPos_iff.mpr ⟨z, hza, (Metric.mem_ball.mp hq).le⟩)⟩
  · intro hrel
    rw [isNonEmptyRelevantPoint_iff] at hrel
    let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ z ∈ a.erase x, (Metric.closedBall z r)ᶜ
    have hU_open : IsOpen U :=
      (a.erase x).finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isClosed_closedBall.isOpen_compl
    have hpU : p ∈ U := Set.mem_iInter₂.mpr fun z hz ↦ by
      rcases Finset.mem_erase.mp hz with ⟨hzx, hza⟩
      simpa [Metric.mem_closedBall] using lt_of_le_of_ne (hrel z hza) (hother z hza hzx).symm
    rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [ite_eq_left rfl, mem_nonEmptyPos_iff]
    refine ⟨?_, fun hqx ↦ ⟨x, hx, hqx⟩⟩
    rintro ⟨z, hza, hqz⟩
    rcases eq_or_ne z x with rfl | hzx
    · exact hqz
    · exfalso
      have hgt : r < dist q z := by
        simpa [Metric.mem_closedBall] using
          Set.mem_iInter₂.mp (hball hq) z (Finset.mem_erase.mpr ⟨hzx, hza⟩)
      linarith

/-- Horizontal-slice integral representation for `volume.real (possiblePos a v r)`. -/
theorem volume_possiblePos_eq_sliceIntegral {a v : Finset (EuclideanSpace ℝ (Fin 2))}
    (hv : v.Nonempty) (hva : v ⊆ a) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real (possiblePos a v r) =
      ∑ x ∈ a, ∫ t in (0 : ℝ)..(2 * Real.pi), by
        classical
        exact if IsRelevantPoint a v r (arcPoint x r t) then
          outwardNormalSign v x * (arcPoint x r t) 0 * (r * Real.cos t)
        else 0 := by
  classical
  exact horiz_slice_integral_of_sphereBoundary a hr (isBounded_possiblePos hv r)
    (measurableSet_possiblePos a v r) (measurableSet_isRelevantPoint a v r)
    (fun x _ ↦ by
      by_cases hx : x ∈ v
      · left; exact outwardNormalSign_of_mem hx
      · right; exact outwardNormalSign_of_notMem hx)
    (fun p hp ↦ possiblePos_hlocal_off hva r hp)
    (fun x hx p hpx hother ↦ possiblePos_hlocal_sphere hva hx hpx hother)

/-- Horizontal-slice integral representation for `volume.real (nonEmptyPos a r)`. -/
theorem volume_nonEmptyPos_eq_sliceIntegral (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume.real (nonEmptyPos a r) =
      ∑ x ∈ a, ∫ t in (0 : ℝ)..(2 * Real.pi), by
        classical
        exact if IsNonEmptyRelevantPoint a r (arcPoint x r t) then
          (1 : ℝ) * (arcPoint x r t) 0 * (r * Real.cos t)
        else 0 := by
  classical
  exact horiz_slice_integral_of_sphereBoundary a hr (isCompact_nonEmptyPos a r).isBounded
    (measurableSet_nonEmptyPos a r) (measurableSet_isNonEmptyRelevantPoint a r)
    (fun _ _ ↦ Or.inl rfl)
    (fun p hp ↦ nonEmptyPos_hlocal_off a r hp)
    (fun x hx p hpx hother ↦ nonEmptyPos_hlocal_sphere a hx hpx hother)

end SphereBoundaryHypotheses

/-! ### Antiderivatives, endpoint orientation signs, and branch-wrap counts -/

section ElementaryArcAntiderivatives

/-- Symmetric angular antiderivative `(r ^ 2 / 2) * t + (r / 2) * (x₀ sin t - x₁ cos t)` of
`arcAreaIntegrand 1 x r` (`prior.tex:969`). -/
noncomputable def arcSymmetricAntideriv (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) : ℝ :=
  (r ^ 2 / 2) * t + (r / 2) * (x 0 * Real.sin t - x 1 * Real.cos t)

lemma arcSymmetricAntideriv_def (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    arcSymmetricAntideriv x r t =
      (r ^ 2 / 2) * t + (r / 2) * (x 0 * Real.sin t - x 1 * Real.cos t) := by rfl

lemma hasDerivAt_arcSymmetricAntideriv (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    HasDerivAt (arcSymmetricAntideriv x r) (arcAreaIntegrand 1 x r t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (r ^ 2 / 2) * u) ((r ^ 2 / 2) * 1) t :=
    (hasDerivAt_id t).const_mul _
  have h2 : HasDerivAt (fun u : ℝ ↦ x 0 * Real.sin u - x 1 * Real.cos u)
      (x 0 * Real.cos t - x 1 * (-Real.sin t)) t :=
    ((Real.hasDerivAt_sin t).const_mul (x 0)).sub ((Real.hasDerivAt_cos t).const_mul (x 1))
  refine (h1.add (h2.const_mul (r / 2))).congr_deriv ?_
  rw [arcAreaIntegrand_eq_trig]
  ring

theorem integral_arcAreaIntegrand_eq_sub (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (r a b : ℝ) :
    ∫ t in a..b, arcAreaIntegrand c x r t =
      c * (arcSymmetricAntideriv x r b - arcSymmetricAntideriv x r a) := by
  have heq : (fun t ↦ arcAreaIntegrand c x r t) = fun t ↦ c * arcAreaIntegrand 1 x r t := by
    ext t; rw [arcAreaIntegrand_eq_trig, arcAreaIntegrand_eq_trig]; ring
  have hcont : Continuous (fun t ↦ arcAreaIntegrand 1 x r t) := by
    have hfun : (fun t ↦ arcAreaIntegrand 1 x r t) =
        fun t ↦ (1 / 2 : ℝ) * (r ^ 2 + r * (x 0 * Real.cos t + x 1 * Real.sin t)) := by
      ext t; rw [arcAreaIntegrand_eq_trig]
    rw [hfun]; fun_prop
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_arcSymmetricAntideriv x r t) (hcont.intervalIntegrable _ _)]

lemma arcSymmetricAntideriv_add_two_pi_mul_int (x : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) (n : ℤ) :
    arcSymmetricAntideriv x r (t + (n : ℝ) * (2 * Real.pi)) =
      arcSymmetricAntideriv x r t + (n : ℝ) * Real.pi * r ^ 2 := by
  rw [arcSymmetricAntideriv_def, arcSymmetricAntideriv_def]
  have hsin : Real.sin (t + (n : ℝ) * (2 * Real.pi)) = Real.sin t := by simp
  have hcos : Real.cos (t + (n : ℝ) * (2 * Real.pi)) = Real.cos t := by simp
  rw [hsin, hcos]
  ring

/-- Boundary orientation sign `c_v(x_{ij±}) = (± 1) * c_v(x_i) * c_v(x_j)`
(`prior.tex:910, 1053-1056`). -/
noncomputable def boundaryOrientSign (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) : ℝ :=
  (if isPos then 1 else -1) * outwardNormalSign v x * outwardNormalSign v y

lemma boundaryOrientSign_def (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    boundaryOrientSign v x y isPos =
      (if isPos then 1 else -1) * outwardNormalSign v x * outwardNormalSign v y := by rfl

/-- Boundary orientation sign for `nonEmptyPos a r`: `c_∅(x_{ij±}) = ∓ 1`
(`prior.tex:931, 1142`). -/
noncomputable def nonEmptyBoundaryOrientSign (isPos : Bool) : ℝ :=
  if isPos then -1 else 1

lemma nonEmptyBoundaryOrientSign_def (isPos : Bool) :
    nonEmptyBoundaryOrientSign isPos = if isPos then -1 else 1 := by rfl

lemma boundaryOrientSign_empty (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    boundaryOrientSign ∅ x y isPos = -nonEmptyBoundaryOrientSign isPos := by
  cases isPos <;> simp [boundaryOrientSign, nonEmptyBoundaryOrientSign]

lemma boundaryOrientSign_swap (v : Finset (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) :
    boundaryOrientSign v x y isPos + boundaryOrientSign v y x (!isPos) = 0 := by
  cases isPos <;> simp [boundaryOrientSign] <;> ring

/-- Closed-form boundary antiderivative `A(x_{ij±}; r)` (`prior.tex:1000-1003`). -/
noncomputable def arcAreaAntideriv (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool)
    (r : ℝ) : ℝ :=
  let α := paperAngle x y
  let β := halfChordAngle x y r
  let sgn : ℝ := if isPos then 1 else -1
  (r ^ 2 / 2) * α + sgn * ((r ^ 2 / 2) * β) +
    (dist x y / 4) * ⟪x, EuclideanGeometry.unitDir (α - Real.pi / 2)⟫_ℝ +
    sgn * ((r / 2) * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) *
      ⟪x, EuclideanGeometry.unitDir α⟫_ℝ)

lemma arcAreaAntideriv_def (x y : EuclideanSpace ℝ (Fin 2)) (isPos : Bool) (r : ℝ) :
    arcAreaAntideriv x y isPos r =
      (r ^ 2 / 2) * paperAngle x y +
        (if isPos then 1 else -1) * ((r ^ 2 / 2) * halfChordAngle x y r) +
        (dist x y / 4) * ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫_ℝ +
        (if isPos then 1 else -1) *
          ((r / 2) * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) *
            ⟪x, EuclideanGeometry.unitDir (paperAngle x y)⟫_ℝ) := by rfl

theorem arcSymmetricAntideriv_interAngle_eq_arcAreaAntideriv
    {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hle : dist x y ≤ 2 * r)
    (isPos : Bool) :
    arcSymmetricAntideriv x r (interAngle x (y, isPos) r) = arcAreaAntideriv x y isPos r := by
  let α := paperAngle x y
  let β := halfChordAngle x y r
  let sgn : ℝ := if isPos then 1 else -1
  have ht : interAngle x (y, isPos) r = α + sgn * β := by
    rw [interAngle_def]
    cases isPos <;> simp [circleInterAnglePos_def, circleInterAngleNeg_def, α, β, sgn]
    ring
  have hcos_β : Real.cos β = dist x y / (2 * r) := by
    have hnn : 0 ≤ dist x y / (2 * r) := div_nonneg dist_nonneg (by positivity)
    dsimp only [β]
    rw [halfChordAngle_def]
    exact Real.cos_arccos (by linarith) ((div_le_one (by linarith)).mpr hle)
  have hsin_β : Real.sin β = Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) := by
    dsimp only [β]
    rw [halfChordAngle_def]
    exact Real.sin_arccos _
  have hcos_sgn : Real.cos (sgn * β) = Real.cos β := by
    cases isPos <;> simp [sgn]
  have hsin_sgn : Real.sin (sgn * β) = sgn * Real.sin β := by
    cases isPos <;> simp [sgn]
  have hinn1 : ⟪x, EuclideanGeometry.unitDir (α - Real.pi / 2)⟫_ℝ =
      x 0 * Real.sin α - x 1 * Real.cos α := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, EuclideanGeometry.unitDir_apply_zero,
      EuclideanGeometry.unitDir_apply_one, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    ring
  have hinn2 : ⟪x, EuclideanGeometry.unitDir α⟫_ℝ = x 0 * Real.cos α + x 1 * Real.sin α := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, EuclideanGeometry.unitDir_apply_zero,
      EuclideanGeometry.unitDir_apply_one]
    ring
  rw [arcSymmetricAntideriv_def, arcAreaAntideriv_def, ht]
  change (r ^ 2 / 2) * (α + sgn * β) +
      (r / 2) * (x 0 * Real.sin (α + sgn * β) - x 1 * Real.cos (α + sgn * β)) =
    (r ^ 2 / 2) * α + sgn * ((r ^ 2 / 2) * β) +
      (dist x y / 4) * ⟪x, EuclideanGeometry.unitDir (α - Real.pi / 2)⟫_ℝ +
      sgn * ((r / 2) * Real.sqrt (1 - (dist x y / (2 * r)) ^ 2) *
        ⟪x, EuclideanGeometry.unitDir α⟫_ℝ)
  rw [Real.sin_add, Real.cos_add, hcos_sgn, hsin_sgn, hcos_β, hsin_β, hinn1, hinn2]
  field_simp [hr.ne']
  ring

/-- Integer `2π` branch-wrap shift at the upper endpoint of the `k`-th elementary arc in `L`. -/
noncomputable def arcEndWrapShift (x : EuclideanSpace ℝ (Fin 2))
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool)
    (L : List (EuclideanSpace ℝ (Fin 2) × Bool)) (r : ℝ) (k : ℕ) : ℤ :=
  if hk1 : k + 1 < L.length then
    -⌊(interAngle x (L[k + 1]'hk1) r - interAngle x l₀ r) / (2 * Real.pi)⌋
  else 1

lemma arcEndWrapShift_def (x : EuclideanSpace ℝ (Fin 2))
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool)
    (L : List (EuclideanSpace ℝ (Fin 2) × Bool)) (r : ℝ) (k : ℕ) :
    arcEndWrapShift x l₀ L r k =
      if hk1 : k + 1 < L.length then
        -⌊(interAngle x (L[k + 1]'hk1) r - interAngle x l₀ r) / (2 * Real.pi)⌋
      else 1 := by rfl

/-- Integer `2π` branch-wrap shift at the lower endpoint of the `k`-th elementary arc in `L`. -/
noncomputable def arcStartWrapShift (x : EuclideanSpace ℝ (Fin 2))
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool)
    (L : List (EuclideanSpace ℝ (Fin 2) × Bool)) (r : ℝ) (k : ℕ) : ℤ :=
  if hk : k < L.length then
    -⌊(interAngle x (L[k]'hk) r - interAngle x l₀ r) / (2 * Real.pi)⌋
  else 0

lemma arcStartWrapShift_def (x : EuclideanSpace ℝ (Fin 2))
    (l₀ : EuclideanSpace ℝ (Fin 2) × Bool)
    (L : List (EuclideanSpace ℝ (Fin 2) × Bool)) (r : ℝ) (k : ℕ) :
    arcStartWrapShift x l₀ L r k =
      if hk : k < L.length then
        -⌊(interAngle x (L[k]'hk) r - interAngle x l₀ r) / (2 * Real.pi)⌋
      else 0 := by rfl

/-- Exact integer count of `2π` angular branch-wraps and isolated full circles for `possiblePos a v
r` (Proposition 1 branch-wrap correction). -/
noncomputable def possiblePosWrapCount (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : ℤ := by
  classical
  exact ∑ x ∈ a,
    let sgn : ℤ := if x ∈ v then 1 else -1
    if h : (circleInterLabels a x r).Nonempty then
      let l₀ := Classical.choose h
      let L := orderedInterLabels a x l₀ r
      sgn * ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
        (arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k)
    else if IsRelevantPoint a v r (arcPoint x r 0) then sgn else 0

lemma possiblePosWrapCount_def (a v : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    possiblePosWrapCount a v r = by
      classical
      exact ∑ x ∈ a,
        let sgn : ℤ := if x ∈ v then 1 else -1
        if h : (circleInterLabels a x r).Nonempty then
          let l₀ := Classical.choose h
          let L := orderedInterLabels a x l₀ r
          sgn * ∑ k ∈ activeElementaryArcIndices a v x l₀ r,
            (arcEndWrapShift x l₀ L r k - arcStartWrapShift x l₀ L r k)
        else if IsRelevantPoint a v r (arcPoint x r 0) then sgn else 0 := by rfl

/-- Exact integer count of `2π` angular branch-wraps and isolated full circles for `nonEmptyPos a
r` (Proposition 1 branch-wrap correction). -/
noncomputable def nonEmptyPosWrapCount (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) : ℤ :=
  -possiblePosWrapCount a ∅ r

lemma nonEmptyPosWrapCount_def (a : Finset (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    nonEmptyPosWrapCount a r = -possiblePosWrapCount a ∅ r := by rfl

private lemma floor_relInterAngle_const_on_Ioo {a : Finset (EuclideanSpace ℝ (Fin 2))}
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ a) {l₀ l : EuclideanSpace ℝ (Fin 2) × Bool}
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r)
    (hl₀ : l₀ ∈ circleInterLabels a x r₁) (hl : l ∈ circleInterLabels a x r₁) :
    ⌊(interAngle x l r₁ - interAngle x l₀ r₁) / (2 * Real.pi)⌋ =
      ⌊(interAngle x l r₂ - interAngle x l₀ r₂) / (2 * Real.pi)⌋ := by
  by_cases hll₀ : l = l₀
  · subst hll₀; simp
  · have hsub : Set.Ioo r_l r_r ⊆ Set.Ioi 0 := fun r hr ↦
      Set.mem_Ioi.mpr (by linarith [hr.1, hrMin, hlo])
    let φ : ℝ → ℝ := fun r ↦ interAngle x l r - interAngle x l₀ r
    have hφ_cont : ContinuousOn φ (Set.Ioo r_l r_r) :=
      ((continuousOn_interAngle x l).sub (continuousOn_interAngle x l₀)).mono hsub
    have hne_wrap : ∀ r ∈ Set.Ioo r_l r_r, wrapAngleZeroTwoPi (φ r) ≠ 0 := fun r hr hzero ↦ by
      have hs := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr
      exact hll₀ (relInterAngle_injOn hrMin hlo hhi hdisj hx hr l₀ (hs ▸ hl) (hs ▸ hl₀)
        (by dsimp only; rw [relInterAngle_self, relInterAngle_def]; exact hzero))
    have haux : ∀ u v : ℝ, u ∈ Set.Ioo r_l r_r → v ∈ Set.Ioo r_l r_r → u ≤ v →
        ⌊φ u / (2 * Real.pi)⌋ = ⌊φ v / (2 * Real.pi)⌋ := fun u v hu hv huv ↦ by
      have hsub_cc : Set.Icc u v ⊆ Set.Ioo r_l r_r := fun t ht ↦
        ⟨lt_of_lt_of_le hu.1 ht.1, lt_of_le_of_lt ht.2 hv.2⟩
      have hdc : ContinuousOn (fun t ↦ φ t / (2 * Real.pi)) (Set.Icc u v) :=
        (hφ_cont.mono hsub_cc).div_const _
      rcases lt_trichotomy ⌊φ u / (2 * Real.pi)⌋ ⌊φ v / (2 * Real.pi)⌋ with hlt | heq | hgt
      · have h1 : φ u / (2 * Real.pi) < ((⌊φ u / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        have h2 : ((⌊φ u / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ (⌊φ v / (2 * Real.pi)⌋ : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.mpr hlt
        rcases intermediate_value_Icc huv hdc ⟨h1.le, h2.trans (Int.floor_le _)⟩ with ⟨c, hc, hfc⟩
        exact absurd (wrapAngleZeroTwoPi_eq_zero_iff.mpr
          ⟨_, (div_eq_iff Real.two_pi_pos.ne').mp hfc⟩) (hne_wrap c (hsub_cc hc))
      · exact heq
      · have h1 : φ v / (2 * Real.pi) < ((⌊φ v / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        have h2 : ((⌊φ v / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) ≤ (⌊φ u / (2 * Real.pi)⌋ : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.mpr hgt
        rcases intermediate_value_Icc' huv hdc ⟨h1.le, h2.trans (Int.floor_le _)⟩ with
          ⟨c, hc, hfc⟩
        exact absurd (wrapAngleZeroTwoPi_eq_zero_iff.mpr
          ⟨_, (div_eq_iff Real.two_pi_pos.ne').mp hfc⟩) (hne_wrap c (hsub_cc hc))
    rcases le_total r₁ r₂ with h | h
    · exact haux r₁ r₂ hr₁ hr₂ h
    · exact (haux r₂ r₁ hr₂ hr₁ h).symm

/-- On any open interval `(r_l, r_{l+1})` disjoint from `criticalRadiusSet`,
`possiblePosWrapCount a v r` is constant. -/
theorem possiblePosWrapCount_const_on_Ioo
    {a v : Finset (EuclideanSpace ℝ (Fin 2))} (hva : v ⊆ a)
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    possiblePosWrapCount a v r₁ = possiblePosWrapCount a v r₂ := by
  classical
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hs_eq := circleInterLabels_const_on_Ioo hlo hhi hdisj hx hr₁ hr₂
  by_cases h1 : (circleInterLabels a x r₁).Nonempty
  · have h2 : (circleInterLabels a x r₂).Nonempty := hs_eq ▸ h1
    rw [dite_eq_left h1, dite_eq_left h2]
    have hchoose : Classical.choose h1 = Classical.choose h2 := by
      have : ∀ (s₁ s₂ : Finset (EuclideanSpace ℝ (Fin 2) × Bool)) (hs : s₁ = s₂)
          (hs1 : s₁.Nonempty) (hs2 : s₂.Nonempty),
          Classical.choose hs1 = Classical.choose hs2 := by
        intro s₁ s₂ hs hs1 hs2; subst hs; rfl
      exact this _ _ hs_eq h1 h2
    let l₀ := Classical.choose h1
    have hl₀ : l₀ ∈ circleInterLabels a x r₁ := Classical.choose_spec h1
    have hL := orderedInterLabels_const_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀
    have hact := activeElementaryArcIndices_const_on_Ioo hva hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀
    simp_rw [← hchoose]
    rw [hact]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_len : k < (orderedInterLabels a x l₀ r₁).length :=
      (mem_activeElementaryArcIndices_iff.mp (hact ▸ hk)).1
    have hstart : arcStartWrapShift x l₀ (orderedInterLabels a x l₀ r₁) r₁ k =
        arcStartWrapShift x l₀ (orderedInterLabels a x l₀ r₂) r₂ k := by
      have h_mem : (orderedInterLabels a x l₀ r₁)[k]'hk_len ∈ circleInterLabels a x r₁ :=
        orderedInterLabels_mem_set (List.getElem_mem hk_len)
      have hk_len2 : k < (orderedInterLabels a x l₀ r₂).length := hL ▸ hk_len
      simp only [arcStartWrapShift, hk_len, hk_len2, ↓reduceDIte]
      have hfl := floor_relInterAngle_const_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀ h_mem
      congr 1; rw [hfl]; congr 3; simp only [hL]
    have hend : arcEndWrapShift x l₀ (orderedInterLabels a x l₀ r₁) r₁ k =
        arcEndWrapShift x l₀ (orderedInterLabels a x l₀ r₂) r₂ k := by
      by_cases hk1 : k + 1 < (orderedInterLabels a x l₀ r₁).length
      · have hk1_2 : k + 1 < (orderedInterLabels a x l₀ r₂).length := hL ▸ hk1
        have h_mem : (orderedInterLabels a x l₀ r₁)[k + 1]'hk1 ∈ circleInterLabels a x r₁ :=
          orderedInterLabels_mem_set (List.getElem_mem hk1)
        simp only [arcEndWrapShift, hk1, hk1_2, ↓reduceDIte]
        have hfl := floor_relInterAngle_const_on_Ioo hrMin hlo hhi hdisj hx hr₁ hr₂ hl₀ h_mem
        congr 1; rw [hfl]; congr 3; simp only [hL]
      · have hk1_2 : ¬ k + 1 < (orderedInterLabels a x l₀ r₂).length := hL ▸ hk1
        simp [arcEndWrapShift, hk1, hk1_2]
    rw [hstart, hend]
  · have h2 : ¬ (circleInterLabels a x r₂).Nonempty := by rw [← hs_eq]; exact h1
    rw [dite_eq_right h1, dite_eq_right h2]
    have hgt : ∀ y ∈ a, y ≠ x → ∀ r ∈ Set.Ioo r_l r_r, 2 * r < dist x y := fun y hy hyx r hr ↦ by
      have hnot : ¬ dist x y < 2 * r₁ := fun hlt ↦ h1 ⟨(y, true),
        mem_circleInterLabels_iff.mpr (mem_activePartners_iff.mpr ⟨hy, hyx, hlt⟩)⟩
      have hnot_r : ¬ dist x y < 2 * r := fun hlt ↦
        hnot ((dist_lt_two_mul_const_on_Ioo hlo hhi hdisj hx hy hyx.symm hr hr₁).mp hlt)
      exact lt_of_le_of_ne (not_lt.mp hnot_r)
        (dist_ne_two_mul_on_Ioo hlo hhi hdisj hx hy hyx.symm hr).symm
    have hchar : ∀ r : ℝ, 0 < r → r ∈ Set.Ioo r_l r_r →
        (IsRelevantPoint a v r (arcPoint x r 0) ↔ ∀ y ∈ v, y = x) := fun r hrpos hrI ↦ by
      rw [isRelevantPoint_iff]
      refine ⟨fun hrel y hyv ↦ by_contra fun hyx ↦ ?_,
        fun hsub ↦ ⟨fun y hyv ↦ ?_, fun y hyav ↦ ?_⟩⟩
      · have h2r := hgt y (hva hyv) hyx r hrI
        have htri := dist_triangle x (arcPoint x r 0) y
        rw [dist_comm x (arcPoint x r 0), dist_arcPoint, abs_of_pos hrpos] at htri
        linarith [hrel.1 y hyv]
      · rw [hsub y hyv, dist_arcPoint, abs_of_pos hrpos]
      · rcases Finset.mem_sdiff.mp hyav with ⟨hya, _⟩
        rcases eq_or_ne y x with rfl | hyx
        · rw [dist_arcPoint, abs_of_pos hrpos]
        · have h2r := hgt y hya hyx r hrI; have htri := dist_triangle x (arcPoint x r 0) y
          rw [dist_comm x (arcPoint x r 0), dist_arcPoint, abs_of_pos hrpos] at htri; linarith
    have hrel_iff : IsRelevantPoint a v r₁ (arcPoint x r₁ 0) ↔
        IsRelevantPoint a v r₂ (arcPoint x r₂ 0) :=
      (hchar r₁ (by linarith [hr₁.1, hrMin, hlo]) hr₁).trans
        (hchar r₂ (by linarith [hr₂.1, hrMin, hlo]) hr₂).symm
    simp only [hrel_iff]

/-- On any open interval `(r_l, r_{l+1})` disjoint from `criticalRadiusSet`,
`nonEmptyPosWrapCount a r` is constant. -/
theorem nonEmptyPosWrapCount_const_on_Ioo
    (a : Finset (EuclideanSpace ℝ (Fin 2)))
    {rMin rMax r_l r_r : ℝ} (hrMin : 0 ≤ rMin) (hlo : rMin ≤ r_l) (hhi : r_r ≤ rMax)
    (hdisj : Disjoint (Set.Ioo r_l r_r) (criticalRadiusSet a rMin rMax : Set ℝ))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo r_l r_r) (hr₂ : r₂ ∈ Set.Ioo r_l r_r) :
    nonEmptyPosWrapCount a r₁ = nonEmptyPosWrapCount a r₂ := by
  simp only [nonEmptyPosWrapCount]
  rw [possiblePosWrapCount_const_on_Ioo (Finset.empty_subset a) hrMin hlo hhi hdisj hr₁ hr₂]

end ElementaryArcAntiderivatives

end Papers.arxiv_2512_05539
