module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandar Miladinović,
   "$G\mathrm{-CGWH}$ spaces and their (homotopy) colimits", arXiv:2508.19037 (v1),
   https://arxiv.org/abs/2508.19037. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19037.SerreFibrationPullback

/-!
# Mapping Spaces out of Standard Disks and Spheres

This module proves that post-composition `C(K, Y₁) → C(K, Y₂)` with a weak homotopy equivalence
`f : C(Y₁, Y₂)` is a weak homotopy equivalence when `K = ULift.{u} (StdClosedBall k)` or
`K = ULift.{u} (StdSphere k)`, using contractibility of disks and cellular induction along the
hemisphere pushout `D^{k+1} ∪_{S^k} D^{k+1} ≅ S^{k+1}`. It also builds the PL pair homeomorphism
`(I × D^{k+1}, {0} × D^{k+1}) ≃ₜ (I × D^{k+1}, {0} × D^{k+1} ∪ I × S^k)` and proves that the
corner map out of `D^{k+1}` induced by a Serre fibration is a Serre fibration.

## Main declarations

- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_closedBall_precomp`: mapping out of
  `ULift.{u} (StdClosedBall k)` preserves weak homotopy equivalences.
- `Papers.arxiv_2508_19037.isWeakHomotopyEquivalence_sphere_precomp`: mapping out of
  `ULift.{u} (StdSphere k)` preserves weak homotopy equivalences.
- `Papers.arxiv_2508_19037.cylinderHornHomeo`: explicit PL pair homeomorphism on `I × D^{k+1}`.
- `Papers.arxiv_2508_19037.closedBallCornerTarget`,
  `Papers.arxiv_2508_19037.closedBallCornerMap`,
  `Papers.arxiv_2508_19037.serreFibrations_closedBall_sphere_cornerMap`: corner map and its
  Serre fibration property.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology unitInterval
open scoped Topology Topology.Homotopy ContinuousMap

namespace Papers.arxiv_2508_19037

section DisksAndSpheres

/-- Post-composition `C(ULift.{u} D^{k+1}, Y₁) → C(ULift.{u} D^{k+1}, Y₂)` with a weak homotopy
equivalence `f` is a weak homotopy equivalence, by contractibility of `D^{k+1}`. -/
theorem isWeakHomotopyEquivalence_closedBall_precomp (k : ℕ)
    {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : C(Y₁, Y₂)} (hf : f.IsWeakHomotopyEquivalence) :
    (postcompMap (ULift.{u} (StdClosedBall k)) f).IsWeakHomotopyEquivalence := by
  have hconv : Convex ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    convex_closedBall 0 1
  have h1 : ContractibleSpace (StdClosedBall k) :=
    hconv.contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcontr : ContractibleSpace (ULift.{u} (StdClosedBall k)) :=
    @Homeomorph.contractibleSpace (ULift.{u, 0} (StdClosedBall k)) (StdClosedBall k) _ _
      h1 Homeomorph.ulift
  obtain ⟨H⟩ := hcontr.hequiv_unit
  obtain ⟨hleft⟩ := H.left_inv
  let y₀ : ULift.{u} (StdClosedBall k) := H.invFun ()
  let heqY (Y : Type u) [TopologicalSpace Y] : C(ULift.{u} (StdClosedBall k), Y) ≃ₕ Y :=
    { toFun := ⟨fun φ ↦ φ y₀, continuous_eval_const y₀⟩
      invFun := ContinuousMap.const'
      left_inv := ⟨
        { toFun := fun ⟨t, φ⟩ ↦
            ⟨fun x ↦ φ (hleft.1 (t, x)),
              φ.continuous.comp (hleft.1.continuous.comp (continuous_const.prodMk continuous_id))⟩
          continuous_toFun := by
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            exact continuous_eval.comp
              ((continuous_snd.comp continuous_fst).prodMk
                (hleft.1.continuous.comp
                  ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
          map_zero_left := fun φ ↦ by
            ext x
            exact congrArg φ (hleft.apply_zero x)
          map_one_left := fun φ ↦ by
            ext x
            exact congrArg φ (hleft.apply_one x) }⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  have hsq : (⟨heqY Y₂, (heqY Y₂).continuous⟩ :
        C(C(ULift.{u} (StdClosedBall k), Y₂), Y₂)).comp
      (postcompMap (ULift.{u} (StdClosedBall k)) f) =
      f.comp ⟨heqY Y₁, (heqY Y₁).continuous⟩ := by
    ext φ
    rfl
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
    (heqY Y₂).isWeakHomotopyEquivalence
    (hsq ▸ hf.comp (heqY Y₁).isWeakHomotopyEquivalence)

private noncomputable def sphereSnoc (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  (WithLp.equiv 2 (Fin (k + 2) → ℝ)).symm (Fin.lastCases t v)

private lemma continuous_sphereSnoc (k : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦ sphereSnoc k p.1 p.2) := by
  have hfst : Continuous (fun p : EuclideanSpace ℝ (Fin (k + 1)) × ℝ ↦
      (p.1 : Fin (k + 1) → ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).continuous_of_finiteDimensional.comp continuous_fst
  refine ((WithLp.linearEquiv 2 ℝ (Fin (k + 2) → ℝ)).symm.continuous_of_finiteDimensional).comp
    (continuous_pi fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    exact continuous_snd
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    exact (continuous_apply j).comp hfst

private lemma sphereSnoc_apply_last (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ) :
    sphereSnoc k v t (Fin.last (k + 1)) = t := by
  simp [sphereSnoc]

private lemma sphereSnoc_apply_castSucc (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ)
    (j : Fin (k + 1)) :
    sphereSnoc k v t j.castSucc = v j := by
  simp [sphereSnoc]

private lemma norm_sq_sphereSnoc (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) (t : ℝ) :
    ‖sphereSnoc k v t‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp [sphereSnoc_apply_last, sphereSnoc_apply_castSucc, Real.norm_eq_abs, sq_abs]

private lemma sphereSnoc_mem_sphere (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1)))
    {t : ℝ} (ht : t ^ 2 = 1 - ‖v‖ ^ 2) :
    sphereSnoc k v t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖sphereSnoc k v t‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_sphereSnoc, ht]
    ring
  nlinarith [norm_nonneg (sphereSnoc k v t)]

private noncomputable def hemiUpMap (k : ℕ) :
    C(ULift.{u} (StdClosedBall k), ULift.{u} (StdSphere (k + 1))) where
  toFun x :=
    let v := x.down.1
    have hv : ‖v‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.down.2
    have hnonneg : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    ⟨⟨sphereSnoc k v (Real.sqrt (1 - ‖v‖ ^ 2)),
      sphereSnoc_mem_sphere k v (Real.sq_sqrt hnonneg)⟩⟩
  continuous_toFun := by
    have hv : Continuous (fun x : ULift.{u} (StdClosedBall k) ↦ x.down.1) :=
      continuous_subtype_val.comp continuous_uliftDown
    have hs : Continuous (fun x : ULift.{u} (StdClosedBall k) ↦
        sphereSnoc k x.down.1 (Real.sqrt (1 - ‖x.down.1‖ ^ 2))) :=
      (continuous_sphereSnoc k).comp
        (hv.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (hv.norm.pow 2))))
    refine continuous_uliftUp.comp (hs.subtype_mk fun x ↦ ?_)
    have hxv : ‖x.down.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.down.2
    have hnonneg : 0 ≤ 1 - ‖x.down.1‖ ^ 2 := by nlinarith [norm_nonneg x.down.1]
    exact sphereSnoc_mem_sphere k x.down.1 (Real.sq_sqrt hnonneg)

private noncomputable def hemiDnMap (k : ℕ) :
    C(ULift.{u} (StdClosedBall k), ULift.{u} (StdSphere (k + 1))) where
  toFun x :=
    let v := x.down.1
    have hv : ‖v‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.down.2
    have hnonneg : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    ⟨⟨sphereSnoc k v (-Real.sqrt (1 - ‖v‖ ^ 2)),
      sphereSnoc_mem_sphere k v (by rw [neg_sq]; exact Real.sq_sqrt hnonneg)⟩⟩
  continuous_toFun := by
    have hv : Continuous (fun x : ULift.{u} (StdClosedBall k) ↦ x.down.1) :=
      continuous_subtype_val.comp continuous_uliftDown
    have hs : Continuous (fun x : ULift.{u} (StdClosedBall k) ↦
        sphereSnoc k x.down.1 (-Real.sqrt (1 - ‖x.down.1‖ ^ 2))) :=
      (continuous_sphereSnoc k).comp
        (hv.prodMk (Real.continuous_sqrt.comp (continuous_const.sub (hv.norm.pow 2))).neg)
    refine continuous_uliftUp.comp (hs.subtype_mk fun x ↦ ?_)
    have hxv : ‖x.down.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.down.2
    have hnonneg : 0 ≤ 1 - ‖x.down.1‖ ^ 2 := by nlinarith [norm_nonneg x.down.1]
    exact sphereSnoc_mem_sphere k x.down.1 (by rw [neg_sq]; exact Real.sq_sqrt hnonneg)

private lemma hemiUpMap_comp_sphere (k : ℕ) :
    (hemiUpMap k).comp (uliftSphereToBall k) = (hemiDnMap k).comp (uliftSphereToBall k) := by
  ext x
  have hv : ‖x.down.1‖ = 1 := by simp
  simp [hemiUpMap, hemiDnMap, hv]

private noncomputable def projFirstCoords (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm fun j ↦ y j.castSucc

private lemma continuous_projFirstCoords (k : ℕ) :
    Continuous (projFirstCoords k) :=
  ((WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).symm.continuous_of_finiteDimensional).comp
    (continuous_pi fun j ↦
      (continuous_apply j.castSucc).comp
        (WithLp.linearEquiv 2 ℝ (Fin (k + 2) → ℝ)).continuous_of_finiteDimensional)

private lemma norm_sq_projFirstCoords (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖projFirstCoords k y‖ ^ 2 + (y (Fin.last (k + 1))) ^ 2 = ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc (n := k + 1)]
  simp [projFirstCoords, Real.norm_eq_abs, sq_abs]

private lemma projFirstCoords_mem_closedBall (k : ℕ) (y : ULift.{u} (StdSphere (k + 1))) :
    projFirstCoords k y.down.1 ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
  rw [mem_closedBall_zero_iff]
  have hy : ‖y.down.1‖ = 1 := by simp
  have hpy := norm_sq_projFirstCoords k y.down.1
  rw [hy, one_pow] at hpy
  nlinarith [norm_nonneg (projFirstCoords k y.down.1), sq_nonneg (y.down.1 (Fin.last (k + 1)))]

private lemma sphereSnoc_projFirstCoords_of_nonneg (k : ℕ)
    (y : EuclideanSpace ℝ (Fin (k + 2))) (hy : ‖y‖ = 1) (ht : 0 ≤ y (Fin.last (k + 1))) :
    sphereSnoc k (projFirstCoords k y) (Real.sqrt (1 - ‖projFirstCoords k y‖ ^ 2)) = y := by
  have hpy := norm_sq_projFirstCoords k y
  rw [hy, one_pow] at hpy
  have hsq : y (Fin.last (k + 1)) = Real.sqrt (1 - ‖projFirstCoords k y‖ ^ 2) := by
    have : 1 - ‖projFirstCoords k y‖ ^ 2 = (y (Fin.last (k + 1))) ^ 2 := by linarith
    rw [this, Real.sqrt_sq ht]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [sphereSnoc_apply_last, hsq]
  · intro j
    simp [sphereSnoc_apply_castSucc, projFirstCoords]

private lemma sphereSnoc_projFirstCoords_of_nonpos (k : ℕ)
    (y : EuclideanSpace ℝ (Fin (k + 2))) (hy : ‖y‖ = 1) (ht : y (Fin.last (k + 1)) ≤ 0) :
    sphereSnoc k (projFirstCoords k y) (-Real.sqrt (1 - ‖projFirstCoords k y‖ ^ 2)) = y := by
  have hpy := norm_sq_projFirstCoords k y
  rw [hy, one_pow] at hpy
  have hsq : y (Fin.last (k + 1)) = -Real.sqrt (1 - ‖projFirstCoords k y‖ ^ 2) := by
    have : 1 - ‖projFirstCoords k y‖ ^ 2 = (-y (Fin.last (k + 1))) ^ 2 := by linarith
    rw [this, Real.sqrt_sq (neg_nonneg.mpr ht), neg_neg]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [sphereSnoc_apply_last, hsq]
  · intro j
    simp [sphereSnoc_apply_castSucc, projFirstCoords]

private noncomputable def glueHemispheres (k : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f₁ f₂ : C(ULift.{u} (StdClosedBall k), Y))
    (h : f₁.comp (uliftSphereToBall k) = f₂.comp (uliftSphereToBall k)) :
    C(ULift.{u} (StdSphere (k + 1)), Y) where
  toFun y :=
    let v : ULift.{u} (StdClosedBall k) :=
      ⟨⟨projFirstCoords k y.down.1, projFirstCoords_mem_closedBall k y⟩⟩
    if 0 ≤ y.down.1 (Fin.last (k + 1)) then f₁ v else f₂ v
  continuous_toFun := by
    have hv_cont : Continuous (fun y : ULift.{u} (StdSphere (k + 1)) ↦
        (⟨⟨projFirstCoords k y.down.1, projFirstCoords_mem_closedBall k y⟩⟩ :
          ULift.{u} (StdClosedBall k))) :=
      continuous_uliftUp.comp
        (((continuous_projFirstCoords k).comp
          (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk
          (projFirstCoords_mem_closedBall k))
    refine Continuous.if_le (f₁.continuous.comp hv_cont) (f₂.continuous.comp hv_cont)
      continuous_const
      ((continuous_apply (Fin.last (k + 1))).comp
        ((WithLp.linearEquiv 2 ℝ (Fin (k + 2) → ℝ)).continuous_of_finiteDimensional.comp
          (continuous_subtype_val.comp continuous_uliftDown))) fun y h0 ↦ ?_
    have hy : ‖y.down.1‖ = 1 := by simp
    have hpy := norm_sq_projFirstCoords k y.down.1
    rw [hy, one_pow, ← h0, zero_pow two_ne_zero, add_zero] at hpy
    have hvs : projFirstCoords k y.down.1 ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (projFirstCoords k y.down.1)]
    exact DFunLike.congr_fun h ⟨⟨projFirstCoords k y.down.1, hvs⟩⟩

private lemma glueHemispheres_left (k : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f₁ f₂ : C(ULift.{u} (StdClosedBall k), Y))
    (h : f₁.comp (uliftSphereToBall k) = f₂.comp (uliftSphereToBall k))
    (x : ULift.{u} (StdClosedBall k)) :
    glueHemispheres k f₁ f₂ h (hemiUpMap k x) = f₁ x := by
  have hlast : (hemiUpMap k x).down.1 (Fin.last (k + 1)) = Real.sqrt (1 - ‖x.down.1‖ ^ 2) :=
    sphereSnoc_apply_last k x.down.1 _
  have hproj : projFirstCoords k (hemiUpMap k x).down.1 = x.down.1 := by
    ext j
    simp [hemiUpMap, projFirstCoords, sphereSnoc_apply_castSucc]
  have hx_eq : (⟨⟨projFirstCoords k (hemiUpMap k x).down.1,
      projFirstCoords_mem_closedBall k (hemiUpMap k x)⟩⟩ : ULift.{u} (StdClosedBall k)) = x := by
    apply ULift.ext
    apply Subtype.ext
    exact hproj
  simp only [glueHemispheres, ContinuousMap.coe_mk, hlast, Real.sqrt_nonneg, ↓reduceIte, hx_eq]

private lemma glueHemispheres_right (k : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f₁ f₂ : C(ULift.{u} (StdClosedBall k), Y))
    (h : f₁.comp (uliftSphereToBall k) = f₂.comp (uliftSphereToBall k))
    (x : ULift.{u} (StdClosedBall k)) :
    glueHemispheres k f₁ f₂ h (hemiDnMap k x) = f₂ x := by
  have hv : ‖x.down.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.down.2
  have hlast : (hemiDnMap k x).down.1 (Fin.last (k + 1)) = -Real.sqrt (1 - ‖x.down.1‖ ^ 2) :=
    sphereSnoc_apply_last k x.down.1 _
  have hproj : projFirstCoords k (hemiDnMap k x).down.1 = x.down.1 := by
    ext j
    simp [hemiDnMap, projFirstCoords, sphereSnoc_apply_castSucc]
  have hx_eq : (⟨⟨projFirstCoords k (hemiDnMap k x).down.1,
      projFirstCoords_mem_closedBall k (hemiDnMap k x)⟩⟩ : ULift.{u} (StdClosedBall k)) = x := by
    apply ULift.ext
    apply Subtype.ext
    exact hproj
  by_cases hle : 0 ≤ (hemiDnMap k x).down.1 (Fin.last (k + 1))
  · have hsqrt0 : Real.sqrt (1 - ‖x.down.1‖ ^ 2) = 0 := by
      have hnonneg := Real.sqrt_nonneg (1 - ‖x.down.1‖ ^ 2)
      linarith
    have hv1 : ‖x.down.1‖ = 1 := by
      have hnonneg : 0 ≤ 1 - ‖x.down.1‖ ^ 2 := by nlinarith [norm_nonneg x.down.1]
      have hsq : 1 - ‖x.down.1‖ ^ 2 = 0 := by
        have := Real.sq_sqrt hnonneg
        rw [hsqrt0] at this
        linarith
      nlinarith [norm_nonneg x.down.1]
    have hxs : x.down.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hv1
    simp only [glueHemispheres, ContinuousMap.coe_mk, hle, ↓reduceIte, hx_eq]
    exact DFunLike.congr_fun h ⟨⟨x.down.1, hxs⟩⟩
  · simp only [glueHemispheres, ContinuousMap.coe_mk, hle, ↓reduceIte, hx_eq]

private lemma isQuotientMap_hemispheres (k : ℕ) :
    Topology.IsQuotientMap
      (Sum.elim (hemiUpMap.{u} k) (hemiDnMap.{u} k) :
        ULift.{u} (StdClosedBall k) ⊕ ULift.{u} (StdClosedBall k) →
        ULift.{u} (StdSphere (k + 1))) := by
  have : CompactSpace (StdClosedBall k) :=
    isCompact_iff_compactSpace.mp (ProperSpace.isCompact_closedBall _ _)
  have : CompactSpace (ULift.{u} (StdClosedBall k)) :=
    (Homeomorph.ulift.{u, 0} (X := StdClosedBall k)).symm.compactSpace
  have hcont : Continuous
      (Sum.elim (hemiUpMap.{u} k) (hemiDnMap.{u} k) :
        ULift.{u} (StdClosedBall k) ⊕ ULift.{u} (StdClosedBall k) →
        ULift.{u} (StdSphere (k + 1))) :=
    continuous_sum_dom.mpr ⟨(hemiUpMap.{u} k).continuous, (hemiDnMap.{u} k).continuous⟩
  refine hcont.isProperMap.isClosedMap.isQuotientMap hcont fun y ↦ ?_
  have hy : ‖y.down.1‖ = 1 := by simp
  by_cases ht : 0 ≤ y.down.1 (Fin.last (k + 1))
  · refine ⟨Sum.inl ⟨⟨projFirstCoords k y.down.1, projFirstCoords_mem_closedBall k y⟩⟩, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    exact sphereSnoc_projFirstCoords_of_nonneg k y.down.1 hy ht
  · refine ⟨Sum.inr ⟨⟨projFirstCoords k y.down.1, projFirstCoords_mem_closedBall k y⟩⟩, ?_⟩
    apply ULift.ext
    apply Subtype.ext
    exact sphereSnoc_projFirstCoords_of_nonpos k y.down.1 hy (le_of_not_ge ht)

private noncomputable def sphereZeroHomeoBool : ULift.{u} (StdSphere 0) ≃ₜ Bool where
  toFun x := decide (0 ≤ x.down.1 0)
  invFun b :=
    let c : ℝ := if b then 1 else -1
    ⟨⟨EuclideanSpace.single 0 c, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
      simp [c, Real.norm_eq_abs]⟩⟩
  left_inv x := by
    have hx : ‖x.down.1‖ = 1 := by simp
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
      Real.norm_eq_abs] at hx
    apply ULift.ext
    apply Subtype.ext
    ext i
    fin_cases i
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  right_inv b := by
    cases b <;> simp
  continuous_toFun := by
    refine continuous_discrete_rng.mpr fun b ↦ ?_
    have hcont : Continuous (fun x : ULift.{u} (StdSphere 0) ↦ x.down.1 0) :=
      (continuous_apply 0).comp
        ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).continuous_of_finiteDimensional.comp
          (continuous_subtype_val.comp continuous_uliftDown))
    have hne0 : ∀ x : ULift.{u} (StdSphere 0), x.down.1 0 ≠ 0 := by
      intro x h0
      have hx : ‖x.down.1‖ = 1 := by simp
      rw [PiLp.norm_eq_of_L2] at hx
      simp [h0] at hx
    cases b
    · convert isOpen_lt hcont
        (continuous_const : Continuous fun _ : ULift.{u} (StdSphere 0) ↦ (0 : ℝ)) using 1
      ext x
      simp [not_le]
    · convert isOpen_lt
        (continuous_const : Continuous fun _ : ULift.{u} (StdSphere 0) ↦ (0 : ℝ)) hcont using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, decide_eq_true_eq]
      exact ⟨fun h ↦ lt_of_le_of_ne h (hne0 x).symm, le_of_lt⟩
  continuous_invFun := continuous_of_discreteTopology

/-- Post-composition `C(ULift.{u} S^k, Y₁) → C(ULift.{u} S^k, Y₂)` with a weak homotopy
equivalence `f` is a weak homotopy equivalence for every `k : ℕ`. -/
theorem isWeakHomotopyEquivalence_sphere_precomp :
    ∀ (k : ℕ) {Y₁ Y₂ : Type u} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
      {f : C(Y₁, Y₂)}, f.IsWeakHomotopyEquivalence →
      (postcompMap (ULift.{u} (StdSphere k)) f).IsWeakHomotopyEquivalence
  | 0, Y₁, Y₂, _, _, f, hf => by
    let eBool (Y : Type u) [TopologicalSpace Y] : C(ULift.{u} (StdSphere 0), Y) ≃ₜ Y × Y :=
      (Homeomorph.arrowCongr sphereZeroHomeoBool (Homeomorph.refl Y)).trans
        { toFun := fun g ↦ (g false, g true)
          invFun := fun p ↦ ⟨fun b ↦ cond b p.2 p.1, continuous_of_discreteTopology⟩
          left_inv := fun g ↦ by
            ext b
            cases b <;> rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_eval_const false).prodMk (continuous_eval_const true)
          continuous_invFun := by
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            refine continuous_prod_of_discrete_right.mpr fun b ↦ ?_
            cases b
            · exact continuous_fst
            · exact continuous_snd }
    have hsq : (⟨eBool Y₂, (eBool Y₂).continuous⟩ :
        C(C(ULift.{u} (StdSphere 0), Y₂), Y₂ × Y₂)).comp
        (postcompMap (ULift.{u} (StdSphere 0)) f) =
        (f.prodMap f).comp ⟨eBool Y₁, (eBool Y₁).continuous⟩ := by
      ext φ <;> rfl
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (eBool Y₂).toHomotopyEquiv.isWeakHomotopyEquivalence
      (hsq ▸ (isWeakHomotopyEquivalence_prodMap hf hf).comp
        (eBool Y₁).toHomotopyEquiv.isWeakHomotopyEquivalence)
  | k + 1, Y₁, Y₂, _, _, f, hf => by
    have ih := isWeakHomotopyEquivalence_sphere_precomp k hf
    have hball := isWeakHomotopyEquivalence_closedBall_precomp k hf
    have hq_push := isQuotientMap_hemispheres.{u} k
    have : CompactSpace (StdClosedBall k) :=
      isCompact_iff_compactSpace.mp
        (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    have : CompactSpace (ULift.{u} (StdClosedBall k)) :=
      (Homeomorph.ulift.{u, 0} (X := StdClosedBall k)).symm.compactSpace
    let pbObj (Y : Type u) [TopologicalSpace Y] : TopCat.{u} :=
      TopCat.of.{u} { q : C(ULift.{u} (StdClosedBall k), Y) × C(ULift.{u} (StdClosedBall k), Y) //
        q.1.comp (uliftSphereToBall k) = q.2.comp (uliftSphereToBall k) }
    let pbHomeo (Y : Type u) [TopologicalSpace Y] :
        C(ULift.{u} (StdSphere (k + 1)), Y) ≃ₜ pbObj Y :=
      { toFun := fun φ ↦
          ⟨(φ.comp (hemiUpMap k), φ.comp (hemiDnMap k)), by
            ext x
            exact congrArg φ (DFunLike.congr_fun (hemiUpMap_comp_sphere k) x)⟩
        invFun := fun q ↦ glueHemispheres k q.1.1 q.1.2 q.2
        left_inv := fun φ ↦ by
          ext y
          obtain ⟨z, rfl⟩ := hq_push.surjective y
          rcases z with (x₁ | x₂)
          · exact glueHemispheres_left k _ _ _ x₁
          · exact glueHemispheres_right k _ _ _ x₂
        right_inv := fun q ↦ by
          apply Subtype.ext
          apply Prod.ext
          · ext x
            exact glueHemispheres_left k q.1.1 q.1.2 q.2 x
          · ext x
            exact glueHemispheres_right k q.1.1 q.1.2 q.2 x
        continuous_toFun :=
          ((ContinuousMap.continuous_precomp (hemiUpMap k)).prodMk
            (ContinuousMap.continuous_precomp (hemiDnMap k))).subtype_mk
            (fun φ ↦ by
              ext x
              exact congrArg φ (DFunLike.congr_fun (hemiUpMap_comp_sphere k) x))
        continuous_invFun := by
          refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
          have hqProd : Topology.IsQuotientMap
              (Prod.map (id : pbObj Y → pbObj Y)
                (Sum.elim (hemiUpMap.{u} k) (hemiDnMap.{u} k))) :=
            (isProperMap_id.prodMap hq_push.continuous.isProperMap).isClosedMap.isQuotientMap
              (continuous_id.prodMap hq_push.continuous)
              (Function.surjective_id.prodMap hq_push.surjective)
          rw [hqProd.continuous_iff]
          let eSum : pbObj Y × (ULift.{u} (StdClosedBall k) ⊕ ULift.{u} (StdClosedBall k)) ≃ₜ
              (pbObj Y × ULift.{u} (StdClosedBall k)) ⊕ (pbObj Y × ULift.{u} (StdClosedBall k)) :=
            Homeomorph.prodSumDistrib
          have hcomp :
              ((Function.uncurry fun (q : pbObj Y) (y : ULift.{u} (StdSphere (k + 1))) ↦
                  glueHemispheres k q.1.1 q.1.2 q.2 y) ∘
                Prod.map (id : pbObj Y → pbObj Y)
                  (Sum.elim (hemiUpMap.{u} k) (hemiDnMap.{u} k))) =
              (Sum.elim
                (fun r : pbObj Y × ULift.{u} (StdClosedBall k) ↦ r.1.1.1 r.2)
                (fun r : pbObj Y × ULift.{u} (StdClosedBall k) ↦ r.1.1.2 r.2)) ∘ eSum := by
            ext ⟨q, (x₁ | x₂)⟩
            · exact glueHemispheres_left k q.1.1 q.1.2 q.2 x₁
            · exact glueHemispheres_right k q.1.1 q.1.2 q.2 x₂
          rw [hcomp]
          exact (continuous_sum_dom.mpr
            ⟨continuous_eval.comp
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
                continuous_snd),
             continuous_eval.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
                continuous_snd)⟩).comp
            eSum.continuous }
    let gBall : TopCat.of C(ULift.{u} (StdClosedBall k), Y₁) ⟶
        TopCat.of C(ULift.{u} (StdClosedBall k), Y₂) :=
      TopCat.ofHom.{u} (postcompMap (ULift.{u} (StdClosedBall k)) f)
    let gSphere : TopCat.of C(ULift.{u} (StdSphere k), Y₁) ⟶
        TopCat.of C(ULift.{u} (StdSphere k), Y₂) :=
      TopCat.ofHom.{u} (postcompMap (ULift.{u} (StdSphere k)) f)
    let pbMap : pbObj Y₁ ⟶ pbObj Y₂ :=
      TopCat.ofHom.{u}
        (⟨fun q : pbObj Y₁ ↦ ⟨(gBall q.1.1, gBall q.1.2), by
          ext x
          exact congrArg f (DFunLike.congr_fun q.2 x)⟩,
          ((gBall.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (gBall.hom.continuous.comp
              (continuous_snd.comp continuous_subtype_val))).subtype_mk
            (fun q : pbObj Y₁ ↦ by
              ext x
              exact congrArg f (DFunLike.congr_fun q.2 x))⟩ :
          C(pbObj Y₁, pbObj Y₂))
    let kRestr₁ : TopCat.of C(ULift.{u} (StdClosedBall k), Y₁) ⟶
        TopCat.of C(ULift.{u} (StdSphere k), Y₁) :=
      TopCat.ofHom.{u} (precompMap (TopCat.of Y₁) (uliftSphereToBall k))
    let kRestr₂ : TopCat.of C(ULift.{u} (StdClosedBall k), Y₂) ⟶
        TopCat.of C(ULift.{u} (StdSphere k), Y₂) :=
      TopCat.ofHom.{u} (precompMap (TopCat.of Y₂) (uliftSphereToBall k))
    have hpb_we : pbMap.hom.IsWeakHomotopyEquivalence :=
      isWeakHomotopyEquivalence_pullback_map
        (k' := kRestr₁) (p' := kRestr₁) (k := kRestr₂) (p := kRestr₂)
        (g₁ := gBall) (g := gSphere) (f := gBall)
        (serreFibrations_closedBall_sphere_precomp k (TopCat.of Y₁))
        (serreFibrations_closedBall_sphere_precomp k (TopCat.of Y₂))
        ⟨TopCat.ext fun φ ↦ ContinuousMap.ext fun x ↦ by
          dsimp [kRestr₁, kRestr₂, gBall, gSphere]; rfl⟩
        ⟨TopCat.ext fun φ ↦ ContinuousMap.ext fun x ↦ by
          dsimp [kRestr₁, kRestr₂, gBall, gSphere]; rfl⟩
        hball ih hball
    have hsq : (⟨pbHomeo Y₂, (pbHomeo Y₂).continuous⟩ :
        C(C(ULift.{u} (StdSphere (k + 1)), Y₂), pbObj Y₂)).comp
        (postcompMap (ULift.{u} (StdSphere (k + 1))) f) =
        pbMap.hom.comp ⟨pbHomeo Y₁, (pbHomeo Y₁).continuous⟩ := by
      ext φ <;> rfl
    exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp
      (pbHomeo Y₂).toHomotopyEquiv.isWeakHomotopyEquivalence
      (hsq ▸ hpb_we.comp (pbHomeo Y₁).toHomotopyEquiv.isWeakHomotopyEquivalence)

end DisksAndSpheres

/-! ### Cylinder–Horn Homeomorphism and Serre Fibration Corner Map -/

section CylinderHorn

private lemma mem_range_stdSphereToBall_iff (k : ℕ) (x : StdClosedBall k) :
    x ∈ Set.range (stdSphereToBall k) ↔ ‖x.1‖ = 1 := by
  refine ⟨?_, fun hx ↦ ⟨⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩, Subtype.ext rfl⟩⟩
  rintro ⟨s, rfl⟩
  exact mem_sphere_zero_iff_norm.mp s.2

/-- Explicit piecewise-linear pair homeomorphism `I × D^{k+1} ≃ₜ I × D^{k+1}` mapping
`{0} × D^{k+1}` onto the horn `({0} × D^{k+1}) ∪ (I × S^k)`. -/
noncomputable def cylinderHornHomeo (k : ℕ) :
    I × StdClosedBall k ≃ₜ I × StdClosedBall k where
  toFun p :=
    let v : ℝ := 1 - (p.1 : ℝ)
    let r : ℝ := ‖p.2.1‖
    let w' : ℝ := if r ≤ 1 / 2 then v else if 2 * r + v ≤ 2 then v else 2 - 2 * r
    let s : ℝ :=
      if r ≤ 1 / 2 then 1 / 2 + 3 * v / 2
      else if 2 * r + v ≤ 2 then (r / 2 + 3 * v / 4) / r
      else ((1 + v) / 2) / r
    (⟨1 - w', by
      have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1; have hu1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hr : r ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      dsimp only [w']; split_ifs <;> constructor <;> linarith⟩,
     ⟨s • p.2.1, by
      have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1; have hu1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hr0 : 0 ≤ r := norm_nonneg _
      have hs0 : 0 ≤ s := by
        dsimp only [s]; split_ifs <;>
          [linarith; exact div_nonneg (by linarith) (by linarith);
           exact div_nonneg (by linarith) (by linarith)]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      dsimp only [s]; split_ifs
      · nlinarith
      · rw [div_mul_cancel₀ _ (by linarith)]; linarith
      · rw [div_mul_cancel₀ _ (by linarith)]; linarith⟩)
  invFun q :=
    let w' : ℝ := 1 - (q.1 : ℝ)
    let r' : ℝ := ‖q.2.1‖
    let v : ℝ := if 4 * r' ≤ 1 + 3 * w' then w' else if 2 * r' ≤ 1 + w' then w' else 2 * r' - 1
    let s : ℝ :=
      if 4 * r' ≤ 1 + 3 * w' then 2 / (1 + 3 * w')
      else if 2 * r' ≤ 1 + w' then (2 * r' - 3 * w' / 2) / r'
      else (1 - w' / 2) / r'
    (⟨1 - v, by
      have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1; have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have hr' : r' ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      dsimp only [v]; split_ifs <;> constructor <;> linarith⟩,
     ⟨s • q.2.1, by
      have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1; have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
      have hr0 : 0 ≤ r' := norm_nonneg _
      have hs0 : 0 ≤ s := by
        dsimp only [s]; split_ifs <;>
          [exact div_nonneg zero_le_two (by linarith);
           exact div_nonneg (by linarith) (by linarith);
           exact div_nonneg (by linarith) (by linarith)]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      dsimp only [s]; split_ifs
      · rw [div_mul_eq_mul_div, div_le_one (by linarith)]; linarith
      · rw [div_mul_cancel₀ _ (by linarith)]; linarith
      · rw [div_mul_cancel₀ _ (by linarith)]; linarith⟩)
  left_inv p := by
    have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1; have hu1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hr0 : 0 ≤ ‖p.2.1‖ := norm_nonneg _
    have hr1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    by_cases h1 : ‖p.2.1‖ ≤ 1 / 2
    · have hnorm : ‖(1 / 2 + 3 * (1 - (p.1 : ℝ)) / 2) • p.2.1‖ =
          (1 / 2 + 3 * (1 - (p.1 : ℝ)) / 2) * ‖p.2.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have hinv1 : 4 * ‖(1 / 2 + 3 * (1 - (p.1 : ℝ)) / 2) • p.2.1‖ ≤
          1 + 3 * (1 - (1 - (1 - (p.1 : ℝ)))) := by rw [hnorm]; nlinarith
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;> simp only [h1, ↓reduceIte, hinv1]
      · ring
      · rw [smul_smul, show (2 / (1 + 3 * (1 - (1 - (1 - (p.1 : ℝ)))))) *
            (1 / 2 + 3 * (1 - (p.1 : ℝ)) / 2) = 1 by
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by linarith)]; ring, one_smul]
    · by_cases h2 : 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) ≤ 2
      · have hnorm : ‖((‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) / ‖p.2.1‖) • p.2.1‖ =
            ‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        have hinv1 : ¬ 4 * ‖((‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) / ‖p.2.1‖) • p.2.1‖ ≤
            1 + 3 * (1 - (1 - (1 - (p.1 : ℝ)))) := by rw [hnorm]; linarith
        have hinv2 : 2 * ‖((‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) / ‖p.2.1‖) • p.2.1‖ ≤
            1 + (1 - (1 - (1 - (p.1 : ℝ)))) := by rw [hnorm]; linarith
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
          simp only [h1, h2, hinv1, hinv2, ↓reduceIte]
        · ring
        · rw [hnorm, smul_smul]
          have hrne : ‖p.2.1‖ ≠ 0 := by linarith
          have hdne : ‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4 ≠ 0 := by linarith
          rw [div_mul_div_cancel₀ hdne]
          have hnum : 2 * (‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) -
              3 * (1 - (1 - (1 - (p.1 : ℝ)))) / 2 = ‖p.2.1‖ := by ring
          rw [hnum, div_self hrne, one_smul]
      · have hnorm : ‖(((1 + (1 - (p.1 : ℝ))) / 2) / ‖p.2.1‖) • p.2.1‖ =
            (1 + (1 - (p.1 : ℝ))) / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        have hinv1 : ¬ 4 * ‖(((1 + (1 - (p.1 : ℝ))) / 2) / ‖p.2.1‖) • p.2.1‖ ≤
            1 + 3 * (1 - (1 - (2 - 2 * ‖p.2.1‖))) := by rw [hnorm]; linarith
        have hinv2 : ¬ 2 * ‖(((1 + (1 - (p.1 : ℝ))) / 2) / ‖p.2.1‖) • p.2.1‖ ≤
            1 + (1 - (1 - (2 - 2 * ‖p.2.1‖))) := by rw [hnorm]; linarith
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
          simp only [h1, h2, hinv1, hinv2, ↓reduceIte]
        · rw [hnorm]; ring
        · rw [hnorm, smul_smul]
          have hrne : ‖p.2.1‖ ≠ 0 := by linarith
          have hdne : (1 + (1 - (p.1 : ℝ))) / 2 ≠ 0 := by linarith
          rw [div_mul_div_cancel₀ hdne]
          have hnum : 1 - (1 - (1 - (2 - 2 * ‖p.2.1‖))) / 2 = ‖p.2.1‖ := by ring
          rw [hnum, div_self hrne, one_smul]
  right_inv q := by
    have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1; have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    have hr0 : 0 ≤ ‖q.2.1‖ := norm_nonneg _
    have hr1 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
    by_cases h1 : 4 * ‖q.2.1‖ ≤ 1 + 3 * (1 - (q.1 : ℝ))
    · have hnorm : ‖(2 / (1 + 3 * (1 - (q.1 : ℝ)))) • q.2.1‖ =
          (2 / (1 + 3 * (1 - (q.1 : ℝ)))) * ‖q.2.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two (by linarith))]
      have hfwd1 : ‖(2 / (1 + 3 * (1 - (q.1 : ℝ)))) • q.2.1‖ ≤ 1 / 2 := by
        rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;> simp only [h1, hfwd1, ↓reduceIte]
      · ring
      · rw [smul_smul]
        have hden : 1 + 3 * (1 - (q.1 : ℝ)) ≠ 0 := by linarith
        have hmul : (1 / 2 + 3 * (1 - (1 - (1 - (q.1 : ℝ)))) / 2) *
            (2 / (1 + 3 * (1 - (q.1 : ℝ)))) = 1 := by
          rw [mul_div_assoc', div_eq_one_iff_eq hden]; ring
        rw [hmul, one_smul]
    · by_cases h2 : 2 * ‖q.2.1‖ ≤ 1 + (1 - (q.1 : ℝ))
      · have hnorm : ‖((2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ =
            2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        have hfwd1 : ¬ ‖((2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ ≤ 1 / 2 := by
          rw [hnorm]; linarith
        have hfwd2 : 2 * ‖((2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ +
            (1 - (1 - (1 - (q.1 : ℝ)))) ≤ 2 := by rw [hnorm]; linarith
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
          simp only [h1, h2, hfwd1, hfwd2, ↓reduceIte]
        · ring
        · rw [hnorm, smul_smul]
          have hrne : ‖q.2.1‖ ≠ 0 := by linarith
          have hdne : 2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2 ≠ 0 := by linarith
          rw [div_mul_div_cancel₀ hdne]
          have hnum : (2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / 2 +
              3 * (1 - (1 - (1 - (q.1 : ℝ)))) / 4 = ‖q.2.1‖ := by ring
          rw [hnum, div_self hrne, one_smul]
      · have hnorm : ‖((1 - (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ =
            1 - (1 - (q.1 : ℝ)) / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
            div_mul_cancel₀ _ (by linarith)]
        have hfwd1 : ¬ ‖((1 - (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ ≤ 1 / 2 := by
          rw [hnorm]; linarith
        have hfwd2 : ¬ 2 * ‖((1 - (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1‖ +
            (1 - (1 - (2 * ‖q.2.1‖ - 1))) ≤ 2 := by rw [hnorm]; linarith
        apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;>
          simp only [h1, h2, hfwd1, hfwd2, ↓reduceIte]
        · rw [hnorm]; ring
        · rw [hnorm, smul_smul]
          have hrne : ‖q.2.1‖ ≠ 0 := by linarith
          have hdne : 1 - (1 - (q.1 : ℝ)) / 2 ≠ 0 := by linarith
          rw [div_mul_div_cancel₀ hdne]
          have hnum : (1 + (1 - (1 - (2 * ‖q.2.1‖ - 1)))) / 2 = ‖q.2.1‖ := by ring
          rw [hnum, div_self hrne, one_smul]
  continuous_toFun := by
    have hvCont : Continuous (fun p : I × StdClosedBall k ↦ 1 - (p.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hyCont : Continuous (fun p : I × StdClosedBall k ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hrCont : Continuous (fun p : I × StdClosedBall k ↦ ‖p.2.1‖) := hyCont.norm
    refine Continuous.prodMk ((continuous_const.sub ?_).subtype_mk _) (Continuous.subtype_mk ?_ _)
    · have hwEq :
          (fun p : I × StdClosedBall k ↦
            if ‖p.2.1‖ ≤ 1 / 2 then 1 - (p.1 : ℝ)
            else if 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) ≤ 2 then 1 - (p.1 : ℝ)
            else 2 - 2 * ‖p.2.1‖) = fun p ↦ min (1 - (p.1 : ℝ)) (2 - 2 * ‖p.2.1‖) := by
        ext p; have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1
        split_ifs
        · exact (min_eq_left (by linarith)).symm
        · exact (min_eq_left (by linarith)).symm
        · exact (min_eq_right (by linarith)).symm
      rw [hwEq]
      exact hvCont.min (continuous_const.sub (continuous_const.mul hrCont))
    · let S₁ : Set (I × StdClosedBall k) := {p | ‖p.2.1‖ ≤ 1 / 2}
      let S₂ : Set (I × StdClosedBall k) :=
        {p | 1 / 2 ≤ ‖p.2.1‖ ∧ 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) ≤ 2}
      let S₃ : Set (I × StdClosedBall k) :=
        {p | 1 / 2 ≤ ‖p.2.1‖ ∧ 2 ≤ 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ))}
      have hC₁ : IsClosed S₁ := isClosed_le hrCont continuous_const
      have hC₂ : IsClosed S₂ := (isClosed_le continuous_const hrCont).inter
        (isClosed_le ((continuous_const.mul hrCont).add hvCont) continuous_const)
      have hC₃ : IsClosed S₃ := (isClosed_le continuous_const hrCont).inter
        (isClosed_le continuous_const ((continuous_const.mul hrCont).add hvCont))
      refine continuousOn_univ.mp
        (((ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂).union_of_isClosed ?_
          (hC₁.union hC₂) hC₃).mono fun p _ ↦ ?_)
      · have hg : Continuous (fun p : I × StdClosedBall k ↦
            (1 / 2 + 3 * (1 - (p.1 : ℝ)) / 2) • p.2.1) :=
          (continuous_const.add ((continuous_const.mul hvCont).div_const 2)).smul hyCont
        refine hg.continuousOn.congr fun p hp ↦ ?_
        have hp' : ‖p.2.1‖ ≤ 1 / 2 := hp; dsimp only; simp only [hp', ↓reduceIte]
      · have hg : ContinuousOn
            (fun p : I × StdClosedBall k ↦
              ((‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) / ‖p.2.1‖) • p.2.1) S₂ :=
          ((((hrCont.div_const 2).add ((continuous_const.mul hvCont).div_const 4)).continuousOn.div
            hrCont.continuousOn fun p hp ↦ by
              have : (1 / 2 : ℝ) ≤ ‖p.2.1‖ := hp.1; linarith).smul hyCont.continuousOn)
        refine hg.congr fun p hp ↦ ?_
        have hr : 1 / 2 ≤ ‖p.2.1‖ := hp.1; have h2 : 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) ≤ 2 := hp.2
        dsimp only; split_ifs with h1
        · have hreq : ‖p.2.1‖ = 1 / 2 := le_antisymm h1 hr; congr 1; rw [hreq]; ring
        · rfl
      · have hg : ContinuousOn
            (fun p : I × StdClosedBall k ↦
              (((1 + (1 - (p.1 : ℝ))) / 2) / ‖p.2.1‖) • p.2.1) S₃ :=
          ((((continuous_const.add hvCont).div_const 2).continuousOn.div
            hrCont.continuousOn fun p hp ↦ by
              have : (1 / 2 : ℝ) ≤ ‖p.2.1‖ := hp.1; linarith).smul hyCont.continuousOn)
        refine hg.congr fun p hp ↦ ?_
        have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1
        have hr : 1 / 2 ≤ ‖p.2.1‖ := hp.1; have h2 : 2 ≤ 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) := hp.2
        dsimp only; split_ifs with h1 _
        · have hreq : ‖p.2.1‖ = 1 / 2 := le_antisymm h1 hr
          have hveq : 1 - (p.1 : ℝ) = 1 := by linarith
          congr 1; rw [hreq, hveq]; norm_num
        · rw [show (‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4) / ‖p.2.1‖ =
              ((1 + (1 - (p.1 : ℝ))) / 2) / ‖p.2.1‖ by
            rw [show ‖p.2.1‖ / 2 + 3 * (1 - (p.1 : ℝ)) / 4 = (1 + (1 - (p.1 : ℝ))) / 2 by
              linarith]]
        · rfl
      · rcases le_or_gt ‖p.2.1‖ (1 / 2) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt (2 * ‖p.2.1‖ + (1 - (p.1 : ℝ))) 2 with h2 | h2
          · exact Or.inl (Or.inr ⟨le_of_lt h1, h2⟩)
          · exact Or.inr ⟨le_of_lt h1, le_of_lt h2⟩
  continuous_invFun := by
    have hwCont : Continuous (fun q : I × StdClosedBall k ↦ 1 - (q.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hxCont : Continuous (fun q : I × StdClosedBall k ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hrCont : Continuous (fun q : I × StdClosedBall k ↦ ‖q.2.1‖) := hxCont.norm
    refine Continuous.prodMk ((continuous_const.sub ?_).subtype_mk _) (Continuous.subtype_mk ?_ _)
    · have hvEq :
          (fun q : I × StdClosedBall k ↦
            if 4 * ‖q.2.1‖ ≤ 1 + 3 * (1 - (q.1 : ℝ)) then 1 - (q.1 : ℝ)
            else if 2 * ‖q.2.1‖ ≤ 1 + (1 - (q.1 : ℝ)) then 1 - (q.1 : ℝ)
            else 2 * ‖q.2.1‖ - 1) = fun q ↦ max (1 - (q.1 : ℝ)) (2 * ‖q.2.1‖ - 1) := by
        ext q; have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1
        split_ifs
        · exact (max_eq_left (by linarith)).symm
        · exact (max_eq_left (by linarith)).symm
        · exact (max_eq_right (by linarith)).symm
      rw [hvEq]
      exact hwCont.max ((continuous_const.mul hrCont).sub continuous_const)
    · let T₁ : Set (I × StdClosedBall k) := {q | 4 * ‖q.2.1‖ ≤ 1 + 3 * (1 - (q.1 : ℝ))}
      let T₂ : Set (I × StdClosedBall k) :=
        {q | 1 + 3 * (1 - (q.1 : ℝ)) ≤ 4 * ‖q.2.1‖ ∧ 2 * ‖q.2.1‖ ≤ 1 + (1 - (q.1 : ℝ))}
      let T₃ : Set (I × StdClosedBall k) := {q | 1 + (1 - (q.1 : ℝ)) ≤ 2 * ‖q.2.1‖}
      have hC₁ : IsClosed T₁ := isClosed_le (continuous_const.mul hrCont)
        (continuous_const.add (continuous_const.mul hwCont))
      have hC₂ : IsClosed T₂ :=
        (isClosed_le (continuous_const.add (continuous_const.mul hwCont))
          (continuous_const.mul hrCont)).inter
          (isClosed_le (continuous_const.mul hrCont) (continuous_const.add hwCont))
      have hC₃ : IsClosed T₃ :=
        isClosed_le (continuous_const.add hwCont) (continuous_const.mul hrCont)
      refine continuousOn_univ.mp
        (((ContinuousOn.union_of_isClosed ?_ ?_ hC₁ hC₂).union_of_isClosed ?_
          (hC₁.union hC₂) hC₃).mono fun q _ ↦ ?_)
      · have hg : Continuous
            (fun q : I × StdClosedBall k ↦ (2 / (1 + 3 * (1 - (q.1 : ℝ)))) • q.2.1) :=
          (continuous_const.div (continuous_const.add (continuous_const.mul hwCont)) fun q ↦ by
            have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2; change 1 + 3 * (1 - (q.1 : ℝ)) ≠ 0; linarith).smul
            hxCont
        refine hg.continuousOn.congr fun q hq ↦ ?_
        have hq' : 4 * ‖q.2.1‖ ≤ 1 + 3 * (1 - (q.1 : ℝ)) := hq
        dsimp only; simp only [hq', ↓reduceIte]
      · have hg : ContinuousOn
            (fun q : I × StdClosedBall k ↦
              ((2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1) T₂ :=
          ((((continuous_const.mul hrCont).sub
              ((continuous_const.mul hwCont).div_const 2)).continuousOn.div
            hrCont.continuousOn fun q hq ↦ by
              have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
              have h1 : 1 + 3 * (1 - (q.1 : ℝ)) ≤ 4 * ‖q.2.1‖ := hq.1; linarith).smul
            hxCont.continuousOn)
        refine hg.congr fun q hq ↦ ?_
        have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
        have h1 : 1 + 3 * (1 - (q.1 : ℝ)) ≤ 4 * ‖q.2.1‖ := hq.1
        have h2 : 2 * ‖q.2.1‖ ≤ 1 + (1 - (q.1 : ℝ)) := hq.2
        dsimp only; split_ifs with hle
        · have hline : 4 * ‖q.2.1‖ = 1 + 3 * (1 - (q.1 : ℝ)) := le_antisymm hle h1
          have hrpos : ‖q.2.1‖ ≠ 0 := by linarith
          have hden : 1 + 3 * (1 - (q.1 : ℝ)) ≠ 0 := by linarith
          have hnum : 2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2 = 1 / 2 := by linarith
          congr 1; rw [hnum, eq_comm, div_eq_div_iff hrpos hden]; linarith
        · rfl
      · have hg : ContinuousOn
            (fun q : I × StdClosedBall k ↦ ((1 - (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖) • q.2.1) T₃ :=
          (((continuous_const.sub (hwCont.div_const 2)).continuousOn.div
            hrCont.continuousOn fun q hq ↦ by
              have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
              have h2 : 1 + (1 - (q.1 : ℝ)) ≤ 2 * ‖q.2.1‖ := hq; linarith).smul
            hxCont.continuousOn)
        refine hg.congr fun q hq ↦ ?_
        have ht0 : (0 : ℝ) ≤ q.1 := q.1.2.1; have ht1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
        have hr1 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
        have h2 : 1 + (1 - (q.1 : ℝ)) ≤ 2 * ‖q.2.1‖ := hq
        dsimp only; split_ifs with hle₁ _
        · have hreq : ‖q.2.1‖ = 1 := by linarith
          have hweq : 1 - (q.1 : ℝ) = 1 := by linarith
          congr 1; rw [hreq, hweq]; norm_num
        · rw [show (2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖ =
              (1 - (1 - (q.1 : ℝ)) / 2) / ‖q.2.1‖ by
            rw [show 2 * ‖q.2.1‖ - 3 * (1 - (q.1 : ℝ)) / 2 = 1 - (1 - (q.1 : ℝ)) / 2 by linarith]]
        · rfl
      · rcases le_or_gt (4 * ‖q.2.1‖) (1 + 3 * (1 - (q.1 : ℝ))) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt (2 * ‖q.2.1‖) (1 + (1 - (q.1 : ℝ))) with h2 | h2
          · exact Or.inl (Or.inr ⟨le_of_lt h1, h2⟩)
          · exact Or.inr (le_of_lt h2)

/-- A point `(u, y) : I × D^{k+1}` lies in `{0} × D^{k+1}` if and only if its image under
`cylinderHornHomeo k` lies in the horn `({0} × D^{k+1}) ∪ (I × S^k)`. -/
theorem cylinderHornHomeo_zero_iff (k : ℕ) (p : I × StdClosedBall k) :
    p.1 = 0 ↔ (cylinderHornHomeo k p).1 = 0 ∨ ‖(cylinderHornHomeo k p).2.1‖ = 1 := by
  have hu0 : (0 : ℝ) ≤ p.1 := p.1.2.1; have hu1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
  have hr0 : 0 ≤ ‖p.2.1‖ := norm_nonneg _
  have hr1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change (p.1 : ℝ) = 0 ↔
    ((cylinderHornHomeo k).toFun p).1.1 = 0 ∨ ‖((cylinderHornHomeo k).toFun p).2.1‖ = 1
  dsimp only [cylinderHornHomeo]
  by_cases h1 : ‖p.2.1‖ ≤ 1 / 2
  · simp only [h1, ↓reduceIte]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    constructor
    · intro hp0; left; linarith
    · rintro (ht | hr) <;> [linarith; nlinarith]
  · by_cases h2 : 2 * ‖p.2.1‖ + (1 - (p.1 : ℝ)) ≤ 2
    · simp only [h1, h2, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith)]
      constructor
      · intro hp0; left; linarith
      · rintro (ht | hr) <;> linarith
    · simp only [h1, h2, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith)]
      constructor
      · intro hp0; right; linarith
      · rintro (ht | hr) <;> linarith

/-- Exact inverse zero characterization: `((cylinderHornHomeo k).symm (t', x')).1 = 0` if and
only if `(t', x')` lies in the horn `t' = 0 ∨ ‖x'.1‖ = 1`. -/
theorem cylinderHornHomeo_symm_zero_iff (k : ℕ) (q : I × StdClosedBall k) :
    ((cylinderHornHomeo k).symm q).1 = 0 ↔ q.1 = 0 ∨ ‖q.2.1‖ = 1 := by
  simpa using cylinderHornHomeo_zero_iff k ((cylinderHornHomeo k).symm q)

/-- `cylinderHornHomeo k` maps `{0} × D^{k+1}` onto `({0} × D^{k+1}) ∪ (I × S^k)`. -/
theorem cylinderHornHomeo_zero_eq (k : ℕ) :
    cylinderHornHomeo k '' ({(0 : I)} ×ˢ Set.univ) =
      ({(0 : I)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.range (stdSphereToBall k)) := by
  ext q
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
    Set.mem_union, true_and, mem_range_stdSphereToBall_iff]
  constructor
  · rintro ⟨p, hp0, rfl⟩; exact (cylinderHornHomeo_zero_iff k p).mp hp0
  · intro hq
    exact ⟨(cylinderHornHomeo k).symm q,
      (cylinderHornHomeo_symm_zero_iff k q).mpr hq, (cylinderHornHomeo k).apply_symm_apply q⟩

/-- `(cylinderHornHomeo k).symm` maps the horn `({0} × D^{k+1}) ∪ (I × S^k)` onto
`{0} × D^{k+1}`. -/
theorem cylinderHornHomeo_symm_image_horn (k : ℕ) :
    (cylinderHornHomeo k).symm ''
      (({(0 : I)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.range (stdSphereToBall k))) =
        {(0 : I)} ×ˢ Set.univ := by
  rw [← cylinderHornHomeo_zero_eq k, Set.image_image]; simp

end CylinderHorn

/-! ### Corner Map for Serre Fibrations -/

section CornerMap

/-- Target pullback `C(ULift.{u} S^k, E) ×_{C(ULift.{u} S^k, B)} C(ULift.{u} D^{k+1}, B)` for
the corner map induced by `p : C(E, B)`. -/
abbrev closedBallCornerTarget (k : ℕ) {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Type u :=
  { q : C(ULift.{u} (StdSphere k), E) × C(ULift.{u} (StdClosedBall k), B) //
    p.comp q.1 = q.2.comp (uliftSphereToBall k) }

/-- Canonical corner map `C(ULift.{u} D^{k+1}, E) → closedBallCornerTarget k p` sending `φ` to
`(φ ∘ i, p ∘ φ)`. -/
def closedBallCornerMap (k : ℕ) {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : C(C(ULift.{u} (StdClosedBall k), E), closedBallCornerTarget k p) where
  toFun φ := ⟨(φ.comp (uliftSphereToBall k), p.comp φ), rfl⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp (uliftSphereToBall k)).prodMk
      (ContinuousMap.continuous_postcomp p)).subtype_mk _

/-- Evaluation formula for `closedBallCornerMap`. -/
@[simp, grind =]
theorem closedBallCornerMap_apply (k : ℕ) {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (φ : C(ULift.{u} (StdClosedBall k), E)) :
    closedBallCornerMap k p φ = ⟨(φ.comp (uliftSphereToBall k), p.comp φ), rfl⟩ :=
  rfl

/-- For every Serre fibration `p : E ⟶ B` in `TopCat.{u}`, the induced corner map
`C(ULift.{u} D^{k+1}, E) → C(ULift.{u} S^k, E) ×_{C(ULift.{u} S^k, B)} C(ULift.{u} D^{k+1}, B)`
is a Serre fibration. -/
theorem serreFibrations_closedBall_sphere_cornerMap (k : ℕ) {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : TauCeti.TopCat.serreFibrations p) :
    TauCeti.TopCat.serreFibrations (TopCat.ofHom (closedBallCornerMap k p.hom)) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro m f H hH
  obtain ⟨eCube⟩ :=
    TauCeti.nonempty_homeomorph_cube_closedBall (EuclideanSpace ℝ (Fin (k + 1)))
  rw [finrank_euclideanSpace_fin] at eCube
  let eProd : (Fin m → I) × StdClosedBall k ≃ₜ (Fin (m + (k + 1)) → I) :=
    ((Homeomorph.refl (Fin m → I)).prodCongr eCube.symm).trans
      ((Homeomorph.sumArrowHomeomorphProdArrow).symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ ↦ I) finSumFinEquiv))
  have hHLP : TauCeti.HasHomotopyLiftingProperty p.hom ((Fin m → I) × StdClosedBall k) :=
    (TauCeti.TopCat.mem_serreFibrations_iff_cube.1 hp (m + (k + 1))).of_homeomorph eProd
  let φ := cylinderHornHomeo k
  have hH1_cont : Continuous (fun z : (I × (Fin m → I)) × ULift.{u} (StdSphere k) ↦
      (H z.1).1.1 z.2) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun z ↦ (H z).1.1, continuous_fst.comp (continuous_subtype_val.comp H.continuous)⟩
  have hH2_cont : Continuous (fun z : (I × (Fin m → I)) × ULift.{u} (StdClosedBall k) ↦
      (H z.1).1.2 z.2) :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun z ↦ (H z).1.2, continuous_snd.comp (continuous_subtype_val.comp H.continuous)⟩
  have hφ_fwd : Continuous (fun x : I × ((Fin m → I) × StdClosedBall k) ↦ φ (x.1, x.2.2)) :=
    φ.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  let H' : C(I × ((Fin m → I) × StdClosedBall k), B) :=
    ⟨fun x ↦ (H ((φ (x.1, x.2.2)).1, x.2.1)).1.2 ⟨(φ (x.1, x.2.2)).2⟩,
      hH2_cont.comp (((continuous_fst.comp hφ_fwd).prodMk
        (continuous_fst.comp continuous_snd)).prodMk
        (continuous_uliftUp.comp (continuous_snd.comp hφ_fwd)))⟩
  let f0'Fun : (Fin m → I) × StdClosedBall k → E := fun r ↦
    if hr : ‖(φ (0, r.2)).2.1‖ = 1 then
      (H ((φ (0, r.2)).1, r.1)).1.1 ⟨⟨(φ (0, r.2)).2.1, mem_sphere_zero_iff_norm.mpr hr⟩⟩
    else f r.1 ⟨(φ (0, r.2)).2⟩
  have hf0'_cont : Continuous f0'Fun := by
    let φ₀ : C(StdClosedBall k, I × StdClosedBall k) :=
      ⟨fun y ↦ φ (0, y), φ.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let A₁ : Set ((Fin m → I) × StdClosedBall k) := {r | ‖(φ₀ r.2).2.1‖ = 1}
    let A₂ : Set ((Fin m → I) × StdClosedBall k) := {r | (φ₀ r.2).1 = 0}
    have hCA₁ : IsClosed A₁ := isClosed_eq
      (continuous_subtype_val.comp (continuous_snd.comp
        (φ₀.continuous.comp continuous_snd))).norm continuous_const
    have hCA₂ : IsClosed A₂ := isClosed_eq
      (continuous_fst.comp (φ₀.continuous.comp continuous_snd)) continuous_const
    have hOn₁ : ContinuousOn f0'Fun A₁ := by
      let S₁ := {r : (Fin m → I) × StdClosedBall k // ‖(φ₀ r.2).2.1‖ = 1}
      have hφ₀S : Continuous (fun r : S₁ ↦ φ₀ r.1.2) :=
        φ₀.continuous.comp (continuous_snd.comp continuous_subtype_val)
      have hsub : Continuous (fun r : S₁ ↦
          (H ((φ₀ r.1.2).1, r.1.1)).1.1 ⟨⟨(φ₀ r.1.2).2.1, mem_sphere_zero_iff_norm.mpr r.2⟩⟩) :=
        hH1_cont.comp (((continuous_fst.comp hφ₀S).prodMk
          (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_uliftUp.comp
          ((continuous_subtype_val.comp (continuous_snd.comp hφ₀S)).subtype_mk fun r ↦
            mem_sphere_zero_iff_norm.mpr r.2)))
      refine continuousOn_iff_continuous_domRestrict.mpr (hsub.congr fun r ↦ ?_)
      change (H ((φ (0, r.1.2)).1, r.1.1)).1.1
          ⟨⟨(φ (0, r.1.2)).2.1, mem_sphere_zero_iff_norm.mpr r.2⟩⟩ = f0'Fun r.1
      have hr : ‖(φ (0, r.1.2)).2.1‖ = 1 := r.2; simp only [f0'Fun, hr, ↓reduceDIte]
    have hOn₂ : ContinuousOn f0'Fun A₂ := by
      have hg : Continuous (fun r : (Fin m → I) × StdClosedBall k ↦ f r.1 ⟨(φ₀ r.2).2⟩) :=
        (ContinuousMap.continuous_uncurry_of_continuous f).comp ((continuous_fst).prodMk
          (continuous_uliftUp.comp (continuous_snd.comp (φ₀.continuous.comp continuous_snd))))
      refine hg.continuousOn.congr fun r hrA₂ ↦ ?_
      change f0'Fun r = f r.1 ⟨(φ (0, r.2)).2⟩
      by_cases hr : ‖(φ (0, r.2)).2.1‖ = 1
      · simp only [f0'Fun, hr, ↓reduceDIte]
        have ht0 : (φ (0, r.2)).1 = 0 := hrA₂
        have hEqH := congrArg (fun g : closedBallCornerTarget k p.hom ↦
          g.1.1 ⟨⟨(φ (0, r.2)).2.1, mem_sphere_zero_iff_norm.mpr hr⟩⟩) (hH r.1)
        simpa [ht0, closedBallCornerMap] using hEqH
      · simp only [f0'Fun, hr, ↓reduceDIte]
    refine continuousOn_univ.mp ((hOn₁.union_of_isClosed hOn₂ hCA₁ hCA₂).mono fun r _ ↦ ?_)
    rcases (cylinderHornHomeo_zero_iff k (0, r.2)).mp rfl with ht0 | hr1 <;>
      [exact Or.inr ht0; exact Or.inl hr1]
  let f0' : C((Fin m → I) × StdClosedBall k, E) := ⟨f0'Fun, hf0'_cont⟩
  have hf0'_lifts : ∀ r : (Fin m → I) × StdClosedBall k, H' (0, r) = p.hom (f0' r) := by
    intro r
    change (H ((φ (0, r.2)).1, r.1)).1.2 ⟨(φ (0, r.2)).2⟩ = p.hom (f0'Fun r)
    by_cases hr : ‖(φ (0, r.2)).2.1‖ = 1
    · simp only [f0'Fun, hr, ↓reduceDIte]
      exact (congrArg (fun g : C(ULift.{u} (StdSphere k), B) ↦
        g ⟨⟨(φ (0, r.2)).2.1, mem_sphere_zero_iff_norm.mpr hr⟩⟩)
        (H ((φ (0, r.2)).1, r.1)).2).symm
    · simp only [f0'Fun, hr, ↓reduceDIte]
      have ht0 : (φ (0, r.2)).1 = 0 := by
        rcases (cylinderHornHomeo_zero_iff k (0, r.2)).mp rfl with h | h <;>
          [exact h; exact absurd h hr]
      have hEqH := congrArg (fun g : closedBallCornerTarget k p.hom ↦ g.1.2 ⟨(φ (0, r.2)).2⟩)
        (hH r.1)
      simpa [ht0, closedBallCornerMap] using hEqH
  obtain ⟨G', hG', hG'₀⟩ := hHLP f0' H' hf0'_lifts
  have hφ_symm : Continuous (fun z : (I × (Fin m → I)) × ULift.{u} (StdClosedBall k) ↦
      φ.symm (z.1.1, z.2.down)) :=
    φ.symm.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_uliftDown.comp continuous_snd))
  have hG'_cont : Continuous (fun z : (I × (Fin m → I)) × ULift.{u} (StdClosedBall k) ↦
      let pxy := φ.symm (z.1.1, z.2.down); G' (pxy.1, (z.1.2, pxy.2))) :=
    G'.continuous.comp ((continuous_fst.comp hφ_symm).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp hφ_symm)))
  refine ⟨ContinuousMap.curry ⟨_, hG'_cont⟩, ?_, fun q ↦ ?_⟩
  · funext ⟨t', q⟩
    apply Subtype.ext; apply Prod.ext
    · ext s
      change G' ((φ.symm (t', stdSphereToBall k s.down)).1,
        (q, (φ.symm (t', stdSphereToBall k s.down)).2)) = (H (t', q)).1.1 s
      have hs_norm : ‖(stdSphereToBall k s.down).1‖ = 1 := by simp
      have hu0 : (φ.symm (t', stdSphereToBall k s.down)).1 = 0 :=
        (cylinderHornHomeo_symm_zero_iff k (t', stdSphereToBall k s.down)).mpr (Or.inr hs_norm)
      let y := (φ.symm (t', stdSphereToBall k s.down)).2
      have h0y : (0, y) = φ.symm (t', stdSphereToBall k s.down) := Prod.ext hu0.symm rfl
      have hφy : φ (0, y) = (t', stdSphereToBall k s.down) :=
        (congrArg φ h0y).trans (φ.apply_symm_apply _)
      have hφy2 : (φ (0, y)).2 = stdSphereToBall k s.down := congrArg Prod.snd hφy
      have hφy2_norm : ‖(φ (0, y)).2.1‖ = 1 := by rw [hφy2]; exact hs_norm
      have hs_eq : (⟨⟨(φ (0, y)).2.1, mem_sphere_zero_iff_norm.mpr hφy2_norm⟩⟩ :
          ULift.{u} (StdSphere k)) = s :=
        ULift.ext (Subtype.ext (congrArg (fun z : StdClosedBall k ↦ z.1) hφy2))
      have hG0 : G' (0, (q, y)) = f0'Fun (q, y) := hG'₀ (q, y)
      rw [congrArg (fun u : I ↦ G' (u, (q, y))) hu0, hG0]
      simp only [f0'Fun, hφy2_norm, ↓reduceDIte, congrArg Prod.fst hφy, hs_eq]
    · ext x
      refine (congrFun hG' ((φ.symm (t', x.down)).1, (q, (φ.symm (t', x.down)).2))).trans ?_
      change (H ((φ (φ.symm (t', x.down))).1, q)).1.2 ⟨(φ (φ.symm (t', x.down))).2⟩ =
        (H (t', q)).1.2 x
      rw [φ.apply_symm_apply]
  · ext x
    change G' ((φ.symm (0, x.down)).1, (q, (φ.symm (0, x.down)).2)) = f q x
    have hu0 : (φ.symm (0, x.down)).1 = 0 :=
      (cylinderHornHomeo_symm_zero_iff k (0, x.down)).mpr (Or.inl rfl)
    let y := (φ.symm (0, x.down)).2
    have h0y : (0, y) = φ.symm (0, x.down) := Prod.ext hu0.symm rfl
    have hφy : φ (0, y) = (0, x.down) := (congrArg φ h0y).trans (φ.apply_symm_apply _)
    have hx_eq : (⟨(φ (0, y)).2⟩ : ULift.{u} (StdClosedBall k)) = x :=
      ULift.ext (congrArg Prod.snd hφy)
    have hG0 : G' (0, (q, y)) = f0'Fun (q, y) := hG'₀ (q, y)
    rw [congrArg (fun u : I ↦ G' (u, (q, y))) hu0, hG0]
    by_cases hr : ‖(φ (0, y)).2.1‖ = 1
    · simp only [f0'Fun, hr, ↓reduceDIte]
      have hEqH := congrArg (fun g : closedBallCornerTarget k p.hom ↦
        g.1.1 ⟨⟨(φ (0, y)).2.1, mem_sphere_zero_iff_norm.mpr hr⟩⟩) (hH q)
      simpa [congrArg Prod.fst hφy, closedBallCornerMap, hx_eq] using hEqH
    · simp only [f0'Fun, hr, ↓reduceDIte, hx_eq]

end CornerMap

end Papers.arxiv_2508_19037
