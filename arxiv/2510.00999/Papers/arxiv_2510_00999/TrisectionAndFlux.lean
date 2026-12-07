module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.BoxIntegral.Hierarchy
public import Papers.arxiv_2510_00999.RiemannPartition

/-!
# Flux-Continuity, Higher-Dimensional Trisection Lemma, and Examples

This module formalizes flux-continuity for differential $k$-forms on rectangular $(k+1)$-boxes,
the higher-dimensional Trisection Lemma under flux-continuity (and continuity), and the
Section 2.3 examples and counterexample.

## Main declarations

- `IsFluxContinuousOn`, `IsFluxContinuousOn.mono`, `isFluxContinuousOn_of_continuousOn`,
  `IsFluxContinuousOn.boundaryBlockIntegrable`,
  `IsFluxContinuousOn.boundaryBlockIntegral_eq_sum_trisection`: flux-continuity and its boundary
  integrability and trisection additivity consequences.
- `trisection_lemma_flux`, `trisection_lemma_continuous`: higher-dimensional Trisection Lemma under
  flux-continuity and continuity.
- `coordTailVolumeForm`, `not_isFluxContinuousOn_dirichlet_twoForm`,
  `isFluxContinuousOn_of_continuous_add_riemannIntegrable`, `heaviside_twoForm_example`: the
  canonical tail volume form, the Dirichlet counterexample, the repaired Section 2.3 family, and
  the explicit 2D Heaviside example.

## Source correspondence

Corresponds to `sections/repercussions-of-trisection-lemma.tex`:
- Lemma 6 (`sections/repercussions-of-trisection-lemma.tex:145–158`):
  `trisection_lemma_continuous`.
- Definition 7 (`sections/repercussions-of-trisection-lemma.tex:181–183`): `IsFluxContinuousOn`.
- Lemma 8 (`sections/repercussions-of-trisection-lemma.tex:188–195`): `trisection_lemma_flux`.
- Example 1 (`sections/repercussions-of-trisection-lemma.tex:199–250`):
  `isFluxContinuousOn_of_continuous_add_riemannIntegrable`, `heaviside_twoForm_example`, and
  `not_isFluxContinuousOn_dirichlet_twoForm`.

## Formalization Notes

In `sections/repercussions-of-trisection-lemma.tex` (Section 2.3,
`Example`), the general example writes $\omega(x) = (F(x) + S(x_2, \dots, x_k))\,dx_2 \wedge
\cdots \wedge dx_k$ with $F$ continuous on $B$ and $S$ "any bounded function which has at least one
point of discontinuity", concluding that $\omega$ is flux-continuous on $B$. Under the paper's
Riemann-integral convention, flux-continuity
requires $\omega$ to be Riemann integrable over every face of every admissible sub-block
$x + \beta_h \subseteq B$. If $S$ is bounded but not Riemann integrable on the face
$\prod_{i=2}^k [a_i, b_i]$ (for instance, Dirichlet's rational indicator in
`not_isFluxContinuousOn_dirichlet_twoForm`), the individual face integrals fail to exist in the
Riemann sense, so $\omega$ is not flux-continuous on $B$. Requiring `BoxIntegral.Integrable
(B.face 0) BoxIntegral.IntegrationParams.Riemann` on $S$ restores the conclusion
(`isFluxContinuousOn_of_continuous_add_riemannIntegrable`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Flux-Continuity and Boundary Integrability / Additivity -/

section FluxContinuity

/-- Flux-continuity of a differential `k`-form `ω` on a `(k + 1)`-box `B`: for every admissible
translation box size `0 < hᵢ < bᵢ - aᵢ`, `ω` is boundary-integrable on every translated sub-block
`y + [0, h]` contained in `B`, and its boundary integral varies continuously with `y`. -/
def IsFluxContinuousOn {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    Prop :=
  ∀ (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i ∧ h i < B.upper i - B.lower i),
    let dom : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
      {y | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i}
    (∀ y ∈ dom, boundaryBlockIntegrable (translatedBox y h (fun i ↦ (hh i).1)) ω) ∧
    ContinuousOn (fun y ↦ boundaryBlockIntegral (translatedBox y h (fun i ↦ (hh i).1)) ω) dom

/-- Unfolding formula for `IsFluxContinuousOn`. -/
theorem isFluxContinuousOn_def {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    (ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ) :
    IsFluxContinuousOn B ω ↔
      ∀ (h : Fin (k + 1) → ℝ) (hh : ∀ i, 0 < h i ∧ h i < B.upper i - B.lower i),
        let dom : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
          {y | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i}
        (∀ y ∈ dom, boundaryBlockIntegrable (translatedBox y h (fun i ↦ (hh i).1)) ω) ∧
        ContinuousOn (fun y ↦ boundaryBlockIntegral (translatedBox y h (fun i ↦ (hh i).1)) ω) dom :=
  by rfl

/-- Flux-continuity is monotone under passing to sub-boxes `B₁ ≤ B₂`. -/
theorem IsFluxContinuousOn.mono {k : ℕ} {B₁ B₂ : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hB : B₁ ≤ B₂) (hω : IsFluxContinuousOn B₂ ω) : IsFluxContinuousOn B₁ ω := fun h hh ↦ by
  have hbounds := BoxIntegral.Box.le_iff_bounds.mp hB
  obtain ⟨hint₂, hcont₂⟩ := hω h fun i ↦
    ⟨(hh i).1, (hh i).2.trans_le (sub_le_sub (hbounds.2 i) (hbounds.1 i))⟩
  have hsub : {y : EuclideanSpace ℝ (Fin (k + 1)) |
        y ∈ boxIccEuc B₁ ∧ ∀ i, y i + h i ≤ B₁.upper i} ⊆
      {y : EuclideanSpace ℝ (Fin (k + 1)) |
        y ∈ boxIccEuc B₂ ∧ ∀ i, y i + h i ≤ B₂.upper i} :=
    fun y hy ↦ ⟨(boxIccEuc_le_iff.mpr hB) hy.1, fun i ↦ (hy.2 i).trans (hbounds.2 i)⟩
  exact ⟨fun y hy ↦ hint₂ y (hsub hy), hcont₂.mono hsub⟩

private lemma translatedBox_zero_add_mem {k m : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {h : Fin (k + 1) → ℝ} {hh₁ : ∀ i, 0 < h i} {I : BoxIntegral.Box (Fin m)}
    {z : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (k + 1))}
    (hzI : ∀ t ∈ BoxIntegral.Box.Icc I, z t ∈ boxIccEuc (translatedBox 0 h hh₁))
    {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i)
    {t : Fin m → ℝ} (ht : t ∈ BoxIntegral.Box.Icc I) : y + z t ∈ boxIccEuc B := by
  have hzt := (mem_boxIccEuc_translatedBox _ _ _ _).mp (hzI t ht)
  rw [mem_boxIccEuc]; intro i
  have hyi := (mem_boxIccEuc.mp hy.1) i; have hzi := hzt i
  have hz0 : (0 : EuclideanSpace ℝ (Fin (k + 1))) i = 0 := rfl
  rw [hz0, zero_add] at hzi; have hyz : (y + z t) i = y i + z t i := rfl
  rw [hyz]; exact ⟨by linarith [hyi.1, hzi.1], by linarith [hy.2 i, hzi.2]⟩

private lemma continuousOn_integral_shift {d m : ℕ} {B : BoxIntegral.Box (Fin d)}
    {I : BoxIntegral.Box (Fin m)} {dom : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : ContinuousOn G (boxIccEuc B))
    (z : (Fin m → ℝ) → EuclideanSpace ℝ (Fin d)) (hz_cont : Continuous z)
    (hz : ∀ y ∈ dom, ∀ t ∈ BoxIntegral.Box.Icc I, y + z t ∈ boxIccEuc B) :
    ContinuousOn (fun y ↦ BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ G (y + z t)) BoxIntegral.BoxAdditiveMap.volume) dom := by
  rw [Metric.continuousOn_iff]; intro y₀ hy₀ ε hε
  let V : ℝ := (∏ i : Fin m, (I.upper i - I.lower i)) + 1
  have hV_pos : 0 < V := by
    have hprod : 0 ≤ ∏ i : Fin m, (I.upper i - I.lower i) :=
      Finset.prod_nonneg fun i _ ↦ (sub_pos.mpr (I.lower_lt_upper i)).le
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_boxIccEuc B).uniformContinuousOn_of_continuous hG) (ε / V) (div_pos hε hV_pos)
  refine ⟨δ, hδ_pos, fun y hy hydist ↦ ?_⟩
  have hcont_y : ContinuousOn (fun t ↦ G (y + z t)) (BoxIntegral.Box.Icc I) :=
    hG.comp (continuous_const.add hz_cont).continuousOn fun t ht ↦ hz y hy t ht
  have hint_y : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ G (y + z t)) BoxIntegral.BoxAdditiveMap.volume :=
    BoxIntegral.integrable_of_continuousOn BoxIntegral.IntegrationParams.Riemann hcont_y volume
  have hcont_y₀ : ContinuousOn (fun t ↦ G (y₀ + z t)) (BoxIntegral.Box.Icc I) :=
    hG.comp (continuous_const.add hz_cont).continuousOn fun t ht ↦ hz y₀ hy₀ t ht
  have hint_y₀ : BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
      (fun t ↦ G (y₀ + z t)) BoxIntegral.BoxAdditiveMap.volume :=
    BoxIntegral.integrable_of_continuousOn BoxIntegral.IntegrationParams.Riemann hcont_y₀ volume
  rw [Real.dist_eq, ← BoxIntegral.integral_sub hint_y hint_y₀, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ BoxIntegral.Box.Icc I, ‖(fun s ↦ G (y + z s) - G (y₀ + z s)) t‖ ≤ ε / V :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hδ (y + z t) (hz y hy t ht) (y₀ + z t) (hz y₀ hy₀ t ht) (by simpa using hydist)).le
  have hnorm := BoxIntegral.norm_integral_le_of_le_const
    (l := BoxIntegral.IntegrationParams.Riemann) hbound volume
  rw [measureReal_def, I.volume_apply'] at hnorm
  exact hnorm.trans_lt ((mul_lt_mul_of_pos_right (by dsimp [V]; linarith)
    (div_pos hε hV_pos)).trans_eq (mul_div_cancel₀ ε hV_pos.ne'))



/-- Every form continuous on `boxIccEuc B` is flux-continuous on `B`. -/
theorem isFluxContinuousOn_of_continuousOn {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω (boxIccEuc B)) : IsFluxContinuousOn B ω := by
  intro h hh; have hh₁ : ∀ i, 0 < h i := fun i ↦ (hh i).1
  let dom : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {y | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i}
  refine ⟨fun y hy ↦ boundaryBlockIntegrable_of_continuousOn
    (hω.mono (boxIccEuc_le_iff.mpr ((translatedBox_le_iff hh₁).mpr
      fun i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩))), ?_⟩
  let B₀ : BoxIntegral.Box (Fin (k + 1)) := translatedBox 0 h hh₁
  have hface_eq (y : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
      (translatedBox y h hh₁).face i = shiftBox (fun r ↦ y (i.succAbove r)) (B₀.face i) :=
    BoxIntegral.Box.injective_coe
      (by ext t; simp [BoxIntegral.Box.face, B₀, BoxIntegral.Box.mem_def])
  have h_eq (y : EuclideanSpace ℝ (Fin (k + 1))) :
      boundaryBlockIntegral (translatedBox y h hh₁) ω =
        ∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
          BoxIntegral.integral (B₀.face i) BoxIntegral.IntegrationParams.Riemann
            (fun t ↦ ω (y + faceInsertionMap B₀ i j (WithLp.toLp 2 t))
              (fun r ↦ EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r)))
            BoxIntegral.BoxAdditiveMap.volume := by
    rw [boundaryBlockIntegral_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; rw [blockFormIntegral_def, hface_eq y i, integral_riemann_shiftBox]
    congr 1; funext t; rw [eucTopFormCoeff_formPullback_face]
    rw [show faceInsertionMap (translatedBox y h hh₁) i j
        (WithLp.toLp 2 ((fun r ↦ y (i.succAbove r)) + t)) =
        y + faceInsertionMap B₀ i j (WithLp.toLp 2 t) by
      ext m; simp only [faceInsertionMap_def, PiLp.add_apply, PiLp.toLp_apply, translatedBox_lower,
        translatedBox_upper, B₀, PiLp.zero_apply, zero_add]
      induction m using i.succAboveCases with
      | x => rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]; split_ifs <;> ring
      | p r => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl]
  simp_rw [h_eq]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul ?_
  let b_vec : Fin k → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun r ↦ EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r)
  exact continuousOn_integral_shift
    ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (k + 1))) ℝ
      b_vec).continuous.comp_continuousOn hω) _
    ((contDiff_faceInsertionMap (r := 1) B₀ i j).continuous.comp
      (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous)
    fun y hy t ht ↦ translatedBox_zero_add_mem (fun s hs ↦ mapsTo_faceInsertionMap B₀ i j
      (toLp_mem_boxIccEuc_iff.mpr hs)) hy ht

/-- A flux-continuous `k`-form on a `(k + 1)`-box `B` is boundary-integrable on `B`. -/
theorem IsFluxContinuousOn.boundaryBlockIntegrable {k : ℕ} {B : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) : boundaryBlockIntegrable B ω := by
  let h : Fin (k + 1) → ℝ := trisectionStep B
  have hh : ∀ i, 0 < h i ∧ h i < B.upper i - B.lower i :=
    fun i ↦ ⟨trisectionStep_pos B i, trisectionStep_lt B i⟩
  obtain ⟨hint, -⟩ := hω h hh
  cases k with
  | zero =>
    rw [boundaryBlockIntegrable_def]; intro i j; obtain rfl : i = 0 := Fin.eq_zero i
    have hy0_mem : (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0)) ∈
        {y : EuclideanSpace ℝ (Fin 1) | y ∈ boxIccEuc B ∧ ∀ m, y m + h m ≤ B.upper m} := by
      refine ⟨mem_boxIccEuc.mpr fun m ↦ ⟨by simp [Fin.eq_zero m],
        by rw [Fin.eq_zero m]; exact B.lower_le_upper 0⟩, fun m ↦ ?_⟩
      obtain rfl : m = 0 := Fin.eq_zero m
      change B.lower 0 + trisectionStep B 0 ≤ B.upper 0; linarith [(trisectionStep_lt B 0).le]
    have hy2_mem : (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0 + 2 * h 0)) ∈
        {y : EuclideanSpace ℝ (Fin 1) | y ∈ boxIccEuc B ∧ ∀ m, y m + h m ≤ B.upper m} := by
      have h3 : B.lower 0 + 3 * h 0 = B.upper 0 := by dsimp [h]; rw [trisectionStep_apply]; ring
      have h0p := (trisectionStep_pos B 0).le
      refine ⟨mem_boxIccEuc.mpr fun m ↦ ?_, fun m ↦ ?_⟩ <;> obtain rfl : m = 0 := Fin.eq_zero m
      · exact ⟨by linarith, by linarith⟩
      · linarith
    fin_cases j
    · have hbi := (boundaryBlockIntegrable_def _ ω).mp (hint _ hy0_mem) 0 0
      rwa [show (translatedBox (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0)) h
            (fun m ↦ (hh m).1)).face 0 = B.face 0 from
          BoxIntegral.Box.ext fun t ↦ by simp [BoxIntegral.Box.mem_def],
        show faceInsertionMap (translatedBox (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0)) h
            (fun m ↦ (hh m).1)) 0 0 = faceInsertionMap B 0 0 by
          ext t m; simp [faceInsertionMap_def]] at hbi
    · have hbi := (boundaryBlockIntegrable_def _ ω).mp (hint _ hy2_mem) 0 1
      rwa [show (translatedBox (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0 + 2 * h 0)) h
            (fun m ↦ (hh m).1)).face 0 = B.face 0 from
          BoxIntegral.Box.ext fun t ↦ by simp [BoxIntegral.Box.mem_def],
        show faceInsertionMap (translatedBox (WithLp.toLp 2 (fun _ : Fin 1 ↦ B.lower 0 + 2 * h 0)) h
            (fun m ↦ (hh m).1)) 0 1 = faceInsertionMap B 0 1 by
          ext t m; obtain rfl : m = 0 := Fin.eq_zero m
          have h3 : B.lower 0 + 3 * h 0 = B.upper 0 := by dsimp [h]; rw [trisectionStep_apply]; ring
          simp only [faceInsertionMap_def, PiLp.toLp_apply, one_ne_zero, ↓reduceIte,
            translatedBox_upper, Fin.insertNth_apply_same]; linarith] at hbi
  | succ m =>
    rw [boundaryBlockIntegrable_def]; intro i j; rw [blockFormIntegrable_def]
    refine integrable_riemann_of_isPartition (trisectionPartition (B.face i))
      (isPartition_trisectionPartition (B.face i)) fun J hJ ↦ ?_
    obtain ⟨c', rfl⟩ := mem_trisectionPartition.mp hJ
    let c : Fin (m + 2) → Fin 3 := i.insertNth (if j = 0 then 0 else 2) c'
    let yc : EuclideanSpace ℝ (Fin (m + 2)) :=
      WithLp.toLp 2 fun r ↦ B.lower r + (c r : ℝ) * trisectionStep B r
    have hyc_dom : yc ∈ {y : EuclideanSpace ℝ (Fin (m + 2)) |
        y ∈ boxIccEuc B ∧ ∀ r, y r + h r ≤ B.upper r} := by
      have hsub := BoxIntegral.Box.le_iff_bounds.mp (trisectionSubBox_le B c)
      refine ⟨mem_boxIccEuc.mpr fun r ↦ ⟨?_, ?_⟩, fun r ↦ ?_⟩
      · dsimp [yc]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (trisectionStep_pos B r).le)
      · have hr := hsub.2 r; rw [trisectionSubBox_upper] at hr
        dsimp [yc]; linarith [trisectionStep_pos B r]
      · have hr := hsub.2 r; rw [trisectionSubBox_upper] at hr; dsimp [yc, h]; linarith
    have hbi := (boundaryBlockIntegrable_def _ ω).mp (hint yc hyc_dom) i j
    rw [show translatedBox yc h (fun r ↦ (hh r).1) = trisectionSubBox B c from
      (trisectionSubBox_eq_translatedBox B c).symm,
      show (trisectionSubBox B c).face i = trisectionSubBox (B.face i) c' by
        rw [trisectionSubBox_face_eq]; congr 1; funext r; simp [c],
      show faceInsertionMap (trisectionSubBox B c) i j = faceInsertionMap B i j by
        ext t r; simp only [faceInsertionMap_def, PiLp.toLp_apply]
        induction r using i.succAboveCases with
        | x =>
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]; split_ifs with hj
          · simp [c, hj]
          · have hc2' : (c i : ℝ) = 2 := by rw [show c i = 2 by simp [c, hj]]; norm_num
            have h3 : B.lower i + 3 * trisectionStep B i = B.upper i := by
              rw [trisectionStep_apply]; ring
            rw [trisectionSubBox_upper, hc2']; linarith
        | p s => rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]] at hbi
    exact (blockFormIntegrable_def _ _).mp hbi

/-- A flux-continuous form on `B` is boundary-integrable on every sub-box `J ≤ B`. -/
theorem IsFluxContinuousOn.boundaryBlockIntegrable_of_le {k : ℕ}
    {B : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) {J : BoxIntegral.Box (Fin (k + 1))} (hJ : J ≤ B) :
    Papers.arxiv_2510_00999.boundaryBlockIntegrable J ω :=
  (hω.mono hJ).boundaryBlockIntegrable

/-- The boundary integral of a flux-continuous `k`-form on `B` equals the sum of its boundary
integrals over the `3^{k+1}` trisection sub-boxes of `B`. -/
theorem IsFluxContinuousOn.boundaryBlockIntegral_eq_sum_trisection {k : ℕ}
    {B : BoxIntegral.Box (Fin (k + 1))}
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) :
    Papers.arxiv_2510_00999.boundaryBlockIntegral B ω =
      ∑ c : Fin (k + 1) → Fin 3,
        Papers.arxiv_2510_00999.boundaryBlockIntegral (trisectionSubBox B c) ω :=
  (boundaryBlockIntegral_boxAdditive (I₀ := B) (ω := ω)
    (fun _ hJ ↦ hω.boundaryBlockIntegrable_of_le hJ) (isPartition_trisectionPartition B)).trans
    (sum_trisectionPartition_boxes B _)

end FluxContinuity

/-! ### Higher-Dimensional Trisection Lemma -/

section TrisectionLemma

/-- **Trisection Lemma under flux-continuity**: if `ω` is flux-continuous on `B`, there exists a
sub-box `B₁` with `boxIccEuc B₁ ⊆ boxIooEuc B` whose side lengths are one third of those of `B`
and whose normalized boundary flux equals that of `B`. -/
theorem trisection_lemma_flux {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : IsFluxContinuousOn B ω) :
    ∃ B₁ : BoxIntegral.Box (Fin (k + 1)),
      boxIccEuc B₁ ⊆ boxIooEuc B ∧
      (∀ i, B₁.upper i - B₁.lower i = (B.upper i - B.lower i) / 3) ∧
      (boxVolume B₁)⁻¹ * boundaryBlockIntegral B₁ ω =
        (boxVolume B)⁻¹ * boundaryBlockIntegral B ω := by
  let h : Fin (k + 1) → ℝ := trisectionStep B
  have hh : ∀ i, 0 < h i ∧ h i < B.upper i - B.lower i :=
    fun i ↦ ⟨trisectionStep_pos B i, trisectionStep_lt B i⟩
  have hh₁ : ∀ i, 0 < h i := fun i ↦ (hh i).1
  let dom : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    {y | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i}
  obtain ⟨_, hcont⟩ := hω h hh
  let α : ℝ := (boxVolume B)⁻¹ * boundaryBlockIntegral B ω
  let v_sub : ℝ := boxVolume B / 3 ^ (k + 1)
  have hv_trans (y : EuclideanSpace ℝ (Fin (k + 1))) :
      boxVolume (translatedBox y h hh₁) = v_sub := by
    rw [boxVolume_translatedBox]; simp_rw [h, trisectionStep_apply, div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow, ← boxVolume_def, ← div_eq_mul_inv]
  let m : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
    fun y ↦ v_sub⁻¹ * boundaryBlockIntegral (translatedBox y h hh₁) ω - α
  have hm_cont : ContinuousOn m dom := (continuousOn_const.mul hcont).sub continuousOn_const
  let xc : (Fin (k + 1) → Fin 3) → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun c ↦ WithLp.toLp 2 fun i ↦ B.lower i + (c i : ℝ) * h i
  have hxc_dom (c : Fin (k + 1) → Fin 3) : xc c ∈ dom := by
    have hsub := BoxIntegral.Box.le_iff_bounds.mp (trisectionSubBox_le B c)
    refine ⟨mem_boxIccEuc.mpr fun i ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩
    · dsimp [xc]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hh i).1.le)
    · have hi := hsub.2 i; rw [trisectionSubBox_upper] at hi; dsimp [xc]; linarith [(hh i).1]
    · have hi := hsub.2 i; rw [trisectionSubBox_upper] at hi; dsimp [xc, h]; linarith
  have hm_sum : ∑ c : Fin (k + 1) → Fin 3, m (xc c) = 0 := by
    have hsum_int : ∑ c : Fin (k + 1) → Fin 3,
          boundaryBlockIntegral (translatedBox (xc c) h hh₁) ω = boundaryBlockIntegral B ω := by
      simp_rw [show ∀ c, translatedBox (xc c) h hh₁ = trisectionSubBox B c from
        fun c ↦ (trisectionSubBox_eq_translatedBox B c).symm]
      exact hω.boundaryBlockIntegral_eq_sum_trisection.symm
    simp only [m, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_int, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; have := (boxVolume_pos B).ne'; dsimp [v_sub, α]; field_simp; ring
  let x_star : EuclideanSpace ℝ (Fin (k + 1)) := xc (fun _ ↦ 1)
  have hx_star_in : ∀ i, B.lower i < x_star i ∧ x_star i + h i < B.upper i := fun i ↦ by
    have h3 : B.lower i + 3 * h i = B.upper i := by dsimp [h]; rw [trisectionStep_apply]; ring
    simp only [x_star, xc, Fin.val_one, Nat.cast_one, one_mul]
    exact ⟨by linarith [(hh i).1], by linarith [(hh i).1]⟩
  have finish_with (y : EuclideanSpace ℝ (Fin (k + 1)))
      (hy_in : ∀ i, B.lower i < y i ∧ y i + h i < B.upper i) (hmy : m y = 0) :
      ∃ B₁ : BoxIntegral.Box (Fin (k + 1)),
        boxIccEuc B₁ ⊆ boxIooEuc B ∧
        (∀ i, B₁.upper i - B₁.lower i = (B.upper i - B.lower i) / 3) ∧
        (boxVolume B₁)⁻¹ * boundaryBlockIntegral B₁ ω =
          (boxVolume B)⁻¹ * boundaryBlockIntegral B ω :=
    ⟨translatedBox y h hh₁, fun _ hz ↦ mem_boxIooEuc.mpr fun i ↦
      ⟨(hy_in i).1.trans_le (((mem_boxIccEuc_translatedBox _ _ _ _).mp hz) i).1,
       (((mem_boxIccEuc_translatedBox _ _ _ _).mp hz) i).2.trans_lt (hy_in i).2⟩,
      fun i ↦ by rw [translatedBox_upper, translatedBox_lower]; simp [h, trisectionStep_apply],
      by rw [hv_trans]; exact sub_eq_zero.mp hmy⟩
  by_cases hall : ∀ c : Fin (k + 1) → Fin 3, m (xc c) = 0
  · exact finish_with x_star hx_star_in (hall (fun _ ↦ 1))
  · push Not at hall; obtain ⟨c_ne, hc_ne⟩ := hall
    have hneg : ∃ c₀ : Fin (k + 1) → Fin 3, m (xc c₀) < 0 := by
      by_contra! hge; have hgt := lt_of_le_of_ne (hge c_ne) hc_ne.symm
      linarith [Finset.sum_pos' (fun c _ ↦ hge c) ⟨c_ne, Finset.mem_univ _, hgt⟩]
    have hpos : ∃ c₁ : Fin (k + 1) → Fin 3, 0 < m (xc c₁) := by
      by_contra! hle; have hlt := lt_of_le_of_ne (hle c_ne) hc_ne
      have hneg_sum := (Finset.add_sum_erase Finset.univ (fun c ↦ m (xc c))
        (Finset.mem_univ c_ne)).symm.trans_le
        (add_le_add_right (Finset.sum_nonpos fun c _ ↦ hle c) _)
      linarith
    obtain ⟨c₀, hc₀⟩ := hneg; obtain ⟨c₁, hc₁⟩ := hpos
    let x₀ := xc c₀; let x₁ := xc c₁
    let γ : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun t ↦
      if t ≤ 1 / 2 then (1 - 2 * t) • x₀ + (2 * t) • x_star
      else (2 - 2 * t) • x_star + (2 * t - 1) • x₁
    have hγ_cont : Continuous γ :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        simp [ht]; norm_num
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ1 : γ 1 = x₁ := by simp [γ]; norm_num
    have dom_coord (y : EuclideanSpace ℝ (Fin (k + 1))) :
        y ∈ dom ↔ ∀ i, B.lower i ≤ y i ∧ y i + h i ≤ B.upper i :=
      ⟨fun hy i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩, fun hy ↦
        ⟨mem_boxIccEuc.mpr fun i ↦ ⟨(hy i).1, by linarith [(hh i).1, (hy i).2]⟩, fun i ↦ (hy i).2⟩⟩
    have hx₀d := (dom_coord x₀).mp (hxc_dom c₀)
    have hx_stard := (dom_coord x_star).mp (hxc_dom (fun _ ↦ 1))
    have hx₁d := (dom_coord x₁).mp (hxc_dom c₁)
    have hγ_maps : MapsTo γ (Set.Icc 0 1) dom := fun t ht ↦ (dom_coord _).mpr fun i ↦ by
      dsimp only [γ]; split_ifs with hle
      · have hw1 : 0 ≤ 1 - 2 * t := by linarith
        have hw2 : 0 ≤ 2 * t := by linarith [ht.1]
        change B.lower i ≤ (1 - 2 * t) * x₀ i + (2 * t) * x_star i ∧
          ((1 - 2 * t) * x₀ i + (2 * t) * x_star i) + h i ≤ B.upper i
        exact ⟨by nlinarith [(hx₀d i).1, (hx_stard i).1],
          by nlinarith [(hx₀d i).2, (hx_stard i).2]⟩
      · have hw1 : 0 ≤ 2 - 2 * t := by linarith [ht.2]
        have hw2 : 0 ≤ 2 * t - 1 := by linarith
        change B.lower i ≤ (2 - 2 * t) * x_star i + (2 * t - 1) * x₁ i ∧
          ((2 - 2 * t) * x_star i + (2 * t - 1) * x₁ i) + h i ≤ B.upper i
        exact ⟨by nlinarith [(hx_stard i).1, (hx₁d i).1],
          by nlinarith [(hx_stard i).2, (hx₁d i).2]⟩
    obtain ⟨θ, hθ_icc, hθ_zero⟩ := intermediate_value_Icc zero_le_one
      (hm_cont.comp hγ_cont.continuousOn hγ_maps)
      (by simp only [Function.comp_apply, hγ0, hγ1]; exact ⟨hc₀.le, hc₁.le⟩)
    have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hθ_icc.1 (fun h0 ↦ by
        rw [← h0, Function.comp_apply, hγ0] at hθ_zero; linarith),
       lt_of_le_of_ne hθ_icc.2 (fun h1 ↦ by
        rw [h1, Function.comp_apply, hγ1] at hθ_zero; linarith)⟩
    have hγθ_in : ∀ i, B.lower i < γ θ i ∧ γ θ i + h i < B.upper i := fun i ↦ by
      have hstar := hx_star_in i; dsimp only [γ]; split_ifs with hle
      · have hw1 : 0 ≤ 1 - 2 * θ := by linarith
        have hw2 : 0 < 2 * θ := by linarith [hθ_ioo.1]
        change B.lower i < (1 - 2 * θ) * x₀ i + (2 * θ) * x_star i ∧
          ((1 - 2 * θ) * x₀ i + (2 * θ) * x_star i) + h i < B.upper i
        exact ⟨by nlinarith [(hx₀d i).1], by nlinarith [(hx₀d i).2]⟩
      · have hw1 : 0 < 2 - 2 * θ := by linarith [hθ_ioo.2]
        have hw2 : 0 ≤ 2 * θ - 1 := by linarith
        change B.lower i < (2 - 2 * θ) * x_star i + (2 * θ - 1) * x₁ i ∧
          ((2 - 2 * θ) * x_star i + (2 * θ - 1) * x₁ i) + h i < B.upper i
        exact ⟨by nlinarith [(hx₁d i).1], by nlinarith [(hx₁d i).2]⟩
    exact finish_with (γ θ) hγθ_in hθ_zero

/-- **Trisection Lemma for continuous forms**: if `ω` is continuous on `boxIccEuc B`, there exists
a sub-box `B₁` with `boxIccEuc B₁ ⊆ boxIooEuc B` whose side lengths are one third of those of `B`
and whose normalized boundary flux equals that of `B`. -/
theorem trisection_lemma_continuous {k : ℕ} (B : BoxIntegral.Box (Fin (k + 1)))
    {ω : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω (boxIccEuc B)) :
    ∃ B₁ : BoxIntegral.Box (Fin (k + 1)),
      boxIccEuc B₁ ⊆ boxIooEuc B ∧
      (∀ i, B₁.upper i - B₁.lower i = (B.upper i - B.lower i) / 3) ∧
      (boxVolume B₁)⁻¹ * boundaryBlockIntegral B₁ ω =
        (boxVolume B)⁻¹ * boundaryBlockIntegral B ω :=
  trisection_lemma_flux B (isFluxContinuousOn_of_continuousOn hω)

end TrisectionLemma

/-! ### Discontinuous Flux-Continuous Forms and Dirichlet Counterexample -/

section FluxContinuityExamples

/-- The canonical `(k + 1)`-form `dx^1 ∧ ... ∧ dx^{k+1}` on `EuclideanSpace ℝ (Fin (k + 2))`,
evaluating `v ↦ Matrix.det (Matrix.of fun r s ↦ v r s.succ)`. -/
def coordTailVolumeForm (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 2)) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  let projTail : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    { toFun := fun x s ↦ x s.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ((Matrix.detRowAlternating : (Fin (k + 1) → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ).compLinearMap
    projTail).mkContinuous (Nat.factorial (k + 1) : ℝ) fun v ↦ by
    change ‖Matrix.det (Matrix.of fun r s : Fin (k + 1) ↦ v r s.succ)‖ ≤ _
    rw [Matrix.det_apply, Real.norm_eq_abs]; simp only [Matrix.of_apply]
    calc |∑ σ : Equiv.Perm (Fin (k + 1)),
            Equiv.Perm.sign σ • ∏ r : Fin (k + 1), v (σ r) r.succ|
        ≤ ∑ σ : Equiv.Perm (Fin (k + 1)), ∏ r : Fin (k + 1), |v (σ r) r.succ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ by
            have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod])
      _ ≤ ∑ σ : Equiv.Perm (Fin (k + 1)), ∏ r : Fin (k + 1), ‖v (σ r)‖ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_; gcongr with r
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v (σ r)) r.succ
      _ = (Nat.factorial (k + 1) : ℝ) * ∏ r : Fin (k + 1), ‖v r‖ := by
          rw [Finset.sum_congr rfl fun σ _ ↦ Equiv.prod_comp σ fun r ↦ ‖v r‖]
          simp [Fintype.card_perm]

/-- Pointwise evaluation formula for `coordTailVolumeForm`. -/
theorem coordTailVolumeForm_apply (k : ℕ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) :
    coordTailVolumeForm k v = Matrix.det (Matrix.of fun r s : Fin (k + 1) ↦ v r s.succ) := by rfl

/-- Evaluation of `coordTailVolumeForm` on the `0`-omitted standard basis vectors. -/
theorem coordTailVolumeForm_basisFun_zero (k : ℕ) :
    coordTailVolumeForm k (fun r : Fin (k + 1) ↦
      EuclideanSpace.basisFun (Fin (k + 2)) ℝ ((0 : Fin (k + 2)).succAbove r)) = 1 := by
  rw [coordTailVolumeForm_apply]
  have hmat : Matrix.of (fun r s : Fin (k + 1) ↦
      (EuclideanSpace.basisFun (Fin (k + 2)) ℝ ((0 : Fin (k + 2)).succAbove r)) s.succ) = 1 := by
    ext r s; simp only [Matrix.of_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply,
      Fin.succAbove_zero, PiLp.single_apply, Fin.succ_inj]
    by_cases h : r = s
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hmat, Matrix.det_one]

/-- Vanishing of `coordTailVolumeForm` on standard basis tuples omitting coordinate `i ≠ 0`. -/
theorem coordTailVolumeForm_basisFun_of_ne_zero (k : ℕ) {i : Fin (k + 2)} (hi : i ≠ 0) :
    coordTailVolumeForm k
        (fun r : Fin (k + 1) ↦ EuclideanSpace.basisFun (Fin (k + 2)) ℝ (i.succAbove r)) = 0 := by
  rw [coordTailVolumeForm_apply]; refine Matrix.det_eq_zero_of_row_eq_zero 0 fun s ↦ ?_
  have h0 : i.succAbove (0 : Fin (k + 1)) = 0 :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.pos_iff_ne_zero.mpr hi)
  simp [h0, EuclideanSpace.basisFun_apply]

/-- On `[-1, 1]^2`, the `1`-form `ω(x) = S(x_1) dx_2` with `S` given by Dirichlet's bounded
rational indicator (`0 ≤ S ≤ 1`, discontinuous everywhere) fails to be flux-continuous because its
pullback to the right vertical face of `[0, 1] × [0, 1] ⊆ [-1, 1]^2` is not Riemann integrable. -/
theorem not_isFluxContinuousOn_dirichlet_twoForm :
    let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
    let S : ℝ → ℝ := fun y ↦ BoxIntegral.dirichletBoxFun (fun _ ↦ y)
    let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun x ↦ S (x 1) • coordTailVolumeForm 0
    (∀ y, 0 ≤ S y ∧ S y ≤ 1) ∧ (∀ y, ¬ ContinuousAt S y) ∧ ¬ IsFluxContinuousOn B ω := by
  let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let S : ℝ → ℝ := fun y ↦ BoxIntegral.dirichletBoxFun (fun _ ↦ y)
  let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x ↦ S (x 1) • coordTailVolumeForm 0
  refine ⟨fun y ↦ ⟨BoxIntegral.dirichletBoxFun_nonneg _, BoxIntegral.dirichletBoxFun_le_one _⟩,
    fun y hcont ↦ ?_, fun hflux ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self y hδ_pos)
    obtain ⟨z, hz_irr, hz_lo, hz_hi⟩ := exists_irrational_btwn (sub_lt_self y hδ_pos)
    have h1 : dist (S q) (S y) < 1 / 2 :=
      hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have h2 : dist (S z) (S y) < 1 / 2 :=
      hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hSq : S q = 1 := BoxIntegral.dirichletBoxFun_ratCast q
    have hSz : S z = 0 := BoxIntegral.dirichletBoxFun_apply_of_irrational hz_irr
    rw [hSq, Real.dist_eq] at h1; rw [hSz, Real.dist_eq] at h2
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  · let h : Fin 2 → ℝ := fun _ ↦ 1
    have hh : ∀ i, 0 < h i ∧ h i < B.upper i - B.lower i := fun _ ↦ by
      dsimp [h, B]; constructor <;> norm_num
    have hy0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        {y : EuclideanSpace ℝ (Fin 2) | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i} :=
      ⟨mem_boxIccEuc.mpr fun _ ↦ ⟨by dsimp [B]; norm_num, by dsimp [B]; norm_num⟩,
        fun _ ↦ by dsimp [h, B]; norm_num⟩
    have hbi := (blockFormIntegrable_def _ _).mp
      ((boundaryBlockIntegrable_def _ ω).mp ((hflux h hh).1 0 hy0) 0 1)
    rw [show (translatedBox (0 : EuclideanSpace ℝ (Fin 2)) h (fun i ↦ (hh i).1)).face 0 =
        TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one from
          BoxIntegral.Box.ext fun t ↦ by simp [BoxIntegral.Box.mem_def, BoxIntegral.Box.face, h],
      show eucTopFormCoeff (formPullback (faceInsertionMap
        (translatedBox (0 : EuclideanSpace ℝ (Fin 2)) h (fun i ↦ (hh i).1)) 0 1) ω) =
        BoxIntegral.dirichletBoxFun from funext fun t ↦ by
          rw [eucTopFormCoeff_formPullback_face]
          simp only [ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
            coordTailVolumeForm_basisFun_zero, mul_one]
          rw [show (faceInsertionMap (translatedBox (0 : EuclideanSpace ℝ (Fin 2)) h
            (fun i ↦ (hh i).1)) 0 1 (WithLp.toLp 2 t)) 1 = t 0 by simp [faceInsertionMap_def]]
          dsimp [S]; congr 1; funext r; rw [Fin.eq_zero r]] at hbi
    exact BoxIntegral.not_integrable_riemann_dirichletBoxFun hbi

/-- For `ω(x) = (F(x) + S(x_1, ..., x_{k+1})) dx_1 ∧ ... ∧ dx_{k+1}` on a `(k + 2)`-box `B`, if `F`
is continuous on `boxIccEuc B` and `S` is Riemann integrable on `B.face 0`, then `ω` is
flux-continuous on `B`; moreover, if `S` is discontinuous within `Box.Icc (B.face 0)` at `y₀`, then
`ω` fails to be continuous (both within `boxIccEuc B` and globally) at every point `(p₁, y₀)` with
`p₁ ∈ [B.lower 0, B.upper 0]`. -/
theorem isFluxContinuousOn_of_continuous_add_riemannIntegrable {k : ℕ}
    {B : BoxIntegral.Box (Fin (k + 2))} {F : EuclideanSpace ℝ (Fin (k + 2)) → ℝ}
    (hF : ContinuousOn F (boxIccEuc B)) {S : (Fin (k + 1) → ℝ) → ℝ}
    (hS : BoxIntegral.Integrable (B.face 0) BoxIntegral.IntegrationParams.Riemann S
      BoxIntegral.BoxAdditiveMap.volume) :
    let ω : EuclideanSpace ℝ (Fin (k + 2)) →
        EuclideanSpace ℝ (Fin (k + 2)) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
      fun x ↦ (F x + S (fun i ↦ x i.succ)) • coordTailVolumeForm k
    IsFluxContinuousOn B ω ∧
    (∀ {y₀ : Fin (k + 1) → ℝ}, y₀ ∈ BoxIntegral.Box.Icc (B.face 0) →
      ¬ ContinuousWithinAt S (BoxIntegral.Box.Icc (B.face 0)) y₀ →
      ∀ p₁ ∈ Set.Icc (B.lower 0) (B.upper 0),
        ¬ ContinuousWithinAt ω (boxIccEuc B) (WithLp.toLp 2 (Fin.cons p₁ y₀)) ∧
        ¬ ContinuousAt ω (WithLp.toLp 2 (Fin.cons p₁ y₀))) := by
  let ω : EuclideanSpace ℝ (Fin (k + 2)) →
      EuclideanSpace ℝ (Fin (k + 2)) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    fun x ↦ (F x + S (fun i ↦ x i.succ)) • coordTailVolumeForm k
  refine ⟨fun h hh ↦ ?_, fun {y₀} hy₀ hS_disc p₁ hp₁ ↦ ?_⟩
  · have hh₁ : ∀ i, 0 < h i := fun i ↦ (hh i).1
    let dom : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      {y | y ∈ boxIccEuc B ∧ ∀ i, y i + h i ≤ B.upper i}
    let B₀ : BoxIntegral.Box (Fin (k + 2)) := translatedBox 0 h hh₁
    have hcoeff_zero (B' : BoxIntegral.Box (Fin (k + 2))) {i : Fin (k + 2)} (hi : i ≠ 0)
        (j : Fin 2) : eucTopFormCoeff (formPullback (faceInsertionMap B' i j) ω) = 0 := by
      funext t; rw [eucTopFormCoeff_formPullback_face]
      simp only [ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        coordTailVolumeForm_basisFun_of_ne_zero k hi, mul_zero, Pi.zero_apply]
    have hcoeff_0 (B' : BoxIntegral.Box (Fin (k + 2))) (j : Fin 2) (t : Fin (k + 1) → ℝ) :
        eucTopFormCoeff (formPullback (faceInsertionMap B' 0 j) ω) t =
          F (faceInsertionMap B' 0 j (WithLp.toLp 2 t)) + S t := by
      rw [eucTopFormCoeff_formPullback_face]
      simp only [ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        coordTailVolumeForm_basisFun_zero, mul_one]
      rw [show (fun i : Fin (k + 1) ↦ (faceInsertionMap B' 0 j (WithLp.toLp 2 t)) i.succ) = t
        by funext r; simp [faceInsertionMap_def]]
    have hint_F (y : EuclideanSpace ℝ (Fin (k + 2))) (hy : y ∈ dom) (j : Fin 2) :
        BoxIntegral.Integrable ((translatedBox y h hh₁).face 0)
          BoxIntegral.IntegrationParams.Riemann
          (fun t ↦ F (faceInsertionMap (translatedBox y h hh₁) 0 j (WithLp.toLp 2 t)))
          BoxIntegral.BoxAdditiveMap.volume := by
      have hle := (translatedBox_le_iff hh₁).mpr fun i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩
      have hcont_face : ContinuousOn
          (fun t ↦ F (faceInsertionMap (translatedBox y h hh₁) 0 j (WithLp.toLp 2 t)))
          (BoxIntegral.Box.Icc ((translatedBox y h hh₁).face 0)) :=
        hF.comp ((contDiff_faceInsertionMap (r := 1) _ 0 j).continuous.comp
          (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous).continuousOn
          fun t ht ↦ (boxIccEuc_le_iff.mpr hle)
            (mapsTo_faceInsertionMap _ 0 j (toLp_mem_boxIccEuc_iff.mpr ht))
      exact BoxIntegral.integrable_of_continuousOn
        BoxIntegral.IntegrationParams.Riemann hcont_face volume
    have hint_S (y : EuclideanSpace ℝ (Fin (k + 2))) (hy : y ∈ dom) :
        BoxIntegral.Integrable ((translatedBox y h hh₁).face 0)
          BoxIntegral.IntegrationParams.Riemann S BoxIntegral.BoxAdditiveMap.volume :=
      hS.to_subbox (BoxIntegral.Box.face_mono
        ((translatedBox_le_iff hh₁).mpr fun i ↦ ⟨((mem_boxIccEuc.mp hy.1) i).1, hy.2 i⟩) 0)
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · rw [boundaryBlockIntegrable_def]; intro i j; rw [blockFormIntegrable_def]
      by_cases hi : i = 0 <;> [subst hi; skip]
      · rw [show eucTopFormCoeff (formPullback (faceInsertionMap (translatedBox y h hh₁) 0 j) ω) =
            (fun t ↦ F (faceInsertionMap (translatedBox y h hh₁) 0 j (WithLp.toLp 2 t))) + S
          from funext (hcoeff_0 _ j)]
        exact (hint_F y hy j).add (hint_S y hy)
      · rw [hcoeff_zero _ hi j]; exact BoxIntegral.integrable_zero
    · have hface_eq (y : EuclideanSpace ℝ (Fin (k + 2))) :
          (translatedBox y h hh₁).face 0 = shiftBox (fun r ↦ y r.succ) (B₀.face 0) :=
        BoxIntegral.Box.injective_coe
          (by ext t; simp [BoxIntegral.Box.face, B₀, BoxIntegral.Box.mem_def])
      have hflux_eq (y : EuclideanSpace ℝ (Fin (k + 2))) (hy : y ∈ dom) :
          boundaryBlockIntegral (translatedBox y h hh₁) ω =
            BoxIntegral.integral (B₀.face 0) BoxIntegral.IntegrationParams.Riemann
              (fun t ↦ F (y + faceInsertionMap B₀ 0 1 (WithLp.toLp 2 t)))
              BoxIntegral.BoxAdditiveMap.volume -
            BoxIntegral.integral (B₀.face 0) BoxIntegral.IntegrationParams.Riemann
              (fun t ↦ F (y + faceInsertionMap B₀ 0 0 (WithLp.toLp 2 t)))
              BoxIntegral.BoxAdditiveMap.volume := by
        rw [boundaryBlockIntegral_def, Fin.sum_univ_succ, show ∑ i : Fin (k + 1), ∑ j : Fin 2,
            ((-1 : ℝ) ^ (i.succ.val + 1 + j.val)) *
              blockFormIntegral ((translatedBox y h hh₁).face i.succ)
                (formPullback (faceInsertionMap (translatedBox y h hh₁) i.succ j) ω) = 0 from
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [blockFormIntegral_def, hcoeff_zero _ (Fin.succ_ne_zero i) j,
              show (0 : (Fin (k + 1) → ℝ) → ℝ) = fun _ ↦ 0 from rfl,
              BoxIntegral.integral_zero, mul_zero], add_zero, Fin.sum_univ_two]
        have h_int (j : Fin 2) : blockFormIntegral ((translatedBox y h hh₁).face 0)
              (formPullback (faceInsertionMap (translatedBox y h hh₁) 0 j) ω) =
            BoxIntegral.integral (B₀.face 0) BoxIntegral.IntegrationParams.Riemann
              (fun t ↦ F (y + faceInsertionMap B₀ 0 j (WithLp.toLp 2 t)))
              BoxIntegral.BoxAdditiveMap.volume +
            BoxIntegral.integral ((translatedBox y h hh₁).face 0)
              BoxIntegral.IntegrationParams.Riemann S BoxIntegral.BoxAdditiveMap.volume := by
          rw [blockFormIntegral_def,
            show eucTopFormCoeff (formPullback (faceInsertionMap (translatedBox y h hh₁) 0 j) ω) =
              (fun t ↦ F (faceInsertionMap (translatedBox y h hh₁) 0 j (WithLp.toLp 2 t))) + S
            from funext (hcoeff_0 _ j), BoxIntegral.integral_add (hint_F y hy j) (hint_S y hy)]
          congr 1; rw [hface_eq y, integral_riemann_shiftBox]; congr 1; funext t; congr 1; ext m
          simp only [faceInsertionMap_def, PiLp.add_apply, PiLp.toLp_apply, translatedBox_lower,
            translatedBox_upper, B₀, PiLp.zero_apply, zero_add]
          induction m using Fin.cases with
          | zero =>
            rw [Fin.insertNth_zero, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_zero]
            split_ifs <;> ring
          | succ r => rw [Fin.insertNth_zero, Fin.insertNth_zero, Fin.cons_succ, Fin.cons_succ]; rfl
        rw [h_int 0, h_int 1]; simp only [Fin.val_zero, Fin.val_one]; ring
      have h_term (j : Fin 2) : ContinuousOn
          (fun y ↦ BoxIntegral.integral (B₀.face 0) BoxIntegral.IntegrationParams.Riemann
            (fun t ↦ F (y + faceInsertionMap B₀ 0 j (WithLp.toLp 2 t)))
            BoxIntegral.BoxAdditiveMap.volume) dom :=
        continuousOn_integral_shift hF (fun t ↦ faceInsertionMap B₀ 0 j (WithLp.toLp 2 t))
          ((contDiff_faceInsertionMap (r := 1) B₀ 0 j).continuous.comp
            (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous)
          fun y hy t ht ↦ translatedBox_zero_add_mem (fun s hs ↦ mapsTo_faceInsertionMap B₀ 0 j
            (toLp_mem_boxIccEuc_iff.mpr hs)) hy ht
      exact ((h_term 1).sub (h_term 0)).congr fun y hy ↦ hflux_eq y hy
  · let p : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 (Fin.cons p₁ y₀)
    have hnot_within : ¬ ContinuousWithinAt ω (boxIccEuc B) p := fun hcont ↦ by
      let ι : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 2)) :=
        fun y ↦ WithLp.toLp 2 (Fin.cons p₁ y)
      have hι_maps : MapsTo ι (BoxIntegral.Box.Icc (B.face 0)) (boxIccEuc B) := fun y hy ↦ by
        rw [mem_boxIccEuc]; intro m; induction m using Fin.cases with
        | zero => simpa [ι] using hp₁
        | succ r => simpa [ι, BoxIntegral.Box.face] using ⟨hy.1 r, hy.2 r⟩
      have hι_cont : ContinuousWithinAt ι (BoxIntegral.Box.Icc (B.face 0)) y₀ :=
        ((EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp
          (continuous_const.finCons continuous_id)).continuousWithinAt
      let e_tail : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
        fun r ↦ EuclideanSpace.basisFun (Fin (k + 2)) ℝ ((0 : Fin (k + 2)).succAbove r)
      have hωι : ContinuousWithinAt (ω ∘ ι) (BoxIntegral.Box.Icc (B.face 0)) y₀ :=
        ContinuousWithinAt.comp (g := ω) hcont hι_cont hι_maps
      have heval : ContinuousWithinAt (fun y ↦ ω (ι y) e_tail)
          (BoxIntegral.Box.Icc (B.face 0)) y₀ :=
        ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (k + 2))) ℝ
          e_tail).continuous.continuousAt).comp_continuousWithinAt hωι
      have hF_within : ContinuousWithinAt (F ∘ ι) (BoxIntegral.Box.Icc (B.face 0)) y₀ :=
        ContinuousWithinAt.comp (g := F) (hF p (hι_maps hy₀)) hι_cont hι_maps
      rw [show S = fun y ↦ ω (ι y) e_tail - (F ∘ ι) y from funext fun y ↦ by
        simp only [ω, ι, e_tail, Function.comp_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, coordTailVolumeForm_basisFun_zero, mul_one, Fin.cons_succ]; ring] at hS_disc
      exact hS_disc (heval.sub hF_within)
    exact ⟨hnot_within, fun hca ↦ hnot_within hca.continuousWithinAt⟩

/-- **Explicit 2D Heaviside example**: on `B = [-1, 1]^2`, `ω(p) = (sin(p₀) + H(p₁)) dx₂` (with
Heaviside step `H(y) = 1` for `y ≥ 0` and `0` for `y < 0`) is discontinuous along `boxIccEuc B` at
every point `(x, 0)` with `x ∈ [-1, 1]`, has exact boundary flux `h₁ (sin(y₀ + h₀) - sin y₀)` on
every translated sub-block, and is flux-continuous on `B`. -/
theorem heaviside_twoForm_example :
    let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
    let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun p ↦ (Real.sin (p 0) + (if 0 ≤ p 1 then (1 : ℝ) else 0)) • coordTailVolumeForm 0
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ¬ ContinuousWithinAt ω (boxIccEuc B) (WithLp.toLp 2 ![x, 0])) ∧
    (∀ (y : EuclideanSpace ℝ (Fin 2)) (h : Fin 2 → ℝ) (hh : ∀ i, 0 < h i),
      boundaryBlockIntegral (translatedBox y h hh) ω =
        h 1 * (Real.sin (y 0 + h 0) - Real.sin (y 0))) ∧
    IsFluxContinuousOn B ω := by
  let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ -1, fun _ ↦ 1, fun _ ↦ by norm_num⟩
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ Real.sin (p 0)
  let S : (Fin 1 → ℝ) → ℝ := fun y ↦ if 0 ≤ y 0 then 1 else 0
  let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p ↦ (F p + S (fun i ↦ p i.succ)) • coordTailVolumeForm 0
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sin (p 0) + (if 0 ≤ p 1 then (1 : ℝ) else 0)) • coordTailVolumeForm 0) = ω from rfl]
  have hF_cont : ContinuousOn F (boxIccEuc B) :=
    (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).continuousOn
  have hS_int (I : BoxIntegral.Box (Fin 1)) :
      BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann S
        BoxIntegral.BoxAdditiveMap.volume := by
    have hbdd : ∃ C : ℝ, ∀ y ∈ BoxIntegral.Box.Icc I, ‖S y‖ ≤ C :=
      ⟨1, fun y _ ↦ by dsimp [S]; split_ifs <;> norm_num⟩
    have hae : ∀ᵐ y ∂(volume : Measure (Fin 1 → ℝ)), ContinuousAt S y := by
      refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_)
        (by simp : (volume : Measure (Fin 1 → ℝ)) {(0 : Fin 1 → ℝ)} = 0))
      rw [Set.mem_singleton_iff]; by_contra hne
      have hy0 : y 0 ≠ 0 := fun h0 ↦ hne (funext fun r ↦ by rw [Fin.eq_zero r]; exact h0)
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · refine hy (continuousAt_const.congr (?_ : S =ᶠ[𝓝 y] fun _ ↦ 0).symm)
        filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hlt] with z hz
        simp [S, not_le.mpr hz]
      · refine hy (continuousAt_const.congr (?_ : S =ᶠ[𝓝 y] fun _ ↦ 1).symm)
        filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hgt] with z hz
        simp [S, hz.le]
    exact BoxIntegral.integrable_of_bounded_and_ae_continuous
      BoxIntegral.IntegrationParams.Riemann hbdd volume hae
  obtain ⟨hflux, hdisc⟩ := isFluxContinuousOn_of_continuous_add_riemannIntegrable hF_cont (hS_int _)
  refine ⟨fun x hx ↦ ?_, fun y h hh ↦ ?_, hflux⟩
  · let y₀ : Fin 1 → ℝ := fun _ ↦ 0
    have hy₀ : y₀ ∈ BoxIntegral.Box.Icc (B.face 0) :=
      ⟨fun _ ↦ by simp [B, BoxIntegral.Box.face, y₀], fun _ ↦ by simp [B, BoxIntegral.Box.face, y₀]⟩
    have hS_disc : ¬ ContinuousWithinAt S (BoxIntegral.Box.Icc (B.face 0)) y₀ := fun hcont ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 2) (by norm_num)
      let t : ℝ := -(min (δ / 2) 1)
      have hpos_m : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) zero_lt_one
      have ht_mem : (fun _ : Fin 1 ↦ t) ∈ BoxIntegral.Box.Icc (B.face 0) :=
        ⟨fun _ ↦ by change (-1 : ℝ) ≤ -(min (δ / 2) 1); linarith [min_le_right (δ / 2) 1],
         fun _ ↦ by change -(min (δ / 2) 1) ≤ (1 : ℝ); linarith [hpos_m.le]⟩
      have ht_dist : dist (fun _ : Fin 1 ↦ t) y₀ < δ :=
        (dist_pi_lt_iff hδ_pos).mpr fun _ ↦ by
          change |-(min (δ / 2) 1) - 0| < δ
          rw [sub_zero, abs_neg, abs_of_pos hpos_m]; linarith [min_le_left (δ / 2) 1]
      have hdist_S := hδ ht_mem ht_dist
      have ht_neg : t < 0 := neg_lt_zero.mpr hpos_m
      rw [show S (fun _ : Fin 1 ↦ t) = 0 by simp [S, not_le.mpr ht_neg],
        show S y₀ = 1 by simp [S, y₀], Real.dist_eq] at hdist_S; norm_num at hdist_S
    rw [show WithLp.toLp 2 ![x, 0] = WithLp.toLp 2 (Fin.cons x y₀) by
      congr 1; funext i; fin_cases i <;> rfl]; exact (hdisc hy₀ hS_disc x hx).1
  · rw [boundaryBlockIntegral_def, Fin.sum_univ_two, show ∑ j : Fin 2,
        ((-1 : ℝ) ^ ((1 : Fin 2).val + 1 + j.val)) *
          blockFormIntegral ((translatedBox y h hh).face 1)
            (formPullback (faceInsertionMap (translatedBox y h hh) 1 j) ω) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by
        rw [blockFormIntegral_def, show eucTopFormCoeff
            (formPullback (faceInsertionMap (translatedBox y h hh) 1 j) ω) = 0 from
          funext fun t ↦ by
            rw [eucTopFormCoeff_formPullback_face]
            simp only [ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
              coordTailVolumeForm_basisFun_of_ne_zero 0 (by decide : (1 : Fin 2) ≠ 0),
              mul_zero, Pi.zero_apply],
          show (0 : (Fin 1 → ℝ) → ℝ) = fun _ ↦ 0 from rfl,
          BoxIntegral.integral_zero, mul_zero], add_zero, Fin.sum_univ_two]
    have h0_face (j : Fin 2) : blockFormIntegral ((translatedBox y h hh).face 0)
          (formPullback (faceInsertionMap (translatedBox y h hh) 0 j) ω) =
        BoxIntegral.integral ((translatedBox y h hh).face 0) BoxIntegral.IntegrationParams.Riemann
          (fun _ ↦ Real.sin (if j = 0 then y 0 else y 0 + h 0)) BoxIntegral.BoxAdditiveMap.volume +
        BoxIntegral.integral ((translatedBox y h hh).face 0) BoxIntegral.IntegrationParams.Riemann
          S BoxIntegral.BoxAdditiveMap.volume := by
      rw [blockFormIntegral_def, show eucTopFormCoeff
          (formPullback (faceInsertionMap (translatedBox y h hh) 0 j) ω) =
          (fun _ ↦ Real.sin (if j = 0 then y 0 else y 0 + h 0)) + S from funext fun t ↦ by
        rw [eucTopFormCoeff_formPullback_face]
        simp only [ω, F, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          coordTailVolumeForm_basisFun_zero, mul_one, Pi.add_apply]
        rw [show (faceInsertionMap (translatedBox y h hh) 0 j (WithLp.toLp 2 t)) 0 =
            if j = 0 then y 0 else y 0 + h 0 by simp [faceInsertionMap_def],
          show (fun i : Fin 1 ↦ (faceInsertionMap (translatedBox y h hh) 0 j (WithLp.toLp 2 t))
            i.succ) = t by funext r; simp [faceInsertionMap_def]],
        BoxIntegral.integral_add (BoxIntegral.integrable_const _) (hS_int _)]
    rw [h0_face 0, h0_face 1]; simp only [Fin.val_zero, Fin.val_one, zero_add, one_ne_zero,
      ↓reduceIte, BoxIntegral.integral_const, BoxIntegral.BoxAdditiveMap.volume_apply, smul_eq_mul]
    rw [show (∏ r : Fin 1, (((translatedBox y h hh).face 0).upper r -
      ((translatedBox y h hh).face 0).lower r)) = h 1 by simp [BoxIntegral.Box.face]]; ring
end FluxContinuityExamples

end Papers.arxiv_2510_00999

end
