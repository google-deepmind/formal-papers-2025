module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagna Wiśniewska, "Two-boost problem for
   the Newtonian potential at the infinity", arXiv:2512.13373v2,
   https://arxiv.org/abs/2512.13373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13373.CutoffPerturbation

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Poisson Brackets of `H₁` and Empty-Set Criterion (`arXiv:2512.13373v2`, Section 2.2)

This module computes the Hamiltonian brackets `{H₁, r}`, `{H₁, {H₁, r}}`, and `{H₁, p_θ}` on
`H₁⁻¹(c) ∩ T*(ℝ² \ B(R₁))` (`defXH1`) and proves that no point in
`T*(ℝ² \ B(R₁)) ∩ {H₁ - p_θ ≥ e}` can simultaneously satisfy `{H₁, r} = 0` and
`{H₁, {H₁, r}} ≤ 0` when `R₂ = R₁ + 2 a / e` (`Lemma 2.7`).

## Main declarations

* `Papers.arxiv_2512_13373.poissonBracket_perturbedHam_norm`,
  `Papers.arxiv_2512_13373.poissonBracket_perturbedHam_twice_norm`,
  `Papers.arxiv_2512_13373.poissonBracket_perturbedHam_angMom`: Poisson brackets of `H₁` on
  `H₁⁻¹(c) ∩ T*(ℝ² \ B(R₁))` (`defXH1`).
* `Papers.arxiv_2512_13373.lem_emptySet`: empty-set criterion for `R₂ = R₁ + 2 a / e`
  (`Lemma 2.7`).

## Source correspondence

* `defXH1` (`main2.tex:304-307`): `poissonBracket_perturbedHam_norm`,
  `poissonBracket_perturbedHam_twice_norm`, `poissonBracket_perturbedHam_angMom`
* `lem:emptySet` (`main2.tex:355-379`): `lem_emptySet`

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_13373

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ContDiff ENNReal Interval

/-! ### Hamiltonian Vector Field and Brackets of `H₁` on `H₁⁻¹(c)`
(`defXH1`, `main2.tex:304-307`) -/

private lemma deriv_bumpKernel_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    deriv bumpKernel u = 0 := by
  rcases hu.eq_or_lt with rfl | hlt
  · have hmin : IsLocalMin bumpKernel 0 :=
      (Eventually.of_forall bumpKernel_nonneg).mono fun t ht ↦ by
        rwa [bumpKernel_eq_zero_of_nonpos le_rfl]
    exact hmin.hasDerivAt_eq_zero
      ((contDiff_bumpKernel (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  · have hev : bumpKernel =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with t ht
      exact bumpKernel_eq_zero_of_nonpos ht.le
    exact hev.deriv_eq.trans (deriv_const u 0)

private lemma fderiv_fderiv_cutoffChi1_eq_zero_of_le {V : Plane → ℝ} {c : ℝ} {x : PhaseSpace}
    (hx : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c) :
    fderiv ℝ (fderiv ℝ (cutoffChi1 V c)) x = 0 := by
  let g : PhaseSpace → ℝ := fun y ↦ RabinowitzFloer.planarCoriolisHam y - sSup (Set.range V) - c
  have hg_cd : ContDiff ℝ 2 g :=
    ((RabinowitzFloer.contDiff_planarCoriolisHam (n := 2)).sub contDiff_const).sub contDiff_const
  have heq : fderiv ℝ (cutoffChi1 V c) =
      fun y : PhaseSpace ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv stdCutoff (g y)) |>.comp (fderiv ℝ g y) := by
    funext y
    have hcomp := (hasDerivAt_stdCutoff (g y)).comp_hasFDerivAt y
      ((hg_cd.of_le one_le_two).differentiable one_ne_zero y).hasFDerivAt
    have hchi1_eq : cutoffChi1 V c = stdCutoff ∘ g := funext (cutoffChi1_def V c)
    rw [hchi1_eq, hcomp.fderiv]
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp [deriv_stdCutoff, mul_comm]
  rw [heq]
  have hd_g : DifferentiableAt ℝ g x := (hg_cd.of_le one_le_two).differentiable one_ne_zero x
  have hd_dchi : HasFDerivAt (fun y : PhaseSpace ↦ deriv stdCutoff (g y))
      (0 : PhaseSpace →L[ℝ] ℝ) x := by
    have hd_b : HasDerivAt bumpKernel (deriv bumpKernel (g x)) (g x) :=
      ((contDiff_bumpKernel (n := 1)).differentiable one_ne_zero (g x)).hasDerivAt
    have h1 : HasDerivAt (deriv stdCutoff) (-bumpMass⁻¹ * deriv bumpKernel (g x)) (g x) :=
      (hd_b.const_mul (-bumpMass⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ deriv_stdCutoff t)
    have h2 := h1.comp_hasFDerivAt x hd_g.hasFDerivAt
    have hd2_0 : -bumpMass⁻¹ * deriv bumpKernel (g x) = 0 := by
      rw [deriv_bumpKernel_eq_zero_of_nonpos (by dsimp [g]; linarith), mul_zero]
    simpa [Function.comp_def, hd2_0] using h2
  have hd_left : HasFDerivAt
      (fun y : PhaseSpace ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv stdCutoff (g y)))
      (0 : PhaseSpace →L[ℝ] ℝ →L[ℝ] ℝ) x := by
    have hsmul := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.comp x hd_dchi
    simpa [Function.comp_def] using hsmul
  have hd_right : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hprod := hd_left.clm_comp hd_right.hasFDerivAt
  rw [hprod.fderiv]
  refine ContinuousLinearMap.ext fun δ₁ ↦ ContinuousLinearMap.ext fun δ₂ ↦ ?_
  have h0 : deriv stdCutoff (g x) = 0 := by
    rw [deriv_stdCutoff, bumpKernel_eq_zero_of_nonpos (by dsimp [g]; linarith), mul_zero]
  simp [h0]

private lemma fderiv_perturbedHam_eq_of_mem_preimage {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hx : x ∈ (perturbedHam V R₁ R₂ c) ⁻¹' {c}) :
    fderiv ℝ (perturbedHam V R₁ R₂ c) x =
      fderiv ℝ (totalHam (fun q ↦ cutoffChi0 R₁ R₂ q * V q)) x := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).1 hx
  have hle : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c :=
    planarCoriolisHam_le_sSup_add_of_perturbedHam_eq hR₁ hV hx
  have hd_chi1 : fderiv ℝ (cutoffChi1 V c) x = 0 := fderiv_cutoffChi1_eq_zero_of_le hle
  have hdH0 : DifferentiableAt ℝ RabinowitzFloer.planarCoriolisHam x :=
    (RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).differentiable one_ne_zero x
  have hd0 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) x :=
    ((contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1).comp
      x differentiableAt_fst
  have hd1 : DifferentiableAt ℝ (cutoffChi1 V c) x :=
    (contDiff_cutoffChi1 V c (n := 1)).differentiable one_ne_zero x
  have hdV : DifferentiableAt ℝ (fun y : PhaseSpace ↦ V y.1) x :=
    ((hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1).comp
      x differentiableAt_fst
  have hph : perturbedHam V R₁ R₂ c =
      RabinowitzFloer.planarCoriolisHam -
        ((fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) * cutoffChi1 V c *
          fun y : PhaseSpace ↦ V y.1) := by
    ext y
    rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, perturbedHam_def, perturbedPotential_def]
  have hth : totalHam (fun q ↦ cutoffChi0 R₁ R₂ q * V q) =
      RabinowitzFloer.planarCoriolisHam -
        ((fun y : PhaseSpace ↦ cutoffChi0 R₁ R₂ y.1) * fun y : PhaseSpace ↦ V y.1) := by
    ext y
    rw [Pi.sub_apply, Pi.mul_apply, totalHam_def]
  rw [hph, hth, fderiv_sub hdH0 ((hd0.mul hd1).mul hdV), fderiv_sub hdH0 (hd0.mul hdV),
    fderiv_mul (hd0.mul hd1) hdV, fderiv_mul hd0 hd1, fderiv_mul hd0 hdV]
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp [hd_chi1, hchi1]

/-- `{H₁, r}(x) = p_r` on `H₁⁻¹(c)` away from `q = 0`. -/
theorem poissonBracket_perturbedHam_norm {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hx0 : x.1 ≠ 0) (hx : x ∈ (perturbedHam V R₁ R₂ c) ⁻¹' {c}) :
    RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun y ↦ ‖y.1‖) x =
      RabinowitzFloer.planarRadialMom x := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hX : RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) x =
      RabinowitzFloer.cotangentHamVecField (totalHam (fun q ↦ cutoffChi0 R₁ R₂ q * V q)) x := by
    rw [RabinowitzFloer.cotangentHamVecField_def, RabinowitzFloer.cotangentHamVecField_def]
    refine (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).2 fun δ ↦ ?_
    rw [← fderiv_perturbedHam_eq_of_mem_preimage hR₁ hV hR hx]
    exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl δ
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hX,
    ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv]
  have hW_diff : DifferentiableAt ℝ (fun q ↦ cutoffChi0 R₁ R₂ q * V q) x.1 :=
    ((contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1).mul
      ((hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1)
  exact poissonBracket_totalHam_norm hx0 hW_diff

/-- `{H₁, {H₁, r}}(x) = p_θ² / r³ + χ₀ ∂_r V + χ₀' V` on `H₁⁻¹(c) ∩ T*(ℝ² \ B(R₁))`. -/
theorem poissonBracket_perturbedHam_twice_norm {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hq : R₁ ≤ ‖x.1‖) (hx : x ∈ (perturbedHam V R₁ R₂ c) ⁻¹' {c}) :
    RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
      (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun y ↦ ‖y.1‖)) x =
      RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 + cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hr_pos : 0 < ‖x.1‖ := hR₁.trans_le hq
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  let W : Plane → ℝ := fun q ↦ cutoffChi0 R₁ R₂ q * V q
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) W := (contDiff_cutoffChi0 hR₁ hR).mul hV_spec.1
  have hchi1 : cutoffChi1 V c x = 1 := (rem_relHvsH1 hR₁ hV R₂).1 hx
  have hle : RabinowitzFloer.planarCoriolisHam x ≤ sSup (Set.range V) + c :=
    planarCoriolisHam_le_sSup_add_of_perturbedHam_eq hR₁ hV hx
  have hd_chi1 : fderiv ℝ (cutoffChi1 V c) x = 0 := fderiv_cutoffChi1_eq_zero_of_le hle
  have hd2_chi1 : fderiv ℝ (fderiv ℝ (cutoffChi1 V c)) x = 0 :=
    fderiv_fderiv_cutoffChi1_eq_zero_of_le hle
  have hX_eq : RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) x =
      RabinowitzFloer.cotangentHamVecField (totalHam W) x := by
    rw [RabinowitzFloer.cotangentHamVecField_def, RabinowitzFloer.cotangentHamVecField_def]
    refine (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).2 fun δ ↦ ?_
    rw [← fderiv_perturbedHam_eq_of_mem_preimage hR₁ hV hR hx]
    exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl δ
  have hdiff_pb :
      fderiv ℝ
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun y ↦ ‖y.1‖)) x =
      fderiv ℝ (RabinowitzFloer.cotangentPoissonBracket (totalHam W) (fun y ↦ ‖y.1‖)) x := by
    let nr : PhaseSpace → ℝ := fun y ↦ ‖y.1‖
    have hnr_cd : ContDiffAt ℝ 2 nr x :=
      ((contDiff_fst : ContDiff ℝ 2 (Prod.fst : PhaseSpace → Plane)).contDiffAt (x := x)).norm
        ℝ hx0
    have hpb_eq : ∀ H : PhaseSpace → ℝ,
        RabinowitzFloer.cotangentPoissonBracket H nr =
          fun y ↦ fderiv ℝ nr y (RabinowitzFloer.cotangentHamVecField H y) :=
      fun H ↦ funext (RabinowitzFloer.cotangentPoissonBracket_eq_fderiv H nr)
    rw [hpb_eq, hpb_eq]
    have hH1_cd : ContDiff ℝ 2 (perturbedHam V R₁ R₂ c) :=
      contDiff_perturbedHam hV_spec.1 hR₁ hR (n := 2)
    have hHW_cd : ContDiff ℝ 2 (totalHam W) :=
      (contDiff_totalHam hW_cd).of_le (WithTop.coe_le_coe.mpr le_top)
    have hX1_da :
        DifferentiableAt ℝ (RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c)) x := by
      rw [show RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) =
          TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField
            (perturbedHam V R₁ R₂ c) from
        funext (RabinowitzFloer.cotangentHamVecField_def _)]
      exact (TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
        (n := 1) (by simpa only [one_add_one_eq_two] using hH1_cd)).differentiable one_ne_zero x
    have hXW_da : DifferentiableAt ℝ (RabinowitzFloer.cotangentHamVecField (totalHam W)) x := by
      rw [show RabinowitzFloer.cotangentHamVecField (totalHam W) =
          TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField (totalHam W) from
        funext (RabinowitzFloer.cotangentHamVecField_def _)]
      exact (TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
        (n := 1) (by simpa only [one_add_one_eq_two] using hHW_cd)).differentiable one_ne_zero x
    have hfnr_da : DifferentiableAt ℝ (fderiv ℝ nr) x :=
      (hnr_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hfX_eq :
        fderiv ℝ (RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c)) x =
          fderiv ℝ (RabinowitzFloer.cotangentHamVecField (totalHam W)) x := by
      refine ContinuousLinearMap.ext fun δ ↦ ?_
      have hsymp : ∀ (H : PhaseSpace → ℝ) (hH2 : ContDiff ℝ 2 H) (u : PhaseSpace),
          TauCeti.strongDualCotangentSymplecticForm
              (fderiv ℝ (RabinowitzFloer.cotangentHamVecField H) x δ) u =
            fderiv ℝ (fderiv ℝ H) x δ u := by
        intro H hH2 u
        have hX_da : DifferentiableAt ℝ (RabinowitzFloer.cotangentHamVecField H) x := by
          rw [show RabinowitzFloer.cotangentHamVecField H =
              TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField H from
            funext (RabinowitzFloer.cotangentHamVecField_def _)]
          exact (TauCeti.strongDualCotangentSymplecticForm.contDiff_hamiltonianVectorField
            (n := 1) (by simpa only [one_add_one_eq_two] using hH2)).differentiable
            one_ne_zero x
        have h1 : HasDerivAt (fun s : ℝ ↦
            TauCeti.strongDualCotangentSymplecticForm
              (RabinowitzFloer.cotangentHamVecField H (x + s • δ)) u)
            (TauCeti.strongDualCotangentSymplecticForm
              (fderiv ℝ (RabinowitzFloer.cotangentHamVecField H) x δ) u) 0 := by
          have hline : HasDerivAt (fun s : ℝ ↦ x + s • δ) δ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x
          have hx0_eq : x + (0 : ℝ) • δ = x := by simp
          let Lu : PhaseSpace →L[ℝ] ℝ :=
            (u.2.comp (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) -
              ((ContinuousLinearMap.apply ℝ ℝ u.1).comp
                (ContinuousLinearMap.snd ℝ Plane (StrongDual ℝ Plane)))
          have hc := ((Lu.hasFDerivAt
            (x := RabinowitzFloer.cotangentHamVecField H (x + (0 : ℝ) • δ))).comp_hasDerivAt 0
            ((hx0_eq ▸ hX_da.hasFDerivAt).comp_hasDerivAt 0 hline))
          exact (hc.congr_deriv (by
            simp [Lu, TauCeti.strongDualCotangentSymplecticForm_apply])).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by
              simp only [Lu, Function.comp_apply, sub_apply, ContinuousLinearMap.coe_comp,
                ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
                ContinuousLinearMap.apply_apply, TauCeti.strongDualCotangentSymplecticForm_apply])
        have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ H (x + s • δ) u)
            (fderiv ℝ (fderiv ℝ H) x δ u) 0 := by
          have hline : HasDerivAt (fun s : ℝ ↦ x + s • δ) δ 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add x
          have hx0_eq : x + (0 : ℝ) • δ = x := by simp
          have hfd_da : DifferentiableAt ℝ (fderiv ℝ H) x :=
            (hH2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
          have hc := (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt
            (x := fderiv ℝ H (x + (0 : ℝ) • δ))).comp (x + (0 : ℝ) • δ)
            (hx0_eq ▸ hfd_da.hasFDerivAt)).comp_hasDerivAt 0 hline
          exact hc.congr_deriv (by simp)
        have heq_fun : (fun s : ℝ ↦
            TauCeti.strongDualCotangentSymplecticForm
              (RabinowitzFloer.cotangentHamVecField H (x + s • δ)) u) =
            fun s : ℝ ↦ fderiv ℝ H (x + s • δ) u := by
          ext s
          rw [RabinowitzFloer.cotangentHamVecField_def]
          exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl u
        rw [heq_fun] at h1
        exact h1.unique h2
      rw [← sub_eq_zero]
      refine TauCeti.SymplecticForm.separatingLeft
        TauCeti.strongDualCotangentSymplecticForm _ fun u ↦ ?_
      dsimp only at hsymp
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
        hsymp (perturbedHam V R₁ R₂ c) hH1_cd u, hsymp (totalHam W) hHW_cd u]
      have hd2_eq : fderiv ℝ (fderiv ℝ (perturbedHam V R₁ R₂ c)) x =
          fderiv ℝ (fderiv ℝ (totalHam W)) x := by
        let fW : PhaseSpace → ℝ := fun y ↦ W y.1
        have hfW_cd : ContDiff ℝ 2 fW :=
          (hW_cd.comp contDiff_fst).of_le (WithTop.coe_le_coe.mpr le_top)
        have hchi1_cd : ContDiff ℝ 2 (cutoffChi1 V c) :=
          contDiff_cutoffChi1 V c (n := 2)
        have hH0_cd : ContDiff ℝ 2 RabinowitzFloer.planarCoriolisHam :=
          RabinowitzFloer.contDiff_planarCoriolisHam
        have heq_fd : fderiv ℝ (perturbedHam V R₁ R₂ c) =
            fun y ↦ fderiv ℝ RabinowitzFloer.planarCoriolisHam y -
              ((cutoffChi1 V c y) • fderiv ℝ fW y + (fW y) • fderiv ℝ (cutoffChi1 V c) y) := by
          funext y
          have hdH0y : DifferentiableAt ℝ RabinowitzFloer.planarCoriolisHam y :=
            (hH0_cd.of_le one_le_two).differentiable one_ne_zero y
          have hdfWy : DifferentiableAt ℝ fW y :=
            (hfW_cd.of_le one_le_two).differentiable one_ne_zero y
          have hd1y : DifferentiableAt ℝ (cutoffChi1 V c) y :=
            (hchi1_cd.of_le one_le_two).differentiable one_ne_zero y
          have hpot_eq : perturbedPotential V R₁ R₂ c = fun z ↦ fW z * cutoffChi1 V c z := by
            ext z
            rw [perturbedPotential_def]
            dsimp only [fW, W]
            ring
          have hph : perturbedHam V R₁ R₂ c =
              fun z ↦ RabinowitzFloer.planarCoriolisHam z - perturbedPotential V R₁ R₂ c z :=
            funext (perturbedHam_def V R₁ R₂ c)
          rw [hph, hpot_eq]
          dsimp only
          rw [fderiv_fun_sub hdH0y (hdfWy.fun_mul hd1y), fderiv_fun_mul hdfWy hd1y]
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp [add_comm]
        have heq_fdW : fderiv ℝ (totalHam W) =
            fun y ↦ fderiv ℝ RabinowitzFloer.planarCoriolisHam y - fderiv ℝ fW y := by
          funext y
          have hdH0y : DifferentiableAt ℝ RabinowitzFloer.planarCoriolisHam y :=
            (hH0_cd.of_le one_le_two).differentiable one_ne_zero y
          have hdfWy : DifferentiableAt ℝ fW y :=
            (hfW_cd.of_le one_le_two).differentiable one_ne_zero y
          have hth : totalHam W = fun z ↦ RabinowitzFloer.planarCoriolisHam z - fW z :=
            funext (totalHam_def W)
          rw [hth, fderiv_fun_sub hdH0y hdfWy]
        rw [heq_fd, heq_fdW]
        have hd_H0 : DifferentiableAt ℝ (fderiv ℝ RabinowitzFloer.planarCoriolisHam) x :=
          (hH0_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        have hd_fW : DifferentiableAt ℝ (fderiv ℝ fW) x :=
          (hfW_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        have hd_1 : DifferentiableAt ℝ (cutoffChi1 V c) x :=
          (hchi1_cd.of_le one_le_two).differentiable one_ne_zero x
        have hd_fW0 : DifferentiableAt ℝ fW x :=
          (hfW_cd.of_le one_le_two).differentiable one_ne_zero x
        have hd_fd1 : DifferentiableAt ℝ (fderiv ℝ (cutoffChi1 V c)) x :=
          (hchi1_cd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
        have hterm1 : HasFDerivAt (fun y ↦ cutoffChi1 V c y • fderiv ℝ fW y)
            (cutoffChi1 V c x • fderiv ℝ (fderiv ℝ fW) x +
              (fderiv ℝ (cutoffChi1 V c) x).smulRight (fderiv ℝ fW x)) x :=
          hd_1.hasFDerivAt.smul hd_fW.hasFDerivAt
        have hterm2 : HasFDerivAt (fun y ↦ fW y • fderiv ℝ (cutoffChi1 V c) y)
            (fW x • fderiv ℝ (fderiv ℝ (cutoffChi1 V c)) x +
              (fderiv ℝ fW x).smulRight (fderiv ℝ (cutoffChi1 V c) x)) x :=
          hd_fW0.hasFDerivAt.smul hd_fd1.hasFDerivAt
        have hsub1 : HasFDerivAt
            (fun y ↦ fderiv ℝ RabinowitzFloer.planarCoriolisHam y -
              (cutoffChi1 V c y • fderiv ℝ fW y + fW y • fderiv ℝ (cutoffChi1 V c) y))
            (fderiv ℝ (fderiv ℝ RabinowitzFloer.planarCoriolisHam) x -
              ((cutoffChi1 V c x • fderiv ℝ (fderiv ℝ fW) x +
                  (fderiv ℝ (cutoffChi1 V c) x).smulRight (fderiv ℝ fW x)) +
                (fW x • fderiv ℝ (fderiv ℝ (cutoffChi1 V c)) x +
                  (fderiv ℝ fW x).smulRight (fderiv ℝ (cutoffChi1 V c) x)))) x :=
          hd_H0.hasFDerivAt.sub (hterm1.add hterm2)
        have hsub2 : HasFDerivAt
            (fun y ↦ fderiv ℝ RabinowitzFloer.planarCoriolisHam y - fderiv ℝ fW y)
            (fderiv ℝ (fderiv ℝ RabinowitzFloer.planarCoriolisHam) x -
              fderiv ℝ (fderiv ℝ fW) x) x :=
          hd_H0.hasFDerivAt.sub hd_fW.hasFDerivAt
        rw [hsub1.fderiv, hsub2.fderiv]
        refine ContinuousLinearMap.ext fun a1 ↦ ContinuousLinearMap.ext fun a2 ↦ ?_
        simp [hchi1, hd_chi1, hd2_chi1]
      rw [hd2_eq]
    have hc1 := hfnr_da.hasFDerivAt.clm_apply hX1_da.hasFDerivAt
    have hc2 := hfnr_da.hasFDerivAt.clm_apply hXW_da.hasFDerivAt
    rw [hc1.fderiv, hc2.fderiv]
    refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp [hX_eq, hfX_eq]
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hX_eq, hdiff_pb,
    ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv,
    poissonBracket_totalHam_twice_norm hx0
      (Eventually.of_forall ((hW_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero))]
  have hd0 : DifferentiableAt ℝ (cutoffChi0 R₁ R₂) x.1 :=
    (contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1
  have hdV : DifferentiableAt ℝ V x.1 :=
    (hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1
  have hrdW : radialDeriv W x.1 =
      cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 := by
    rw [radialDeriv_def, radialDeriv_def, ← radialDeriv_cutoffChi0 hR₁ hR hq, radialDeriv_def]
    dsimp only [W]
    rw [fderiv_fun_mul hd0 hdV]
    simp only [add_apply, smul_apply, smul_eq_mul, map_smul]
    ring
  rw [hrdW]
  ring

/-- `{H₁, p_θ}(x) = -χ₀ ∂_θ V` on `H₁⁻¹(c) ∩ T*(ℝ² \ B(R₁))`. -/
theorem poissonBracket_perturbedHam_angMom {V : Plane → ℝ} {R₁ a c R₂ : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (hR : R₁ < R₂)
    {x : PhaseSpace} (hq : R₁ ≤ ‖x.1‖) (hx : x ∈ (perturbedHam V R₁ R₂ c) ⁻¹' {c}) :
    RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        RabinowitzFloer.planarAngMom x =
      -cutoffChi0 R₁ R₂ x.1 * angDeriv V x.1 := by
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have hX : RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) x =
      RabinowitzFloer.cotangentHamVecField (totalHam (fun q ↦ cutoffChi0 R₁ R₂ q * V q)) x := by
    rw [RabinowitzFloer.cotangentHamVecField_def, RabinowitzFloer.cotangentHamVecField_def]
    refine (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).2 fun δ ↦ ?_
    rw [← fderiv_perturbedHam_eq_of_mem_preimage hR₁ hV hR hx]
    exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl δ
  have hd0 : DifferentiableAt ℝ (cutoffChi0 R₁ R₂) x.1 :=
    (contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1
  have hdV : DifferentiableAt ℝ V x.1 :=
    (hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1
  rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hX,
    ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv]
  change RabinowitzFloer.cotangentPoissonBracket (totalHam (cutoffChi0 R₁ R₂ * V))
    RabinowitzFloer.planarAngMom x = _
  rw [poissonBracket_totalHam_angMom (hd0.mul hdV), angDeriv_def, fderiv_mul hd0 hdV]
  simp [← angDeriv_def, angDeriv_cutoffChi0 hR₁ hq]

/-! ### Empty-Set Criterion (`Lemma 2.7`, `main2.tex:355-379`) -/

/-- For `R₂ = R₁ + 2 a / e`, no point in `T*(ℝ² \ B(R₁)) ∩ {H₁ - p_θ ≥ e}` can simultaneously
satisfy `{H₁, r} = 0` and `{H₁, {H₁, r}} ≤ 0`. -/
theorem lem_emptySet {V : Plane → ℝ} {R₁ a c e : ℝ}
    (hR₁ : 0 < R₁) (hV : IsAdmissiblePotential V R₁ a) (he : 0 < e) :
    let R₂ := R₁ + 2 * a / e
    {x | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (fun y ↦ ‖y.1‖) x = 0} ∩
      {x | RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
          (fun y ↦ ‖y.1‖)) x ≤ 0} ∩
      {x | e ≤ perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x} ∩
      {x | R₁ < ‖x.1‖} = ∅ := by
  intro R₂
  have hV_spec := (isAdmissiblePotential_iff V R₁ a).mp hV
  have ha : 0 < a := hV_spec.2.2.1
  have hR : R₁ < R₂ := by
    have : 0 < 2 * a / e := by positivity
    linarith
  let W₀ : Plane → ℝ := fun q ↦ cutoffChi0 R₁ R₂ q * V q
  let g : PhaseSpace → ℝ :=
    fun y ↦ RabinowitzFloer.planarCoriolisHam y - sSup (Set.range V) - c
  let A : PhaseSpace → ℝ := fun y ↦ 1 - W₀ y.1 * deriv stdCutoff (g y)
  have hW₀_cd : ContDiff ℝ ∞ W₀ := (contDiff_cutoffChi0 hR₁ hR).mul hV_spec.1
  have hA_ge : ∀ y : PhaseSpace, 1 ≤ A y := fun y ↦ by
    have h1 : 0 ≤ W₀ y.1 := mul_nonneg (cutoffChi0_nonneg _ _ _) (hV_spec.2.1 y.1)
    have h2 : deriv stdCutoff (g y) ≤ 0 := deriv_stdCutoff_nonpos _
    dsimp only [A]
    nlinarith
  have hd_H0 : ∀ y : PhaseSpace,
      HasFDerivAt RabinowitzFloer.planarCoriolisHam
        (fderiv ℝ RabinowitzFloer.planarCoriolisHam y) y := fun y ↦
    ((RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).differentiable
      one_ne_zero y).hasFDerivAt
  have hH1_fd : ∀ y : PhaseSpace,
      HasFDerivAt (perturbedHam V R₁ R₂ c)
        (A y • fderiv ℝ RabinowitzFloer.planarCoriolisHam y -
          cutoffChi1 V c y • ((fderiv ℝ W₀ y.1).comp
            (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)))) y := by
    intro y
    have hdW₀ : HasFDerivAt (fun z : PhaseSpace ↦ W₀ z.1)
        ((fderiv ℝ W₀ y.1).comp (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane))) y :=
      (((hW₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable
        one_ne_zero y.1).hasFDerivAt).comp y
        (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)).hasFDerivAt
    have hd_chi1 : HasFDerivAt (cutoffChi1 V c)
        (deriv stdCutoff (g y) • fderiv ℝ RabinowitzFloer.planarCoriolisHam y) y := by
      have hg_fd : HasFDerivAt g (fderiv ℝ RabinowitzFloer.planarCoriolisHam y) y :=
        ((hd_H0 y).sub_const _).sub_const _
      have heq_c1 : cutoffChi1 V c = stdCutoff ∘ g := funext (cutoffChi1_def V c)
      rw [heq_c1]
      exact ((hasDerivAt_stdCutoff (g y)).comp_hasFDerivAt y hg_fd).congr_fderiv (by
        refine ContinuousLinearMap.ext fun δ ↦ ?_
        simp [deriv_stdCutoff])
    have hsub :
        HasFDerivAt (fun z : PhaseSpace ↦ RabinowitzFloer.planarCoriolisHam z -
            W₀ z.1 * cutoffChi1 V c z)
          (A y • fderiv ℝ RabinowitzFloer.planarCoriolisHam y -
            cutoffChi1 V c y • ((fderiv ℝ W₀ y.1).comp
              (ContinuousLinearMap.fst ℝ Plane (StrongDual ℝ Plane)))) y :=
      ((hd_H0 y).sub (hdW₀.mul hd_chi1)).congr_fderiv (by
        refine ContinuousLinearMap.ext fun δ ↦ ?_
        simp only [A, sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
          Function.comp_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
        ring)
    refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    rw [perturbedHam_def, perturbedPotential_def]
    dsimp only [W₀]
    ring
  have hX_eq : ∀ y : PhaseSpace,
      RabinowitzFloer.cotangentHamVecField (perturbedHam V R₁ R₂ c) y =
        A y • RabinowitzFloer.cotangentHamVecField RabinowitzFloer.planarCoriolisHam y +
          ((0 : Plane), cutoffChi1 V c y • fderiv ℝ W₀ y.1) := by
    intro y
    rw [RabinowitzFloer.cotangentHamVecField_def]
    symm
    refine (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).2 fun δ ↦ ?_
    rw [(hH1_fd y).fderiv]
    have hX0 : TauCeti.strongDualCotangentSymplecticForm
        (RabinowitzFloer.cotangentHamVecField RabinowitzFloer.planarCoriolisHam y) δ =
        fderiv ℝ RabinowitzFloer.planarCoriolisHam y δ := by
      rw [RabinowitzFloer.cotangentHamVecField_def]
      exact (TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff _ _ _ _).1 rfl δ
    simp only [TauCeti.strongDualCotangentSymplecticForm_apply, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, add_zero, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      map_smul, smul_eq_mul] at hX0 ⊢
    rw [← hX0]
    ring
  have hpb_eq : ∀ {y : PhaseSpace}, y.1 ≠ 0 →
      RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun z ↦ ‖z.1‖) y =
        A y * RabinowitzFloer.planarRadialMom y := by
    intro y hy0
    have hnr_da : DifferentiableAt ℝ (fun z : PhaseSpace ↦ ‖z.1‖) y :=
      (((contDiff_fst (E := Plane) (F := StrongDual ℝ Plane)).contDiffAt
        (x := y)).norm ℝ hy0).differentiableAt one_ne_zero
    let ξ : StrongDual ℝ Plane := cutoffChi1 V c y • fderiv ℝ W₀ y.1
    have hnr_vert : fderiv ℝ (fun z : PhaseSpace ↦ ‖z.1‖) y ((0 : Plane), ξ) = 0 := by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • ((0 : Plane), ξ)) ((0 : Plane), ξ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Plane), ξ)).const_add y
      have hy0_eq : y + (0 : ℝ) • ((0 : Plane), ξ) = y := by simp
      have hcomp := (hy0_eq ▸ hnr_da.hasFDerivAt).comp_hasDerivAt 0 hline
      simp only [Function.comp_def, hy0_eq] at hcomp
      have hconst_line : (fun s : ℝ ↦ ‖(y + s • ((0 : Plane), ξ)).1‖) = fun _ ↦ ‖y.1‖ := by
        ext s; simp
      rw [hconst_line] at hcomp
      exact hcomp.unique (hasDerivAt_const 0 ‖y.1‖)
    rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hX_eq y, map_add, map_smul, smul_eq_mul,
      hnr_vert, add_zero, ← RabinowitzFloer.cotangentPoissonBracket_eq_fderiv,
      poissonBracket_planarCoriolisHam_norm hy0]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨hpb1, hpb2⟩, he_ge⟩, hgt⟩
  have hr_pos : 0 < ‖x.1‖ := hR₁.trans hgt
  have hx0 : x.1 ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hA1 : 1 ≤ A x := hA_ge x
  have hpr : RabinowitzFloer.planarRadialMom x = 0 := by
    rw [hpb_eq hx0] at hpb1
    exact (mul_eq_zero.mp hpb1).resolve_left (by linarith only [hA1])
  have hev_pb : RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
      (fun z ↦ ‖z.1‖) =ᶠ[𝓝 x] fun y ↦ A y * RabinowitzFloer.planarRadialMom y := by
    have hopen : IsOpen {y : PhaseSpace | y.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    filter_upwards [hopen.mem_nhds hx0] with y hy
    exact hpb_eq hy
  have hA_da : DifferentiableAt ℝ A x := by
    have heq : A = fun y : PhaseSpace ↦
        1 - W₀ y.1 * (-bumpMass⁻¹ * bumpKernel (g y)) := by
      funext y
      simp only [A, deriv_stdCutoff]
    have hg_cd : ContDiff ℝ 1 g :=
      ((RabinowitzFloer.contDiff_planarCoriolisHam (n := 1)).sub contDiff_const).sub
        contDiff_const
    have hA_cd : ContDiff ℝ 1 A := by
      rw [heq]
      exact contDiff_const.sub (((hW₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        contDiff_fst).mul (contDiff_const.mul ((contDiff_bumpKernel (n := 1)).comp hg_cd)))
    exact hA_cd.differentiable one_ne_zero x
  have hrad_da : DifferentiableAt ℝ RabinowitzFloer.planarRadialMom x :=
    (RabinowitzFloer.contDiffAt_planarRadialMom hx0 (n := 1)).differentiableAt one_ne_zero
  have hrad_H0 :
      fderiv ℝ RabinowitzFloer.planarRadialMom x
          (RabinowitzFloer.cotangentHamVecField RabinowitzFloer.planarCoriolisHam x) =
        RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 := by
    have hev0 : RabinowitzFloer.cotangentPoissonBracket
        (totalHam (fun _ : Plane ↦ (0 : ℝ))) (fun y ↦ ‖y.1‖) =ᶠ[𝓝 x]
        RabinowitzFloer.planarRadialMom := by
      have hopen : IsOpen {y : PhaseSpace | y.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      filter_upwards [hopen.mem_nhds hx0] with y hy
      exact poissonBracket_totalHam_norm hy (differentiableAt_const (0 : ℝ))
    have hpb0 := poissonBracket_totalHam_twice_norm (V := fun _ : Plane ↦ (0 : ℝ)) hx0
      (Eventually.of_forall fun _ ↦ differentiableAt_const (0 : ℝ))
    have hH0_eq : totalHam (fun _ : Plane ↦ (0 : ℝ)) = RabinowitzFloer.planarCoriolisHam := by
      ext y
      simp [totalHam_def]
    have hrd0 : radialDeriv (fun _ : Plane ↦ (0 : ℝ)) x.1 = 0 := by
      simp [radialDeriv_def]
    rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hev0.fderiv_eq, hH0_eq, hrd0,
      add_zero] at hpb0
    exact hpb0
  have hrad_vert : ∀ ξ : StrongDual ℝ Plane,
      fderiv ℝ RabinowitzFloer.planarRadialMom x ((0 : Plane), ξ) = ξ x.1 / ‖x.1‖ := by
    intro ξ
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • ((0 : Plane), ξ)) ((0 : Plane), ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Plane), ξ)).const_add x
    have hx0_eq : x + (0 : ℝ) • ((0 : Plane), ξ) = x := by simp
    have hcomp := (hx0_eq ▸ hrad_da.hasFDerivAt).comp_hasDerivAt 0 hline
    simp only [Function.comp_def, hx0_eq] at hcomp
    have hlin : HasDerivAt (fun s : ℝ ↦ RabinowitzFloer.planarRadialMom x + s * (ξ x.1 / ‖x.1‖))
        (0 + 1 * (ξ x.1 / ‖x.1‖)) 0 :=
      (hasDerivAt_const (0 : ℝ) (RabinowitzFloer.planarRadialMom x)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (ξ x.1 / ‖x.1‖))
    have heq_line : (fun s : ℝ ↦ RabinowitzFloer.planarRadialMom (x + s • ((0 : Plane), ξ))) =
        fun s : ℝ ↦ RabinowitzFloer.planarRadialMom x + s * (ξ x.1 / ‖x.1‖) := by
      ext s
      simp only [RabinowitzFloer.planarRadialMom_def, Prod.fst_add, Prod.smul_fst, smul_zero,
        add_zero, Prod.snd_add, Prod.smul_snd, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [heq_line] at hcomp
    linarith only [hcomp.unique hlin]
  have htwice :
      RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun z ↦ ‖z.1‖)) x =
      A x * (A x * (RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3) +
        cutoffChi1 V c x * (cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
          (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1)) := by
    have hd0 : DifferentiableAt ℝ (cutoffChi0 R₁ R₂) x.1 :=
      (contDiff_cutoffChi0 hR₁ hR (n := 1)).differentiable one_ne_zero x.1
    have hdV : DifferentiableAt ℝ V x.1 :=
      (hV_spec.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x.1
    have hrdW : radialDeriv W₀ x.1 =
        cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
          (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 := by
      rw [radialDeriv_def, radialDeriv_def, ← radialDeriv_cutoffChi0 hR₁ hR hgt.le,
        radialDeriv_def]
      dsimp only [W₀]
      rw [fderiv_fun_mul hd0 hdV]
      simp only [add_apply, smul_apply, smul_eq_mul, map_smul]
      ring
    rw [RabinowitzFloer.cotangentPoissonBracket_eq_fderiv, hev_pb.fderiv_eq,
      fderiv_fun_mul hA_da hrad_da, hpr, zero_smul, add_zero, smul_apply, smul_eq_mul, hX_eq x,
      map_add, map_smul, smul_eq_mul, hrad_H0,
      show ((0 : Plane), cutoffChi1 V c x • fderiv ℝ W₀ x.1) =
          cutoffChi1 V c x • ((0 : Plane), fderiv ℝ W₀ x.1) by simp,
      map_smul, smul_eq_mul, hrad_vert (fderiv ℝ W₀ x.1),
      show fderiv ℝ W₀ x.1 x.1 / ‖x.1‖ = radialDeriv W₀ x.1 by
        rw [radialDeriv_eq_inv_norm_mul, div_eq_inv_mul],
      hrdW]
  have hpol := RabinowitzFloer.planarCoriolisHam_eq_polar hx0
  rw [hpr] at hpol
  have hH1_diff : perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x =
      RabinowitzFloer.planarAngMom x ^ 2 / (2 * ‖x.1‖ ^ 2) -
        cutoffChi0 R₁ R₂ x.1 * cutoffChi1 V c x * V x.1 := by
    rw [perturbedHam_def, perturbedPotential_def, hpol]
    ring
  have hvir := (hV_spec.2.2.2 x.1 hgt).2
  have hV_le : V x.1 ≤ a / ‖x.1‖ := (hV_spec.2.2.2 x.1 hgt).1
  have hdchi : -2 ≤ deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) :=
    neg_two_le_deriv_stdCutoff _
  have hR_sub : R₂ - R₁ = 2 * a / e := by dsimp [R₂]; ring
  have hR_pos : 0 < R₂ - R₁ := sub_pos.mpr hR
  have hr_ne : ‖x.1‖ ≠ 0 := hr_pos.ne'
  have hr2_ne : ‖x.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
  have hr3_ne : ‖x.1‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
  have hR_ne : R₂ - R₁ ≠ 0 := hR_pos.ne'
  have he_ne : e ≠ 0 := he.ne'
  have hid : RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 +
        cutoffChi1 V c x * (cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
          (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) =
      (2 / ‖x.1‖) * (perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x) +
        cutoffChi1 V c x * cutoffChi0 R₁ R₂ x.1 *
          (radialDeriv V x.1 + 2 / ‖x.1‖ * V x.1) +
        cutoffChi1 V c x *
          ((deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) := by
    rw [hH1_diff]
    field_simp [hr_ne, hr2_ne, hr3_ne, hR_ne]
    ring
  have hterm2 : 0 ≤ cutoffChi1 V c x * cutoffChi0 R₁ R₂ x.1 *
      (radialDeriv V x.1 + 2 / ‖x.1‖ * V x.1) :=
    mul_nonneg (mul_nonneg (cutoffChi1_nonneg _ _ _) (cutoffChi0_nonneg _ _ _)) hvir
  have hterm3 : -(2 / ‖x.1‖) * (a / (R₂ - R₁)) ≤
      cutoffChi1 V c x * ((deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) := by
    have h1 : (-2 / (R₂ - R₁)) * V x.1 ≤
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdchi hR_pos.le) (hV_spec.2.1 x.1)
    have h2 : (-2 / (R₂ - R₁)) * (a / ‖x.1‖) ≤ (-2 / (R₂ - R₁)) * V x.1 := by
      have hneg : -2 / (R₂ - R₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hR_pos.le
      exact mul_le_mul_of_nonpos_left hV_le hneg
    have h3 : -(2 / ‖x.1‖) * (a / (R₂ - R₁)) = (-2 / (R₂ - R₁)) * (a / ‖x.1‖) := by
      field_simp [hr_ne, hR_ne]
    have hnonpos : (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (deriv_stdCutoff_nonpos _) hR_pos.le)
        (hV_spec.2.1 x.1)
    have hchi_mul :
        (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1 ≤
          cutoffChi1 V c x *
            ((deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) := by
      simpa only [one_mul] using mul_le_mul_of_nonpos_right (cutoffChi1_le_one V c x) hnonpos
    linarith only [h1, h2, h3, hchi_mul]
  have hAx_ang : RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 ≤
      A x * (RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3) := by
    have hsq_nonneg : 0 ≤ RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3 := by positivity
    exact le_mul_of_one_le_left hsq_nonneg hA1
  have hstep1 :
      (2 / ‖x.1‖) * (perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x - a / (R₂ - R₁)) ≤
        A x * (RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3) +
          cutoffChi1 V c x * (cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
            (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) := by
    linarith only [hid, hterm2, hterm3, hAx_ang, show (2 / ‖x.1‖) *
        (perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x - a / (R₂ - R₁)) =
      (2 / ‖x.1‖) * (perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x) -
        (2 / ‖x.1‖) * (a / (R₂ - R₁)) by ring]
  have hstep2 : (2 / ‖x.1‖) * (e - a / (R₂ - R₁)) ≤
      (2 / ‖x.1‖) *
        (perturbedHam V R₁ R₂ c x - RabinowitzFloer.planarAngMom x - a / (R₂ - R₁)) :=
    mul_le_mul_of_nonneg_left (by linarith only [he_ge]) (div_nonneg two_pos.le hr_pos.le)
  have hstep3 : (2 / ‖x.1‖) * (e - a / (R₂ - R₁)) = e / ‖x.1‖ := by
    rw [hR_sub]
    field_simp [hr_ne, he_ne, ha.ne']
    norm_num
  have hpos : 0 < e / ‖x.1‖ := div_pos he hr_pos
  have hinner_ge : e / ‖x.1‖ ≤
      A x * (RabinowitzFloer.planarAngMom x ^ 2 / ‖x.1‖ ^ 3) +
        cutoffChi1 V c x * (cutoffChi0 R₁ R₂ x.1 * radialDeriv V x.1 +
          (deriv stdCutoff ((‖x.1‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁)) * V x.1) := by
    linarith only [hstep1, hstep2, hstep3]
  have houter_ge : e / ‖x.1‖ ≤
      RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c)
        (RabinowitzFloer.cotangentPoissonBracket (perturbedHam V R₁ R₂ c) (fun z ↦ ‖z.1‖)) x := by
    rw [htwice]
    exact hinner_ge.trans (le_mul_of_one_le_left (hpos.le.trans hinner_ge) hA1)
  linarith only [hpos, houter_ge, hpb2]

end Papers.arxiv_2512_13373

end
