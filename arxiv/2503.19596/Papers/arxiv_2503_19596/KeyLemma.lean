/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Maeta, "Classification of gradient
   Einstein-type Kähler manifolds with $α=0$", arXiv:2503.19596 (v1),
   https://arxiv.org/abs/2503.19596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Riemannian.ConformalPFunction
public import Papers.arxiv_2503_19596.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Differential Identities for Gradient Einstein-Type Manifolds (`arXiv:2503.19596v1`)

Formalizes Lemma 1.2 (`main.tex:209-234`) and the Kähler gradient identity (Eq. (1.11),
`main.tex:394-396`) from Section 1 of Shun Maeta's preprint
*"Classification of gradient Einstein-type Kähler manifolds with $\alpha=0$"*
(`arXiv:2503.19596v1`):

* **Connection and Laplacian identities**:
  `Papers.arxiv_2503_19596.leviCivitaConnection_mgradient_of_normalized`,
  `Papers.arxiv_2503_19596.laplaceBeltrami_of_normalized`,
  `Papers.arxiv_2503_19596.isClosedConformalGradient_exp_neg_mul`.
* **First, second, and traced differential identities (Eqs. (1.4), (1.5), (1.6),
  `main.tex:212-232`)**:
  `Papers.arxiv_2503_19596.key_eq_one`,
  `Papers.arxiv_2503_19596.key_eq_two`,
  `Papers.arxiv_2503_19596.key_eq_three`.
* **Curvature of `∇F` and the Kähler identity Eq. (1.11) (`∇φ = c φ ∇F`, `main.tex:394-396`)**:
  `Papers.arxiv_2503_19596.curvatureTensor_mgradient_of_normalized`,
  `Papers.arxiv_2503_19596.kahler_mgradient_phi_eq`.

## Source correspondence

* `main.tex` (`arXiv:2503.19596v1`, Section 1):
  Lemma 1.2 (Eqs. (1.4), (1.5), (1.6), `main.tex:209-234`) and Eq. (1.11) (`main.tex:394-396`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace Papers.arxiv_2503_19596

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_exp_neg_mul {c : ℝ} {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (y : M) (u : TangentSpace I y) :
    mvfderiv I (fun z ↦ Real.exp (-c * F z)) y u =
      (-c * Real.exp (-c * F y)) * mvfderiv I F y u := by
  have hF_md : MDifferentiableAt I 𝓘(ℝ) F y := (hF y).mdifferentiableAt (by simp)
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-c * r)
  have hψ : HasDerivAt ψ (-c * Real.exp (-c * F y)) (F y) := by
    simpa [ψ, mul_comm, one_mul] using ((hasDerivAt_id (F y)).const_mul (-c)).exp
  change mvfderiv I (ψ ∘ F) y u = _
  rw [TauCeti.mvfderiv_scalar_comp hF_md hψ.differentiableAt, hψ.deriv, smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_mul_exp_neg_mul {c : ℝ} {F phi : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) ∞ F) (hphi : ContMDiff I 𝓘(ℝ) ∞ phi)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ phi y * Real.exp (-c * F y)) x u =
      Real.exp (-c * F x) * (mvfderiv I phi x u - c * phi x * mvfderiv I F x u) := by
  have hphi_md : MDifferentiableAt I 𝓘(ℝ) phi x := (hphi x).mdifferentiableAt (by simp)
  have hw_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-c * F y)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hF)
  have hw_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.exp (-c * F y)) x :=
    (hw_sm x).mdifferentiableAt (by simp)
  change mvfderiv I (phi * fun y ↦ Real.exp (-c * F y)) x u = _
  rw [mvfderiv_mul hphi_md hw_md, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, mvfderiv_exp_neg_mul I hF x u]
  ring

private lemma mvfderiv_apply_section_eq_hessian_add
    [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u =
      hessian I f x u (V x) + mvfderiv I f x (leviCivitaConnection I M V x u) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hG_md : MDiffAt (T% (mgradient I f)) x := hG.mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  obtain ⟨U, -, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hfun : (fun y ↦ mvfderiv I f y (V y)) =
      fun y ↦ inner ℝ (mgradient I f y) (V y) := funext fun y ↦ (inner_mgradient (V y)).symm
  rw [hfun, hcov.mvfderiv_inner_eq U hG_md hV_md]
  dsimp only
  rw [hessian_def, inner_mgradient]

private lemma mdifferentiableAt_mvfderiv_apply_section
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I f y (V y)) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hG_md : MDiffAt (T% (mgradient I f)) x := hG.mdifferentiableAt (by simp)
  have hV_md : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ mvfderiv I f y (V y)) =
      fun y ↦ inner ℝ (mgradient I f y) (V y) := funext fun y ↦ (inner_mgradient (V y)).symm
  rw [hfun]
  exact mdifferentiableAt_inner hG_md hV_md

end Helpers

section KeyLemma

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- For a normalized gradient Einstein-type manifold `∇∇F = φ g + c ∇F ⊗ ∇F`, the Levi-Civita
covariant derivative of `∇F` satisfies `∇_u (∇F) = φ(x) u + c (u F) ∇F(x)`. -/
theorem leviCivitaConnection_mgradient_of_normalized
    {c : ℝ} {F phi : M → ℝ} (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I F) x u =
      phi x • u + (c * mvfderiv I F x u) • mgradient I F x := by
  apply ext_inner_right ℝ
  intro v
  rw [← hessian_def, h.2.2 x u v, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mgradient, mul_assoc]

omit [T2Space M] in
/-- On a normalized gradient Einstein-type manifold `∇∇F = φ g + c ∇F ⊗ ∇F`, the Laplacian of `F`
satisfies `ΔF = n φ + c ‖∇F‖²` (`n = finrank ℝ E`). -/
theorem laplaceBeltrami_of_normalized
    {c : ℝ} {F phi : M → ℝ} (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) :
    laplaceBeltrami I F x =
      (Module.finrank ℝ E : ℝ) * phi x + c * ‖mgradient I F x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I F x b]
  simp_rw [h.2.2 x, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), inner ℝ (b i) (b i) =
      (Module.finrank ℝ E : ℝ) := by
    simp [b.orthonormal.norm_eq_one, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
  have h2 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      mvfderiv I F x (b i) * mvfderiv I F x (b i) = ‖mgradient I F x‖ ^ 2 := by
    calc
      ∑ i, mvfderiv I F x (b i) * mvfderiv I F x (b i)
        = ∑ i, inner ℝ (mgradient I F x) (b i) * inner ℝ (b i) (mgradient I F x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← inner_mgradient, real_inner_comm (b i) (mgradient I F x)]
      _ = ‖mgradient I F x‖ ^ 2 := by
          rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  rw [h1, h2]
  ring

omit [T2Space M] in
/-- When `∇∇F = φ g + c ∇F ⊗ ∇F`, the exponential potential `w(y) = exp(-c F(y))` has a closed
conformal gradient with `Hess w = (-c φ exp(-c F)) g` and `Δw = -n c φ exp(-c F)`. -/
theorem isClosedConformalGradient_exp_neg_mul
    {c : ℝ} {F phi : M → ℝ} (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi) :
    IsClosedConformalGradient I (fun y ↦ Real.exp (-c * F y)) ∧
      ∀ x : M, laplaceBeltrami I (fun y ↦ Real.exp (-c * F y)) x =
        -(Module.finrank ℝ E : ℝ) * c * phi x * Real.exp (-c * F x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let w : M → ℝ := fun y ↦ Real.exp (-c * F y)
  have hw_sm : ContMDiff I 𝓘(ℝ) ∞ w :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul h.1)
  have hw_grad : mgradient I w =
      (fun y ↦ -c * Real.exp (-c * F y)) • mgradient I F := funext fun y ↦ by
    apply ext_inner_right ℝ
    intro u
    rw [Pi.smul_apply', inner_mgradient, mvfderiv_exp_neg_mul I h.1 y u, real_inner_smul_left,
      inner_mgradient]
  have hw_hess (x : M) (u v : TangentSpace I x) :
      hessian I w x u v = (-c * phi x * Real.exp (-c * F x)) * inner ℝ u v := by
    let cov := leviCivitaConnection I M
    have hG : CMDiff ∞ (T% (mgradient I F)) := contMDiff_mgradient h.1
    have hG_md : MDiffAt (T% (mgradient I F)) x := hG.mdifferentiableAt (by simp)
    have hsc : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ -c * Real.exp (-c * F y)) :=
      contMDiff_const.mul hw_sm
    have hsc_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ -c * Real.exp (-c * F y)) x :=
      (hsc x).mdifferentiableAt (by simp)
    have hsc_mvf : mvfderiv I (fun y ↦ -c * Real.exp (-c * F y)) x u =
        (c ^ 2 * Real.exp (-c * F x)) * mvfderiv I F x u := by
      have h1 : (fun y ↦ -c * Real.exp (-c * F y)) = (-c) • w :=
        funext fun y ↦ by simp [w, smul_eq_mul]
      rw [h1, mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
        mvfderiv_exp_neg_mul I h.1 x u]
      ring
    rw [hessian_def, hw_grad, cov.isCovariantDerivativeOnUniv.leibniz hG_md hsc_md,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      leviCivitaConnection_mgradient_of_normalized I h x u, hsc_mvf]
    simp only [inner_add_left, real_inner_smul_left, inner_mgradient]
    ring
  have hcl : IsClosedConformalGradient I w :=
    (isClosedConformalGradient_iff_exists_hessian_eq_mul_inner I w).mpr
      ⟨hw_sm, _, hw_hess⟩
  refine ⟨hcl, fun x ↦ ?_⟩
  have hΔ := laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (I := I) (hw_hess x)
  rw [hΔ]
  ring

/-- **First differential identity (Eq. (1.4) of Lemma 1.2, `main.tex:212-214`)**:
on an `n`-dimensional (`n = finrank ℝ E`) gradient Einstein-type manifold with `α = 0` and
`β ≠ 0`, `(n - 1) (u φ - c φ (u F)) + Ric(u, ∇F) = 0` for every `x : M` and `u : T_x M`. -/
theorem key_eq_one {c : ℝ} {F phi : M → ℝ}
    (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) (u : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * (mvfderiv I phi x u - c * phi x * mvfderiv I F x u) +
      (leviCivitaConnection I M).ricciTensor x u (mgradient I F x) = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsym : (leviCivitaConnection I M).ricciTensor x u (mgradient I F x) =
      (leviCivitaConnection I M).ricciTensor x (mgradient I F x) u :=
    (isMetricCompatible_leviCivitaConnection I).ricciTensor_comm
      (cov := leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x u _
  rw [hsym]
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) := by
      rw [← Module.finrank_zero_iff (R := ℝ),
        (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
      exact hN
    rw [Subsingleton.elim u 0, map_zero, map_zero, map_zero]
    simp
  · have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rcases eq_or_ne c 0 with rfl | hc
    · have hcl : IsClosedConformalGradient I F :=
        (isClosedConformalGradient_iff_exists_hessian_eq_mul_inner I F).mpr
          ⟨h.1, phi, fun y a b ↦ by simpa using h.2.2 y a b⟩
      have hΔ : laplaceBeltrami I F = ((Module.finrank ℝ E : ℝ)) • phi := funext fun y ↦ by
        simpa [smul_eq_mul] using laplaceBeltrami_of_normalized I h y
      have hric := ricciTensor_mgradient_of_isClosedConformalGradient hcl x u
      rw [hΔ, mgradient_smul, Pi.smul_apply, real_inner_smul_left, inner_mgradient] at hric
      rw [hric]
      simp only [zero_mul, sub_zero]
      field_simp [hN']
      ring
    · obtain ⟨hcl, hΔw⟩ := isClosedConformalGradient_exp_neg_mul I h
      let w : M → ℝ := fun y ↦ Real.exp (-c * F y)
      have hric := ricciTensor_mgradient_of_isClosedConformalGradient hcl x u
      have hw_grad : mgradient I w x = (-c * Real.exp (-c * F x)) • mgradient I F x := by
        apply ext_inner_right ℝ
        intro v
        rw [inner_mgradient, mvfderiv_exp_neg_mul I h.1 x v, real_inner_smul_left, inner_mgradient]
      have hΔw_fun : laplaceBeltrami I w =
          (-(Module.finrank ℝ E : ℝ) * c) • fun y ↦ phi y * Real.exp (-c * F y) :=
        funext fun y ↦ by rw [hΔw y]; simp [smul_eq_mul]; ring
      have hΔw_mvf : mvfderiv I (laplaceBeltrami I w) x u =
          -(Module.finrank ℝ E : ℝ) * c * Real.exp (-c * F x) *
            (mvfderiv I phi x u - c * phi x * mvfderiv I F x u) := by
        rw [hΔw_fun, mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
          mvfderiv_mul_exp_neg_mul I h.1 h.2.1 x u]
        ring
      rw [hw_grad, map_smul, LinearMap.smul_apply, smul_eq_mul, inner_mgradient, hΔw_mvf] at hric
      have hfac : -c * Real.exp (-c * F x) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hc) (Real.exp_ne_zero _)
      apply mul_left_cancel₀ hfac
      rw [mul_zero, mul_add, hric]
      field_simp [hN']
      ring

/-- **Second differential identity (Eq. (1.5) of Lemma 1.2, `main.tex:215-223`)**:
covariant derivative of Eq. (1.4) along `u` paired with `v`. -/
theorem key_eq_two {c : ℝ} {F phi : M → ℝ}
    (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) (u v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 1) * hessian I phi x u v -
      ((Module.finrank ℝ E : ℝ) - 1) * c * mvfderiv I phi x u * mvfderiv I F x v -
      ((Module.finrank ℝ E : ℝ) - 1) * c * phi x ^ 2 * inner ℝ u v -
      ((Module.finrank ℝ E : ℝ) - 1) * c ^ 2 * phi x * mvfderiv I F x u * mvfderiv I F x v +
      (leviCivitaConnection I M).derivRicciTensor x v (mgradient I F x) u +
      phi x * (leviCivitaConnection I M).ricciTensor x v u +
      c * (leviCivitaConnection I M).ricciTensor x (mgradient I F x) v * mvfderiv I F x u = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hV_md : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hG : CMDiff ∞ (T% (mgradient I F)) := contMDiff_mgradient h.1
  have hG_md : MDiffAt (T% (mgradient I F)) x := hG.mdifferentiableAt (by simp)
  have hphi_md : MDifferentiableAt I 𝓘(ℝ) phi x := (h.2.1 x).mdifferentiableAt (by simp)
  have h1_phi : mvfderiv I (fun y ↦ mvfderiv I phi y (V y)) x u =
      hessian I phi x u (V x) + mvfderiv I phi x (cov V x u) :=
    mvfderiv_apply_section_eq_hessian_add I h.2.1 hV x u
  have h1_F : mvfderiv I (fun y ↦ mvfderiv I F y (V y)) x u =
      hessian I F x u (V x) + mvfderiv I F x (cov V x u) :=
    mvfderiv_apply_section_eq_hessian_add I h.1 hV x u
  have h1_phi_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I phi y (V y)) x :=
    mdifferentiableAt_mvfderiv_apply_section I h.2.1 hV x
  have h1_F_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ mvfderiv I F y (V y)) x :=
    mdifferentiableAt_mvfderiv_apply_section I h.1 hV x
  have hcphi_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ c * phi y) := contMDiff_const.mul h.2.1
  have hcphi_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ c * phi y) x :=
    (hcphi_sm x).mdifferentiableAt (by simp)
  have hcphi_mvf : mvfderiv I (fun y ↦ c * phi y) x u = c * mvfderiv I phi x u := by
    change mvfderiv I (c • phi) x u = _
    rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
  have hprod : mvfderiv I (fun y ↦ c * phi y * mvfderiv I F y (V y)) x u =
      (c * phi x) * mvfderiv I (fun y ↦ mvfderiv I F y (V y)) x u +
        mvfderiv I F x (V x) * (c * mvfderiv I phi x u) := by
    change mvfderiv I ((fun y ↦ c * phi y) * (fun y ↦ mvfderiv I F y (V y))) x u = _
    rw [mvfderiv_mul hcphi_md h1_F_md, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hcphi_mvf]
  have hric_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ cov.ricciTensor y (V y) (mgradient I F y)) x :=
    cov.mdifferentiableAt_ricciTensor_apply hV_md hG_md
  have hric_d : mvfderiv I (fun y ↦ cov.ricciTensor y (V y) (mgradient I F y)) x u =
      cov.derivRicciTensor x (V x) (mgradient I F x) u +
        cov.ricciTensor x (cov V x u) (mgradient I F x) +
        cov.ricciTensor x (V x) (cov (mgradient I F) x u) := by
    rw [cov.derivRicciTensor_apply hV_md hG_md]
    ring
  have hzero : mvfderiv I (fun y ↦
      ((Module.finrank ℝ E : ℝ) - 1) * (mvfderiv I phi y (V y) - c * phi y * mvfderiv I F y (V y)) +
        cov.ricciTensor y (V y) (mgradient I F y)) x u = 0 := by
    have hfun : (fun y ↦
        ((Module.finrank ℝ E : ℝ) - 1) *
          (mvfderiv I phi y (V y) - c * phi y * mvfderiv I F y (V y)) +
          cov.ricciTensor y (V y) (mgradient I F y)) = fun _ ↦ 0 :=
      funext fun y ↦ key_eq_one I h y (V y)
    rw [hfun, mvfderiv_const, zero_apply]
  have hg2_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ c * phi y * mvfderiv I F y (V y)) x :=
    hcphi_md.mul h1_F_md
  have hdiff_md : MDifferentiableAt I 𝓘(ℝ)
      ((fun y ↦ mvfderiv I phi y (V y)) - (fun y ↦ c * phi y * mvfderiv I F y (V y))) x :=
    h1_phi_md.sub hg2_md
  have hsmul_md : MDifferentiableAt I 𝓘(ℝ)
      (((Module.finrank ℝ E : ℝ) - 1) •
        ((fun y ↦ mvfderiv I phi y (V y)) - (fun y ↦ c * phi y * mvfderiv I F y (V y)))) x :=
    hdiff_md.const_smul _
  have hlin : mvfderiv I (fun y ↦
      ((Module.finrank ℝ E : ℝ) - 1) * (mvfderiv I phi y (V y) - c * phi y * mvfderiv I F y (V y)) +
        cov.ricciTensor y (V y) (mgradient I F y)) x u =
      ((Module.finrank ℝ E : ℝ) - 1) *
        (mvfderiv I (fun y ↦ mvfderiv I phi y (V y)) x u -
          mvfderiv I (fun y ↦ c * phi y * mvfderiv I F y (V y)) x u) +
        mvfderiv I (fun y ↦ cov.ricciTensor y (V y) (mgradient I F y)) x u := by
    change mvfderiv I
        ((((Module.finrank ℝ E : ℝ) - 1) •
            ((fun y ↦ mvfderiv I phi y (V y)) -
              (fun y ↦ c * phi y * mvfderiv I F y (V y)))) +
          (fun y ↦ cov.ricciTensor y (V y) (mgradient I F y))) x u = _
    rw [mvfderiv_add hsmul_md hric_md, add_apply,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul, mvfderiv_sub h1_phi_md hg2_md,
      sub_apply]
  rw [hlin, h1_phi, hprod, h1_F, hric_d, h.2.2 x u (V x),
    leviCivitaConnection_mgradient_of_normalized I h x u] at hzero
  simp only [map_add, map_smul, smul_eq_mul] at hzero
  have hcovV := key_eq_one I h x (cov V x u)
  have hsym_ric : cov.ricciTensor x (V x) (mgradient I F x) =
      cov.ricciTensor x (mgradient I F x) (V x) :=
    (isMetricCompatible_leviCivitaConnection I).ricciTensor_comm
      (cov := cov) (torsion_leviCivitaConnection_eq_zero I) x (V x) (mgradient I F x)
  rw [hsym_ric] at hzero
  dsimp only [cov] at hzero
  linear_combination hzero - hcovV

/-- **Traced differential identity (Eq. (1.6) of Lemma 1.2, `main.tex:224-232`)**:
taking the metric trace of Eq. (1.5) and applying the twice-contracted second Bianchi
identity yields the scalar PDE relating `Δφ`, `ΔF`, `R`, and `Ric(∇F, ∇F)`. -/
theorem key_eq_three {c : ℝ} {F phi : M → ℝ}
    (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi) (x : M) :
    ((Module.finrank ℝ E : ℝ) - 1) * laplaceBeltrami I phi x -
      ((Module.finrank ℝ E : ℝ) - 1) * c * inner ℝ (mgradient I phi x) (mgradient I F x) -
      ((Module.finrank ℝ E : ℝ) - 1) * (Module.finrank ℝ E : ℝ) * c * phi x ^ 2 -
      ((Module.finrank ℝ E : ℝ) - 1) * c ^ 2 * phi x * ‖mgradient I F x‖ ^ 2 +
      (1 / 2 : ℝ) *
        inner ℝ (mgradient I (leviCivitaConnection I M).scalarCurvature x) (mgradient I F x) +
      phi x * (leviCivitaConnection I M).scalarCurvature x +
      c * (leviCivitaConnection I M).ricciTensor x (mgradient I F x) (mgradient I F x) = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i, (((Module.finrank ℝ E : ℝ) - 1) * hessian I phi x (b i) (b i) -
      ((Module.finrank ℝ E : ℝ) - 1) * c * mvfderiv I phi x (b i) * mvfderiv I F x (b i) -
      ((Module.finrank ℝ E : ℝ) - 1) * c * phi x ^ 2 * inner ℝ (b i) (b i) -
      ((Module.finrank ℝ E : ℝ) - 1) * c ^ 2 * phi x * mvfderiv I F x (b i) * mvfderiv I F x (b i) +
      cov.derivRicciTensor x (b i) (mgradient I F x) (b i) +
      phi x * cov.ricciTensor x (b i) (b i) +
      c * cov.ricciTensor x (mgradient I F x) (b i) * mvfderiv I F x (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ key_eq_two I h x (b i) (b i)
  have h1 : ∑ i, hessian I phi x (b i) (b i) = laplaceBeltrami I phi x :=
    (laplaceBeltrami_eq_sum_hessian I phi x b).symm
  have h2 : ∑ i, mvfderiv I phi x (b i) * mvfderiv I F x (b i) =
      inner ℝ (mgradient I phi x) (mgradient I F x) := by
    calc
      ∑ i, mvfderiv I phi x (b i) * mvfderiv I F x (b i)
        = ∑ i, inner ℝ (mgradient I phi x) (b i) * inner ℝ (b i) (mgradient I F x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← inner_mgradient, ← inner_mgradient, real_inner_comm (b i) (mgradient I F x)]
      _ = inner ℝ (mgradient I phi x) (mgradient I F x) :=
          b.sum_inner_mul_inner (mgradient I phi x) (mgradient I F x)
  have h3 : ∑ i, inner ℝ (b i) (b i) = (Module.finrank ℝ E : ℝ) := by
    simp [b.orthonormal.norm_eq_one, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
  have h4 : ∑ i, mvfderiv I F x (b i) * mvfderiv I F x (b i) = ‖mgradient I F x‖ ^ 2 := by
    calc
      ∑ i, mvfderiv I F x (b i) * mvfderiv I F x (b i)
        = ∑ i, inner ℝ (mgradient I F x) (b i) * inner ℝ (b i) (mgradient I F x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← inner_mgradient, real_inner_comm (b i) (mgradient I F x)]
      _ = ‖mgradient I F x‖ ^ 2 := by
          rw [b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  have h5 : ∑ i, cov.derivRicciTensor x (b i) (mgradient I F x) (b i) =
      (1 / 2 : ℝ) * inner ℝ (mgradient I cov.scalarCurvature x) (mgradient I F x) := by
    have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
    have hb := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      (cov := cov) (torsion_leviCivitaConnection_eq_zero I) x b (mgradient I F x)
    rw [inner_mgradient]
    linarith
  have h6 : ∑ i, cov.ricciTensor x (b i) (b i) = cov.scalarCurvature x :=
    (cov.scalarCurvature_eq_sum x b).symm
  have h7 : ∑ i, cov.ricciTensor x (mgradient I F x) (b i) * mvfderiv I F x (b i) =
      cov.ricciTensor x (mgradient I F x) (mgradient I F x) := by
    have hrepr : ∑ i, mvfderiv I F x (b i) • b i = mgradient I F x := by
      have hrepr' : ∑ i, inner ℝ (mgradient I F x) (b i) • b i = mgradient I F x := by
        calc
          ∑ i, inner ℝ (mgradient I F x) (b i) • b i
            = ∑ i, b.repr (mgradient I F x) i • b i :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [b.repr_apply_apply, real_inner_comm]
          _ = mgradient I F x := b.sum_repr (mgradient I F x)
      simpa only [← inner_mgradient] using hrepr'
    calc
      ∑ i, cov.ricciTensor x (mgradient I F x) (b i) * mvfderiv I F x (b i)
        = ∑ i, cov.ricciTensor x (mgradient I F x) (mvfderiv I F x (b i) • b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
      _ = cov.ricciTensor x (mgradient I F x) (∑ i, mvfderiv I F x (b i) • b i) :=
          (map_sum _ _ _).symm
      _ = cov.ricciTensor x (mgradient I F x) (mgradient I F x) := by rw [hrepr]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hsum
  rw [h1, h2, h3, h4, h5, h6, h7] at hsum
  linarith

/-- **Curvature identity for `∇F`**: on a normalized gradient Einstein-type manifold
`∇∇F = φ g + c ∇F ⊗ ∇F`, `R(u, v) ∇F = ⟪u, ∇φ - c φ ∇F⟫ v - ⟪v, ∇φ - c φ ∇F⟫ u`. -/
theorem curvatureTensor_mgradient_of_normalized
    {c : ℝ} {F phi : M → ℝ} (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I F x) =
      inner ℝ u (mgradient I phi x - (c * phi x) • mgradient I F x) • v -
        inner ℝ v (mgradient I phi x - (c * phi x) • mgradient I F x) • u := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rcases eq_or_ne c 0 with rfl | hc
  · have hcl : IsClosedConformalGradient I F :=
      (isClosedConformalGradient_iff_exists_hessian_eq_mul_inner I F).mpr
        ⟨h.1, phi, fun y a b ↦ by simpa using h.2.2 y a b⟩
    have hΔ : laplaceBeltrami I F = ((Module.finrank ℝ E : ℝ)) • phi := funext fun y ↦ by
      simpa [smul_eq_mul] using laplaceBeltrami_of_normalized I h y
    have hcurv := riemannCurvature_mgradient_of_isClosedConformalGradient hcl x u v
    rw [hΔ, mgradient_smul, Pi.smul_apply, real_inner_smul_right,
      real_inner_smul_right] at hcurv
    by_cases hN : Module.finrank ℝ E = 0
    · have hsub : Subsingleton (TangentSpace I x) := by
        rw [← Module.finrank_zero_iff (R := ℝ),
          (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
        exact hN
      simp [Subsingleton.elim v 0, Subsingleton.elim u 0]
    · have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      rw [hcurv]
      simp only [zero_mul, zero_smul, sub_zero]
      rw [smul_sub, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
        one_div_mul_cancel hN', one_mul, one_mul]
  · obtain ⟨hcl, hΔw⟩ := isClosedConformalGradient_exp_neg_mul I h
    let w : M → ℝ := fun y ↦ Real.exp (-c * F y)
    have hcurv : (leviCivitaConnection I M).curvatureTensor x u v (mgradient I w x) =
        (1 / (Module.finrank ℝ E : ℝ)) •
          (inner ℝ u (mgradient I (laplaceBeltrami I w) x) • v -
            inner ℝ v (mgradient I (laplaceBeltrami I w) x) • u) :=
      riemannCurvature_mgradient_of_isClosedConformalGradient hcl x u v
    have hw_grad : mgradient I w x = (-c * Real.exp (-c * F x)) • mgradient I F x := by
      apply ext_inner_right ℝ
      intro z
      rw [inner_mgradient, mvfderiv_exp_neg_mul I h.1 x z, real_inner_smul_left, inner_mgradient]
    have hΔw_fun : laplaceBeltrami I w =
        (-(Module.finrank ℝ E : ℝ) * c) • fun y ↦ phi y * Real.exp (-c * F y) :=
      funext fun y ↦ by rw [hΔw y]; simp [smul_eq_mul]; ring
    have hΔw_grad : mgradient I (laplaceBeltrami I w) x =
        (-(Module.finrank ℝ E : ℝ) * c * Real.exp (-c * F x)) •
          (mgradient I phi x - (c * phi x) • mgradient I F x) := by
      apply ext_inner_right ℝ
      intro z
      rw [hΔw_fun, mgradient_smul, Pi.smul_apply, real_inner_smul_left, inner_mgradient,
        mvfderiv_mul_exp_neg_mul I h.1 h.2.1 x z, real_inner_smul_left, inner_sub_left,
        inner_mgradient, real_inner_smul_left, inner_mgradient]
      ring
    rw [hw_grad, map_smul, hΔw_grad, real_inner_smul_right, real_inner_smul_right] at hcurv
    by_cases hN : Module.finrank ℝ E = 0
    · have hsub : Subsingleton (TangentSpace I x) := by
        rw [← Module.finrank_zero_iff (R := ℝ),
          (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]
        exact hN
      simp [Subsingleton.elim v 0, Subsingleton.elim u 0]
    · have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hfac : -c * Real.exp (-c * F x) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hc) (Real.exp_ne_zero _)
      apply smul_right_injective _ hfac
      change (-c * Real.exp (-c * F x)) •
          ((leviCivitaConnection I M).curvatureTensor x u v (mgradient I F x)) =
        (-c * Real.exp (-c * F x)) •
          (inner ℝ u (mgradient I phi x - (c * phi x) • mgradient I F x) • v -
            inner ℝ v (mgradient I phi x - (c * phi x) • mgradient I F x) • u)
      rw [hcurv, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      have hid (t : ℝ) : (1 / (Module.finrank ℝ E : ℝ)) *
          (-(Module.finrank ℝ E : ℝ) * c * Real.exp (-c * F x) * t) =
          -c * Real.exp (-c * F x) * t := by
        field_simp [hN']
      rw [hid, hid]

/-- **Key Kähler gradient identity (Eq. (1.11), `main.tex:394-396`)**: on a `2m`-dimensional
(`m > 1`) Kähler manifold satisfying `∇∇F = φ g + c ∇F ⊗ ∇F`, we have `∇φ = c φ ∇F` everywhere on
`M`. -/
theorem kahler_mgradient_phi_eq {m : ℕ} (hm : 1 < m) (hdim : Module.finrank ℝ E = 2 * m)
    {J : SmoothAlmostComplexStructure I M} (hJ : J.IsKahlerStructure)
    {c : ℝ} {F phi : M → ℝ} (h : IsNormalizedGradientEinsteinTypeAlphaZero I c F phi)
    (x : M) :
    mgradient I phi x = (c * phi x) • mgradient I F x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  let Z : TangentSpace I x := mgradient I phi x - (c * phi x) • mgradient I F x
  have hJsub (a b : TangentSpace I x) : J x (a - b) = J x a - J x b :=
    (J.toEndomorphism x).map_sub a b
  have hJsmul (r : ℝ) (a : TangentSpace I x) : J x (r • a) = r • J x a :=
    (J.toEndomorphism x).map_smul r a
  have hric_J (y : TangentSpace I x) :
      cov.ricciTensor x y (J x (mgradient I F x)) = -inner ℝ y (J x Z) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [cov.ricciTensor_eq_sum_inner x b y (J x (mgradient I F x))]
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (b i) (cov.curvatureTensor x (b i) y (J x (mgradient I F x))) =
          inner ℝ (b i) Z * inner ℝ (b i) (J x y) -
            inner ℝ y Z * inner ℝ (b i) (J x (b i)) := by
      rw [hJ.curvatureTensor_apply_right x (b i) y (mgradient I F x),
        curvatureTensor_mgradient_of_normalized I h x (b i) y,
        hJsub, hJsmul, hJsmul, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right]
    simp_rw [hterm]
    have hsum1 : ∑ i, inner ℝ (b i) Z * inner ℝ (b i) (J x y) = inner ℝ Z (J x y) := by
      have hterm1 (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
          inner ℝ (b i) Z * inner ℝ (b i) (J x y) =
            inner ℝ Z (b i) * inner ℝ (b i) (J x y) := by
        rw [real_inner_comm (b i) Z]
      simp_rw [hterm1, b.sum_inner_mul_inner Z (J x y)]
    have hsum2 : ∑ i, inner ℝ y Z * inner ℝ (b i) (J x (b i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : inner ℝ (J x (b i)) (b i) = 0 :=
        hJ.isRiemannianHermitian.inner_apply_self x (b i)
      rw [real_inner_comm (J x (b i)) (b i), h0, mul_zero]
    rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_zero,
      hJ.isRiemannianHermitian.inner_apply_right x Z y, real_inner_comm (J x Z) y]
  have hric_u (u : TangentSpace I x) :
      cov.ricciTensor x u (mgradient I F x) = -inner ℝ u Z := by
    have h1 := hric_J (J x u)
    rw [hJ.ricciTensor_apply_apply x u (mgradient I F x),
      hJ.isRiemannianHermitian.inner_apply x u Z] at h1
    exact h1
  have hZ_zero : Z = 0 := by
    apply ext_inner_left ℝ
    intro u
    have hk1 := key_eq_one I h x u
    rw [hdim, Nat.cast_mul, Nat.cast_ofNat, ← inner_mgradient, ← inner_mgradient,
      hric_u u] at hk1
    rw [real_inner_comm u (mgradient I phi x), real_inner_comm u (mgradient I F x)] at hk1
    dsimp only [Z] at hk1 ⊢
    rw [inner_sub_right, real_inner_smul_right] at hk1
    rw [inner_sub_right, real_inner_smul_right, inner_zero_right]
    have hm_ne : (m : ℝ) - 1 ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hfac : 2 * ((m : ℝ) - 1) *
        (inner ℝ u (mgradient I phi x) - c * phi x * inner ℝ u (mgradient I F x)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exfalso
      exact mul_ne_zero two_ne_zero hm_ne h0
    · exact h0
  exact sub_eq_zero.mp hZ_zero

end KeyLemma

end Papers.arxiv_2503_19596

end
