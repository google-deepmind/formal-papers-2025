module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17138.AnalyticEuclidean

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic 1PI Effective Action `Γ'_B` and Legendre Duality (Appendix A)
Main declarations: `gamma'BAnal`, `gamma'B_anal_eq_at_critical`,
`gamma'B_anal_contDiffAt_and_ward`, `ward_identity_gamma'B_anal_fderiv`,
`ward_identity_gamma'B_anal_iff_W'B_anal`, `master_equation_from_gamma'B`,
under standard Lean axioms.
Source: Appendix A of `arXiv:2501.17138v3` (Eqs. (25)–(27), (10)).
-/

public section
namespace Papers.arxiv_2501_17138
open MeasureTheory Real Set Filter
open scoped ContDiff BigOperators Topology

section EffectiveActionGamma
variable {V : Type*} (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)

/-- Analytic 1PI effective action `Γ'_B[φ, B, ρ, α]` via the Legendre transform (Eq. (26)):
`Γ'_B[φ, B, ρ, α] = sup_{(J_φ, J_B) ∈ D} (W'_B[J_φ, J_B, ρ, α] - ∑_x (J_φ φ + J_B B))`. -/
noncomputable def gamma'BAnal [Fintype V] (δ η : ℝ) (φ B ρ : V → ℝ) (α : ℝ) : ℝ :=
  sSup {y | ∃ Jφ JB : V → ℝ, (Jφ, JB, ρ, α) ∈ extMomentDomain V δ η ∧
    y = W'BAnal S O Jφ JB ρ α - (∑ x, Jφ x * φ x + ∑ x, JB x * B x)}
theorem gamma'B_anal_def [Fintype V] (δ η : ℝ) : gamma'BAnal S O δ η = fun φ B ρ α ↦
    sSup {y | ∃ Jφ JB : V → ℝ, (Jφ, JB, ρ, α) ∈ extMomentDomain V δ η ∧
      y = W'BAnal S O Jφ JB ρ α - (∑ x, Jφ x * φ x + ∑ x, JB x * B x)} := by rfl

private theorem contDiffOn_fderiv_apply' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ ∞ H U) (v : E) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ H p v) U :=
  (hH.fderiv_of_isOpen hU (by simp)).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)

private lemma fderiv_pi_expand [Fintype V] [DecidableEq V] (F : (V → ℝ) → ℝ) (z u : V → ℝ) :
    fderiv ℝ F z u = ∑ x, u x * fderiv ℝ F z (Pi.single x 1) := by
  have hu : u = ∑ x : V, u x • Pi.single x (1 : ℝ) := funext fun y ↦ by
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [hu]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma fderiv_quad_expand [Fintype V] [DecidableEq V]
    {F : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ → ℝ} {q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ}
    (hF : DifferentiableAt ℝ F q) (d : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ) :
    fderiv ℝ F q d =
      (∑ x, d.1 x * fderiv ℝ (fun Jφ ↦ F (Jφ, q.2.1, q.2.2.1, q.2.2.2)) q.1 (Pi.single x 1)) +
      (∑ x, d.2.1 x * fderiv ℝ (fun JB ↦ F (q.1, JB, q.2.2.1, q.2.2.2)) q.2.1 (Pi.single x 1)) +
      fderiv ℝ (fun ρ ↦ F (q.1, q.2.1, ρ, q.2.2.2)) q.2.2.1 d.2.2.1 +
      fderiv ℝ (fun α ↦ F (q.1, q.2.1, q.2.2.1, α)) q.2.2.2 d.2.2.2 := by
  have hd : d = (d.1, (0, (0, 0))) + (0, (d.2.1, (0, 0))) +
      (0, (0, (d.2.2.1, 0))) + (0, (0, (0, d.2.2.2))) := by
    ext <;> simp
  have hz3 : (0 : (V → ℝ) × (V → ℝ) × ℝ) = (0, 0, 0) := rfl
  have hz2 : (0 : (V → ℝ) × ℝ) = (0, 0) := rfl
  have h1_map : HasFDerivAt (fun x : V → ℝ ↦ (x, (q.2.1, (q.2.2.1, q.2.2.2))))
      ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (q.2.1, (q.2.2.1, q.2.2.2)) q.1)
  have h1 : fderiv ℝ F q (d.1, (0, (0, 0))) =
      fderiv ℝ (fun Jφ ↦ F (Jφ, q.2.1, q.2.2.1, q.2.2.2)) q.1 d.1 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hz3] using
      congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L d.1) (hF.hasFDerivAt.comp q.1 h1_map).fderiv.symm
  have h2_map : HasFDerivAt (fun x : V → ℝ ↦ (q.1, (x, (q.2.2.1, q.2.2.2))))
      (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0)) q.2.1 :=
    (hasFDerivAt_const q.1 q.2.1).prodMk
      ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const (q.2.2.1, q.2.2.2) q.2.1))
  have h2 : fderiv ℝ F q (0, (d.2.1, (0, 0))) =
      fderiv ℝ (fun JB ↦ F (q.1, JB, q.2.2.1, q.2.2.2)) q.2.1 d.2.1 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hz2] using
      congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L d.2.1) (hF.hasFDerivAt.comp q.2.1 h2_map).fderiv.symm
  have h3_map : HasFDerivAt (fun x : V → ℝ ↦ (q.1, (q.2.1, (x, q.2.2.2))))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
        ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0))) q.2.2.1 :=
    (hasFDerivAt_const q.1 q.2.2.1).prodMk ((hasFDerivAt_const q.2.1 q.2.2.1).prodMk
      ((hasFDerivAt_id q.2.2.1).prodMk (hasFDerivAt_const q.2.2.2 q.2.2.1)))
  have h3 : fderiv ℝ F q (0, (0, (d.2.2.1, 0))) =
      fderiv ℝ (fun ρ ↦ F (q.1, q.2.1, ρ, q.2.2.2)) q.2.2.1 d.2.2.1 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using
      congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L d.2.2.1)
        (hF.hasFDerivAt.comp q.2.2.1 h3_map).fderiv.symm
  have h4_map : HasFDerivAt (fun x : ℝ ↦ (q.1, (q.2.1, (q.2.2.1, x))))
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)))) q.2.2.2 :=
    (hasFDerivAt_const q.1 q.2.2.2).prodMk ((hasFDerivAt_const q.2.1 q.2.2.2).prodMk
      ((hasFDerivAt_const q.2.2.1 q.2.2.2).prodMk (hasFDerivAt_id q.2.2.2)))
  have h4 : fderiv ℝ F q (0, (0, (0, d.2.2.2))) =
      fderiv ℝ (fun α ↦ F (q.1, q.2.1, q.2.2.1, α)) q.2.2.2 d.2.2.2 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] using
      congrArg (fun (L : ℝ →L[ℝ] ℝ) ↦ L d.2.2.2)
        (hF.hasFDerivAt.comp q.2.2.2 h4_map).fderiv.symm
  conv_lhs => rw [hd]
  rw [map_add, map_add, map_add, h1, h2, h3, h4, fderiv_pi_expand _ q.1 d.1,
    fderiv_pi_expand _ q.2.1 d.2.1]

private lemma extMomentDomain_slice_convex {δ η : ℝ} {Jφ₀ JB₀ Jφ₁ JB₁ ρ : V → ℝ} {α : ℝ}
    (h0 : (Jφ₀, JB₀, ρ, α) ∈ extMomentDomain V δ η)
    (h1 : (Jφ₁, JB₁, ρ, α) ∈ extMomentDomain V δ η) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Jφ₀ + t • (Jφ₁ - Jφ₀), JB₀ + t • (JB₁ - JB₀), ρ, α) ∈ extMomentDomain V δ η := by
  have hm0 := mem_extMomentDomain.mp h0; have hm1 := mem_extMomentDomain.mp h1
  have hseg (a b : ℝ) (ha : |a| < η) (hb : |b| < η) : |a + t * (b - a)| < η := by
    have heq : a + t * (b - a) = (1 - t) * a + t * b := by ring
    rw [heq]
    have htri : |(1 - t) * a + t * b| ≤ (1 - t) * |a| + t * |b| :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0])
    have hlt : (1 - t) * |a| + t * |b| < η := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa using ha
      · nlinarith
    exact htri.trans_lt hlt
  refine mem_extMomentDomain.mpr ⟨fun x ↦ hseg _ _ (hm0.1 x) (hm1.1 x), fun x ↦ ?_, hm0.2.2⟩
  simpa [show ρ x + α * (JB₀ x + t * (JB₁ x - JB₀ x)) = (ρ x + α * JB₀ x) +
    t * ((ρ x + α * JB₁ x) - (ρ x + α * JB₀ x)) by ring] using hseg _ _ (hm0.2.1 x) (hm1.2.1 x)

section GammaAnal
variable [Fintype V]
  (hS : Measurable S) (hO : ∀ x, Measurable (fun φ ↦ O φ x)) {δ η : ℝ} (hδ : 0 < δ)
  (hη : 0 < η) (hint : ∀ k : ℕ, Integrable (fun φ : V → ℝ ↦
    (1 + ∑ x, (|φ x| + |O φ x|)) ^ k *
      exp (-S φ + (δ ^ 2 / 2) * ∑ x, O φ x ^ 2 + η * ∑ x, (|φ x| + |O φ x|))))
include hS hO hδ hη hint

private lemma line_slice_second_deriv_neg_W'B_anal {Jφ₀ JB₀ ρ₀ u v : V → ℝ} {α₀ : ℝ}
    {I : Set ℝ} (hI : IsOpen I)
    (hsub : ∀ t ∈ I, (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀) ∈ extMomentDomain V δ η)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    let h : ℝ → ℝ := fun t ↦ -W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀
    DifferentiableAt ℝ h t₀ ∧ DifferentiableAt ℝ (deriv h) t₀ ∧
      ((u, v) ≠ (0, 0) → 0 < deriv (deriv h) t₀) := by
  classical
  let L_fn : (V → ℝ) → ℝ := fun φ ↦ ∑ x, u x * φ x + α₀ * ∑ x, v x * O φ x
  let M : (V → ℝ) → ℝ := fun φ ↦ ∑ x, (|φ x| + |O φ x|)
  let E_dom : (V → ℝ) → ℝ := fun φ ↦
    exp (-S φ + (δ ^ 2 / 2) * ∑ x, O φ x ^ 2 + η * M φ)
  let w : ℝ → (V → ℝ) → ℝ := fun t φ ↦
    exp (-(modifiedAction S O α₀ φ + ∑ x, (Jφ₀ x + t * u x) * φ x +
      ∑ x, (ρ₀ x + α₀ * (JB₀ x + t * v x)) * O φ x))
  have hw_eq (t φ) : w t φ = exp (-(modifiedAction S O α₀ φ + ∑ x, Jφ₀ x * φ x +
      ∑ x, (ρ₀ x + α₀ * JB₀ x) * O φ x) - t * L_fn φ) := by
    have h1 (x) : (Jφ₀ x + t * u x) * φ x = Jφ₀ x * φ x + t * (u x * φ x) := by ring
    have h2 (x) : (ρ₀ x + α₀ * (JB₀ x + t * v x)) * O φ x =
        (ρ₀ x + α₀ * JB₀ x) * O φ x + t * (α₀ * (v x * O φ x)) := by ring
    simp only [w, L_fn, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; ring
  have hw_unnorm (t : ℝ) :
      unnormZMod S O (Jφ₀ + t • u) (ρ₀ + α₀ • (JB₀ + t • v)) α₀ = ∫ φ, w t φ := by
    simp only [unnormZMod_apply, w, modifiedAction_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hM_meas : Measurable M := Finset.measurable_sum _ fun x _ ↦
    Measurable.add (f := fun φ : V → ℝ ↦ |φ x|) (g := fun φ : V → ℝ ↦ |O φ x|)
      (continuous_abs.measurable.comp (measurable_pi_apply x))
      (continuous_abs.measurable.comp (hO x))
  have hL_meas : Measurable L_fn := (Finset.measurable_sum _ fun x _ ↦
    (measurable_pi_apply x).const_mul _).add ((Finset.measurable_sum _ fun x _ ↦
    (hO x).const_mul _).const_mul _)
  have hw_meas (t : ℝ) : Measurable (w t) := by
    refine Measurable.exp (Measurable.neg ?_)
    have hma : Measurable (modifiedAction S O α₀) := by
      simp_rw [modifiedAction_def]
      exact hS.sub ((Finset.measurable_sum _ fun x _ ↦ (hO x).pow_const 2).const_mul _)
    exact (hma.add (Finset.measurable_sum _ fun x _ ↦ (measurable_pi_apply x).const_mul _)).add
      (Finset.measurable_sum _ fun x _ ↦ (hO x).const_mul _)
  let K : ℝ := (∑ x, |u x|) + |α₀| * ∑ x, |v x|
  have hK : 0 ≤ K := by positivity
  have hL_bd (φ : V → ℝ) : |L_fn φ| ≤ K * (1 + M φ) := by
    have hsum_le (a b : V → ℝ) : |∑ x, a x * b x| ≤ (∑ x, |a x|) * (∑ x, |b x|) := by
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x _ ↦ by
        rw [abs_mul, Finset.mul_sum]
        exact Finset.single_le_sum (f := fun y ↦ |a x| * |b y|) (fun y _ ↦ by positivity)
          (Finset.mem_univ x)
    have h1 : ∑ x, |φ x| ≤ M φ := Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (abs_nonneg _)
    have h2 : ∑ x, |O φ x| ≤ M φ := Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left (abs_nonneg _)
    have hM : 0 ≤ M φ := by positivity
    calc |L_fn φ| ≤ |∑ x, u x * φ x| + |α₀ * ∑ x, v x * O φ x| := abs_add_le _ _
      _ ≤ (∑ x, |u x|) * ∑ x, |φ x| + |α₀| * ((∑ x, |v x|) * ∑ x, |O φ x|) := by
        rw [abs_mul]; exact add_le_add (hsum_le _ _) (mul_le_mul_of_nonneg_left (hsum_le _ _)
          (abs_nonneg _))
      _ ≤ (∑ x, |u x|) * M φ + |α₀| * ((∑ x, |v x|) * M φ) := add_le_add
        (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _))
      _ = K * M φ := by dsimp [K]; ring
      _ ≤ K * (1 + M φ) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK
  have hw_bd {t : ℝ} (ht : t ∈ I) (φ : V → ℝ) : w t φ ≤ E_dom φ := by
    have hm := mem_extMomentDomain.mp (hsub t ht)
    have hma : -(modifiedAction S O α₀ φ) = -S φ + (α₀ ^ 2 / 2) * ∑ x, O φ x ^ 2 := by
      simp [modifiedAction_apply]; ring
    have ha2 : α₀ ^ 2 / 2 ≤ δ ^ 2 / 2 := by
      nlinarith [sq_abs α₀, abs_lt.mp hm.2.2]
    have h1 : -(∑ x, (Jφ₀ x + t * u x) * φ x) ≤ η * ∑ x, |φ x| := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦
        ((neg_le_abs _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right
          (hm.1 x).le (abs_nonneg _))
    have h2 : -(∑ x, (ρ₀ x + α₀ * (JB₀ x + t * v x)) * O φ x) ≤ η * ∑ x, |O φ x| := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦
        ((neg_le_abs _).trans_eq (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right
          (hm.2.1 x).le (abs_nonneg _))
    have hsO : 0 ≤ ∑ x, O φ x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM_eq : η * M φ = η * ∑ x, |φ x| + η * ∑ x, |O φ x| := by
      simp only [M, Finset.sum_add_distrib, mul_add]
    dsimp only [w, E_dom]
    exact exp_le_exp.mpr (by linarith [hma, mul_le_mul_of_nonneg_right ha2 hsO, h1, h2, hM_eq])
  have hd1 (t φ) : HasDerivAt (w · φ) (-(L_fn φ) * w t φ) t := by
    simp_rw [hw_eq]
    have hlin : HasDerivAt (fun s ↦ -(modifiedAction S O α₀ φ + ∑ x, Jφ₀ x * φ x +
        ∑ x, (ρ₀ x + α₀ * JB₀ x) * O φ x) - s * L_fn φ) (-(L_fn φ)) t := by
      simpa using ((hasDerivAt_id t).mul_const (L_fn φ)).const_sub _
    simpa [mul_comm] using hlin.exp
  have hd2 (t φ) : HasDerivAt (fun s ↦ -(L_fn φ) * w s φ) (L_fn φ ^ 2 * w t φ) t := by
    simpa [sq, neg_mul, mul_neg, neg_neg, mul_assoc] using (hd1 t φ).const_mul (-(L_fn φ))
  have hint_w (t : ℝ) (ht : t ∈ I) : Integrable (w t) := by
    have hm := mem_extMomentDomain.mp (hsub t ht)
    dsimp only at hm
    have h_int :=
      integrable_zModKernel S O hS hO hδ hint (mem_expMomentDomain.mpr ⟨hm.1, hm.2.1, hm.2.2⟩)
    refine h_int.congr (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp only [w, modifiedAction_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb1 (s : ℝ) (hs : s ∈ I) (φ : V → ℝ) :
      ‖-(L_fn φ) * w s φ‖ ≤ K * ((1 + M φ) ^ 1 * E_dom φ) := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs, norm_of_nonneg (exp_pos _).le, pow_one, ← mul_assoc]
    exact mul_le_mul (hL_bd φ) (hw_bd hs φ) (exp_pos _).le (by positivity)
  have hb2 (s : ℝ) (hs : s ∈ I) (φ : V → ℝ) :
      ‖L_fn φ ^ 2 * w s φ‖ ≤ K ^ 2 * ((1 + M φ) ^ 2 * E_dom φ) := by
    rw [norm_mul, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (exp_pos _).le, ← mul_assoc]
    have hsq : L_fn φ ^ 2 ≤ K ^ 2 * (1 + M φ) ^ 2 := by
      rw [← sq_abs (L_fn φ), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hL_bd φ) 2
    exact mul_le_mul hsq (hw_bd hs φ) (exp_pos _).le (by positivity)
  have hg_diff (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s ↦ ∫ φ, w s φ) (∫ φ, -(L_fn φ) * w t φ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI.mem_nhds ht)
      (Filter.Eventually.of_forall fun s ↦ (hw_meas s).aestronglyMeasurable) (hint_w t ht)
      ((hL_meas.neg.mul (hw_meas t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ s hs ↦ hb1 s hs φ)
      ((hint 1).const_mul K) (Filter.Eventually.of_forall fun φ s _ ↦ hd1 s φ)).2
  have hg'_diff : HasDerivAt (fun s ↦ ∫ φ, -(L_fn φ) * w s φ) (∫ φ, L_fn φ ^ 2 * w t₀ φ) t₀ := by
    have hint1 : Integrable (fun φ ↦ -(L_fn φ) * w t₀ φ) :=
      ((hint 1).const_mul K).mono' (hL_meas.neg.mul (hw_meas t₀)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun φ ↦ hb1 t₀ ht₀ φ)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI.mem_nhds ht₀)
      (Filter.Eventually.of_forall fun s ↦ (hL_meas.neg.mul (hw_meas s)).aestronglyMeasurable)
      hint1 (((hL_meas.pow_const 2).mul (hw_meas t₀)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun φ s hs ↦ hb2 s hs φ)
      ((hint 2).const_mul (K ^ 2)) (Filter.Eventually.of_forall fun φ s _ ↦ hd2 s φ)).2
  have hg_pos (t : ℝ) (ht : t ∈ I) : 0 < ∫ φ, w t φ := by
    have hm := mem_extMomentDomain.mp (hsub t ht)
    dsimp only at hm
    rw [← hw_unnorm t]
    exact unnormZMod_pos S O hS hO hδ hint (mem_expMomentDomain.mpr ⟨hm.1, hm.2.1, hm.2.2⟩)
  have hden_pos : 0 < partitionMod S O α₀ :=
    partitionMod_pos S O hS hO hδ hη hint (mem_extMomentDomain.mp (hsub t₀ ht₀)).2.2
  have hh_eq_on : ∀ t ∈ I, -W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀ =
      (1 / 2 : ℝ) * ∑ x, (JB₀ x + t * v x) ^ 2 +
        log (∫ φ, w t φ) - log (partitionMod S O α₀) := by
    intro t ht
    have hm := mem_extMomentDomain.mp (hsub t ht)
    dsimp only at hm
    have hm_rho : ∀ x, |(ρ₀ + α₀ • (JB₀ + t • v)) x| < η := fun x ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hm.2.1 x
    have hnum := unnormZMod_pos S O hS hO hδ hint (mem_expMomentDomain.mpr ⟨hm.1, hm_rho, hm.2.2⟩)
    rw [W'B_anal_eq S O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀ hnum hden_pos,
      WMod_anal_apply, ZMod_anal_apply, log_div hnum.ne' hden_pos.ne', hw_unnorm t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hh_ev : (fun t ↦ -W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀) =ᶠ[𝓝 t₀]
      fun t ↦ (1 / 2 : ℝ) * ∑ x, (JB₀ x + t * v x) ^ 2 +
        log (∫ φ, w t φ) - log (partitionMod S O α₀) :=
    Filter.eventuallyEq_of_mem (hI.mem_nhds ht₀) hh_eq_on
  have hquad_d (t : ℝ) : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ x, (JB₀ x + s * v x) ^ 2)
      (∑ x, v x * (JB₀ x + t * v x)) t := by
    have hterm (x : V) : HasDerivAt (fun s ↦ (JB₀ x + s * v x) ^ 2)
        (2 * (JB₀ x + t * v x) * v x) t := by
      have hp := (((hasDerivAt_id t).mul_const (v x)).const_add (JB₀ x)).fun_pow 2
      simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul] using hp
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm x).const_mul (1 / 2 : ℝ)
    convert hsum using 2
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hh_deriv_on (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∑ x, (JB₀ x + s * v x) ^ 2 +
        log (∫ φ, w s φ) - log (partitionMod S O α₀))
        (∑ x, v x * (JB₀ x + t * v x) + (∫ φ, -(L_fn φ) * w t φ) / ∫ φ, w t φ) t :=
    ((hquad_d t).add ((hg_diff t ht).log (hg_pos t ht).ne')).sub_const _
  have hderiv_ev : deriv (fun s ↦ -W'BAnal S O (Jφ₀ + s • u) (JB₀ + s • v) ρ₀ α₀) =ᶠ[𝓝 t₀]
      fun s ↦ ∑ x, v x * (JB₀ x + s * v x) + (∫ φ, -(L_fn φ) * w s φ) / ∫ φ, w s φ := by
    refine Filter.eventuallyEq_of_mem (hI.mem_nhds ht₀) fun t ht ↦ ?_
    exact (Filter.eventuallyEq_of_mem (hI.mem_nhds ht) hh_eq_on).deriv_eq ▸ (hh_deriv_on t ht).deriv
  have hlin_v : HasDerivAt (fun s ↦ ∑ x, v x * (JB₀ x + s * v x)) (∑ x, v x ^ 2) t₀ := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
      ((((hasDerivAt_id t₀).mul_const (v x)).const_add (JB₀ x)).const_mul (v x))
    simpa only [id_eq, one_mul, mul_zero, add_zero, sq] using hs
  have hquot : HasDerivAt (fun s ↦ (∫ φ, -(L_fn φ) * w s φ) / ∫ φ, w s φ)
      (((∫ φ, L_fn φ ^ 2 * w t₀ φ) * (∫ φ, w t₀ φ) -
        (∫ φ, -(L_fn φ) * w t₀ φ) ^ 2) / (∫ φ, w t₀ φ) ^ 2) t₀ := by
    have hq := hg'_diff.fun_div (hg_diff t₀ ht₀) (hg_pos t₀ ht₀).ne'
    rw [← sq] at hq
    exact hq
  have h2_diff := (hlin_v.add hquot).congr_of_eventuallyEq hderiv_ev
  refine ⟨((hh_deriv_on t₀ ht₀).congr_of_eventuallyEq hh_ev).differentiableAt,
    h2_diff.differentiableAt, fun huv ↦ ?_⟩
  rw [h2_diff.deriv]
  let g0 := ∫ φ, w t₀ φ
  let g1 := ∫ φ, L_fn φ * w t₀ φ
  let g2 := ∫ φ, L_fn φ ^ 2 * w t₀ φ
  let m : ℝ := g1 / g0
  have hg0_pos : 0 < g0 := hg_pos t₀ ht₀
  have hmg1 : -g1 = ∫ φ, -(L_fn φ) * w t₀ φ := by
    rw [← integral_neg]; congr 1; ext φ; ring
  have hint1 : Integrable (fun φ ↦ L_fn φ * w t₀ φ) :=
    ((hint 1).const_mul K).mono' (hL_meas.mul (hw_meas t₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ ↦ by
        have h := hb1 t₀ ht₀ φ
        dsimp only [M, E_dom] at h
        simpa only [norm_neg, neg_mul] using h)
  have hint2 : Integrable (fun φ ↦ L_fn φ ^ 2 * w t₀ φ) :=
    ((hint 2).const_mul (K ^ 2)).mono'
      ((hL_meas.pow_const 2).mul (hw_meas t₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ ↦ hb2 t₀ ht₀ φ)
  have hint_var : Integrable (fun φ ↦ (L_fn φ - m) ^ 2 * w t₀ φ) := by
    have hexp (φ) : (L_fn φ - m) ^ 2 * w t₀ φ =
        L_fn φ ^ 2 * w t₀ φ - 2 * m * (L_fn φ * w t₀ φ) + m ^ 2 * w t₀ φ := by ring
    simp_rw [hexp]
    exact (hint2.sub (hint1.const_mul (2 * m))).add ((hint_w t₀ ht₀).const_mul (m ^ 2))
  have hvar_eq : ((∫ φ, L_fn φ ^ 2 * w t₀ φ) * (∫ φ, w t₀ φ) -
      (∫ φ, -(L_fn φ) * w t₀ φ) ^ 2) / (∫ φ, w t₀ φ) ^ 2 =
      (∫ φ, (L_fn φ - m) ^ 2 * w t₀ φ) / g0 := by
    have hexp (φ) : (L_fn φ - m) ^ 2 * w t₀ φ =
        L_fn φ ^ 2 * w t₀ φ - 2 * m * (L_fn φ * w t₀ φ) + m ^ 2 * w t₀ φ := by ring
    simp_rw [hexp]
    rw [integral_add (f := fun φ ↦ L_fn φ ^ 2 * w t₀ φ - 2 * m * (L_fn φ * w t₀ φ))
        (g := fun φ ↦ m ^ 2 * w t₀ φ) (hint2.sub (hint1.const_mul (2 * m)))
        ((hint_w t₀ ht₀).const_mul (m ^ 2)),
      integral_sub (f := fun φ ↦ L_fn φ ^ 2 * w t₀ φ) (g := fun φ ↦ 2 * m * (L_fn φ * w t₀ φ))
        hint2 (hint1.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, ← hmg1]
    have hg0_ne : (∫ φ, w t₀ φ) ≠ 0 := hg0_pos.ne'
    dsimp only [g0, g1, g2, m]
    field_simp [hg0_ne]; ring
  rw [hvar_eq]
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := fun h ↦ huv (Prod.ext h rfl)
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
    simp only [Pi.zero_apply] at hx₀
    have hL_cont : Continuous L_fn := by
      simp only [L_fn, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      fun_prop
    let φ₀ : V → ℝ := ((m + 1) / u x₀) • Pi.single x₀ 1
    have hφ₀ : L_fn φ₀ ≠ m := by
      simp only [L_fn, φ₀, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, add_zero,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [mul_div_cancel₀ _ hx₀]; linarith
    have hU_open : IsOpen {φ : V → ℝ | L_fn φ ≠ m} := isOpen_ne.preimage hL_cont
    have hU_pos : 0 < volume {φ : V → ℝ | L_fn φ ≠ m} := hU_open.measure_pos volume ⟨φ₀, hφ₀⟩
    have hsupp : {φ : V → ℝ | L_fn φ ≠ m} ⊆
        Function.support (fun φ ↦ (L_fn φ - m) ^ 2 * w t₀ φ) := fun φ hφ ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, pow_eq_zero_iff', sub_eq_zero, not_or]
      exact ⟨fun h ↦ hφ h.1, (exp_pos _).ne'⟩
    have hint_pos : 0 < ∫ φ, (L_fn φ - m) ^ 2 * w t₀ φ := by
      rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_var]
      exact hU_pos.trans_le (measure_mono hsupp)
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, zero_add]
    exact div_pos hint_pos hg0_pos
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
    have hsum_pos : 0 < ∑ x, v x ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
    have hvar_nn : 0 ≤ (∫ φ, (L_fn φ - m) ^ 2 * w t₀ φ) / g0 :=
      div_nonneg (integral_nonneg fun _ ↦ by positivity) hg0_pos.le
    linarith

/-- **Analytic Legendre Transform (Eq. (26))**: at any critical point `(Jφ₀, JB₀)` where
`∇_{Jφ} W'_B = φ` and `∇_{JB} W'_B = B`, the supremum `gamma'BAnal` is attained uniquely at
`(Jφ₀, JB₀)`. -/
theorem gamma'B_anal_eq_at_critical [DecidableEq V] {Jφ₀ JB₀ φ B ρ : V → ℝ} {α : ℝ}
    (hmem : (Jφ₀, JB₀, ρ, α) ∈ extMomentDomain V δ η)
    (hφ : ∀ x, fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ JB₀ ρ α) Jφ₀ (Pi.single x 1) = φ x)
    (hB : ∀ x, fderiv ℝ (fun JB ↦ W'BAnal S O Jφ₀ JB ρ α) JB₀ (Pi.single x 1) = B x) :
    gamma'BAnal S O δ η φ B ρ α =
      W'BAnal S O Jφ₀ JB₀ ρ α - (∑ x, Jφ₀ x * φ x + ∑ x, JB₀ x * B x) := by
  have hub : ∀ y ∈ {y | ∃ Jφ JB : V → ℝ, (Jφ, JB, ρ, α) ∈ extMomentDomain V δ η ∧
      y = W'BAnal S O Jφ JB ρ α - (∑ x, Jφ x * φ x + ∑ x, JB x * B x)},
      y ≤ W'BAnal S O Jφ₀ JB₀ ρ α - (∑ x, Jφ₀ x * φ x + ∑ x, JB₀ x * B x) := by
    rintro y ⟨Jφ₁, JB₁, hmem1, rfl⟩
    by_cases heq : (Jφ₁, JB₁) = (Jφ₀, JB₀)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact le_rfl
    · let u := Jφ₁ - Jφ₀; let v := JB₁ - JB₀
      have huv : (u, v) ≠ (0, 0) := fun h ↦ heq <| by
        ext x <;> simp only [Prod.ext_iff, funext_iff, sub_eq_zero, u, v] at h <;>
          [exact h.1 x; exact h.2 x]
      let I : Set ℝ := {t | (Jφ₀ + t • u, JB₀ + t • v, ρ, α) ∈ extMomentDomain V δ η}
      have hI : IsOpen I := (isOpen_extMomentDomain δ η).preimage (by fun_prop)
      have hIcc : Set.Icc (0 : ℝ) 1 ⊆ I := fun t ht ↦
        extMomentDomain_slice_convex hmem hmem1 ht.1 ht.2
      let f : ℝ → ℝ := fun t ↦ -W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ α +
        (∑ x, (Jφ₀ x + t * u x) * φ x + ∑ x, (JB₀ x + t * v x) * B x)
      have hlin_f (t : ℝ) : HasDerivAt
          (fun s ↦ ∑ x, (Jφ₀ x + s * u x) * φ x + ∑ x, (JB₀ x + s * v x) * B x)
          (∑ x, u x * φ x + ∑ x, v x * B x) t := by
        have ha (a b c : V → ℝ) : HasDerivAt (fun s ↦ ∑ x, (a x + s * b x) * c x)
            (∑ x, b x * c x) t := by
          have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
            ((((hasDerivAt_id t).mul_const (b x)).const_add (a x)).mul_const (c x))
          simpa only [id_eq, one_mul] using hs
        exact (ha Jφ₀ u φ).add (ha JB₀ v B)
      have hf_diff : ∀ t ∈ I, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
          0 < deriv (deriv f) t := fun t ht ↦ by
        have hs := line_slice_second_deriv_neg_W'B_anal S O hS hO hδ hη hint hI
          (fun _ hs ↦ hs) ht
        have hdf_ev : deriv f =ᶠ[𝓝 t] fun s ↦
            deriv (fun r ↦ -W'BAnal S O (Jφ₀ + r • u) (JB₀ + r • v) ρ α) s +
              (∑ x, u x * φ x + ∑ x, v x * B x) := by
          filter_upwards [hI.mem_nhds ht] with s hs
          have hss := line_slice_second_deriv_neg_W'B_anal S O hS hO hδ hη hint hI
            (fun _ hr ↦ hr) hs
          exact (hss.1.hasDerivAt.add (hlin_f s)).deriv
        have hdd := (hs.2.1.hasDerivAt.add_const
          (∑ x, u x * φ x + ∑ x, v x * B x)).congr_of_eventuallyEq hdf_ev
        refine ⟨(hs.1.hasDerivAt.add (hlin_f t)).differentiableAt, hdd.differentiableAt, ?_⟩
        rw [hdd.deriv]; exact hs.2.2 huv
      have hdf_mono : StrictMonoOn (deriv f) (Set.Icc 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 1)
          (fun t ht ↦ (hf_diff t (hIcc ht)).2.1.continuousAt.continuousWithinAt)
          fun t ht ↦ (hf_diff t (hIcc (interior_subset ht))).2.2
      have hf0_deriv : deriv f 0 = 0 := by
        have hw_cd : DifferentiableAt ℝ
            (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2)
            (Jφ₀, JB₀, ρ, α) :=
          ((contDiffOn_W'B_anal S O hS hO hδ hη hint).contDiffAt
            ((isOpen_extMomentDomain δ η).mem_nhds hmem)).differentiableAt (by simp)
        have hlin : HasDerivAt (fun t : ℝ ↦ (Jφ₀ + t • u, JB₀ + t • v, ρ, α))
            (u, v, 0, 0) (0 : ℝ) := by
          have hp := (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add Jφ₀).prodMk
            ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add JB₀).prodMk
              ((hasDerivAt_const (0 : ℝ) ρ).prodMk (hasDerivAt_const (0 : ℝ) α)))
          simpa only [id_eq, one_smul] using hp
        have hw_cd' : HasFDerivAt
            (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2)
            (fderiv ℝ (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
              W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α))
            (Jφ₀ + (0 : ℝ) • u, JB₀ + (0 : ℝ) • v, ρ, α) := by
          simpa only [zero_smul, add_zero] using hw_cd.hasFDerivAt
        have hγ : HasDerivAt (fun t : ℝ ↦ W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ α)
            (fderiv ℝ (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
              W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α) (u, v, 0, 0)) 0 := by
          simpa only [Function.comp_def] using hw_cd'.comp_hasDerivAt (0 : ℝ) hlin
        have hfderiv_val : fderiv ℝ (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
            W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2) (Jφ₀, JB₀, ρ, α) (u, v, 0, 0) =
            ∑ x, u x * φ x + ∑ x, v x * B x := by
          rw [fderiv_quad_expand hw_cd]; simp only [hφ, hB, add_zero, map_zero]
        have hf_0 : HasDerivAt f 0 0 := by
          have hs := (hγ.neg.add (hlin_f 0))
          rw [hfderiv_val, neg_add_cancel] at hs; exact hs
        exact hf_0.deriv
      have hf_mono : StrictMonoOn f (Set.Icc 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 1)
          (fun t ht ↦ (hf_diff t (hIcc ht)).1.continuousAt.continuousWithinAt) fun t ht ↦ by
            have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
            have ht_gt : (0 : ℝ) < t := by rw [interior_Icc] at ht; exact ht.1
            rw [← hf0_deriv]; exact hdf_mono (Set.left_mem_Icc.mpr zero_le_one) ht0 ht_gt
      have hlt : f 0 < f 1 := hf_mono (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
      simp only [f, zero_smul, add_zero, zero_mul, one_smul, one_mul] at hlt
      dsimp only [u, v] at hlt
      simp only [Pi.sub_apply, add_sub_cancel] at hlt
      linarith
  exact le_antisymm (csSup_le ⟨_, Jφ₀, JB₀, hmem, rfl⟩ hub)
    (le_csSup ⟨_, hub⟩ ⟨Jφ₀, JB₀, hmem, rfl⟩)

/-- Smoothness, dual Legendre derivatives (`∂_φ Γ'_B = -J_φ`, `∂_B Γ'_B = -J_B`,
`∂_ρ Γ'_B = ∂_ρ W'_B`), and **1PI Effective Action Ward Identity (Eq. (25))**:
`∂_{B(x)} Γ'_B = B(x) - α ∂_{ρ(x)} Γ'_B`. -/
theorem gamma'B_anal_contDiffAt_and_ward [DecidableEq V] {Jφ₀ JB₀ ρ₀ : V → ℝ} {α₀ : ℝ}
    (hmem : (Jφ₀, JB₀, ρ₀, α₀) ∈ extMomentDomain V δ η) :
    let φ₀ := fun x ↦ fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ JB₀ ρ₀ α₀) Jφ₀ (Pi.single x 1)
    let B₀ := fun x ↦ fderiv ℝ (fun JB ↦ W'BAnal S O Jφ₀ JB ρ₀ α₀) JB₀ (Pi.single x 1)
    ContDiffAt ℝ ∞
      (fun y : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ gamma'BAnal S O δ η y.1 y.2.1 y.2.2.1 y.2.2.2)
      (φ₀, B₀, ρ₀, α₀) ∧
    (∀ x, fderiv ℝ (fun φ ↦ gamma'BAnal S O δ η φ B₀ ρ₀ α₀) φ₀ (Pi.single x 1) = -Jφ₀ x) ∧
    (∀ x, fderiv ℝ (fun B ↦ gamma'BAnal S O δ η φ₀ B ρ₀ α₀) B₀ (Pi.single x 1) = -JB₀ x) ∧
    (∀ x, fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η φ₀ B₀ ρ α₀) ρ₀ (Pi.single x 1) =
      fderiv ℝ (fun ρ ↦ W'BAnal S O Jφ₀ JB₀ ρ α₀) ρ₀ (Pi.single x 1)) ∧
    (∀ x, fderiv ℝ (fun B ↦ gamma'BAnal S O δ η φ₀ B ρ₀ α₀) B₀ (Pi.single x 1) =
      B₀ x - α₀ * fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η φ₀ B₀ ρ α₀) ρ₀ (Pi.single x 1)) := by
  dsimp only
  let E := (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ
  let W_un : E → ℝ := fun q ↦ W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2
  have hW_cd : ContDiffOn ℝ ∞ W_un (extMomentDomain V δ η) :=
    contDiffOn_W'B_anal S O hS hO hδ hη hint
  let Φ : E → E := fun q ↦
    (fun x ↦ fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ q.2.1 q.2.2.1 q.2.2.2) q.1 (Pi.single x 1),
     fun x ↦ fderiv ℝ (fun JB ↦ W'BAnal S O q.1 JB q.2.2.1 q.2.2.2) q.2.1 (Pi.single x 1),
     q.2.2.1, q.2.2.2)
  have hΦ_eq {q : E} (hq : q ∈ extMomentDomain V δ η) : Φ q =
      (fun x ↦ fderiv ℝ W_un q (Pi.single x 1, 0, 0, 0),
       fun x ↦ fderiv ℝ W_un q (0, Pi.single x 1, 0, 0), q.2.2.1, q.2.2.2) := by
    have hd := (hW_cd.contDiffAt ((isOpen_extMomentDomain δ η).mem_nhds hq)).differentiableAt
      (by simp)
    have h1_map : HasFDerivAt (fun z : V → ℝ ↦ (z, (q.2.1, (q.2.2.1, q.2.2.2))))
        ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const (q.2.1, (q.2.2.1, q.2.2.2)) q.1)
    have h2_map : HasFDerivAt (fun z : V → ℝ ↦ (q.1, (z, (q.2.2.1, q.2.2.2))))
        (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0)) q.2.1 :=
      (hasFDerivAt_const q.1 q.2.1).prodMk
        ((hasFDerivAt_id q.2.1).prodMk (hasFDerivAt_const (q.2.2.1, q.2.2.2) q.2.1))
    have hz3 : (0 : (V → ℝ) × (V → ℝ) × ℝ) = (0, 0, 0) := rfl
    have hz2 : (0 : (V → ℝ) × ℝ) = (0, 0) := rfl
    ext x
    · have h1 := congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L (Pi.single x 1))
        (hd.hasFDerivAt.comp q.1 h1_map).fderiv
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply, hz3] at h1
      exact h1
    · have h2 := congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L (Pi.single x 1))
        (hd.hasFDerivAt.comp q.2.1 h2_map).fderiv
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply, hz2] at h2
      exact h2
    · rfl
    · rfl
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (extMomentDomain V δ η) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : E ↦ fun x ↦ fderiv ℝ W_un q (Pi.single x 1, 0, 0, 0))
        (extMomentDomain V δ η) := contDiffOn_pi.mpr fun x ↦
      contDiffOn_fderiv_apply' (isOpen_extMomentDomain δ η) hW_cd (Pi.single x 1, 0, 0, 0)
    have h2 : ContDiffOn ℝ ∞ (fun q : E ↦ fun x ↦ fderiv ℝ W_un q (0, Pi.single x 1, 0, 0))
        (extMomentDomain V δ η) := contDiffOn_pi.mpr fun x ↦
      contDiffOn_fderiv_apply' (isOpen_extMomentDomain δ η) hW_cd (0, Pi.single x 1, 0, 0)
    exact (h1.prodMk (h2.prodMk (by fun_prop))).congr fun _ hq ↦ hΦ_eq hq
  let q₀ : E := (Jφ₀, JB₀, ρ₀, α₀)
  have hΦ_at : ContDiffAt ℝ ∞ Φ q₀ :=
    hΦ_cd.contDiffAt ((isOpen_extMomentDomain δ η).mem_nhds hmem)
  have hΦ_diff : DifferentiableAt ℝ Φ q₀ := hΦ_at.differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ Φ q₀) := by
    intro d₁ d₂ hd12
    rw [← sub_eq_zero, ← map_sub] at hd12
    suffices h0 : ∀ d : E, fderiv ℝ Φ q₀ d = 0 → d = 0 from sub_eq_zero.mp (h0 _ hd12)
    rintro ⟨u, v, dρ, dα⟩ hd
    have hid : HasFDerivAt (fun q : E ↦ q) (ContinuousLinearMap.id ℝ E) q₀ := hasFDerivAt_id q₀
    have h3 : dρ = 0 := by
      have hL := (hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _
        hΦ_diff.hasFDerivAt))).fderiv
      have hR := (hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _
        hid))).fderiv
      have heq := congrArg (fun (L : E →L[ℝ] (V → ℝ)) ↦ L (u, v, dρ, dα)) (hL.symm.trans hR)
      change (fderiv ℝ Φ q₀ (u, v, dρ, dα)).2.2.1 = dρ at heq
      rw [hd] at heq
      exact heq.symm
    have h4 : dα = 0 := by
      have hL := (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _
        hΦ_diff.hasFDerivAt))).fderiv
      have hR := (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _ (hasFDerivAt_snd.comp _
        hid))).fderiv
      have heq := congrArg (fun (L : E →L[ℝ] ℝ) ↦ L (u, v, dρ, dα)) (hL.symm.trans hR)
      change (fderiv ℝ Φ q₀ (u, v, dρ, dα)).2.2.2 = dα at heq
      rw [hd] at heq
      exact heq.symm
    subst h3 h4
    by_contra huv0
    have huv : (u, v) ≠ (0, 0) := fun h ↦ huv0 <| by
      simp only [Prod.ext_iff] at h
      exact Prod.ext h.1 (Prod.ext h.2 (Prod.ext rfl rfl))
    let I : Set ℝ := {t | (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀) ∈ extMomentDomain V δ η}
    have hI : IsOpen I := (isOpen_extMomentDomain δ η).preimage (by fun_prop)
    have h0I : (0 : ℝ) ∈ I := by
      simpa only [Set.mem_ofPred_eq, zero_smul, add_zero, I] using hmem
    have hs := line_slice_second_deriv_neg_W'B_anal S O hS hO hδ hη hint hI
      (fun _ ht ↦ ht) h0I
    have hderiv_ev : deriv (fun t : ℝ ↦ -W'BAnal S O (Jφ₀ + t • u) (JB₀ + t • v) ρ₀ α₀) =ᶠ[𝓝 0]
        fun t ↦ -(∑ x, u x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).1 x +
          ∑ x, v x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).2.1 x) := by
      filter_upwards [hI.mem_nhds h0I] with t ht
      have hw_t := (hW_cd.contDiffAt ((isOpen_extMomentDomain δ η).mem_nhds ht)).differentiableAt
        (by simp)
      have hlin : HasDerivAt (fun s : ℝ ↦ (Jφ₀ + s • u, JB₀ + s • v, ρ₀, α₀)) (u, v, 0, 0) t := by
        have hp := (((hasDerivAt_id t).smul_const u).const_add Jφ₀).prodMk
          ((((hasDerivAt_id t).smul_const v).const_add JB₀).prodMk
            ((hasDerivAt_const t ρ₀).prodMk (hasDerivAt_const t α₀)))
        simpa only [id_eq, one_smul] using hp
      have hd_neg := (hw_t.hasFDerivAt.comp_hasDerivAt t hlin).neg
      change deriv (-W_un ∘ fun s : ℝ ↦ (Jφ₀ + s • u, JB₀ + s • v, ρ₀, α₀)) t = _
      rw [hd_neg.deriv, fderiv_quad_expand hw_t]
      dsimp only [Φ, W_un]
      simp only [add_zero, map_zero]
    have hcomp_diff : HasDerivAt (fun t : ℝ ↦ -(∑ x, u x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀,
        α₀)).1 x + ∑ x, v x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).2.1 x)) 0 0 := by
      have hlin0 : HasDerivAt (fun t : ℝ ↦ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀))
          (u, v, 0, 0) (0 : ℝ) := by
        have hp := (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add Jφ₀).prodMk
          ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add JB₀).prodMk
            ((hasDerivAt_const (0 : ℝ) ρ₀).prodMk (hasDerivAt_const (0 : ℝ) α₀)))
        simpa only [id_eq, one_smul] using hp
      have hΦ0' : HasFDerivAt Φ (fderiv ℝ Φ q₀) (Jφ₀ + (0 : ℝ) • u, JB₀ + (0 : ℝ) • v, ρ₀, α₀) := by
        simpa only [zero_smul, add_zero] using hΦ_diff.hasFDerivAt
      have h1_all := (hasFDerivAt_fst.comp _ hΦ0').comp_hasDerivAt (0 : ℝ) hlin0
      have h1d (x : V) : HasDerivAt (fun t : ℝ ↦ (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).1 x)
          0 0 := by
        have h1 := hasDerivAt_pi.mp h1_all x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hd] at h1
        exact h1
      have h2_all := (hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ hΦ0')).comp_hasDerivAt
        (0 : ℝ) hlin0
      have h2d (x : V) : HasDerivAt (fun t : ℝ ↦ (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).2.1 x)
          0 0 := by
        have h2 := hasDerivAt_pi.mp h2_all x
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hd] at h2
        exact h2
      have hsum : HasDerivAt (fun t : ℝ ↦ -(∑ x, u x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).1 x +
          ∑ x, v x * (Φ (Jφ₀ + t • u, JB₀ + t • v, ρ₀, α₀)).2.1 x)) 0 0 := by
        convert ((HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
          (h1d x).const_mul (u x)).add
          (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
            (h2d x).const_mul (v x))).neg using 1
        simp only [mul_zero, Finset.sum_const_zero, add_zero, neg_zero]
      exact hsum
    have h0 := (hcomp_diff.congr_of_eventuallyEq hderiv_ev).deriv
    linarith [hs.2.2 huv]
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ Φ q₀ : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt Φ (e : E →L[ℝ] E) q₀ := by
    change HasFDerivAt Φ (fderiv ℝ Φ q₀) q₀; exact hΦ_diff.hasFDerivAt
  let Ψ : E → E := hΦ_at.localInverse hf' (by simp)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (Φ q₀) := hΦ_at.to_localInverse hf' (by simp)
  have hΨ_at0 : Ψ (Φ q₀) = q₀ := hΦ_at.localInverse_apply_image hf' (by simp)
  have hΨ_strict := hΦ_at.hasStrictFDerivAt hf' (by simp)
  have hΨ_right : ∀ᶠ y in 𝓝 (Φ q₀), Φ (Ψ y) = y := hΨ_strict.eventually_right_inverse
  have hΨ_mem : ∀ᶠ y in 𝓝 (Φ q₀), Ψ y ∈ extMomentDomain V δ η :=
    hΨ_strict.localInverse_tendsto ((isOpen_extMomentDomain δ η).mem_nhds hmem)
  let G : E → ℝ := fun y ↦
    W_un (Ψ y) - (∑ x, (Ψ y).1 x * y.1 x + ∑ x, (Ψ y).2.1 x * y.2.1 x)
  have hΓ_ev : (fun y : E ↦ gamma'BAnal S O δ η y.1 y.2.1 y.2.2.1 y.2.2.2) =ᶠ[𝓝 (Φ q₀)] G := by
    filter_upwards [hΨ_right, hΨ_mem] with y hy hy_mem
    have hy221 : (Ψ y).2.2.1 = y.2.2.1 := by
      simpa only [Φ] using congrArg (fun p : E ↦ p.2.2.1) hy
    have hy222 : (Ψ y).2.2.2 = y.2.2.2 := by
      simpa only [Φ] using congrArg (fun p : E ↦ p.2.2.2) hy
    have hφy : ∀ x, fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ (Ψ y).2.1 y.2.2.1 y.2.2.2)
        (Ψ y).1 (Pi.single x 1) = y.1 x := fun x ↦ by
      have h1 := congrFun (congrArg (fun p : E ↦ p.1) hy) x
      dsimp only [Φ] at h1; rwa [hy221, hy222] at h1
    have hBy : ∀ x, fderiv ℝ (fun JB ↦ W'BAnal S O (Ψ y).1 JB y.2.2.1 y.2.2.2)
        (Ψ y).2.1 (Pi.single x 1) = y.2.1 x := fun x ↦ by
      have h2 := congrFun (congrArg (fun p : E ↦ p.2.1) hy) x
      dsimp only [Φ] at h2; rwa [hy221, hy222] at h2
    have hy_mem' : ((Ψ y).1, (Ψ y).2.1, y.2.2.1, y.2.2.2) ∈ extMomentDomain V δ η := by
      simpa only [← hy221, ← hy222] using hy_mem
    simpa only [G, W_un, hy221, hy222] using
      gamma'B_anal_eq_at_critical S O hS hO hδ hη hint hy_mem' hφy hBy
  have hG_cd : ContDiffAt ℝ ∞ G (Φ q₀) := by
    have hW_at0 : ContDiffAt ℝ ∞ W_un (Ψ (Φ q₀)) := by
      rw [hΨ_at0]; exact hW_cd.contDiffAt ((isOpen_extMomentDomain δ η).mem_nhds hmem)
    have hW_comp : ContDiffAt ℝ ∞ (W_un ∘ Ψ) (Φ q₀) := hW_at0.comp (Φ q₀) hΨ_cd
    have hΨ1 : ContDiffAt ℝ ∞ (fun y ↦ (Ψ y).1) (Φ q₀) :=
      contDiffAt_fst.comp (Φ q₀) hΨ_cd
    have hΨ2 : ContDiffAt ℝ ∞ (fun y ↦ (Ψ y).2.1) (Φ q₀) :=
      (contDiffAt_fst.comp (Ψ (Φ q₀)) contDiffAt_snd).comp (Φ q₀) hΨ_cd
    have hs1 : ContDiffAt ℝ ∞ (fun y : E ↦ ∑ x, (Ψ y).1 x * y.1 x) (Φ q₀) :=
      ContDiffAt.sum fun x _ ↦ ((contDiffAt_pi.mp hΨ1 x).mul (contDiffAt_pi.mp contDiffAt_fst x))
    have hs2 : ContDiffAt ℝ ∞ (fun y : E ↦ ∑ x, (Ψ y).2.1 x * y.2.1 x) (Φ q₀) :=
      ContDiffAt.sum fun x _ ↦ ((contDiffAt_pi.mp hΨ2 x).mul
        (contDiffAt_pi.mp (contDiffAt_fst.comp (Φ q₀) contDiffAt_snd) x))
    exact hW_comp.sub (hs1.add hs2)
  have hΓ_cd : ContDiffAt ℝ ∞
      (fun y : E ↦ gamma'BAnal S O δ η y.1 y.2.1 y.2.2.1 y.2.2.2) (Φ q₀) :=
    hG_cd.congr_of_eventuallyEq hΓ_ev
  have hG_fderiv (d : E) : fderiv ℝ G (Φ q₀) d =
      -(∑ x, Jφ₀ x * d.1 x + ∑ x, JB₀ x * d.2.1 x) +
      fderiv ℝ (fun ρ ↦ W'BAnal S O Jφ₀ JB₀ ρ α₀) ρ₀ d.2.2.1 +
      fderiv ℝ (fun α ↦ W'BAnal S O Jφ₀ JB₀ ρ₀ α) α₀ d.2.2.2 := by
    have hΨ_diff : DifferentiableAt ℝ Ψ (Φ q₀) := hΨ_cd.differentiableAt (by simp)
    have hlin_y : HasDerivAt (fun t : ℝ ↦ Φ q₀ + t • d) d (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (Φ q₀)
    have hΨ_diff' : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ q₀)) (Φ q₀ + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hΨ_diff.hasFDerivAt
    have hΨ_line : HasDerivAt (fun t : ℝ ↦ Ψ (Φ q₀ + t • d)) (fderiv ℝ Ψ (Φ q₀) d) 0 :=
      hΨ_diff'.comp_hasDerivAt 0 hlin_y
    set δq := fderiv ℝ Ψ (Φ q₀) d
    let projRho : E →L[ℝ] (V → ℝ) :=
      (ContinuousLinearMap.fst ℝ (V → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ) × ℝ)))
    let projAlpha : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (V → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × (V → ℝ) × ℝ)))
    have hδρ : δq.2.2.1 = d.2.2.1 := by
      have hev221 : (fun y : E ↦ (Ψ y).2.2.1) =ᶠ[𝓝 (Φ q₀)] fun y ↦ y.2.2.1 :=
        hΨ_right.mono fun y hy ↦ by simpa only [Φ] using congrArg (fun p : E ↦ p.2.2.1) hy
      have hd1 : fderiv ℝ (fun y : E ↦ (Ψ y).2.2.1) (Φ q₀) d = δq.2.2.1 :=
        congrArg (fun (L : E →L[ℝ] (V → ℝ)) ↦ L d)
          (projRho.hasFDerivAt.comp (Φ q₀) hΨ_diff.hasFDerivAt).fderiv
      have hd2 : fderiv ℝ (fun y : E ↦ y.2.2.1) (Φ q₀) d = d.2.2.1 :=
        congrArg (fun (L : E →L[ℝ] (V → ℝ)) ↦ L d) (projRho.hasFDerivAt (x := Φ q₀)).fderiv
      rw [← hd1, ← hd2, hev221.fderiv_eq]
    have hδα : δq.2.2.2 = d.2.2.2 := by
      have hev222 : (fun y : E ↦ (Ψ y).2.2.2) =ᶠ[𝓝 (Φ q₀)] fun y ↦ y.2.2.2 :=
        hΨ_right.mono fun y hy ↦ by simpa only [Φ] using congrArg (fun p : E ↦ p.2.2.2) hy
      have hd1 : fderiv ℝ (fun y : E ↦ (Ψ y).2.2.2) (Φ q₀) d = δq.2.2.2 :=
        congrArg (fun (L : E →L[ℝ] ℝ) ↦ L d)
          (projAlpha.hasFDerivAt.comp (Φ q₀) hΨ_diff.hasFDerivAt).fderiv
      have hd2 : fderiv ℝ (fun y : E ↦ y.2.2.2) (Φ q₀) d = d.2.2.2 :=
        congrArg (fun (L : E →L[ℝ] ℝ) ↦ L d) (projAlpha.hasFDerivAt (x := Φ q₀)).fderiv
      rw [← hd1, ← hd2, hev222.fderiv_eq]
    have hW_diff : DifferentiableAt ℝ W_un q₀ :=
      (hW_cd.contDiffAt ((isOpen_extMomentDomain δ η).mem_nhds hmem)).differentiableAt (by simp)
    have hW_line : HasDerivAt (fun t : ℝ ↦ W_un (Ψ (Φ q₀ + t • d)))
        (fderiv ℝ W_un q₀ δq) 0 := by
      have hW_diff' : HasFDerivAt W_un (fderiv ℝ W_un q₀) (Ψ (Φ q₀)) := by
        rw [hΨ_at0]; exact hW_diff.hasFDerivAt
      have hcomp0 : HasFDerivAt (W_un ∘ Ψ) ((fderiv ℝ W_un q₀).comp (fderiv ℝ Ψ (Φ q₀)))
          (Φ q₀ + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hW_diff'.comp (Φ q₀) hΨ_diff.hasFDerivAt
      exact hcomp0.comp_hasDerivAt 0 hlin_y
    have h1x (x : V) : HasDerivAt (fun t : ℝ ↦ (Ψ (Φ q₀ + t • d)).1 x * (Φ q₀ + t • d).1 x)
        (δq.1 x * (Φ q₀).1 x + q₀.1 x * d.1 x) 0 := by
      have hL := hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt 0 hΨ_line) x
      have hR := hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt 0 hlin_y) x
      have hm := hL.fun_mul hR
      dsimp only [Function.comp_def, ContinuousLinearMap.coe_fst'] at hm
      change HasDerivAt (fun t : ℝ ↦ (Ψ (Φ q₀ + t • d)).1 x * (Φ q₀ + t • d).1 x)
        (δq.1 x * (Φ q₀ + (0 : ℝ) • d).1 x + (Ψ (Φ q₀ + (0 : ℝ) • d)).1 x * d.1 x) 0 at hm
      simpa only [zero_smul, add_zero, hΨ_at0] using hm
    have h2x (x : V) : HasDerivAt (fun t : ℝ ↦ (Ψ (Φ q₀ + t • d)).2.1 x * (Φ q₀ + t • d).2.1 x)
        (δq.2.1 x * (Φ q₀).2.1 x + q₀.2.1 x * d.2.1 x) 0 := by
      have hL := hasDerivAt_pi.mp
        ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt 0 hΨ_line) x
      have hR := hasDerivAt_pi.mp
        ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt 0 hlin_y) x
      have hm := hL.fun_mul hR
      dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply] at hm
      change HasDerivAt (fun t : ℝ ↦ (Ψ (Φ q₀ + t • d)).2.1 x * (Φ q₀ + t • d).2.1 x)
        (δq.2.1 x * (Φ q₀ + (0 : ℝ) • d).2.1 x + (Ψ (Φ q₀ + (0 : ℝ) • d)).2.1 x * d.2.1 x) 0 at hm
      simpa only [zero_smul, add_zero, hΨ_at0] using hm
    have hG_line : HasDerivAt (fun t : ℝ ↦ G (Φ q₀ + t • d)) (fderiv ℝ G (Φ q₀) d) 0 := by
      have hGd : HasFDerivAt G (fderiv ℝ G (Φ q₀)) (Φ q₀ + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using (hG_cd.differentiableAt (by simp)).hasFDerivAt
      exact hGd.comp_hasDerivAt 0 hlin_y
    have hG_line' : HasDerivAt (fun t : ℝ ↦ G (Φ q₀ + t • d))
        (fderiv ℝ W_un q₀ δq - (∑ x, (δq.1 x * (Φ q₀).1 x + q₀.1 x * d.1 x) +
          ∑ x, (δq.2.1 x * (Φ q₀).2.1 x + q₀.2.1 x * d.2.1 x))) 0 :=
      hW_line.sub ((HasDerivAt.fun_sum fun x _ ↦ h1x x).add (HasDerivAt.fun_sum fun x _ ↦ h2x x))
    have hderiv_eq := hG_line.unique hG_line'
    rw [hderiv_eq, fderiv_quad_expand hW_diff δq, hδρ, hδα]
    dsimp only [W_un, q₀, Φ]
    simp only [Finset.sum_add_distrib]; ring
  let Γ_un : E → ℝ := fun y ↦ gamma'BAnal S O δ η y.1 y.2.1 y.2.2.1 y.2.2.2
  have hΓ_fderiv (d : E) : fderiv ℝ Γ_un (Φ q₀) d =
      -(∑ x, Jφ₀ x * d.1 x + ∑ x, JB₀ x * d.2.1 x) +
      fderiv ℝ (fun ρ ↦ W'BAnal S O Jφ₀ JB₀ ρ α₀) ρ₀ d.2.2.1 +
      fderiv ℝ (fun α ↦ W'BAnal S O Jφ₀ JB₀ ρ₀ α) α₀ d.2.2.2 := by
    rw [hΓ_ev.fderiv_eq]; exact hG_fderiv d
  have hΓ_diff : DifferentiableAt ℝ Γ_un (Φ q₀) := hΓ_cd.differentiableAt (by simp)
  have hΦ221 : (Φ q₀).2.2.1 = ρ₀ := rfl
  have hΦ222 : (Φ q₀).2.2.2 = α₀ := rfl
  have h_phi (x : V) :
      fderiv ℝ (fun φ ↦ gamma'BAnal S O δ η φ (Φ q₀).2.1 ρ₀ α₀) (Φ q₀).1 (Pi.single x 1) =
        -Jφ₀ x := by
    have hmap : HasFDerivAt (fun φ ↦ (φ, (Φ q₀).2.1, (Φ q₀).2.2.1, (Φ q₀).2.2.2))
        ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0) (Φ q₀).1 :=
      (hasFDerivAt_id (Φ q₀).1).prodMk (hasFDerivAt_const ((Φ q₀).2.1, (Φ q₀).2.2.1, (Φ q₀).2.2.2)
        (Φ q₀).1)
    have hΓ' : HasFDerivAt Γ_un (fderiv ℝ Γ_un (Φ q₀))
        ((Φ q₀).1, (Φ q₀).2.1, (Φ q₀).2.2.1, (Φ q₀).2.2.2) := hΓ_diff.hasFDerivAt
    have hs := congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L (Pi.single x 1))
      (hΓ'.comp (Φ q₀).1 hmap).fderiv
    have hz3 : (0 : (V → ℝ) × (V → ℝ) × ℝ) = (0, 0, 0) := rfl
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hz3] at hs
    rw [hΦ221, hΦ222] at hs
    change fderiv ℝ (fun φ ↦ gamma'BAnal S O δ η φ (Φ q₀).2.1 ρ₀ α₀) (Φ q₀).1 (Pi.single x 1) =
      fderiv ℝ Γ_un (Φ q₀) (Pi.single x 1, 0, 0, 0) at hs
    rw [hs, hΓ_fderiv]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.zero_apply, Finset.sum_const_zero, add_zero, map_zero]
  have h_B (x : V) :
      fderiv ℝ (fun B ↦ gamma'BAnal S O δ η (Φ q₀).1 B ρ₀ α₀) (Φ q₀).2.1 (Pi.single x 1) =
        -JB₀ x := by
    have hmap : HasFDerivAt (fun B ↦ ((Φ q₀).1, B, (Φ q₀).2.2.1, (Φ q₀).2.2.2))
        (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0)) (Φ q₀).2.1 :=
      (hasFDerivAt_const (Φ q₀).1 (Φ q₀).2.1).prodMk ((hasFDerivAt_id (Φ q₀).2.1).prodMk
        (hasFDerivAt_const ((Φ q₀).2.2.1, (Φ q₀).2.2.2) (Φ q₀).2.1))
    have hΓ' : HasFDerivAt Γ_un (fderiv ℝ Γ_un (Φ q₀))
        ((Φ q₀).1, (Φ q₀).2.1, (Φ q₀).2.2.1, (Φ q₀).2.2.2) := hΓ_diff.hasFDerivAt
    have hs := congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L (Pi.single x 1))
      (hΓ'.comp (Φ q₀).2.1 hmap).fderiv
    have hz2 : (0 : (V → ℝ) × ℝ) = (0, 0) := rfl
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, hz2] at hs
    rw [hΦ221, hΦ222] at hs
    change fderiv ℝ (fun B ↦ gamma'BAnal S O δ η (Φ q₀).1 B ρ₀ α₀) (Φ q₀).2.1 (Pi.single x 1) =
      fderiv ℝ Γ_un (Φ q₀) (0, Pi.single x 1, 0, 0) at hs
    rw [hs, hΓ_fderiv]
    simp only [Pi.single_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_add, add_zero, map_zero]
  have h_rho (x : V) :
      fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η (Φ q₀).1 (Φ q₀).2.1 ρ α₀) ρ₀ (Pi.single x 1) =
        fderiv ℝ (fun ρ ↦ W'BAnal S O Jφ₀ JB₀ ρ α₀) ρ₀ (Pi.single x 1) := by
    have hmap : HasFDerivAt (fun ρ ↦ ((Φ q₀).1, (Φ q₀).2.1, ρ, (Φ q₀).2.2.2))
        (ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0
          ((ContinuousLinearMap.id ℝ (V → ℝ)).prod 0))) ρ₀ :=
      (hasFDerivAt_const (Φ q₀).1 ρ₀).prodMk ((hasFDerivAt_const (Φ q₀).2.1 ρ₀).prodMk
        ((hasFDerivAt_id ρ₀).prodMk (hasFDerivAt_const (Φ q₀).2.2.2 ρ₀)))
    have hΓ' : HasFDerivAt Γ_un (fderiv ℝ Γ_un (Φ q₀))
        ((Φ q₀).1, (Φ q₀).2.1, ρ₀, (Φ q₀).2.2.2) := hΓ_diff.hasFDerivAt
    have hs := congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L (Pi.single x 1))
      (hΓ'.comp ρ₀ hmap).fderiv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hs
    rw [hΦ222] at hs
    change fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η (Φ q₀).1 (Φ q₀).2.1 ρ α₀) ρ₀ (Pi.single x 1) =
      fderiv ℝ Γ_un (Φ q₀) (0, 0, Pi.single x 1, 0) at hs
    rw [hs, hΓ_fderiv]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, neg_zero, zero_add,
      map_zero]
  refine ⟨hΓ_cd, h_phi, h_B, h_rho, fun x ↦ ?_⟩
  rw [h_B x, h_rho x]
  exact ward_identity_W'B_anal_fderiv S O hS hO hδ hη hint hmem x

/-- **1PI Effective Action Ward Identity (Eq. (25))**: at the Legendre-dual point `(φ₀, B₀)` of
`(Jφ₀, JB₀, ρ₀, α₀)`, `∂_{B(x)} Γ'_B = B(x) - α ∂_{ρ(x)} Γ'_B`. -/
theorem ward_identity_gamma'B_anal_fderiv [DecidableEq V] {Jφ₀ JB₀ ρ₀ : V → ℝ} {α₀ : ℝ}
    (hmem : (Jφ₀, JB₀, ρ₀, α₀) ∈ extMomentDomain V δ η) (x : V) :
    let φ₀ := fun y ↦ fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ JB₀ ρ₀ α₀) Jφ₀ (Pi.single y 1)
    let B₀ := fun y ↦ fderiv ℝ (fun JB ↦ W'BAnal S O Jφ₀ JB ρ₀ α₀) JB₀ (Pi.single y 1)
    fderiv ℝ (fun B ↦ gamma'BAnal S O δ η φ₀ B ρ₀ α₀) B₀ (Pi.single x 1) =
      B₀ x - α₀ * fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η φ₀ B₀ ρ α₀) ρ₀ (Pi.single x 1) :=
  (gamma'B_anal_contDiffAt_and_ward S O hS hO hδ hη hint hmem).2.2.2.2 x

/-- **Equivalence between the `Γ'_B` Ward identity (Eq. (25)) and the `W'_B` Ward identity
(Eq. (27))** at Legendre-dual points. -/
theorem ward_identity_gamma'B_anal_iff_W'B_anal [DecidableEq V] {Jφ₀ JB₀ ρ₀ : V → ℝ} {α₀ : ℝ}
    (hmem : (Jφ₀, JB₀, ρ₀, α₀) ∈ extMomentDomain V δ η) (x : V) :
    let φ₀ := fun y ↦ fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ JB₀ ρ₀ α₀) Jφ₀ (Pi.single y 1)
    let B₀ := fun y ↦ fderiv ℝ (fun JB ↦ W'BAnal S O Jφ₀ JB ρ₀ α₀) JB₀ (Pi.single y 1)
    (fderiv ℝ (fun B ↦ gamma'BAnal S O δ η φ₀ B ρ₀ α₀) B₀ (Pi.single x 1) =
      B₀ x - α₀ * fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ η φ₀ B₀ ρ α₀) ρ₀ (Pi.single x 1)) ↔
    (-(JB₀ x) = fderiv ℝ (fun JB ↦ W'BAnal S O Jφ₀ JB ρ₀ α₀) JB₀ (Pi.single x 1) -
      α₀ * fderiv ℝ (fun ρ ↦ W'BAnal S O Jφ₀ JB₀ ρ α₀) ρ₀ (Pi.single x 1)) := by
  have h := gamma'B_anal_contDiffAt_and_ward S O hS hO hδ hη hint hmem
  dsimp only at h ⊢
  rw [h.2.2.1 x, h.2.2.2.1 x]

/-- **Appendix A Master Equation via `Γ'_B`**: deducing the `r`-point Master Equation (Eq. (10))
from the `Γ'_B` 1PI effective action Ward identity (Eq. (25)) and Legendre duality (Eq. (26)). -/
theorem master_equation_from_gamma'B [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
      directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun ρ ↦ WAnal S O 0 ρ) 0 :=
  master_equation_from_ward_hyp S O hS hO hδ hη hint hr xs fun JB ρ α hm x ↦ by
    linarith [(ward_identity_gamma'B_anal_iff_W'B_anal S O hS hO hδ hη hint hm x).mp
      (ward_identity_gamma'B_anal_fderiv S O hS hO hδ hη hint hm x)]

end GammaAnal

/-- Non-vacuity witness for finite-lattice `λφ⁴` instantiating `Γ'_B` smoothness, Legendre
duality (Eq. (26)), and the 1PI effective action Ward identity (Eq. (25)) at non-zero `α₀`. -/
theorem phi4_nonvacuity_gamma'B_ward (m lam : ℝ) (hlam : 0 < lam) (x : Fin 2) :
    let S := phi4Action m lam
    let O : (Fin 2 → ℝ) → Fin 2 → ℝ := compositePowerOp 2
    let δ : ℝ := √(lam / 3) / 2
    let α₀ : ℝ := δ / 2
    let φ₀ := fun y ↦ fderiv ℝ (fun Jφ ↦ W'BAnal S O Jφ 0 0 α₀) 0 (Pi.single y 1)
    let B₀ := fun y ↦ fderiv ℝ (fun JB ↦ W'BAnal S O 0 JB 0 α₀) 0 (Pi.single y 1)
    ContDiffAt ℝ ∞ (fun y : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
        gamma'BAnal S O δ 1 y.1 y.2.1 y.2.2.1 y.2.2.2) (φ₀, B₀, 0, α₀) ∧
    (fderiv ℝ (fun B ↦ gamma'BAnal S O δ 1 φ₀ B 0 α₀) B₀ (Pi.single x 1) =
      B₀ x - α₀ * fderiv ℝ (fun ρ ↦ gamma'BAnal S O δ 1 φ₀ B₀ ρ α₀) 0 (Pi.single x 1)) ∧
    gamma'BAnal S O δ 1 φ₀ B₀ 0 α₀ = W'BAnal S O 0 0 0 α₀ := by
  let S := phi4Action m lam
  let O : (Fin 2 → ℝ) → Fin 2 → ℝ := compositePowerOp 2
  let δ : ℝ := √(lam / 3) / 2
  have hδ : 0 < δ := by positivity
  have hδ_bd : δ < √(lam / 3) := half_lt_self (Real.sqrt_pos.mpr (by positivity))
  have hS : Measurable S :=
    Continuous.measurable (by dsimp only [S]; rw [phi4Action_def]; fun_prop)
  have hO : ∀ y, Measurable (fun φ : Fin 2 → ℝ ↦ O φ y) := fun y ↦
    Continuous.measurable (by simp only [O, compositePowerOp_two]; fun_prop)
  have hint := phi4_integrable_exp_moments m lam hlam hδ hδ_bd zero_lt_one
  have hmem : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ), δ / 2) ∈
      extMomentDomain (Fin 2) δ 1 := by
    simp only [mem_extMomentDomain, Pi.zero_apply, zero_add, mul_zero, abs_zero]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
      by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ⟩
  have hw := gamma'B_anal_contDiffAt_and_ward S O hS hO hδ zero_lt_one hint hmem
  have hcrit := gamma'B_anal_eq_at_critical S O hS hO hδ zero_lt_one hint hmem
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero] at hcrit
  exact ⟨hw.1, hw.2.2.2.2 x, hcrit⟩

end EffectiveActionGamma
end Papers.arxiv_2501_17138
