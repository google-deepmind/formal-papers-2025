/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.PolydiscModel
public import PaperLib.Analysis.SeveralComplexVariables.Polarization
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2508_13742.TridiscModelSym

/-!
# Knese's `φ₃`, Sum-of-Squares Identity, and 9D Agler Model

Formalizes Knese's rational inner function `φ₃`, the sum-of-squares identity, holomorphic
polarization, and the `9`-dimensional Agler model from Section 10
(`example.tex`) and Section 11
(`model.tex`) of Agler--Evans--Lykova--Young, *Boundary behavior of
functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`), and re-exports
`TridiscModelSym`.

## Source correspondence

* `\label{kneesefunction}`: `phi3NumPoly`, `phi3DenPoly`, `phi3`, `phi3_eq_elemSym`,
  `phi3Den_ne_zero`.
* `\label{kneselayout}`, `\label{kneselayoutnew2}`:
  `knese_sum_of_squares`, `polarization_holomorphic`, `TridiscModelSpace`, `phi3ModelNum`,
  `phi3ModelVec`, `phi3AglerDecomp`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology ContinuousLinearMap OperatorDilation
open scoped ComplexConjugate InnerProduct InnerProductSpace

namespace Papers.arxiv_2508_13742

/-! ### Section 2: Knese's Rational Inner Function `φ₃`, Sum-of-Squares, and 9D Agler Model -/

/-- Numerator polynomial `p(z₀, z₁, z₂) = 3 z₀ z₁ z₂ - z₀ z₁ - z₀ z₂ - z₁ z₂` of `φ₃`
(`model.tex:20`). -/
def phi3NumPoly : MvPolynomial (Fin 3) ℂ :=
  3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.X 1 * MvPolynomial.X 2

/-- Denominator polynomial `q(z₀, z₁, z₂) = 3 - z₀ - z₁ - z₂` of `φ₃` (`model.tex:21`). -/
def phi3DenPoly : MvPolynomial (Fin 3) ℂ :=
  3 - MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2

@[simp, grind =] theorem eval_phi3NumPoly (z : Fin 3 → ℂ) :
    MvPolynomial.eval z phi3NumPoly =
      3 * z 0 * z 1 * z 2 - z 0 * z 1 - z 0 * z 2 - z 1 * z 2 := by simp [phi3NumPoly]
@[simp, grind =] theorem eval_phi3DenPoly (z : Fin 3 → ℂ) :
    MvPolynomial.eval z phi3DenPoly = 3 - z 0 - z 1 - z 2 := by simp [phi3DenPoly]

/-- Knese's tridisc rational inner function `φ₃(z) = p(z) / q(z)` (`\label{kneesefunction}`,
`example.tex:24`, `model.tex:18`). -/
def phi3 (z : Fin 3 → ℂ) : ℂ :=
  MvPolynomial.eval z phi3NumPoly / MvPolynomial.eval z phi3DenPoly
/-- Definitional formula for `phi3`. -/
theorem phi3_def (z : Fin 3 → ℂ) :
    phi3 z = MvPolynomial.eval z phi3NumPoly / MvPolynomial.eval z phi3DenPoly := by rw [phi3]
/-- Explicit rational formula for `phi3 z`. -/
theorem phi3_eq (z : Fin 3 → ℂ) :
    phi3 z = (3 * z 0 * z 1 * z 2 - z 0 * z 1 - z 0 * z 2 - z 1 * z 2) /
      (3 - z 0 - z 1 - z 2) := by simp [phi3_def]
/-- Expression of `phi3 z` in terms of `(elemSym1 z, elemSym2 z, elemSym3 z)` (`example.tex:65`). -/
theorem phi3_eq_elemSym (z : Fin 3 → ℂ) :
    phi3 z = (3 * elemSym3 z - elemSym2 z) / (3 - elemSym1 z) := by
  rw [phi3_eq, elemSym1_def, elemSym2_def, elemSym3_def]; congr 1 <;> ring

/-- On `polydisc 3`, the denominator `3 - z 0 - z 1 - z 2` never vanishes. -/
theorem phi3Den_ne_zero {z : Fin 3 → ℂ} (hz : z ∈ polydisc 3) :
    MvPolynomial.eval z phi3DenPoly ≠ 0 := by
  rw [eval_phi3DenPoly]; intro h0
  have hre := congrArg Complex.re h0; simp only [sub_re, re_ofNat, zero_re] at hre
  linarith [(Complex.re_le_norm (z 0)).trans_lt (mem_polydisc.mp hz 0),
    (Complex.re_le_norm (z 1)).trans_lt (mem_polydisc.mp hz 1),
    (Complex.re_le_norm (z 2)).trans_lt (mem_polydisc.mp hz 2)]

/-- First Knese SOS component `s₁(η, ζ) = √3 (η ζ - η/2 - ζ/2)` (`model.tex:34`). -/
def kneseS1 (η ζ : ℂ) : ℂ := (Real.sqrt 3 : ℂ) * (η * ζ - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ)
/-- Second Knese SOS component `s₂(η, ζ) = √3 (1 - η/2 - ζ/2)` (`model.tex:35`). -/
def kneseS2 (η ζ : ℂ) : ℂ := (Real.sqrt 3 : ℂ) * (1 - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ)
/-- Third Knese SOS component `s₃(η, ζ) = (η - ζ) / √2` (`model.tex:36`). -/
def kneseS3 (η ζ : ℂ) : ℂ := ((Real.sqrt 2)⁻¹ : ℂ) * (η - ζ)
/-- Evaluation formula for `kneseS1`. -/
theorem kneseS1_eq (η ζ : ℂ) :
    kneseS1 η ζ = (Real.sqrt 3 : ℂ) * (η * ζ - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ) := by
  rw [kneseS1]
/-- Evaluation formula for `kneseS2`. -/
theorem kneseS2_eq (η ζ : ℂ) :
    kneseS2 η ζ = (Real.sqrt 3 : ℂ) * (1 - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ) := by
  rw [kneseS2]
/-- Evaluation formula for `kneseS3`. -/
theorem kneseS3_eq (η ζ : ℂ) :
    kneseS3 η ζ = ((Real.sqrt 2)⁻¹ : ℂ) * (η - ζ) := by
  rw [kneseS3]
/-- Knese 3-vector `w(η, ζ) = (s₁(η, ζ), s₂(η, ζ), s₃(η, ζ)) ∈ ℂ³` (`model.tex:48-52`). -/
def kneseW (η ζ : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![kneseS1 η ζ, kneseS2 η ζ, kneseS3 η ζ]

@[simp, grind =] theorem kneseW_apply_zero (η ζ : ℂ) :
    kneseW η ζ 0 = kneseS1 η ζ := by simp [kneseW]
@[simp, grind =] theorem kneseW_apply_one (η ζ : ℂ) :
    kneseW η ζ 1 = kneseS2 η ζ := by simp [kneseW]
@[simp, grind =] theorem kneseW_apply_two (η ζ : ℂ) :
    kneseW η ζ 2 = kneseS3 η ζ := by simp [kneseW]

/-- Norm-square expansion `‖kneseW η ζ‖² = ‖kneseS1 η ζ‖² + ‖kneseS2 η ζ‖² + ‖kneseS3 η ζ‖²`
(`model.tex:56`). -/
theorem norm_kneseW_sq (η ζ : ℂ) :
    ‖kneseW η ζ‖ ^ 2 = ‖kneseS1 η ζ‖ ^ 2 + ‖kneseS2 η ζ‖ ^ 2 + ‖kneseS3 η ζ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [add_assoc]

private lemma norm_kneseW_sq_eq (η ζ : ℂ) :
    ‖kneseW η ζ‖ ^ 2 =
      3 * ‖η * ζ - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ‖ ^ 2 +
      3 * ‖1 - (1 / 2 : ℂ) * η - (1 / 2 : ℂ) * ζ‖ ^ 2 + (1 / 2 : ℝ) * ‖η - ζ‖ ^ 2 := by
  have hs3 : ‖(Real.sqrt 3 : ℂ)‖ ^ 2 = 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), Real.sq_sqrt (by norm_num)]
  have hs2 : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num), one_div]
  rw [norm_kneseW_sq, kneseS1, kneseS2, kneseS3, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow,
    mul_pow, hs3, hs2]

/-- **Knese's sum-of-squares identity for `φ₃`** (`\label{kneselayout}`, `model.tex:25-26`):
for every `z : Fin 3 → ℂ`,
`‖q(z)‖² - ‖p(z)‖² =`
`(1 - ‖z₀‖²) ‖w(z₁, z₂)‖² + (1 - ‖z₁‖²) ‖w(z₀, z₂)‖² + (1 - ‖z₂‖²) ‖w(z₀, z₁)‖²`. -/
theorem knese_sum_of_squares (z : Fin 3 → ℂ) :
    ‖MvPolynomial.eval z phi3DenPoly‖ ^ 2 - ‖MvPolynomial.eval z phi3NumPoly‖ ^ 2 =
      (1 - ‖z 0‖ ^ 2) * ‖kneseW (z 1) (z 2)‖ ^ 2 +
      (1 - ‖z 1‖ ^ 2) * ‖kneseW (z 0) (z 2)‖ ^ 2 +
      (1 - ‖z 2‖ ^ 2) * ‖kneseW (z 0) (z 1)‖ ^ 2 := by
  rw [eval_phi3DenPoly, eval_phi3NumPoly, norm_kneseW_sq_eq, norm_kneseW_sq_eq, norm_kneseW_sq_eq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, re_ofNat, im_ofNat]; ring

/-- **Polarization theorem for holomorphic functions** (Proposition 11.2, `model.tex:63-69`,
after D'Angelo). -/
theorem polarization_holomorphic {d : ℕ} {Ω : Set (Fin d → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) {H : (Fin d → ℂ) × (Fin d → ℂ) → ℂ}
    (hH : DifferentiableOn ℂ H (Ω ×ˢ Complex.conjDomain Ω))
    (hdiag : ∀ z ∈ Ω, H (z, star z) = 0) : EqOn H 0 (Ω ×ˢ Complex.conjDomain Ω) :=
  Complex.eqOn_zero_of_conj_diag hΩ_open hΩ_conn hH hdiag

/-- The `9`-dimensional Hilbert model space `ℂ³ ⊕ ℂ³ ⊕ ℂ³` for `φ₃` (`model.tex:58`). -/
abbrev TridiscModelSpace := PiLp 2 fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3)
/-- Unscaled numerator vector `[w(z₁, z₂); w(z₀, z₂); w(z₀, z₁)] ∈ TridiscModelSpace` of `v₃(z)`. -/
def phi3ModelNum (z : Fin 3 → ℂ) : TridiscModelSpace :=
  WithLp.toLp 2 ![kneseW (z 1) (z 2), kneseW (z 0) (z 2), kneseW (z 0) (z 1)]
@[simp, grind =] theorem phi3ModelNum_zero (z : Fin 3 → ℂ) :
    phi3ModelNum z 0 = kneseW (z 1) (z 2) := by simp [phi3ModelNum]
@[simp, grind =] theorem phi3ModelNum_one (z : Fin 3 → ℂ) :
    phi3ModelNum z 1 = kneseW (z 0) (z 2) := by simp [phi3ModelNum]
@[simp, grind =] theorem phi3ModelNum_two (z : Fin 3 → ℂ) :
    phi3ModelNum z 2 = kneseW (z 0) (z 1) := by simp [phi3ModelNum]

/-- Explicit `9`-dimensional model vector `v(z) = q(z)⁻¹ [w(z₁, z₂); w(z₀, z₂); w(z₀, z₁)]`
(`\label{defv}`, `model.tex:40-44`). -/
def phi3ModelVec (z : Fin 3 → ℂ) : TridiscModelSpace :=
  (MvPolynomial.eval z phi3DenPoly)⁻¹ • phi3ModelNum z
/-- Definitional formula for `phi3ModelVec`. -/
theorem phi3ModelVec_def (z : Fin 3 → ℂ) :
    phi3ModelVec z = (MvPolynomial.eval z phi3DenPoly)⁻¹ • phi3ModelNum z := by rw [phi3ModelVec]
@[simp, grind =] theorem phi3ModelVec_apply (z : Fin 3 → ℂ) (j : Fin 3) :
    phi3ModelVec z j = (MvPolynomial.eval z phi3DenPoly)⁻¹ • phi3ModelNum z j := by
  simp [phi3ModelVec]

private lemma differentiable_phi3Den :
    Differentiable ℂ (fun z : Fin 3 → ℂ ↦ MvPolynomial.eval z phi3DenPoly) := by
  simp_rw [eval_phi3DenPoly]; fun_prop

private lemma differentiable_phi3Num :
    Differentiable ℂ (fun z : Fin 3 → ℂ ↦ MvPolynomial.eval z phi3NumPoly) := by
  simp_rw [eval_phi3NumPoly]; fun_prop

private lemma differentiable_kneseW_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x ↦ kneseW (f x) (g x)) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)).symm.differentiable.comp
    (differentiable_pi.mpr fun k ↦ by
      fin_cases k <;> dsimp [kneseW, kneseS1, kneseS2, kneseS3] <;> fun_prop)

private lemma differentiableOn_phi3ModelVec : DifferentiableOn ℂ phi3ModelVec (polydisc 3) := by
  have hnum : Differentiable ℂ phi3ModelNum :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))).symm
      |>.differentiable.comp (differentiable_pi.mpr fun j ↦ by
        fin_cases j <;> exact differentiable_kneseW_comp (by fun_prop) (by fun_prop))
  exact fun z hz ↦ (((differentiableAt_inv (phi3Den_ne_zero hz)).comp z
    (differentiable_phi3Den z)).smul (hnum z)).differentiableWithinAt

private lemma knese_polarized_identity {z μ : Fin 3 → ℂ} (hz : z ∈ polydisc 3)
    (hμ : μ ∈ polydisc 3) :
    1 - star (phi3 μ) * phi3 z =
      (1 - star (μ 0) * z 0) * ⟪phi3ModelVec μ 0, phi3ModelVec z 0⟫_ℂ +
      (1 - star (μ 1) * z 1) * ⟪phi3ModelVec μ 1, phi3ModelVec z 1⟫_ℂ +
      (1 - star (μ 2) * z 2) * ⟪phi3ModelVec μ 2, phi3ModelVec z 2⟫_ℂ := by
  let pHol : (Fin 3 → ℂ) → ℂ := fun w ↦ 3 * w 0 * w 1 * w 2 - w 0 * w 1 - w 0 * w 2 - w 1 * w 2
  let qHol : (Fin 3 → ℂ) → ℂ := fun w ↦ 3 - w 0 - w 1 - w 2
  let wPair : ℂ → ℂ → ℂ → ℂ → ℂ := fun a b c d ↦
    kneseS1 c d * kneseS1 a b + kneseS2 c d * kneseS2 a b + kneseS3 c d * kneseS3 a b
  let F : (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ := fun r ↦ qHol r.2 * qHol r.1 - pHol r.2 * pHol r.1
  let G : (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ := fun r ↦
    (1 - r.2 0 * r.1 0) * wPair (r.1 1) (r.1 2) (r.2 1) (r.2 2) +
    (1 - r.2 1 * r.1 1) * wPair (r.1 0) (r.1 2) (r.2 0) (r.2 2) +
    (1 - r.2 2 * r.1 2) * wPair (r.1 0) (r.1 1) (r.2 0) (r.2 1)
  have hFG_diff : Differentiable ℂ (F - G) := by
    change Differentiable ℂ fun r ↦ F r - G r
    dsimp [F, G, pHol, qHol, wPair, kneseS1, kneseS2, kneseS3]; fun_prop
  have hconv : Convex ℝ (polydisc 3) := by
    rw [show polydisc 3 = Set.univ.pi fun _ : Fin 3 ↦ ball (0 : ℂ) 1 by ext; simp [mem_polydisc]]
    exact convex_pi fun _ _ ↦ convex_ball 0 1
  have hstar_mul (c : ℂ) : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hp_star (v : Fin 3 → ℂ) : pHol (star v) = star (pHol v) := by simp [pHol, RCLike.star_def]
  have hq_star (v : Fin 3 → ℂ) : qHol (star v) = star (qHol v) := by simp [qHol, RCLike.star_def]
  have hwPair_star (a b c d : ℂ) :
      wPair a b (star c) (star d) = ⟪kneseW c d, kneseW a b⟫_ℂ := by
    dsimp only [wPair]; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [kneseW_apply_zero, kneseW_apply_one, kneseW_apply_two, kneseS1, kneseS2, kneseS3,
      RCLike.inner_apply, RCLike.star_def, map_mul, map_sub, map_one, map_div₀, map_inv₀,
      Complex.conj_ofReal, conj_ofNat]; ring
  have hdiag : ∀ v ∈ polydisc 3, (F - G) (v, star v) = 0 := fun v _ ↦ sub_eq_zero.mpr <| by
    have hw_diag (a b : ℂ) : wPair a b (star a) (star b) = ((‖kneseW a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [hwPair_star, inner_self_eq_norm_sq_to_K]; simp
    dsimp only [F, G, Pi.star_apply]
    change qHol (star v) * qHol v - pHol (star v) * pHol v = _
    rw [hp_star, hq_star, hstar_mul (qHol v), hstar_mul (pHol v), hstar_mul (v 0),
      hstar_mul (v 1), hstar_mul (v 2), hw_diag, hw_diag, hw_diag]
    have hsos := congrArg (fun x : ℝ ↦ (x : ℂ)) (knese_sum_of_squares v)
    simpa only [eval_phi3DenPoly, eval_phi3NumPoly, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_one] using hsos
  have hpol : F (z, star μ) = G (z, star μ) := sub_eq_zero.mp <|
    polarization_holomorphic (isOpen_polydisc 3) hconv.isPreconnected hFG_diff.differentiableOn
      hdiag ⟨hz, Complex.star_mem_conjDomain_iff.mpr hμ⟩
  dsimp only [F, G, Pi.star_apply] at hpol
  change qHol (star μ) * qHol z - pHol (star μ) * pHol z = _ at hpol
  rw [hp_star, hq_star, hwPair_star, hwPair_star, hwPair_star] at hpol
  have hqz : qHol z ≠ 0 := by simpa only [qHol, eval_phi3DenPoly] using phi3Den_ne_zero hz
  have hqμ : star (qHol μ) ≠ 0 :=
    star_ne_zero.mpr (by simpa only [qHol, eval_phi3DenPoly] using phi3Den_ne_zero hμ)
  have hinner_vec (j : Fin 3) :
      ⟪phi3ModelVec μ j, phi3ModelVec z j⟫_ℂ =
        ⟪phi3ModelNum μ j, phi3ModelNum z j⟫_ℂ / (star (qHol μ) * qHol z) := by
    rw [phi3ModelVec_apply, phi3ModelVec_apply, inner_smul_left, inner_smul_right,
      eval_phi3DenPoly, eval_phi3DenPoly]
    change (starRingEnd ℂ) (qHol μ)⁻¹ * ((qHol z)⁻¹ * ⟪phi3ModelNum μ j, phi3ModelNum z j⟫_ℂ) = _
    rw [map_inv₀, ← RCLike.star_def]; field_simp [hqμ, hqz]
  rw [hinner_vec 0, hinner_vec 1, hinner_vec 2, phi3ModelNum_zero, phi3ModelNum_zero,
    phi3ModelNum_one, phi3ModelNum_one, phi3ModelNum_two, phi3ModelNum_two, phi3_eq, phi3_eq,
    star_div₀]
  change 1 - (star (pHol μ) / star (qHol μ)) * (pHol z / qHol z) = _
  field_simp [hqμ, hqz]; linear_combination hpol

/-- **Explicit `9`-dimensional Agler decomposition `(ℂ⁹, v)` of `φ₃`** (`\label{defv}`,
`model.tex:71-106`), proved via `knese_sum_of_squares` and
`polarization_holomorphic`. -/
def phi3AglerDecomp : PolydiscAglerDecomp phi3 TridiscModelSpace where
  decomp := OrthogonalDecomp.piLp (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))
  v := phi3ModelVec
  differentiableOn_v := differentiableOn_phi3ModelVec
  model_eq μ hμ z hz := by
    let od := OrthogonalDecomp.piLp (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3))
    rw [od.inner_one_sub_aglerTupleOp μ z (phi3ModelVec μ) (phi3ModelVec z), Fin.sum_univ_three,
      knese_polarized_identity hz hμ]
    have hproj (j : Fin 3) :
        ⟪od.P j (phi3ModelVec μ), od.P j (phi3ModelVec z)⟫_ℂ =
          ⟪phi3ModelVec μ j, phi3ModelVec z j⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j
        (fun i _ hij ↦ by simp [od, Pi.single_eq_of_ne hij])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [od]
    rw [hproj 0, hproj 1, hproj 2]

@[simp, grind =] theorem phi3AglerDecomp_v : phi3AglerDecomp.v = phi3ModelVec := by
  rw [phi3AglerDecomp]
@[simp, grind =] theorem phi3AglerDecomp_decomp :
    phi3AglerDecomp.decomp = OrthogonalDecomp.piLp (fun _ : Fin 3 ↦ EuclideanSpace ℂ (Fin 3)) := by
  rw [phi3AglerDecomp]

end Papers.arxiv_2508_13742
