module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2502_09136.WaveOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Lorentz Characteristic Coordinates, Product Separation, and Hyperbolic Profiles

Lorentz-boosted characteristic coordinates, action of `(∂^2 + 1)` on slowly varying envelopes and
separable stationary fields, and second-derivative calculus for hyperbolic `Q`-ball profiles.

## Main declarations

* `Papers.arxiv_2502_09136.lorentzTheta`, `Papers.arxiv_2502_09136.lorentzThetaBar`:
  characteristic variables `θ = q x - \sqrt{q^2 + 1} t` and `\bar{θ} = \sqrt{q^2 + 1} x - q t`.
* `Papers.arxiv_2502_09136.dAlembertian_comp_lorentz`,
  `Papers.arxiv_2502_09136.kleinGordonOp_mul_cexp_harmonic`,
  `Papers.arxiv_2502_09136.kleinGordonOp_mul_cexp_lorentz`,
  `Papers.arxiv_2502_09136.kleinGordonOp_cexp_harmonic`:
  Lorentz invariance of `∂^2` and exact secular action
  `(∂^2 + 1)(S exp(i θ)) = (rgSecularOp S) exp(i θ)`.
* `Papers.arxiv_2502_09136.dAlembertian_separable_real_complex`,
  `Papers.arxiv_2502_09136.dAlembertian_separable_real`,
  `Papers.arxiv_2502_09136.kleinGordonOp_real_mul_cexp_time`,
  `Papers.arxiv_2502_09136.kleinGordonOp_real_mul_cos_time`:
  separation of variables for complex `Q`-balls `f(x) exp(i ω t)` and
  real oscillons `f(x) cos(ω t)`.
* `Papers.arxiv_2502_09136.secondDeriv_inv_cosh_mul`,
  `Papers.arxiv_2502_09136.secondDeriv_cosh_rpow`, `contDiff_tanh_mul`, `sqrt_sq_add_one_sq`:
  regularity and second-derivative identities for `1 / \cosh(a x)` and `\cosh(a x)^p`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Sections 3, 5, and 6:
  characteristic coordinates (Eqs. 359, 371), secular PDE operator (Eqs. 375–380, 1015–1020),
  and stationary `Q`-ball radial ODEs (Eqs. 462, 505, 581, 1094).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma diffAt_fst' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (s, y)) x :=
  (hF (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma diffAt_snd' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (x, s)) y :=
  (hF (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)

private lemma partialFst_const_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {F G : ℝ × ℝ → E} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (p : ℝ × ℝ) :
    partialFst (fun r ↦ a • F r + b • G r) p = a • partialFst F p + b • partialFst G p := by
  have ha := @partialFst_add _ _ _ (fun r ↦ a • F r) (fun r ↦ b • G r) p
    ((diffAt_fst' hF p.1 p.2).const_smul a) ((diffAt_fst' hG p.1 p.2).const_smul b)
  simpa [partialFst_const_smul] using ha

private lemma partialSnd_const_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) {F G : ℝ × ℝ → E} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (p : ℝ × ℝ) :
    partialSnd (fun r ↦ a • F r + b • G r) p = a • partialSnd F p + b • partialSnd G p := by
  have ha := @partialSnd_add _ _ _ (fun r ↦ a • F r) (fun r ↦ b • G r) p
    ((diffAt_snd' hF p.1 p.2).const_smul a) ((diffAt_snd' hG p.1 p.2).const_smul b)
  simpa [partialSnd_const_smul] using ha

private lemma contDiff2_to_1' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 f :=
  hf.of_le (by norm_num)

/-! ### 1. Lorentz Characteristic Coordinates and Harmonic Action -/

section LorentzAndHarmonics

/-- Characteristic phase variable `θ(x, t) = q x - \sqrt{q^2 + 1} t` (Eq. 359). -/
def lorentzTheta (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  q * p.1 - Real.sqrt (q ^ 2 + 1) * p.2

/-- Auxiliary characteristic variable `\bar{θ}(x, t) = \sqrt{q^2 + 1} x - q t` (Eq. 371). -/
def lorentzThetaBar (q : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (q ^ 2 + 1) * p.1 - q * p.2

theorem lorentzTheta_def (q : ℝ) (p : ℝ × ℝ) :
    lorentzTheta q p = q * p.1 - Real.sqrt (q ^ 2 + 1) * p.2 := rfl

theorem lorentzThetaBar_def (q : ℝ) (p : ℝ × ℝ) :
    lorentzThetaBar q p = Real.sqrt (q ^ 2 + 1) * p.1 - q * p.2 := rfl

@[simp]
theorem lorentzTheta_apply (q : ℝ) (p : ℝ × ℝ) :
    lorentzTheta q p = q * p.1 - Real.sqrt (q ^ 2 + 1) * p.2 := rfl

@[simp]
theorem lorentzThetaBar_apply (q : ℝ) (p : ℝ × ℝ) :
    lorentzThetaBar q p = Real.sqrt (q ^ 2 + 1) * p.1 - q * p.2 := rfl

theorem contDiff_lorentzTheta (q : ℝ) : ContDiff ℝ ⊤ (lorentzTheta q) := by
  unfold lorentzTheta; fun_prop

theorem contDiff_lorentzThetaBar (q : ℝ) : ContDiff ℝ ⊤ (lorentzThetaBar q) := by
  unfold lorentzThetaBar; fun_prop

theorem sqrt_sq_add_one_sq (q : ℝ) : Real.sqrt (q ^ 2 + 1) ^ 2 = q ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

theorem partialX_comp_lorentz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    partialX (fun r ↦ F (lorentzTheta q r, lorentzThetaBar q r)) p =
      q • partialX F (lorentzTheta q p, lorentzThetaBar q p) +
        Real.sqrt (q ^ 2 + 1) • partialT F (lorentzTheta q p, lorentzThetaBar q p) := by
  have h1 : HasDerivAt (fun x ↦ lorentzTheta q (x, p.2)) q p.1 := by
    have h0 := ((hasDerivAt_id p.1).const_mul q).sub_const (Real.sqrt (q ^ 2 + 1) * p.2)
    exact h0.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ lorentzThetaBar q (x, p.2)) (Real.sqrt (q ^ 2 + 1)) p.1 := by
    have h0 := ((hasDerivAt_id p.1).const_mul (Real.sqrt (q ^ 2 + 1))).sub_const (q * p.2)
    exact h0.congr_deriv (by ring)
  have hc := hasDerivAt_comp_curve isOpen_univ (hF.contDiffOn) (mem_univ _) h1 h2
  rw [partialX_apply, partialT_apply]
  exact hc.deriv

theorem partialT_comp_lorentz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) {F : ℝ × ℝ → E} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    partialT (fun r ↦ F (lorentzTheta q r, lorentzThetaBar q r)) p =
      (-Real.sqrt (q ^ 2 + 1)) • partialX F (lorentzTheta q p, lorentzThetaBar q p) +
        (-q) • partialT F (lorentzTheta q p, lorentzThetaBar q p) := by
  have h1 : HasDerivAt (fun y ↦ lorentzTheta q (p.1, y)) (-Real.sqrt (q ^ 2 + 1)) p.2 := by
    have h0 := (hasDerivAt_const p.2 (q * p.1)).sub
      ((hasDerivAt_id p.2).const_mul (Real.sqrt (q ^ 2 + 1)))
    exact h0.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ lorentzThetaBar q (p.1, y)) (-q) p.2 := by
    have h0 := (hasDerivAt_const p.2 (Real.sqrt (q ^ 2 + 1) * p.1)).sub
      ((hasDerivAt_id p.2).const_mul q)
    exact h0.congr_deriv (by ring)
  have hc := hasDerivAt_comp_curve isOpen_univ (hF.contDiffOn) (mem_univ _) h1 h2
  rw [partialT_apply, partialX_apply]
  exact hc.deriv

/-- Lorentz invariance of `(1 + 1)`D wave operator under `(x, t) ↦ (θ, \bar{θ})`:
`∂_t^2 (F(θ, \bar{θ})) - ∂_x^2 (F(θ, \bar{θ})) = ∂_1^2 F(θ, \bar{θ}) - ∂_2^2 F(θ, \bar{θ})`. -/
theorem dAlembertian_comp_lorentz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) {F : ℝ × ℝ → E} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    dAlembertian (fun r ↦ F (lorentzTheta q r, lorentzThetaBar q r)) p =
      partialX (partialX F) (lorentzTheta q p, lorentzThetaBar q p) -
        partialT (partialT F) (lorentzTheta q p, lorentzThetaBar q p) := by
  have hF1 : ContDiff ℝ 1 F := contDiff2_to_1' hF
  have hFx : ContDiff ℝ 1 (partialX F) := contDiff_partialX (n := 1) hF
  have hFt : ContDiff ℝ 1 (partialT F) := contDiff_partialT (n := 1) hF
  let c : ℝ × ℝ → ℝ × ℝ := fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)
  have hpx : partialX (fun r ↦ F (c r)) =
      fun r ↦ q • partialX F (c r) + Real.sqrt (q ^ 2 + 1) • partialT F (c r) := by
    ext r; exact partialX_comp_lorentz q hF1 r
  have hpt : partialT (fun r ↦ F (c r)) =
      fun r ↦ (-Real.sqrt (q ^ 2 + 1)) • partialX F (c r) + (-q) • partialT F (c r) := by
    ext r; exact partialT_comp_lorentz q hF1 r
  have hc : ContDiff ℝ 1 c := ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le
    (by simp)
  have hFxc : Differentiable ℝ (fun r ↦ partialX F (c r)) :=
    (hFx.comp hc).differentiable (by norm_num)
  have hFtc : Differentiable ℝ (fun r ↦ partialT F (c r)) :=
    (hFt.comp hc).differentiable (by norm_num)
  have hxx : partialX (partialX (fun r ↦ F (c r))) p =
      q • partialX (fun r ↦ partialX F (c r)) p +
        Real.sqrt (q ^ 2 + 1) • partialX (fun r ↦ partialT F (c r)) p := by
    rw [hpx, partialX_apply, partialX_apply, partialX_apply]
    exact partialFst_const_smul_add q (Real.sqrt (q ^ 2 + 1)) hFxc hFtc p
  have htt : partialT (partialT (fun r ↦ F (c r))) p =
      (-Real.sqrt (q ^ 2 + 1)) • partialT (fun r ↦ partialX F (c r)) p +
        (-q) • partialT (fun r ↦ partialT F (c r)) p := by
    rw [hpt, partialT_apply, partialT_apply, partialT_apply]
    exact partialSnd_const_smul_add (-Real.sqrt (q ^ 2 + 1)) (-q) hFxc hFtc p
  rw [dAlembertian_apply, htt, hxx,
    partialT_comp_lorentz q hFx p, partialT_comp_lorentz q hFt p,
    partialX_comp_lorentz q hFx p, partialX_comp_lorentz q hFt p]
  have hmix : partialT (partialX F) (c p) = partialX (partialT F) (c p) :=
    (partialFst_partialSnd_eq_partialSnd_partialFst
      isOpen_univ hF.contDiffOn (mem_univ (c p))).symm
  simp only [smul_add, smul_smul]
  rw [hmix, ← sub_eq_zero]
  match_scalars <;> ring_nf <;> rw [Real.sq_sqrt (by positivity)] <;> ring

/-- Action of `(∂^2 + 1)` on a slowly varying envelope `S(θ, \bar{θ}) exp(i k θ)` (Eqs. 375–380,
1015–1020):
`(∂^2 + 1)(S(θ, \bar{θ}) exp(i k θ))` equals
`(∂_1^2 S - ∂_2^2 S + 2 i k ∂_1 S + (1 - k^2) S) exp(i k θ)`. -/
theorem kleinGordonOp_mul_cexp_harmonic (k : ℤ) (q : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (p : ℝ × ℝ) :
    kleinGordonOp (fun r ↦ S (lorentzTheta q r, lorentzThetaBar q r) *
        Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q r : ℂ))) p =
      (partialX (partialX S) (lorentzTheta q p, lorentzThetaBar q p) -
          partialT (partialT S) (lorentzTheta q p, lorentzThetaBar q p) +
          2 * (k : ℂ) * Complex.I * partialX S (lorentzTheta q p, lorentzThetaBar q p) +
          (1 - (k : ℂ) ^ 2) * S (lorentzTheta q p, lorentzThetaBar q p)) *
        Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  let E (r : ℝ × ℝ) : ℂ := S r * Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ))
  have hE : ContDiff ℝ 2 E := by
    have hre : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ (r.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ (k : ℂ) * Complex.I * (r.1 : ℂ)) :=
      contDiff_const.mul hre
    exact hS.mul (Complex.contDiff_exp.comp h1)
  have hcomp : (fun r ↦ S (lorentzTheta q r, lorentzThetaBar q r) *
      Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q r : ℂ))) =
      fun r ↦ E (lorentzTheta q r, lorentzThetaBar q r) := rfl
  rw [hcomp, kleinGordonOp_apply, dAlembertian_comp_lorentz q hE p]
  let c := (lorentzTheta q p, lorentzThetaBar q p)
  have hS1 : Differentiable ℝ S := (contDiff2_to_1' hS).differentiable (by norm_num)
  have hSx : Differentiable ℝ (partialX S) :=
    (contDiff_partialX (n := 1) hS).differentiable (by norm_num)
  have hSt : Differentiable ℝ (partialT S) :=
    (contDiff_partialT (n := 1) hS).differentiable (by norm_num)
  have hexp_x (r : ℝ × ℝ) : HasDerivAt
      (fun x : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)))
      ((k : ℂ) * Complex.I * Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ))) r.1 := by
    have hd : HasDerivAt (fun x : ℝ ↦ (k : ℂ) * Complex.I * (x : ℂ))
        ((k : ℂ) * Complex.I) r.1 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r.1 (hasDerivAt_id r.1)).const_mul
        ((k : ℂ) * Complex.I)
    simpa [mul_comm] using hd.cexp
  have hEx : partialX E = fun r ↦
      (partialX S r + (k : ℂ) * Complex.I * S r) *
        Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ)) := by
    ext r
    have h1 : HasDerivAt (fun x ↦ S (x, r.2)) (partialX S r) r.1 :=
      (diffAt_fst' hS1 r.1 r.2).hasDerivAt
    have hd : HasDerivAt (fun x ↦ S (x, r.2) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)))
        ((partialX S r + (k : ℂ) * Complex.I * S r) *
          Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ))) r.1 :=
      (h1.mul (hexp_x r)).congr_deriv (by ring)
    exact hd.deriv
  have hEt : partialT E = fun r ↦
      partialT S r * Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ)) := by
    ext r
    have h1 : HasDerivAt (fun y ↦ S (r.1, y)) (partialT S r) r.2 :=
      (diffAt_snd' hS1 r.1 r.2).hasDerivAt
    exact (h1.mul_const (Complex.exp ((k : ℂ) * Complex.I * (r.1 : ℂ)))).deriv
  have hExx : partialX (partialX E) c =
      (partialX (partialX S) c + 2 * (k : ℂ) * Complex.I * partialX S c -
          (k : ℂ) ^ 2 * S c) *
        Complex.exp ((k : ℂ) * Complex.I * (c.1 : ℂ)) := by
    rw [hEx]
    have h1 : HasDerivAt (fun x ↦ partialX S (x, c.2) + (k : ℂ) * Complex.I * S (x, c.2))
        (partialX (partialX S) c + (k : ℂ) * Complex.I * partialX S c) c.1 :=
      (diffAt_fst' hSx c.1 c.2).hasDerivAt.add
        ((diffAt_fst' hS1 c.1 c.2).hasDerivAt.const_mul ((k : ℂ) * Complex.I))
    have hd : HasDerivAt
        (fun x ↦ (partialX S (x, c.2) + (k : ℂ) * Complex.I * S (x, c.2)) *
          Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)))
        ((partialX (partialX S) c + 2 * (k : ℂ) * Complex.I * partialX S c -
          (k : ℂ) ^ 2 * S c) *
          Complex.exp ((k : ℂ) * Complex.I * (c.1 : ℂ))) c.1 := by
      refine (h1.mul (hexp_x c)).congr_deriv ?_
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf
      rw [hi2]
      ring
    exact hd.deriv
  have hEtt : partialT (partialT E) c =
      partialT (partialT S) c * Complex.exp ((k : ℂ) * Complex.I * (c.1 : ℂ)) := by
    rw [hEt]
    have h1 : HasDerivAt (fun y ↦ partialT S (c.1, y)) (partialT (partialT S) c) c.2 :=
      (diffAt_snd' hSt c.1 c.2).hasDerivAt
    exact (h1.mul_const (Complex.exp ((k : ℂ) * Complex.I * (c.1 : ℂ)))).deriv
  rw [hExx, hEtt]
  simp only [E, c]
  ring

/-- Secular envelope theorem (Eq. 375–380):
`(∂^2 + 1)(S(θ, \bar{θ}) exp(i θ)) = rgSecularOp S (θ, \bar{θ}) * exp(i θ)`. -/
theorem kleinGordonOp_mul_cexp_lorentz (q : ℝ) {S : ℝ × ℝ → ℂ} (hS : ContDiff ℝ 2 S)
    (p : ℝ × ℝ) :
    kleinGordonOp (fun r ↦ S (lorentzTheta q r, lorentzThetaBar q r) *
        Complex.exp (Complex.I * (lorentzTheta q r : ℂ))) p =
      rgSecularOp S (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
  have h := kleinGordonOp_mul_cexp_harmonic 1 q hS p
  simpa [rgSecularOp_apply] using h

/-- Plane-wave harmonic eigenvalue identity:
`(∂^2 + 1)(exp(i k θ)) = (1 - k^2) * exp(i k θ)`. -/
theorem kleinGordonOp_cexp_harmonic (k : ℤ) (q : ℝ) (p : ℝ × ℝ) :
    kleinGordonOp (fun r ↦ Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q r : ℂ))) p =
      (1 - (k : ℂ) ^ 2) * Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h := kleinGordonOp_mul_cexp_harmonic k q (contDiff_const (c := (1 : ℂ))) p
  have hx : partialX (fun _ : ℝ × ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := funext (partialX_const 1)
  have ht : partialT (fun _ : ℝ × ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := funext (partialT_const 1)
  rw [hx, ht] at h
  simpa using h

end LorentzAndHarmonics

/-! ### 2. Separable Products and Hyperbolic Soliton Profile Calculus -/

section SeparableAndHyperbolic

theorem dAlembertian_separable_real_complex {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    dAlembertian (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * g r.2) p =
      (f p.1 : ℂ) * deriv (deriv g) p.2 - ((deriv (deriv f) p.1 : ℝ) : ℂ) * g p.2 := by
  have hf1 : Differentiable ℝ f := (contDiff2_to_1' hf).differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := (contDiff2_to_1' hg).differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg2 : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hpx : partialX (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * g r.2) =
      fun r : ℝ × ℝ ↦ ((deriv f r.1 : ℝ) : ℂ) * g r.2 := by
    ext r
    have hfd : HasDerivAt f (deriv f r.1) r.1 := (hf1 r.1).hasDerivAt
    have hd : HasDerivAt (fun x ↦ (f x : ℂ)) ((deriv f r.1 : ℝ) : ℂ) r.1 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r.1 hfd).congr_deriv (by simp)
    simpa [partialX_apply, partialFst_def] using (hd.mul_const (g r.2)).deriv
  have hpt : partialT (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * g r.2) =
      fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * deriv g r.2 := by
    ext r
    simp [partialT_apply, partialSnd_def, ((hg1 r.2).hasDerivAt.const_mul (f r.1 : ℂ)).deriv]
  have hxx : partialX (partialX (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * g r.2)) p =
      ((deriv (deriv f) p.1 : ℝ) : ℂ) * g p.2 := by
    rw [hpx]
    have hfd : HasDerivAt (deriv f) (deriv (deriv f) p.1) p.1 := (hf2 p.1).hasDerivAt
    have hd : HasDerivAt (fun x ↦ ((deriv f x : ℝ) : ℂ)) ((deriv (deriv f) p.1 : ℝ) : ℂ) p.1 :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hfd).congr_deriv (by simp)
    simpa [partialX_apply, partialFst_def] using (hd.mul_const (g p.2)).deriv
  have htt : partialT (partialT (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * g r.2)) p =
      (f p.1 : ℂ) * deriv (deriv g) p.2 := by
    rw [hpt]
    simp [partialT_apply, partialSnd_def, ((hg2 p.2).hasDerivAt.const_mul (f p.1 : ℂ)).deriv]
  rw [dAlembertian_apply, htt, hxx]

theorem dAlembertian_separable_real {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    dAlembertian (fun r : ℝ × ℝ ↦ f r.1 * g r.2) p =
      f p.1 * deriv (deriv g) p.2 - deriv (deriv f) p.1 * g p.2 := by
  have hgC : ContDiff ℝ 2 (fun y : ℝ ↦ (g y : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have h := dAlembertian_separable_real_complex hf hgC p
  have h1 : (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * (g r.2 : ℂ)) =
      fun r : ℝ × ℝ ↦ ((f r.1 * g r.2 : ℝ) : ℂ) := by
    ext r; simp [Complex.ofReal_mul]
  rw [h1, dAlembertian_ofReal] at h
  have hdg : deriv (fun y : ℝ ↦ (g y : ℂ)) = fun y : ℝ ↦ ((deriv g y : ℝ) : ℂ) := by
    ext y
    have hgd : HasDerivAt g (deriv g y) y :=
      ((contDiff2_to_1' hg).differentiable (by norm_num) y).hasDerivAt
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hgd).congr_deriv (by simp)).deriv
  have hddg : deriv (deriv (fun y : ℝ ↦ (g y : ℂ))) p.2 = ((deriv (deriv g) p.2 : ℝ) : ℂ) := by
    rw [hdg]
    have hgd2 : HasDerivAt (fun s : ℝ ↦ deriv g s) (deriv (deriv g) p.2) p.2 :=
      (hg.differentiable_deriv_two p.2).hasDerivAt
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 hgd2).congr_deriv (by simp)).deriv
  rw [hddg] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sub, Complex.ofReal_mul] using h)

/-- Klein–Gordon action on a stationary complex ansatz `f(x) exp(i w t)`:
`(∂^2 + 1)(f(x) exp(i w t)) = ((1 - w^2) f(x) - f''(x)) exp(i w t)`. -/
theorem kleinGordonOp_real_mul_cexp_time {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (w : ℝ) (p : ℝ × ℝ) :
    kleinGordonOp (fun r : ℝ × ℝ ↦ (f r.1 : ℂ) * Complex.exp (Complex.I * (w * r.2 : ℂ))) p =
      (((1 - w ^ 2) * f p.1 - deriv (deriv f) p.1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (w * p.2 : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (w * t : ℂ))
  have hg : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ Complex.I * (w * (t : ℂ))) :=
      contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact Complex.contDiff_exp.comp h1
  have hdg1 (t : ℝ) : HasDerivAt g (Complex.I * (w : ℂ) * g t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
      simpa using (hasDerivAt_id t).const_mul w
    have h2 : HasDerivAt (fun s : ℝ ↦ ((w * s : ℝ) : ℂ)) (w : ℂ) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.I * ((w * s : ℝ) : ℂ)) (Complex.I * (w : ℂ)) t :=
      h2.const_mul Complex.I
    have hge : (fun s : ℝ ↦ Complex.exp (Complex.I * ((w * s : ℝ) : ℂ))) = g := by
      ext s; simp [g]
    rw [← hge]
    exact hd.cexp.congr_deriv (by simp; ring)
  have hdg : deriv g = fun t ↦ Complex.I * (w : ℂ) * g t := by
    ext t; exact (hdg1 t).deriv
  have hddg : deriv (deriv g) p.2 = -((w : ℂ) ^ 2) * g p.2 := by
    rw [hdg]
    have hd2 := (hdg1 p.2).const_mul (Complex.I * (w : ℂ))
    rw [hd2.deriv]
    calc
      Complex.I * (w : ℂ) * (Complex.I * (w : ℂ) * g p.2)
        = (Complex.I ^ 2) * ((w : ℂ) ^ 2) * g p.2 := by ring
      _ = -((w : ℂ) ^ 2) * g p.2 := by rw [Complex.I_sq]; ring
  rw [kleinGordonOp_apply, dAlembertian_separable_real_complex hf hg p, hddg]
  simp only [g, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow]
  ring

/-- Klein–Gordon action on a standing real wave `f(x) cos(w t)`:
`(∂^2 + 1)(f(x) cos(w t)) = ((1 - w^2) f(x) - f''(x)) cos(w t)`. -/
theorem kleinGordonOp_real_mul_cos_time {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (w : ℝ) (p : ℝ × ℝ) :
    kleinGordonOp (fun r : ℝ × ℝ ↦ f r.1 * Real.cos (w * r.2)) p =
      ((1 - w ^ 2) * f p.1 - deriv (deriv f) p.1) * Real.cos (w * p.2) := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (w * t)
  have hg : ContDiff ℝ 2 g := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hdg1 (t : ℝ) : HasDerivAt g (-w * Real.sin (w * t)) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ w * s) w t := by
      simpa using (hasDerivAt_id t).const_mul w
    exact ((Real.hasDerivAt_cos (w * t)).comp t hmul).congr_deriv (by ring)
  have hdg : deriv g = fun t ↦ -w * Real.sin (w * t) := by
    ext t; exact (hdg1 t).deriv
  have hddg : deriv (deriv g) p.2 = -(w ^ 2) * Real.cos (w * p.2) := by
    rw [hdg]
    have hmul : HasDerivAt (fun s : ℝ ↦ w * s) w p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul w
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin (w * t)) (w * Real.cos (w * p.2)) p.2 :=
      ((Real.hasDerivAt_sin (w * p.2)).comp p.2 hmul).congr_deriv (by ring)
    rw [(hs.const_mul (-w)).deriv]
    ring
  rw [kleinGordonOp_apply, dAlembertian_separable_real hf hg p, hddg]
  simp only [g]
  ring

theorem contDiff_inv_cosh_mul (a : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (Real.cosh (a * x))⁻¹) :=
  (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv
    (fun x ↦ (Real.cosh_pos (a * x)).ne')

theorem contDiff_tanh_mul (a : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.tanh (a * x)) :=
  Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)

theorem hasDerivAt_inv_cosh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh (a * y))⁻¹)
      (-a * Real.tanh (a * x) * (Real.cosh (a * x))⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_inv_cosh (a * x)).comp x h1).congr_deriv (by ring)

theorem hasDerivAt_tanh_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.tanh (a * y))
      (a * (Real.cosh (a * x))⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_tanh (a * x)).comp x h1).congr_deriv (by ring)

theorem secondDeriv_inv_cosh_mul (a x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ (Real.cosh (a * y))⁻¹)) x =
      a ^ 2 * (Real.cosh (a * x))⁻¹ - 2 * a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 3 := by
  have hd : deriv (fun y : ℝ ↦ (Real.cosh (a * y))⁻¹) =
      fun y ↦ -a * Real.tanh (a * y) * (Real.cosh (a * y))⁻¹ := by
    ext y; exact (hasDerivAt_inv_cosh_mul a y).deriv
  rw [hd]
  have h1 : HasDerivAt (fun y : ℝ ↦ -a * Real.tanh (a * y))
      (-a * (a * (Real.cosh (a * x))⁻¹ ^ 2)) x :=
    (hasDerivAt_tanh_mul a x).const_mul (-a)
  have h2 : HasDerivAt (fun y ↦ -a * Real.tanh (a * y) * (Real.cosh (a * y))⁻¹)
      (-a * (a * (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x))⁻¹ +
        -a * Real.tanh (a * x) * (-a * Real.tanh (a * x) * (Real.cosh (a * x))⁻¹)) x :=
    h1.mul (hasDerivAt_inv_cosh_mul a x)
  rw [h2.deriv]
  have ht : Real.tanh (a * x) ^ 2 = 1 - (Real.cosh (a * x))⁻¹ ^ 2 := by
    have h0 := Real.one_sub_tanh_sq (a * x)
    rw [one_div, ← inv_pow] at h0
    linarith
  calc
    -a * (a * (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x))⁻¹ +
        -a * Real.tanh (a * x) * (-a * Real.tanh (a * x) * (Real.cosh (a * x))⁻¹)
      = -a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 3 +
          a ^ 2 * Real.tanh (a * x) ^ 2 * (Real.cosh (a * x))⁻¹ := by ring
    _ = -a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 3 +
          a ^ 2 * (1 - (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x))⁻¹ := by rw [ht]
    _ = a ^ 2 * (Real.cosh (a * x))⁻¹ - 2 * a ^ 2 * (Real.cosh (a * x))⁻¹ ^ 3 := by ring

theorem contDiff_cosh_rpow (a p : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (Real.cosh (a * x)) ^ p) :=
  (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).rpow contDiff_const
    (by intro x; simp [(Real.cosh_pos _).ne'])

theorem hasDerivAt_cosh_rpow (a p x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.cosh (a * y)) ^ p)
      (p * a * Real.tanh (a * x) * (Real.cosh (a * x)) ^ p) x := by
  have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (a * y)) (a * Real.sinh (a * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cosh (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  have hr : HasDerivAt (fun z : ℝ ↦ z ^ p)
      (p * (Real.cosh (a * x)) ^ (p - 1)) (Real.cosh (a * x)) :=
    Real.hasDerivAt_rpow_const (Or.inl (Real.cosh_pos (a * x)).ne')
  have hpos : 0 < Real.cosh (a * x) := Real.cosh_pos (a * x)
  have hrp : (Real.cosh (a * x)) ^ (p - 1) * Real.cosh (a * x) = (Real.cosh (a * x)) ^ p := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  have hsh : Real.sinh (a * x) = Real.tanh (a * x) * Real.cosh (a * x) := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hpos.ne']
  refine (hr.comp x hc).congr_deriv ?_
  calc
    p * (Real.cosh (a * x)) ^ (p - 1) * (a * Real.sinh (a * x))
      = p * a * Real.tanh (a * x) * ((Real.cosh (a * x)) ^ (p - 1) * Real.cosh (a * x)) := by
        rw [hsh]; ring
    _ = p * a * Real.tanh (a * x) * (Real.cosh (a * x)) ^ p := by rw [hrp]

theorem secondDeriv_cosh_rpow (a p x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ (Real.cosh (a * y)) ^ p)) x =
      p ^ 2 * a ^ 2 * (Real.cosh (a * x)) ^ p -
        p * (p - 1) * a ^ 2 * (Real.cosh (a * x)) ^ (p - 2) := by
  have hd : deriv (fun y : ℝ ↦ (Real.cosh (a * y)) ^ p) =
      fun y ↦ p * a * Real.tanh (a * y) * (Real.cosh (a * y)) ^ p := by
    ext y; exact (hasDerivAt_cosh_rpow a p y).deriv
  rw [hd]
  have h1 : HasDerivAt (fun y : ℝ ↦ p * a * Real.tanh (a * y))
      (p * a * (a * (Real.cosh (a * x))⁻¹ ^ 2)) x :=
    (hasDerivAt_tanh_mul a x).const_mul (p * a)
  have h2 : HasDerivAt (fun y ↦ p * a * Real.tanh (a * y) * (Real.cosh (a * y)) ^ p)
      (p * a * (a * (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x)) ^ p +
        p * a * Real.tanh (a * x) * (p * a * Real.tanh (a * x) * (Real.cosh (a * x)) ^ p)) x :=
    h1.mul (hasDerivAt_cosh_rpow a p x)
  rw [h2.deriv]
  have hpos : 0 < Real.cosh (a * x) := Real.cosh_pos (a * x)
  have hrp2 : (Real.cosh (a * x)) ^ (p - 2) * Real.cosh (a * x) ^ 2 = (Real.cosh (a * x)) ^ p := by
    have hsq : Real.cosh (a * x) ^ 2 = (Real.cosh (a * x)) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_add hpos, sub_add_cancel]
  have hinv2 : (Real.cosh (a * x))⁻¹ ^ 2 * (Real.cosh (a * x)) ^ p =
      (Real.cosh (a * x)) ^ (p - 2) := by
    rw [← hrp2]
    field_simp [hpos.ne']
  have ht : Real.tanh (a * x) ^ 2 = 1 - (Real.cosh (a * x))⁻¹ ^ 2 := by
    have h0 := Real.one_sub_tanh_sq (a * x)
    rw [one_div, ← inv_pow] at h0
    linarith
  calc
    p * a * (a * (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x)) ^ p +
        p * a * Real.tanh (a * x) * (p * a * Real.tanh (a * x) * (Real.cosh (a * x)) ^ p)
      = p * a ^ 2 * ((Real.cosh (a * x))⁻¹ ^ 2 * (Real.cosh (a * x)) ^ p) +
          p ^ 2 * a ^ 2 * Real.tanh (a * x) ^ 2 * (Real.cosh (a * x)) ^ p := by ring
    _ = p * a ^ 2 * (Real.cosh (a * x)) ^ (p - 2) +
          p ^ 2 * a ^ 2 * (1 - (Real.cosh (a * x))⁻¹ ^ 2) * (Real.cosh (a * x)) ^ p := by
        rw [hinv2, ht]
    _ = p ^ 2 * a ^ 2 * (Real.cosh (a * x)) ^ p +
          p * a ^ 2 * (Real.cosh (a * x)) ^ (p - 2) -
          p ^ 2 * a ^ 2 * ((Real.cosh (a * x))⁻¹ ^ 2 * (Real.cosh (a * x)) ^ p) := by ring
    _ = p ^ 2 * a ^ 2 * (Real.cosh (a * x)) ^ p -
          p * (p - 1) * a ^ 2 * (Real.cosh (a * x)) ^ (p - 2) := by
        rw [hinv2]; ring

end SeparableAndHyperbolic

end Papers.arxiv_2502_09136
