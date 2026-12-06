module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.RelativisticVelocity
public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial Momentum IBP Vector Field and 3D Divergence Identity (`arXiv:2509.08072v1`)

Explicit closed-form radial integration-by-parts vector field
$w_\theta(p) = [D v_{c,\theta}(p)]^{-1}(p - v_c(p)) = \psi_{c,\theta}(p)\,p$, its exact
nonnegative momentum divergence $\nabla_p \cdot w_\theta(p)$, $O(c^{-2} \langle p \rangle^4)$
and $O(c^{-2} \langle p \rangle^3)$ uniform bounds, coordinate Fréchet derivatives, and 3D
coordinate integration-by-parts vanishing on $\mathbb{R}^3$.

## Main declarations

- `nrIBPCoeff`, `nrIBPVec`, `nrIBPDiv`: scalar radial multiplier, radial IBP vector field
  $w_\theta(p)$, and exact momentum divergence $\nabla_p \cdot w_\theta(p)$.
- `interpVelocityDeriv_nrIBPVec`: eigenvector identity
  $D v_{c,\theta}(p)(w_\theta(p)) = p - v_c(p)$.
- `norm_nrIBPVec_le`, `nrIBPDiv_nonneg`, `nrIBPDiv_le`: uniform-in-$\theta \in [0, 1]$ and
  uniform-in-$c \ge 1$ bounds for $\|w_\theta(p)\|$ and $\nabla_p \cdot w_\theta(p)$.
- `continuousOn_nrIBPCoeff`, `continuousOn_nrIBPVec`, `continuousOn_nrIBPDiv`,
  `hasFDerivAt_nrIBPVec_coord`, `sum_fderiv_nrIBPVec_coord_eq`,
  `norm_fderiv_nrIBPVec_coord_single_le`, `continuous_fderiv_nrIBPVec_coord`,
  `integral_fderiv_single_eq_zero`: regularity, coordinate derivative bounds, and 3D IBP lemma.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
- Section 5 (Lemma 5.3, lines 1162--1193): Step 1 radial
  momentum integration-by-parts field $w_\theta(p)$ and its divergence.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Radial Momentum IBP Vector Field, Divergence, and Regularity -/

section RadialIBP

section IBPDefs
variable (c : WithTop ℝ) (θ : ℝ) (p : E3)

/-- Scalar radial multiplier
$\psi_{c,\theta}(p) = \frac{1 - \gamma_c(p)^{-1}}{\theta \gamma_c(p)^{-3} + (1 - \theta)}$
defining the radial IBP vector field $w_\theta(p) = \psi_{c,\theta}(p) p$. -/
@[expose, nolint defsWithUnderscore] def nrIBPCoeff : ℝ :=
  (1 - (KineticTransport.lorentzFactor c p)⁻¹) /
    (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ))

lemma nrIBPCoeff_def : nrIBPCoeff c θ = fun p : E3 ↦
    (1 - (KineticTransport.lorentzFactor c p)⁻¹) /
      (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) := rfl

@[simp, grind =] lemma nrIBPCoeff_apply :
    nrIBPCoeff c θ p = (1 - (KineticTransport.lorentzFactor c p)⁻¹) /
      (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) := rfl

/-- Explicit closed-form radial IBP vector field
$w_\theta(p) = [D v_{c,\theta}(p)]^{-1}(p - v_c(p)) = \psi_{c,\theta}(p) p$. -/
@[expose, nolint defsWithUnderscore] def nrIBPVec : E3 := nrIBPCoeff c θ p • p

lemma nrIBPVec_def : nrIBPVec c θ = fun p : E3 ↦ nrIBPCoeff c θ p • p := rfl

@[simp, grind =] lemma nrIBPVec_apply : nrIBPVec c θ p = nrIBPCoeff c θ p • p := rfl

/-- Exact nonnegative momentum divergence $\nabla_p \cdot w_\theta(p)$ for $\theta \in [0, 1]$. -/
@[expose, nolint defsWithUnderscore] def nrIBPDiv : ℝ :=
  let γ := KineticTransport.lorentzFactor c p
  let a := KineticTransport.invSpeedSq c
  let d := θ / γ ^ 3 + (1 - θ)
  a * ‖p‖ ^ 2 / (γ ^ 3 * d) + 3 * θ * a * (1 - γ⁻¹) * ‖p‖ ^ 2 / (γ ^ 5 * d ^ 2) +
    3 * (1 - γ⁻¹) / d

lemma nrIBPDiv_def : nrIBPDiv c θ = fun p : E3 ↦
    let γ := KineticTransport.lorentzFactor c p
    let a := KineticTransport.invSpeedSq c
    let d := θ / γ ^ 3 + (1 - θ)
    a * ‖p‖ ^ 2 / (γ ^ 3 * d) + 3 * θ * a * (1 - γ⁻¹) * ‖p‖ ^ 2 / (γ ^ 5 * d ^ 2) +
      3 * (1 - γ⁻¹) / d := rfl

@[simp, grind =] lemma nrIBPDiv_apply :
    nrIBPDiv c θ p =
      let γ := KineticTransport.lorentzFactor c p
      let a := KineticTransport.invSpeedSq c
      let d := θ / γ ^ 3 + (1 - θ)
      a * ‖p‖ ^ 2 / (γ ^ 3 * d) + 3 * θ * a * (1 - γ⁻¹) * ‖p‖ ^ 2 / (γ ^ 5 * d ^ 2) +
        3 * (1 - γ⁻¹) / d := rfl
end IBPDefs

private lemma lorentz_denom_ge {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    (KineticTransport.lorentzFactor c p)⁻¹ ^ 3 ≤
      θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) := by
  set γ := KineticTransport.lorentzFactor c p
  have hγ1 : 1 ≤ γ := KineticTransport.one_le_lorentzFactor c p
  have hγ0 : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hinv3 : γ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hγ0.le) (inv_le_one_of_one_le₀ hγ1)
  have hmul : (1 - θ) * γ⁻¹ ^ 3 ≤ 1 - θ :=
    mul_le_of_le_one_right (sub_nonneg.mpr hθ1) hinv3
  rw [div_eq_mul_inv, ← inv_pow]
  linarith

private lemma lorentz_denom_pos {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    0 < θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) :=
  (pow_pos (inv_pos.mpr (KineticTransport.lorentzFactor_pos c p)) 3).trans_le
    (lorentz_denom_ge hθ1 p)

private lemma one_sub_inv_lorentz_eq (c : WithTop ℝ) (p : E3) :
    1 - (KineticTransport.lorentzFactor c p)⁻¹ =
      KineticTransport.invSpeedSq c * ‖p‖ ^ 2 /
        (KineticTransport.lorentzFactor c p * (KineticTransport.lorentzFactor c p + 1)) := by
  set γ := KineticTransport.lorentzFactor c p
  have hγ0 : γ ≠ 0 := (KineticTransport.lorentzFactor_pos c p).ne'
  have hγ1 : γ + 1 ≠ 0 := by linarith [KineticTransport.one_le_lorentzFactor c p]
  have hsub : γ ^ 2 - 1 = KineticTransport.invSpeedSq c * ‖p‖ ^ 2 := by
    rw [KineticTransport.lorentzFactor_sq c p]; ring
  rw [← hsub]
  field_simp [hγ0, hγ1]
  ring

lemma nrIBPCoeff_nonneg {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    0 ≤ nrIBPCoeff c θ p := by
  rw [nrIBPCoeff_apply]
  have hnum : 0 ≤ 1 - (KineticTransport.lorentzFactor c p)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))
  exact div_nonneg hnum (lorentz_denom_pos (c := c) hθ1 p).le

private lemma nrIBPCoeff_le {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    nrIBPCoeff c θ p ≤ KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p *
      ‖p‖ ^ 2 := by
  set γ := KineticTransport.lorentzFactor c p
  set a := KineticTransport.invSpeedSq c
  have hγ0 : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hγ1 : 1 ≤ γ := KineticTransport.one_le_lorentzFactor c p
  have ha : 0 ≤ a := KineticTransport.invSpeedSq_nonneg c
  have hd_ge := lorentz_denom_ge (c := c) hθ1 p
  have hnum : 1 - γ⁻¹ ≤ a * ‖p‖ ^ 2 / (γ * (γ + 1)) := (one_sub_inv_lorentz_eq c p).le
  rw [nrIBPCoeff_apply]
  calc (1 - γ⁻¹) / (θ / γ ^ 3 + (1 - θ))
      ≤ (a * ‖p‖ ^ 2 / (γ * (γ + 1))) / (γ⁻¹ ^ 3) :=
        div_le_div₀ (by positivity) hnum (pow_pos (inv_pos.mpr hγ0) 3) hd_ge
    _ = a * ‖p‖ ^ 2 * (γ ^ 2 / (γ + 1)) := by field_simp [hγ0.ne', (by linarith : γ + 1 ≠ 0)]
    _ ≤ a * ‖p‖ ^ 2 * γ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = a * γ * ‖p‖ ^ 2 := by ring

/-- Exact eigenvector identity $D v_{c,\theta}(p)(w_\theta(p)) = p - v_c(p)$ for all
$\theta \le 1$ and $p \in \mathbb{R}^3$. -/
lemma interpVelocityDeriv_nrIBPVec {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    KineticTransport.interpVelocityDeriv c θ p (nrIBPVec c θ p) =
      p - KineticTransport.relativisticVelocity c p := by
  have hd : θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) ≠ 0 :=
    (lorentz_denom_pos (c := c) hθ1 p).ne'
  rw [nrIBPVec_apply, ContinuousLinearMap.map_smul, KineticTransport.interpVelocityDeriv_apply_self,
    smul_smul, nrIBPCoeff_apply, div_mul_cancel₀ _ hd, KineticTransport.relativisticVelocity_apply,
    sub_smul, one_smul]

/-- Pointwise norm bound $\|w_\theta(p)\| \le c^{-2} \gamma_c(p) \|p\|^3$ and hence
$\|w_\theta(p)\| \le c^{-2} \langle p \rangle^4$ for $1 \le c$ and $\theta \le 1$. -/
lemma norm_nrIBPVec_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ} (hθ1 : θ ≤ 1)
    (p : E3) :
    ‖nrIBPVec c θ p‖ ≤ KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p *
        ‖p‖ ^ 3 ∧
      ‖nrIBPVec c θ p‖ ≤ KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 4 := by
  have h1 : ‖nrIBPVec c θ p‖ ≤
      KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p * ‖p‖ ^ 3 := by
    rw [nrIBPVec_apply, norm_smul, Real.norm_of_nonneg (nrIBPCoeff_nonneg hθ1 p)]
    exact (mul_le_mul_of_nonneg_right (nrIBPCoeff_le hθ1 p) (norm_nonneg p)).trans_eq
      (by ring)
  have hγ_jb := KineticTransport.lorentzFactor_le_japaneseBracket hc p
  have hp_jb := TauCeti.PDE.norm_le_japaneseBracket p
  have h2 : ‖nrIBPVec c θ p‖ ≤ KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 4 :=
    h1.trans <| by
      have ha := KineticTransport.invSpeedSq_nonneg c
      have hprod : KineticTransport.lorentzFactor c p * ‖p‖ ^ 3 ≤
          TauCeti.PDE.japaneseBracket p ^ 4 :=
        (mul_le_mul hγ_jb (pow_le_pow_left₀ (norm_nonneg _) hp_jb 3) (by positivity)
          (TauCeti.PDE.japaneseBracket_nonneg p)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hprod ha).trans_eq' (by ring)
  exact ⟨h1, h2⟩

/-- Nonnegativity `0 ≤ nrIBPDiv c θ p` for `θ ∈ [0, 1]`. -/
lemma nrIBPDiv_nonneg {c : WithTop ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (p : E3) :
    0 ≤ nrIBPDiv c θ p := by
  rw [nrIBPDiv_apply]
  have ha := KineticTransport.invSpeedSq_nonneg c
  have hγ := KineticTransport.lorentzFactor_pos c p
  have hd := lorentz_denom_pos (c := c) hθ1 p
  have hnum : 0 ≤ 1 - (KineticTransport.lorentzFactor c p)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))
  positivity

/-- Uniform divergence bound `nrIBPDiv c θ p ≤ 7 * c⁻² * γ_c(p) * ‖p‖² ≤ 7 * c⁻² * ⟨p⟩³`
for $1 \le c$ and $\theta \in [0, 1]$. -/
lemma nrIBPDiv_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c) {θ : ℝ}
    (hθ1 : θ ≤ 1) (p : E3) :
    nrIBPDiv c θ p ≤ 7 * KineticTransport.invSpeedSq c * KineticTransport.lorentzFactor c p *
        ‖p‖ ^ 2 ∧
      nrIBPDiv c θ p ≤ 7 * KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 3 := by
  set γ := KineticTransport.lorentzFactor c p
  set a := KineticTransport.invSpeedSq c
  set d := θ / γ ^ 3 + (1 - θ)
  have ha : 0 ≤ a := KineticTransport.invSpeedSq_nonneg c
  have hγ0 : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hγ1 : 1 ≤ γ := KineticTransport.one_le_lorentzFactor c p
  have hd_ge : γ⁻¹ ^ 3 ≤ d := lorentz_denom_ge hθ1 p
  have hd_pos : 0 < d := lorentz_denom_pos hθ1 p
  have hnum_eq : 1 - γ⁻¹ = a * ‖p‖ ^ 2 / (γ * (γ + 1)) := one_sub_inv_lorentz_eq c p
  have hap_le : a * ‖p‖ ^ 2 / (γ + 1) ≤ γ := by
    have hsq : a * ‖p‖ ^ 2 ≤ γ ^ 2 := by linarith [KineticTransport.lorentzFactor_sq c p]
    rw [div_le_iff₀ (by linarith)]
    exact hsq.trans (by nlinarith)
  have ht1 : a * ‖p‖ ^ 2 / (γ ^ 3 * d) ≤ a * γ * ‖p‖ ^ 2 := by
    have hd1 : 1 ≤ γ ^ 3 * d := by
      have := mul_le_mul_of_nonneg_left hd_ge (pow_nonneg hγ0.le 3)
      rwa [inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hγ0.ne')] at this
    calc a * ‖p‖ ^ 2 / (γ ^ 3 * d) ≤ a * ‖p‖ ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hd1
      _ = a * ‖p‖ ^ 2 := div_one _
      _ ≤ a * γ * ‖p‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hγ1 (by positivity : 0 ≤ a * ‖p‖ ^ 2)
          linarith
  have ht2 : 3 * θ * a * (1 - γ⁻¹) * ‖p‖ ^ 2 / (γ ^ 5 * d ^ 2) ≤ 3 * a * γ * ‖p‖ ^ 2 := by
    have hd2 : γ⁻¹ ≤ γ ^ 5 * d ^ 2 := by
      have h1 : (γ⁻¹ ^ 3) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd_ge 2
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ0.le 5)
      calc γ⁻¹ = γ ^ 5 * (γ⁻¹ ^ 3) ^ 2 := by field_simp [hγ0.ne']
        _ ≤ γ ^ 5 * d ^ 2 := h2
    calc 3 * θ * a * (1 - γ⁻¹) * ‖p‖ ^ 2 / (γ ^ 5 * d ^ 2)
        ≤ 3 * 1 * a * (a * ‖p‖ ^ 2 / (γ * (γ + 1))) * ‖p‖ ^ 2 / γ⁻¹ := by
          refine div_le_div₀ (by positivity) ?_ (inv_pos.mpr hγ0) hd2
          rw [hnum_eq]; gcongr
      _ = 3 * a * (a * ‖p‖ ^ 2 / (γ + 1)) * ‖p‖ ^ 2 := by
          field_simp [hγ0.ne', (by linarith : γ + 1 ≠ 0)]
      _ ≤ 3 * a * γ * ‖p‖ ^ 2 := by gcongr
  have ht3 : 3 * (1 - γ⁻¹) / d ≤ 3 * a * γ * ‖p‖ ^ 2 := by
    calc 3 * (1 - γ⁻¹) / d = 3 * nrIBPCoeff c θ p := by rw [nrIBPCoeff_apply]; ring
      _ ≤ 3 * (a * γ * ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left (nrIBPCoeff_le hθ1 p) (by norm_num)
      _ = 3 * a * γ * ‖p‖ ^ 2 := by ring
  have h1 : nrIBPDiv c θ p ≤ 7 * a * γ * ‖p‖ ^ 2 := by
    rw [nrIBPDiv_apply]; dsimp only; linarith
  have hγ_jb := KineticTransport.lorentzFactor_le_japaneseBracket hc p
  have hp_jb := TauCeti.PDE.norm_le_japaneseBracket p
  have h2 : nrIBPDiv c θ p ≤ 7 * a * TauCeti.PDE.japaneseBracket p ^ 3 :=
    h1.trans <| by
      have hprod : γ * ‖p‖ ^ 2 ≤ TauCeti.PDE.japaneseBracket p ^ 3 :=
        (mul_le_mul hγ_jb (pow_le_pow_left₀ (norm_nonneg _) hp_jb 2) (by positivity)
          (TauCeti.PDE.japaneseBracket_nonneg p)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq' (by ring)
  exact ⟨h1, h2⟩

private lemma hasFDerivAt_nrIBPCoeff {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    let γ := KineticTransport.lorentzFactor c p
    let a := KineticTransport.invSpeedSq c
    let d := θ / γ ^ 3 + (1 - θ)
    HasFDerivAt (nrIBPCoeff c θ)
      ((a / (γ ^ 3 * d) + 3 * θ * a * (1 - γ⁻¹) / (γ ^ 5 * d ^ 2)) • innerSL ℝ p) p := by
  intro γ a d
  have ha : 0 ≤ a := KineticTransport.invSpeedSq_nonneg c
  have hγ0 : 0 < γ := KineticTransport.lorentzFactor_pos c p
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hd_ne : d ≠ 0 := (lorentz_denom_pos (c := c) hθ1 p).ne'
  have h1a : ∀ q : E3, 1 + a * ⟪q, q⟫ ≠ 0 := fun q ↦ by
    rw [real_inner_self_eq_norm_sq]; positivity
  have hinner : HasFDerivAt (fun q : E3 ↦ 1 + a * ⟪q, q⟫) ((2 * a) • innerSL ℝ p) p := by
    refine ((hasFDerivAt_const (1 : ℝ) p).add
      (((hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)).const_mul a)).congr_fderiv ?_
    ext h; simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul, real_inner_comm]; ring
  have hγ_deriv : HasFDerivAt (KineticTransport.lorentzFactor (E := E3) c)
      ((a / γ) • innerSL ℝ p) p := by
    have heq : KineticTransport.lorentzFactor (E := E3) c =
        fun q ↦ Real.sqrt (1 + a * ⟪q, q⟫) := funext fun q ↦ by
      rw [KineticTransport.lorentzFactor_apply, real_inner_self_eq_norm_sq]
    have hsq_eq : Real.sqrt (1 + a * ⟪p, p⟫) = γ := by
      rw [real_inner_self_eq_norm_sq]; rfl
    rw [heq]
    refine (HasFDerivAt.sqrt hinner (h1a p)).congr_fderiv ?_
    ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hsq_eq]; field_simp [hγ_ne]
  have hinv1 : HasFDerivAt (fun q : E3 ↦ 1 - (KineticTransport.lorentzFactor c q)⁻¹)
      ((a / γ ^ 3) • innerSL ℝ p) p := by
    have hinv := (hasDerivAt_inv hγ_ne).comp_hasFDerivAt p hγ_deriv
    refine ((hasFDerivAt_const (1 : ℝ) p).sub hinv).congr_fderiv ?_
    ext h; simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hγ_ne]; ring
  have hd_deriv : HasFDerivAt (fun q : E3 ↦ θ / KineticTransport.lorentzFactor c q ^ 3 + (1 - θ))
      ((-(3 * θ * a / γ ^ 5)) • innerSL ℝ p) p := by
    have hpow3 : HasFDerivAt (fun q : E3 ↦ KineticTransport.lorentzFactor c q ^ 3)
        ((3 * γ * a) • innerSL ℝ p) p := by
      refine (hγ_deriv.pow 3).congr_fderiv ?_
      ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      change 3 * γ ^ (3 - 1) * (a / γ * ⟪p, h⟫) = 3 * γ * a * ⟪p, h⟫
      rw [show (3 - 1 : ℕ) = 2 by norm_num]; field_simp [hγ_ne]
    have hdiv3 : HasFDerivAt (fun q : E3 ↦ θ / KineticTransport.lorentzFactor c q ^ 3)
        ((-(3 * θ * a / γ ^ 5)) • innerSL ℝ p) p := by
      have hinv3 := ((hasDerivAt_inv (pow_ne_zero 3 hγ_ne)).comp_hasFDerivAt p hpow3).const_mul θ
      refine (hinv3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [div_eq_mul_inv])
      ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hγ_ne]
    exact hdiv3.add_const (1 - θ)
  have hquot := hinv1.mul ((hasDerivAt_inv hd_ne).comp_hasFDerivAt p hd_deriv)
  refine (hquot.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
    simp [nrIBPCoeff_apply, div_eq_mul_inv])
  ext h; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply]
  dsimp only [γ, d]
  field_simp [hγ_ne, hd_ne]; ring

lemma continuous_nrIBPCoeff {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) :
    Continuous (nrIBPCoeff c θ : E3 → ℝ) :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasFDerivAt_nrIBPCoeff hθ1 p).continuousAt

lemma continuous_nrIBPVec {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) :
    Continuous (nrIBPVec c θ) := by
  rw [nrIBPVec_def]; exact (continuous_nrIBPCoeff hθ1).smul continuous_id

lemma continuous_nrIBPDiv {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) :
    Continuous (nrIBPDiv c θ) := by
  have hγ_c : Continuous (KineticTransport.lorentzFactor (E := E3) c) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hγ_ne : ∀ p : E3, KineticTransport.lorentzFactor c p ≠ 0 :=
    fun p ↦ (KineticTransport.lorentzFactor_pos c p).ne'
  have hd_ne : ∀ p : E3, θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) ≠ 0 :=
    fun p ↦ (lorentz_denom_pos (c := c) hθ1 p).ne'
  rw [nrIBPDiv_def]; dsimp only
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact (continuous_const.mul (continuous_norm.pow 2)).div
      ((hγ_c.pow 3).mul ((continuous_const.div (hγ_c.pow 3)
        fun p ↦ pow_ne_zero 3 (hγ_ne p)).add continuous_const))
      fun p ↦ mul_ne_zero (pow_ne_zero 3 (hγ_ne p)) (hd_ne p)
  · exact ((continuous_const.mul (continuous_const.sub (hγ_c.inv₀ hγ_ne))).mul
      (continuous_norm.pow 2)).div ((hγ_c.pow 5).mul (((continuous_const.div (hγ_c.pow 3)
        fun p ↦ pow_ne_zero 3 (hγ_ne p)).add continuous_const).pow 2))
      fun p ↦ mul_ne_zero (pow_ne_zero 5 (hγ_ne p)) (pow_ne_zero 2 (hd_ne p))
  · exact (continuous_const.mul (continuous_const.sub (hγ_c.inv₀ hγ_ne))).div
      ((continuous_const.div (hγ_c.pow 3) fun p ↦ pow_ne_zero 3 (hγ_ne p)).add continuous_const)
      hd_ne

lemma continuousOn_nrIBPCoeff (c : WithTop ℝ) (p : E3) :
    ContinuousOn (fun θ : ℝ ↦ nrIBPCoeff c θ p) (Set.Icc 0 1) := by
  simp_rw [nrIBPCoeff_apply]
  refine continuousOn_const.div ?_ fun θ hθ ↦ (lorentz_denom_pos (c := c) hθ.2 p).ne'
  exact (continuousOn_id.div_const _).add (continuousOn_const.sub continuousOn_id)

lemma continuousOn_nrIBPVec (c : WithTop ℝ) (p : E3) :
    ContinuousOn (fun θ : ℝ ↦ nrIBPVec c θ p) (Set.Icc 0 1) :=
  (continuousOn_nrIBPCoeff c p).smul continuousOn_const

lemma continuousOn_nrIBPDiv (c : WithTop ℝ) (p : E3) :
    ContinuousOn (fun θ : ℝ ↦ nrIBPDiv c θ p) (Set.Icc 0 1) := by
  have hd_c : ContinuousOn
      (fun θ : ℝ ↦ θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) (Set.Icc 0 1) :=
    (continuousOn_id.div_const _).add (continuousOn_const.sub continuousOn_id)
  have hd_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) ≠ 0 :=
    fun θ hθ ↦ (lorentz_denom_pos (c := c) hθ.2 p).ne'
  have hγ_ne : KineticTransport.lorentzFactor c p ≠ 0 :=
    (KineticTransport.lorentzFactor_pos c p).ne'
  simp_rw [nrIBPDiv_apply]
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · exact continuousOn_const.div (continuousOn_const.mul hd_c)
      fun θ hθ ↦ mul_ne_zero (pow_ne_zero 3 hγ_ne) (hd_ne θ hθ)
  · exact ((((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul
      continuousOn_const).mul continuousOn_const).div (continuousOn_const.mul (hd_c.pow 2))
      fun θ hθ ↦ mul_ne_zero (pow_ne_zero 5 hγ_ne) (pow_ne_zero 2 (hd_ne θ hθ))
  · exact continuousOn_const.div hd_c hd_ne

lemma continuousOn_nrIBPCoeff_prod (c : WithTop ℝ) :
    ContinuousOn (fun q : ℝ × E3 ↦ nrIBPCoeff c q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hγ_c : Continuous (fun q : ℝ × E3 ↦ KineticTransport.lorentzFactor c q.2) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_norm.comp continuous_snd).pow 2))).sqrt
  have hγ_ne : ∀ q : ℝ × E3, KineticTransport.lorentzFactor c q.2 ≠ 0 :=
    fun q ↦ (KineticTransport.lorentzFactor_pos c q.2).ne'
  have hd_c : Continuous (fun q : ℝ × E3 ↦
      q.1 / KineticTransport.lorentzFactor c q.2 ^ 3 + (1 - q.1)) :=
    (continuous_fst.div (hγ_c.pow 3) fun q ↦ pow_ne_zero 3 (hγ_ne q)).add
      (continuous_const.sub continuous_fst)
  have hnum_c : Continuous (fun q : ℝ × E3 ↦
      1 - (KineticTransport.lorentzFactor c q.2)⁻¹) :=
    continuous_const.sub (hγ_c.inv₀ hγ_ne)
  simp_rw [nrIBPCoeff_apply]
  exact hnum_c.continuousOn.div hd_c.continuousOn fun q hq ↦
    (lorentz_denom_pos (c := c) hq.1.2 q.2).ne'

lemma continuousOn_nrIBPVec_prod (c : WithTop ℝ) :
    ContinuousOn (fun q : ℝ × E3 ↦ nrIBPVec c q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
  (continuousOn_nrIBPCoeff_prod c).smul continuous_snd.continuousOn

lemma continuousOn_nrIBPDiv_prod (c : WithTop ℝ) :
    ContinuousOn (fun q : ℝ × E3 ↦ nrIBPDiv c q.1 q.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hγ_c : Continuous (fun q : ℝ × E3 ↦ KineticTransport.lorentzFactor c q.2) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_norm.comp continuous_snd).pow 2))).sqrt
  have hγ_ne : ∀ q : ℝ × E3, KineticTransport.lorentzFactor c q.2 ≠ 0 :=
    fun q ↦ (KineticTransport.lorentzFactor_pos c q.2).ne'
  have hd_c : Continuous (fun q : ℝ × E3 ↦
      q.1 / KineticTransport.lorentzFactor c q.2 ^ 3 + (1 - q.1)) :=
    (continuous_fst.div (hγ_c.pow 3) fun q ↦ pow_ne_zero 3 (hγ_ne q)).add
      (continuous_const.sub continuous_fst)
  have hd_ne : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E3),
      q.1 / KineticTransport.lorentzFactor c q.2 ^ 3 + (1 - q.1) ≠ 0 :=
    fun q hq ↦ (lorentz_denom_pos (c := c) hq.1.2 q.2).ne'
  have hnum_c : Continuous (fun q : ℝ × E3 ↦ 1 - (KineticTransport.lorentzFactor c q.2)⁻¹) :=
    continuous_const.sub (hγ_c.inv₀ hγ_ne)
  have hnorm_c : Continuous (fun q : ℝ × E3 ↦ ‖q.2‖ ^ 2) :=
    (continuous_norm.comp continuous_snd).pow 2
  simp_rw [nrIBPDiv_apply]
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · exact (continuous_const.mul hnorm_c).continuousOn.div
      ((hγ_c.pow 3).mul hd_c).continuousOn fun q hq ↦
        mul_ne_zero (pow_ne_zero 3 (hγ_ne q)) (hd_ne q hq)
  · exact ((((continuous_const.mul continuous_fst).mul continuous_const).mul
      hnum_c).mul hnorm_c).continuousOn.div ((hγ_c.pow 5).mul (hd_c.pow 2)).continuousOn
      fun q hq ↦ mul_ne_zero (pow_ne_zero 5 (hγ_ne q)) (pow_ne_zero 2 (hd_ne q hq))
  · exact (continuous_const.mul hnum_c).continuousOn.div hd_c.continuousOn hd_ne

lemma hasFDerivAt_nrIBPVec_coord {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1)
    (i : Fin 3) (p : E3) :
    let γ := KineticTransport.lorentzFactor c p
    let a := KineticTransport.invSpeedSq c
    let d := θ / γ ^ 3 + (1 - θ)
    HasFDerivAt (fun q : E3 ↦ (nrIBPVec c θ q) i)
      ((p i * (a / (γ ^ 3 * d) + 3 * θ * a * (1 - γ⁻¹) / (γ ^ 5 * d ^ 2))) • innerSL ℝ p +
        nrIBPCoeff c θ p • EuclideanSpace.proj (𝕜 := ℝ) i) p := by
  intro γ a d
  have hp_proj : HasFDerivAt (fun q : E3 ↦ q i) (EuclideanSpace.proj (𝕜 := ℝ) i) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hmul := (hasFDerivAt_nrIBPCoeff (c := c) hθ1 p).mul hp_proj
  refine hmul.congr_fderiv ?_
  ext h; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  dsimp only [γ, a, d]; ring

private lemma fderiv_nrIBPVec_coord_single {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1)
    (i : Fin 3) (p : E3) :
    fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1) =
      p i ^ 2 * (KineticTransport.invSpeedSq c / (KineticTransport.lorentzFactor c p ^ 3 *
        (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ))) +
        3 * θ * KineticTransport.invSpeedSq c * (1 - (KineticTransport.lorentzFactor c p)⁻¹) /
          (KineticTransport.lorentzFactor c p ^ 5 *
            (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) ^ 2)) +
        nrIBPCoeff c θ p := by
  rw [(hasFDerivAt_nrIBPVec_coord hθ1 i p).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, smul_eq_mul, mul_one,
    show (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single i (1 : ℝ)) = 1 from by
      change (EuclideanSpace.single i (1 : ℝ) : E3) i = 1
      simp]
  ring

lemma sum_fderiv_nrIBPVec_coord_eq {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (p : E3) :
    ∑ i : Fin 3, fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1) =
      nrIBPDiv c θ p := by
  simp_rw [fderiv_nrIBPVec_coord_single hθ1, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hnorm_sq : ∑ i : Fin 3, p i ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    nrIBPDiv_apply, nrIBPCoeff_apply]
  ring

lemma norm_fderiv_nrIBPVec_coord_single_le {c : WithTop ℝ} (hc : (1 : WithTop ℝ) ≤ c)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : Fin 3) (p : E3) :
    |fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1)| ≤
      7 * KineticTransport.invSpeedSq c * TauCeti.PDE.japaneseBracket p ^ 3 := by
  have ha := KineticTransport.invSpeedSq_nonneg c
  have hγ := KineticTransport.lorentzFactor_pos c p
  have hd := lorentz_denom_pos (c := c) hθ1 p
  have hnum_nn : 0 ≤ 1 - (KineticTransport.lorentzFactor c p)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (KineticTransport.one_le_lorentzFactor c p))
  have hsum : ∀ j : Fin 3,
      0 ≤ fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) j) p (EuclideanSpace.single j 1) := fun j ↦ by
    rw [fderiv_nrIBPVec_coord_single hθ1 j p]
    have := nrIBPCoeff_nonneg (c := c) hθ1 p
    positivity
  have hle_sum : fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1) ≤
      nrIBPDiv c θ p := by
    rw [← sum_fderiv_nrIBPVec_coord_eq hθ1 p]
    exact Finset.single_le_sum (fun j _ ↦ hsum j) (Finset.mem_univ i)
  rw [abs_of_nonneg (hsum i)]
  exact hle_sum.trans (nrIBPDiv_le hc hθ1 p).2

lemma continuous_fderiv_nrIBPVec_coord {c : WithTop ℝ} {θ : ℝ} (hθ1 : θ ≤ 1) (i : Fin 3) :
    Continuous (fun p : E3 ↦
      fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1)) := by
  have hsub : (fun p : E3 ↦
      fderiv ℝ (fun q : E3 ↦ (nrIBPVec c θ q) i) p (EuclideanSpace.single i 1)) =
      fun p ↦ p i ^ 2 * (KineticTransport.invSpeedSq c /
        (KineticTransport.lorentzFactor c p ^ 3 *
          (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ))) +
        3 * θ * KineticTransport.invSpeedSq c * (1 - (KineticTransport.lorentzFactor c p)⁻¹) /
          (KineticTransport.lorentzFactor c p ^ 5 *
            (θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) ^ 2)) +
        nrIBPCoeff c θ p := funext fun p ↦ fderiv_nrIBPVec_coord_single hθ1 i p
  rw [hsub]
  have hγ_c : Continuous (KineticTransport.lorentzFactor (E := E3) c) :=
    (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).sqrt
  have hγ_ne : ∀ p : E3, KineticTransport.lorentzFactor c p ≠ 0 :=
    fun p ↦ (KineticTransport.lorentzFactor_pos c p).ne'
  have hd_ne : ∀ p : E3, θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ) ≠ 0 :=
    fun p ↦ (lorentz_denom_pos (c := c) hθ1 p).ne'
  have hd_c : Continuous (fun p : E3 ↦ θ / KineticTransport.lorentzFactor c p ^ 3 + (1 - θ)) :=
    (continuous_const.div (hγ_c.pow 3) fun p ↦ pow_ne_zero 3 (hγ_ne p)).add continuous_const
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).mul
    ((continuous_const.div ((hγ_c.pow 3).mul hd_c)
      fun p ↦ mul_ne_zero (pow_ne_zero 3 (hγ_ne p)) (hd_ne p)).add
      ((continuous_const.mul (continuous_const.sub (hγ_c.inv₀ hγ_ne))).div
        ((hγ_c.pow 5).mul (hd_c.pow 2))
        fun p ↦ mul_ne_zero (pow_ne_zero 5 (hγ_ne p)) (pow_ne_zero 2 (hd_ne p))))).add
    (continuous_nrIBPCoeff hθ1)

/-- Coordinate integration by parts on $\mathbb{R}^3$: if $F \in C^1(\mathbb{R}^3)$ satisfies
$|F(p)| \le C \langle p \rangle^{-4}$ and $\partial_{p_i} F \in L^1(\mathbb{R}^3)$, then
$\int_{\mathbb{R}^3} \partial_{p_i} F(p)\,dp = 0$. -/
lemma integral_fderiv_single_eq_zero {F : E3 → ℝ} (hF : Differentiable ℝ F)
    (i : Fin 3) (hF_int : Integrable (fun p : E3 ↦ fderiv ℝ F p (EuclideanSpace.single i 1))
      volume)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hF_decay : ∀ p : E3, |F p| ≤ C * TauCeti.PDE.japaneseBracket p ^ (-4 : ℝ)) :
    ∫ p : E3, fderiv ℝ F p (EuclideanSpace.single i 1) = 0 := by
  let e₁ : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e₂ : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  let e : (Fin 2 → ℝ) × ℝ ≃ᵐ E3 := (MeasurableEquiv.prodComm).trans (e₂.trans e₁)
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hmp₂ : MeasurePreserving e₂ volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have hmp₀ : MeasurePreserving (MeasurableEquiv.prodComm : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hmp : MeasurePreserving e volume volume := hmp₁.comp (hmp₂.comp hmp₀)
  have he_val : ∀ (y : Fin 2 → ℝ) (u : ℝ) (j : Fin 3),
      (e (y, u)) j = Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) i u y j := fun y u j ↦ by
    change (e₁ (e₂ (u, y))) j = _
    simp [e₁, e₂, MeasurableEquiv.piFinSuccAbove_symm_apply, MeasurableEquiv.toLp_apply]
  have he_eq : ∀ (y : Fin 2 → ℝ) (u : ℝ),
      e (y, u) = e (y, 0) + u • EuclideanSpace.single i 1 := fun y u ↦ by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, he_val]
    by_cases hj : j = i
    · subst hj; simp [Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.insertNth_apply_succAbove]
  have he_i : ∀ (y : Fin 2 → ℝ) (u : ℝ), (e (y, u)) i = u := fun y u ↦ by
    rw [he_val, Fin.insertNth_apply_same]
  have hderiv : ∀ (y : Fin 2 → ℝ) (u : ℝ),
      HasDerivAt (fun r : ℝ ↦ F (e (y, r)))
        (fderiv ℝ F (e (y, u)) (EuclideanSpace.single i 1)) u := fun y u ↦ by
    have he_deriv : HasDerivAt (fun r : ℝ ↦ e (y, r)) (EuclideanSpace.single i 1) u := by
      have hlin := ((hasDerivAt_id u).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (e (y, 0))
      refine (hlin.congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp only [id_eq]; exact he_eq y r)
    exact (hF (e (y, u))).hasFDerivAt.comp_hasDerivAt u he_deriv
  have htend_zero : ∀ (y : Fin 2 → ℝ) (l : Filter ℝ),
      Tendsto (fun r : ℝ ↦ |r|) l atTop → Tendsto (fun r : ℝ ↦ F (e (y, r))) l (𝓝 0) :=
    fun y l hr ↦ by
      have hlim : Tendsto (fun r : ℝ ↦ C * TauCeti.PDE.japaneseBracket r ^ (-4 : ℝ)) l (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ 1 + |r| ^ 2) l atTop :=
          tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num) |>.comp hr)
        have h2 : Tendsto (fun r : ℝ ↦ (1 + |r| ^ 2) ^ (-2 : ℝ)) l (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp h1
        have h3 : (fun r : ℝ ↦ C * TauCeti.PDE.japaneseBracket r ^ (-4 : ℝ)) =
            fun r : ℝ ↦ C * (1 + |r| ^ 2) ^ (-2 : ℝ) := funext fun r ↦ by
          rw [TauCeti.PDE.japaneseBracket_apply, Real.norm_eq_abs, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by positivity)]
          congr 2; ring
        rw [h3]
        simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun r ↦ ?_) hlim)
      have hjb : TauCeti.PDE.japaneseBracket (r : ℝ) ≤
          TauCeti.PDE.japaneseBracket (e (y, r)) := by
        rw [TauCeti.PDE.japaneseBracket_apply, TauCeti.PDE.japaneseBracket_apply]
        refine Real.sqrt_le_sqrt (by
          have hri : ‖(r : ℝ)‖ ≤ ‖e (y, r)‖ := by
            rw [Real.norm_eq_abs]
            conv_lhs => rw [← he_i y r]
            exact PiLp.norm_apply_le (e (y, r)) i
          nlinarith [norm_nonneg r, norm_nonneg (e (y, r))])
      have hpow := Real.rpow_le_rpow_of_nonpos (TauCeti.PDE.japaneseBracket_pos (r : ℝ)) hjb
        (by norm_num : (-4 : ℝ) ≤ 0)
      rw [Real.norm_eq_abs]
      exact (hF_decay (e (y, r))).trans (mul_le_mul_of_nonneg_left hpow hC_nn)
  have hbot : ∀ y : Fin 2 → ℝ, Tendsto (fun r : ℝ ↦ F (e (y, r))) atBot (𝓝 0) := fun y ↦
    htend_zero y atBot tendsto_abs_atBot_atTop
  have htop : ∀ y : Fin 2 → ℝ, Tendsto (fun r : ℝ ↦ F (e (y, r))) atTop (𝓝 0) := fun y ↦
    htend_zero y atTop tendsto_abs_atTop_atTop
  let G : E3 → ℝ := fun p ↦ fderiv ℝ F p (EuclideanSpace.single i 1)
  have hint_prod : Integrable (fun q : (Fin 2 → ℝ) × ℝ ↦ G (e q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
  have hslice := (integrable_prod_iff hint_prod.aestronglyMeasurable).mp hint_prod |>.1
  have hzero_ae : ∀ᵐ y : Fin 2 → ℝ ∂volume, ∫ u : ℝ, G (e (y, u)) = 0 :=
    hslice.mono fun y hy ↦ by
      simpa [G] using integral_of_hasDerivAt_of_tendsto (hderiv y) hy (hbot y) (htop y)
  calc ∫ p : E3, G p
      = ∫ q : (Fin 2 → ℝ) × ℝ, G (e q) :=
        (hmp.integral_comp' (f := e) G).symm
    _ = ∫ y : Fin 2 → ℝ, ∫ u : ℝ, G (e (y, u)) := by
        rw [Measure.volume_eq_prod]; exact integral_prod _ hint_prod
    _ = ∫ _ : Fin 2 → ℝ, (0 : ℝ) := integral_congr_ae hzero_ae
    _ = 0 := by simp

end RadialIBP

end Papers.arxiv_2509_08072
