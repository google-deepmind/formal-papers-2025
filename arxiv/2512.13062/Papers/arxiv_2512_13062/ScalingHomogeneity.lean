module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Rehana Naz, "Conservation
   laws of nonlinear PDEs arising in elasticity and acoustics in Cartesian, cylindrical, and
   spherical geometries", arXiv:2512.13062, https://arxiv.org/abs/2512.13062v2, DOI:
   https://doi.org/10.46298/ocnmp.17124. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13062.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scaling Homogeneity and Algorithmic Construction of Conservation Laws

Formalizes Section 3 of Hereman and Naz (`arXiv:2512.13062v2`), deriving the third conservation
law of the cylindrical shear-wave system due to Kambapalli, Kannan, and Rajagopal via
scaling-homogeneity weights, variational Euler operators, and the homotopy operator.

## Main declarations

* `Papers.arxiv_2512_13062.IsKambapalliEquation1`,
  `Papers.arxiv_2512_13062.IsKambapalliEquation2`: governing PDEs `(\ref{kam-(2.18)})` and
  `(\ref{kam-(2.17)})`.
* `Papers.arxiv_2512_13062.scaleR`, `scaleT`, `scaleSigma`, `scaleU`, `scaleBeta`,
  `kambapalli_scaling_invariance`: two-parameter scaling transformation
  `(\ref{kam-(2.18)-(2.17)-scale})` and invariance of the Kambapalli system.
* `Papers.arxiv_2512_13062.IsRankUniformKambapalliWeights`,
  `rankUniformKambapalliWeights_iff_general`, `simpleKambapalliWeights_rankUniform`,
  `simpleKambapalliWeights_minimal`: scaling weights `(\ref{kam-(2.18)-(2.17)-weights})`–
  `(\ref{kam-(2.18)-(2.17)-weightssimple})`.
* `Papers.arxiv_2512_13062.divergence_equiv_sigma_u_t`,
  `Papers.arxiv_2512_13062.candidateTrN1`: divergence-equivalence identity and 12-term rank-1
  candidate density `(\ref{kam-(2.18)-(2.17)-conslaw3-candidate-Tr-n1})` (`Table 1`).
* `Papers.arxiv_2512_13062.candidateDrTrOnSystemN1`, `eulerSigmaN1`, `eulerUN1`,
  `candidateTrN1_coeff_uniqueness`: on-shell reduction
  `(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-on-system-n1})`, variational Euler operators
  `(\ref{euler-sigma})` and `(\ref{euleru-on-P})`, and uniqueness `c_1 = ... = c_{11} = 0`.
* `Papers.arxiv_2512_13062.integrandSigmaN1`, `integrandUN1`, `homotopyOperatorN1`,
  `homotopyOperatorN1_drTrEvalN1`: homotopy operator `(\ref{homotopysigmau-on-P})`–
  `(\ref{homotopysigmau-on-P-eval})` recovering the `n = 1` flux up to `-(r * β^2) / (4 * δ)`.
* `Papers.arxiv_2512_13062.conslaw3Tr`, `conslaw3Tt`, `conslaw3_isConservationLawRT`:
  arbitrary-`n` density, flux `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})`, and conservation law.

## Source correspondence

* `arXiv:2512.13062` (`Hereman-Naz-OCNMP-Bluman-Issue-paper-17124-Dec23-2025.tex`), Section 3,
  Equations `(\ref{kam-(2.18)})`, `(\ref{kam-(2.17)})`,
  `(\ref{kam-(2.18)-(2.17)-scale})`–`(\ref{kam-(2.18)-(2.17)-weightssimple})`, `Table 1`, and
  `(\ref{kam-(2.18)-(2.17)-conslaw3-candidate-Tr-n1})`–`(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})`.

## Formalization Notes

* Line 637 of `arXiv:2512.13062v2` prints `W(D_r) = 1` and `W(D_t) = n` in prose immediately
  before Equation `(\ref{kam-(2.18)-(2.17)-weightssimple})`, which gives the true values
  `W(D_r) = n + 1` and `W(D_t) = 1` for `W(σ) = 1, W(u) = n`.
* Lines 801 and 804 of `arXiv:2512.13062v2` in `(\ref{euleru-on-P})` print `c_1 / r` instead of
  `c_2 / r` and `4 δ c_8 σ u_{tt}` instead of `4 δ r c_8 σ u_{tt}`; both vanish once `c_1 = 0`
  and `c_8 = 0` are substituted from `(\ref{eulersigma-on-P})`.
* Line 942 of `arXiv:2512.13062v2` in `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})` prints an extra
  factor of `2` in `2 (n + 1) δ^2 (u_t^2 - 2 u u_{tt})`, whereas
  `(\ref{kam-(2.18)-(2.17)-conslaw3})` (line 494) has `(n + 1) δ^2 (u_t^2 - 2 u u_{tt})`. We prove
  the exact law with `(n + 1)`.
-/

namespace Papers.arxiv_2512_13062

public section

private lemma smoothRT_of_le {k m : ℕ∞} {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT k f) (h : m ≤ k) :
    IsSmoothRT m f :=
  hf.of_le h

/-! ### Subsection 3.1: Two-parameter scaling symmetry and weights -/

/-- First equation `(\ref{kam-(2.18)})` of the Kambapalli cylindrical shear-wave system:
`σ_r + 2 σ / r = δ u_{tt}`. -/
@[expose] noncomputable def IsKambapalliEquation1 (δ : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : Prop :=
  derivR σ r t + 2 * σ r t / r = δ * derivTT u r t

@[simp]
theorem isKambapalliEquation1_iff (δ : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsKambapalliEquation1 δ σ u r t ↔ derivR σ r t + 2 * σ r t / r = δ * derivTT u r t :=
  Iff.rfl

/-- Second equation `(\ref{kam-(2.17)})` of the Kambapalli cylindrical shear-wave system:
`u_r - u / r = (1 / δ) σ (β + σ^2)^n`. -/
@[expose] noncomputable def IsKambapalliEquation2 (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    Prop :=
  derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n

@[simp]
theorem isKambapalliEquation2_iff (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    IsKambapalliEquation2 n δ β σ u r t ↔
      derivR u r t - u r t / r = (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n :=
  Iff.rfl

/-- Radial scaling `r ↦ κ^{-(2n+1)p + q} r` in `(\ref{kam-(2.18)-(2.17)-scale})`. -/
@[expose] noncomputable def scaleR (κ : ℝ) (n : ℕ) (p q r : ℝ) : ℝ :=
  κ ^ (-((2 * (n : ℝ) + 1) * p) + q) * r

/-- Temporal scaling `t ↦ κ^{-(n+1)p + q} t` in `(\ref{kam-(2.18)-(2.17)-scale})`. -/
@[expose] noncomputable def scaleT (κ : ℝ) (n : ℕ) (p q t : ℝ) : ℝ :=
  κ ^ (-(((n : ℝ) + 1) * p) + q) * t

/-- Scaled stress field `σ̃(r', t') = κ^p σ(κ^{(2n+1)p - q} r', κ^{(n+1)p - q} t')` in
`(\ref{kam-(2.18)-(2.17)-scale})`. -/
@[expose] noncomputable def scaleSigma (κ : ℝ) (n : ℕ) (p q : ℝ) (σ : ℝ → ℝ → ℝ) (r' t' : ℝ) :
    ℝ :=
  κ ^ p * σ (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r') (κ ^ (((n : ℝ) + 1) * p - q) * t')

/-- Scaled displacement field `ũ(r', t') = κ^q u(κ^{(2n+1)p - q} r', κ^{(n+1)p - q} t')` in
`(\ref{kam-(2.18)-(2.17)-scale})`. -/
@[expose] noncomputable def scaleU (κ : ℝ) (n : ℕ) (p q : ℝ) (u : ℝ → ℝ → ℝ) (r' t' : ℝ) : ℝ :=
  κ ^ q * u (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r') (κ ^ (((n : ℝ) + 1) * p - q) * t')

/-- Scaled auxiliary parameter `β̃ = κ^{2p} β` in `(\ref{kam-(2.18)-(2.17)-scale})`. -/
@[expose] noncomputable def scaleBeta (κ p β : ℝ) : ℝ :=
  κ ^ (2 * p) * β

theorem scaleR_def (κ : ℝ) (n : ℕ) (p q r : ℝ) :
    scaleR κ n p q r = κ ^ (-((2 * (n : ℝ) + 1) * p) + q) * r := rfl

theorem scaleT_def (κ : ℝ) (n : ℕ) (p q t : ℝ) :
    scaleT κ n p q t = κ ^ (-(((n : ℝ) + 1) * p) + q) * t := rfl

theorem scaleSigma_def (κ : ℝ) (n : ℕ) (p q : ℝ) (σ : ℝ → ℝ → ℝ) :
    scaleSigma κ n p q σ =
      fun r' t' ↦ κ ^ p * σ (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r')
        (κ ^ (((n : ℝ) + 1) * p - q) * t') := rfl

@[simp]
theorem scaleSigma_apply (κ : ℝ) (n : ℕ) (p q : ℝ) (σ : ℝ → ℝ → ℝ) (r' t' : ℝ) :
    scaleSigma κ n p q σ r' t' =
      κ ^ p * σ (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r') (κ ^ (((n : ℝ) + 1) * p - q) * t') := rfl

theorem scaleU_def (κ : ℝ) (n : ℕ) (p q : ℝ) (u : ℝ → ℝ → ℝ) :
    scaleU κ n p q u =
      fun r' t' ↦ κ ^ q * u (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r')
        (κ ^ (((n : ℝ) + 1) * p - q) * t') := rfl

@[simp]
theorem scaleU_apply (κ : ℝ) (n : ℕ) (p q : ℝ) (u : ℝ → ℝ → ℝ) (r' t' : ℝ) :
    scaleU κ n p q u r' t' =
      κ ^ q * u (κ ^ ((2 * (n : ℝ) + 1) * p - q) * r') (κ ^ (((n : ℝ) + 1) * p - q) * t') := rfl

theorem scaleBeta_def (κ p β : ℝ) : scaleBeta κ p β = κ ^ (2 * p) * β := rfl

private lemma rpow_inv_mul_self {κ a x : ℝ} (hκ : 0 < κ) :
    κ ^ a * (κ ^ (-a) * x) = x := by
  rw [← mul_assoc, ← Real.rpow_add hκ, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma derivR_scale_field {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT 1 f) (c a b r' t' : ℝ) :
    derivR (fun x y ↦ c * f (a * x) (b * y)) r' t' = c * a * derivR f (a * r') (b * t') := by
  have hd : DifferentiableAt ℝ (fun x ↦ f x (b * t')) (a * r') :=
    hf.differentiableAt_r le_rfl (a * r') (b * t')
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a r' := by
    simpa using (hasDerivAt_id r').const_mul a
  have hcomp : HasDerivAt (fun x ↦ f (a * x) (b * t')) (derivR f (a * r') (b * t') * a) r' :=
    hd.hasDerivAt.comp r' hlin
  rw [derivR_def, deriv_const_mul_field, hcomp.deriv]
  ring

private lemma derivTT_scale_field {f : ℝ → ℝ → ℝ} (hf : IsSmoothRT 2 f) (c a b r' t' : ℝ) :
    derivTT (fun x y ↦ c * f (a * x) (b * y)) r' t' =
      c * b ^ 2 * derivTT f (a * r') (b * t') := by
  have h1 : ∀ y, derivT (fun x s ↦ c * f (a * x) (b * s)) r' y =
      c * b * derivT f (a * r') (b * y) := by
    intro y
    have hd : DifferentiableAt ℝ (fun s ↦ f (a * r') s) (b * y) :=
      hf.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 2) (a * r') (b * y)
    have hlin : HasDerivAt (fun s : ℝ ↦ b * s) b y := by
      simpa using (hasDerivAt_id y).const_mul b
    have hcomp : HasDerivAt (fun s ↦ f (a * r') (b * s)) (derivT f (a * r') (b * y) * b) y :=
      hd.hasDerivAt.comp y hlin
    rw [derivT_def, deriv_const_mul_field, hcomp.deriv]
    ring
  have hfun : (fun y ↦ derivT (fun x s ↦ c * f (a * x) (b * s)) r' y) =
      fun y ↦ c * b * derivT f (a * r') (b * y) := funext h1
  have hft : IsSmoothRT 1 (derivT f) := hf.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hd2 : DifferentiableAt ℝ (fun s ↦ derivT f (a * r') s) (b * t') :=
    hft.differentiableAt_t le_rfl (a * r') (b * t')
  have hlin2 : HasDerivAt (fun s : ℝ ↦ b * s) b t' := by
    simpa using (hasDerivAt_id t').const_mul b
  have hcomp2 : HasDerivAt (fun s ↦ derivT f (a * r') (b * s))
      (derivTT f (a * r') (b * t') * b) t' :=
    hd2.hasDerivAt.comp t' hlin2
  rw [derivTT_def, derivT_def, hfun, deriv_const_mul_field, hcomp2.deriv]
  ring

/-- Invariance of the Kambapalli system `(\ref{kam-(2.18)})`–`(\ref{kam-(2.17)})` under the
two-parameter scaling symmetry `(\ref{kam-(2.18)-(2.17)-scale})`. -/
theorem kambapalli_scaling_invariance {κ p q δ β r t : ℝ} {n : ℕ} {σ u : ℝ → ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ≠ 0)
    (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 2 u)
    (heq1 : IsKambapalliEquation1 δ σ u r t)
    (heq2 : IsKambapalliEquation2 n δ β σ u r t) :
    scaleR κ n p q r ≠ 0 ∧
      IsKambapalliEquation1 δ (scaleSigma κ n p q σ) (scaleU κ n p q u)
        (scaleR κ n p q r) (scaleT κ n p q t) ∧
      IsKambapalliEquation2 n δ (scaleBeta κ p β) (scaleSigma κ n p q σ) (scaleU κ n p q u)
        (scaleR κ n p q r) (scaleT κ n p q t) := by
  set a : ℝ := (2 * (n : ℝ) + 1) * p - q
  set b : ℝ := ((n : ℝ) + 1) * p - q
  have ha_neg : -((2 * (n : ℝ) + 1) * p) + q = -a := by simp only [a]; ring
  have hb_neg : -(((n : ℝ) + 1) * p) + q = -b := by simp only [b]; ring
  have hr_back : κ ^ a * scaleR κ n p q r = r := by
    rw [scaleR_def, ha_neg]; exact rpow_inv_mul_self hκ
  have ht_back : κ ^ b * scaleT κ n p q t = t := by
    rw [scaleT_def, hb_neg]; exact rpow_inv_mul_self hκ
  have hσ_eval : scaleSigma κ n p q σ (scaleR κ n p q r) (scaleT κ n p q t) = κ ^ p * σ r t := by
    rw [scaleSigma_apply]; dsimp only [a, b] at hr_back ht_back; rw [hr_back, ht_back]
  have hu_eval : scaleU κ n p q u (scaleR κ n p q r) (scaleT κ n p q t) = κ ^ q * u r t := by
    rw [scaleU_apply]; dsimp only [a, b] at hr_back ht_back; rw [hr_back, ht_back]
  have hσ_r : derivR (scaleSigma κ n p q σ) (scaleR κ n p q r) (scaleT κ n p q t) =
      κ ^ p * κ ^ a * derivR σ r t := by
    rw [scaleSigma_def, derivR_scale_field (smoothRT_of_le hσ (by decide : (1 : ℕ∞) ≤ 2))]
    dsimp only [a, b] at hr_back ht_back; rw [hr_back, ht_back]
  have hu_r : derivR (scaleU κ n p q u) (scaleR κ n p q r) (scaleT κ n p q t) =
      κ ^ q * κ ^ a * derivR u r t := by
    rw [scaleU_def, derivR_scale_field (smoothRT_of_le hu (by decide : (1 : ℕ∞) ≤ 2))]
    dsimp only [a, b] at hr_back ht_back; rw [hr_back, ht_back]
  have hu_tt : derivTT (scaleU κ n p q u) (scaleR κ n p q r) (scaleT κ n p q t) =
      κ ^ q * (κ ^ b) ^ 2 * derivTT u r t := by
    rw [scaleU_def, derivTT_scale_field hu]
    dsimp only [a, b] at hr_back ht_back; rw [hr_back, ht_back]
  have hdiv_r : ∀ x : ℝ, x / scaleR κ n p q r = κ ^ a * (x / r) := by
    intro x
    rw [scaleR_def, ha_neg, div_mul_eq_div_div, Real.rpow_neg hκ.le, div_inv_eq_mul]
    ring
  have hpow1 : κ ^ p * κ ^ a = κ ^ q * (κ ^ b) ^ 2 := by
    rw [← Real.rpow_natCast (κ ^ b) 2, ← Real.rpow_mul hκ.le, ← Real.rpow_add hκ,
      ← Real.rpow_add hκ]
    congr 1; simp only [a, b]; push_cast; ring
  have hpow2 : κ ^ q * κ ^ a = κ ^ p * (κ ^ (2 * p)) ^ n := by
    rw [← Real.rpow_natCast (κ ^ (2 * p)) n, ← Real.rpow_mul hκ.le, ← Real.rpow_add hκ,
      ← Real.rpow_add hκ]
    congr 1; simp only [a]; ring
  refine ⟨mul_ne_zero (Real.rpow_pos_of_pos hκ _).ne' hr, ?_, ?_⟩
  · rw [isKambapalliEquation1_iff, hσ_r, hσ_eval, hdiv_r, hu_tt]
    have h1 := congrArg (fun z ↦ κ ^ p * κ ^ a * z) ((isKambapalliEquation1_iff _ _ _ _ _).mp heq1)
    calc
      κ ^ p * κ ^ a * derivR σ r t + κ ^ a * (2 * (κ ^ p * σ r t) / r)
          = κ ^ p * κ ^ a * (derivR σ r t + 2 * σ r t / r) := by ring
      _ = κ ^ p * κ ^ a * (δ * derivTT u r t) := h1
      _ = δ * (κ ^ q * (κ ^ b) ^ 2 * derivTT u r t) := by rw [← hpow1]; ring
  · rw [isKambapalliEquation2_iff, hu_r, hu_eval, hdiv_r, hσ_eval, scaleBeta_def]
    have h2 :=
      congrArg (fun z ↦ κ ^ q * κ ^ a * z) ((isKambapalliEquation2_iff _ _ _ _ _ _ t).mp heq2)
    have hfactor : κ ^ (2 * p) * β + (κ ^ p * σ r t) ^ 2 = κ ^ (2 * p) * (β + σ r t ^ 2) := by
      have hp2 : (κ ^ p) ^ 2 = κ ^ (2 * p) := by
        rw [← Real.rpow_natCast (κ ^ p) 2, ← Real.rpow_mul hκ.le]; congr 1; ring
      calc
        κ ^ (2 * p) * β + (κ ^ p * σ r t) ^ 2 = κ ^ (2 * p) * β + (κ ^ p) ^ 2 * σ r t ^ 2 := by
          ring
        _ = κ ^ (2 * p) * (β + σ r t ^ 2) := by rw [hp2]; ring
    calc
      κ ^ q * κ ^ a * derivR u r t - κ ^ a * (κ ^ q * u r t / r)
          = κ ^ q * κ ^ a * (derivR u r t - u r t / r) := by ring
      _ = κ ^ q * κ ^ a * ((1 / δ) * σ r t * (β + σ r t ^ 2) ^ n) := h2
      _ = (1 / δ) * (κ ^ p * σ r t) * (κ ^ (2 * p) * (β + σ r t ^ 2)) ^ n := by
          rw [hpow2, mul_pow]; ring
      _ = (1 / δ) * (κ ^ p * σ r t) * (κ ^ (2 * p) * β + (κ ^ p * σ r t) ^ 2) ^ n := by
          rw [hfactor]

/-- Rank-uniformity linear system `(\ref{kam-(2.18)-(2.17)-weighteq1})`–
`(\ref{kam-(2.18)-(2.17)-weighteq2})` for scaling weights `(W(D_r), W(D_t), W(σ), W(u), W(β))`. -/
@[expose] def IsRankUniformKambapalliWeights (n : ℕ) (W_Dr W_Dt W_sigma W_u W_beta : ℝ) : Prop :=
  W_sigma + W_Dr = W_u + 2 * W_Dt ∧
    W_u + W_Dr = (2 * (n : ℝ) + 1) * W_sigma ∧
    W_beta = 2 * W_sigma

/-- Equivalence between the rank-uniformity system `(\ref{kam-(2.18)-(2.17)-weighteq1})`–
`(\ref{kam-(2.18)-(2.17)-weighteq2})` and the general weight solution
`(\ref{kam-(2.18)-(2.17)-generalweights})`. -/
theorem rankUniformKambapalliWeights_iff_general (n : ℕ) (W_Dr W_Dt W_sigma W_u W_beta : ℝ) :
    IsRankUniformKambapalliWeights n W_Dr W_Dt W_sigma W_u W_beta ↔
      W_Dr = (2 * (n : ℝ) + 1) * W_sigma - W_u ∧
        W_Dt = ((n : ℝ) + 1) * W_sigma - W_u ∧
        W_beta = 2 * W_sigma := by
  unfold IsRankUniformKambapalliWeights
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h3⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h3⟩ <;> linarith

/-- Minimal positive weight assignment `(\ref{kam-(2.18)-(2.17)-weightssimple})`:
`W(D_r) = n + 1`, `W(D_t) = 1`, `W(σ) = 1`, `W(u) = n`, `W(β) = 2`. -/
theorem simpleKambapalliWeights_rankUniform (n : ℕ) :
    IsRankUniformKambapalliWeights n ((n : ℝ) + 1) 1 1 (n : ℝ) 2 := by
  rw [rankUniformKambapalliWeights_iff_general]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Lower bounds on any positive integer weight assignment `(W_Dr, W_Dt, W_sigma, W_u, W_beta)`
satisfying the rank-uniformity relations. -/
theorem simpleKambapalliWeights_minimal (n : ℕ) {W_Dr W_Dt W_sigma W_u W_beta : ℤ}
    (hDt : 1 ≤ W_Dt) (hσ : 1 ≤ W_sigma)
    (h1 : W_sigma + W_Dr = W_u + 2 * W_Dt)
    (h2 : W_u + W_Dr = (2 * (n : ℤ) + 1) * W_sigma)
    (h3 : W_beta = 2 * W_sigma) :
    1 ≤ W_sigma ∧ 1 ≤ W_Dt ∧ (n : ℤ) + 1 ≤ W_Dr ∧ 2 ≤ W_beta := by
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have hnσ : (n : ℤ) ≤ (n : ℤ) * W_sigma := by nlinarith
  refine ⟨hσ, hDt, ?_, by linarith⟩
  linarith

/-! ### Subsection 3.2: Candidate density, Euler operators, homotopy operator, and general `n` -/

/-- Step 1 divergence-equivalence identity (lines 712–714):
`σ u_t = D_t(σ u) - u σ_t`. -/
theorem divergence_equiv_sigma_u_t {σ u : ℝ → ℝ → ℝ} {r t : ℝ}
    (hσ : DifferentiableAt ℝ (fun t' ↦ σ r t') t)
    (hu : DifferentiableAt ℝ (fun t' ↦ u r t') t) :
    σ r t * derivT u r t =
      derivT (fun r' t' ↦ σ r' t' * u r' t') r t - u r t * derivT σ r t := by
  rw [derivT_mul hσ hu]
  ring

/-- Twelve-term rank-1 candidate density `(\ref{kam-(2.18)-(2.17)-conslaw3-candidate-Tr-n1})`
(`Table 1`) for `n = 1`, indexed by `c : Fin 12 → ℝ` (`c 0` = `c_1`, ..., `c 11` = `c_{12}`). -/
@[expose] noncomputable def candidateTrN1 (c : Fin 12 → ℝ) (β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    ℝ :=
  c 0 * σ r t + c 1 * u r t + c 2 * β * r * σ r t + c 3 * t * σ r t ^ 2 +
    c 4 * r * σ r t ^ 3 + c 5 * β * r * u r t + c 6 * t * σ r t * u r t +
    c 7 * r * σ r t ^ 2 * u r t + c 8 * t * u r t ^ 2 + c 9 * r * σ r t * u r t ^ 2 +
    c 10 * r * u r t ^ 3 + c 11 * r * u r t * derivT σ r t

theorem candidateTrN1_def (c : Fin 12 → ℝ) (β : ℝ) (σ u : ℝ → ℝ → ℝ) :
    candidateTrN1 c β σ u =
      fun r t ↦ c 0 * σ r t + c 1 * u r t + c 2 * β * r * σ r t + c 3 * t * σ r t ^ 2 +
        c 4 * r * σ r t ^ 3 + c 5 * β * r * u r t + c 6 * t * σ r t * u r t +
        c 7 * r * σ r t ^ 2 * u r t + c 8 * t * u r t ^ 2 + c 9 * r * σ r t * u r t ^ 2 +
        c 10 * r * u r t ^ 3 + c 11 * r * u r t * derivT σ r t := rfl

@[simp]
theorem candidateTrN1_apply (c : Fin 12 → ℝ) (β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    candidateTrN1 c β σ u r t =
      c 0 * σ r t + c 1 * u r t + c 2 * β * r * σ r t + c 3 * t * σ r t ^ 2 +
        c 4 * r * σ r t ^ 3 + c 5 * β * r * u r t + c 6 * t * σ r t * u r t +
        c 7 * r * σ r t ^ 2 * u r t + c 8 * t * u r t ^ 2 + c 9 * r * σ r t * u r t ^ 2 +
        c 10 * r * u r t ^ 3 + c 11 * r * u r t * derivT σ r t := rfl

/-- Verification of `Table 1`: under `n = 1` weights `W(r) = -2`, `W(t) = -1`, `W(σ) = 1`,
`W(u) = 1`, `W(β) = 2`, `W(D_t) = 1`, every monomial in `candidateTrN1` has rank `1`. -/
theorem candidateTrN1_terms_rank_one :
    let Wr : ℤ := -2
    let Wt : ℤ := -1
    let Wσ : ℤ := 1
    let Wu : ℤ := 1
    let Wβ : ℤ := 2
    let WDt : ℤ := 1
    0 + Wσ = 1 ∧ 0 + Wu = 1 ∧
      Wr + (Wβ + Wσ) = 1 ∧ Wt + 2 * Wσ = 1 ∧ Wr + 3 * Wσ = 1 ∧
      Wr + (Wβ + Wu) = 1 ∧ Wt + (Wσ + Wu) = 1 ∧ Wr + (2 * Wσ + Wu) = 1 ∧
      Wt + 2 * Wu = 1 ∧ Wr + (Wσ + 2 * Wu) = 1 ∧ Wr + 3 * Wu = 1 ∧
      Wr + (Wu + (Wσ + WDt)) = 1 := by
  decide

private lemma deriv_linear (a1 a0 x : ℝ) :
    deriv (fun z : ℝ ↦ a1 * z + a0) x = a1 := by
  have h : HasDerivAt (fun z : ℝ ↦ a1 * z + a0) (a1 * 1) x :=
    ((hasDerivAt_id x).const_mul a1).add_const a0
  rw [h.deriv]
  ring

private lemma deriv_cubic (a3 a2 a1 a0 x : ℝ) :
    deriv (fun z : ℝ ↦ a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0) x =
      3 * a3 * x ^ 2 + 2 * a2 * x + a1 := by
  have h : HasDerivAt (fun z : ℝ ↦ a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0)
      (a3 * ((3 : ℕ) * x ^ (3 - 1) * 1) + a2 * ((2 : ℕ) * x ^ (2 - 1) * 1) + a1 * 1) x :=
    (((((hasDerivAt_id x).pow 3).const_mul a3).add
      (((hasDerivAt_id x).pow 2).const_mul a2)).add
      ((hasDerivAt_id x).const_mul a1)).add_const a0
  rw [h.deriv]
  ring

private lemma deriv_quartic (a4 a3 a2 a1 a0 x : ℝ) :
    deriv (fun z : ℝ ↦ a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0) x =
      4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1 := by
  have h : HasDerivAt (fun z : ℝ ↦ a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0)
      (a4 * ((4 : ℕ) * x ^ (4 - 1) * 1) + a3 * ((3 : ℕ) * x ^ (3 - 1) * 1) +
        a2 * ((2 : ℕ) * x ^ (2 - 1) * 1) + a1 * 1) x :=
    ((((((hasDerivAt_id x).pow 4).const_mul a4).add
      (((hasDerivAt_id x).pow 3).const_mul a3)).add
      (((hasDerivAt_id x).pow 2).const_mul a2)).add
      ((hasDerivAt_id x).const_mul a1)).add_const a0
  rw [h.deriv]
  ring

private lemma deriv_quintic (a5 a4 a3 a2 a1 a0 x : ℝ) :
    deriv (fun z : ℝ ↦ a5 * z ^ 5 + a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0) x =
      5 * a5 * x ^ 4 + 4 * a4 * x ^ 3 + 3 * a3 * x ^ 2 + 2 * a2 * x + a1 := by
  have h : HasDerivAt (fun z : ℝ ↦ a5 * z ^ 5 + a4 * z ^ 4 + a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0)
      (a5 * ((5 : ℕ) * x ^ (5 - 1) * 1) + a4 * ((4 : ℕ) * x ^ (4 - 1) * 1) +
        a3 * ((3 : ℕ) * x ^ (3 - 1) * 1) + a2 * ((2 : ℕ) * x ^ (2 - 1) * 1) + a1 * 1) x :=
    (((((((hasDerivAt_id x).pow 5).const_mul a5).add
      (((hasDerivAt_id x).pow 4).const_mul a4)).add
      (((hasDerivAt_id x).pow 3).const_mul a3)).add
      (((hasDerivAt_id x).pow 2).const_mul a2)).add
      ((hasDerivAt_id x).const_mul a1)).add_const a0
  rw [h.deriv]
  ring

/-- Step 2 off-shell radial derivative `(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-n1-org})`. -/
theorem derivR_candidateTrN1_offshell (c : Fin 12 → ℝ) (β : ℝ) {σ u : ℝ → ℝ → ℝ}
    (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 1 u) (r t : ℝ) :
    derivR (candidateTrN1 c β σ u) r t =
      c 0 * derivR σ r t + c 1 * derivR u r t +
        c 2 * β * (σ r t + r * derivR σ r t) +
        2 * c 3 * t * σ r t * derivR σ r t +
        c 4 * (σ r t ^ 3 + 3 * r * σ r t ^ 2 * derivR σ r t) +
        c 5 * β * (u r t + r * derivR u r t) +
        c 6 * t * (derivR σ r t * u r t + σ r t * derivR u r t) +
        c 7 * (σ r t ^ 2 * u r t + 2 * r * σ r t * derivR σ r t * u r t +
          r * σ r t ^ 2 * derivR u r t) +
        2 * c 8 * t * u r t * derivR u r t +
        c 9 * (σ r t * u r t ^ 2 + r * derivR σ r t * u r t ^ 2 +
          2 * r * σ r t * u r t * derivR u r t) +
        c 10 * (u r t ^ 3 + 3 * r * u r t ^ 2 * derivR u r t) +
        c 11 * (u r t * derivT σ r t + r * derivR u r t * derivT σ r t +
          r * u r t * derivRT σ r t) := by
  have hdσ : DifferentiableAt ℝ (fun r' ↦ σ r' t) r :=
    hσ.differentiableAt_r (by decide : (1 : ℕ∞) ≤ 2) r t
  have hdu : DifferentiableAt ℝ (fun r' ↦ u r' t) r := hu.differentiableAt_r le_rfl r t
  have hσt : IsSmoothRT 1 (derivT σ) := hσ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hdσt : DifferentiableAt ℝ (fun r' ↦ derivT σ r' t) r :=
    hσt.differentiableAt_r le_rfl r t
  have hsum : HasDerivAt (fun r' ↦ candidateTrN1 c β σ u r' t)
      (c 0 * derivR σ r t + c 1 * derivR u r t +
        c 2 * β * (1 * σ r t + r * derivR σ r t) +
        c 3 * t * ((2 : ℕ) * σ r t ^ (2 - 1) * derivR σ r t) +
        c 4 * (1 * σ r t ^ 3 + r * ((3 : ℕ) * σ r t ^ (3 - 1) * derivR σ r t)) +
        c 5 * β * (1 * u r t + r * derivR u r t) +
        c 6 * t * (derivR σ r t * u r t + σ r t * derivR u r t) +
        c 7 * ((1 * σ r t ^ 2 + r * ((2 : ℕ) * σ r t ^ (2 - 1) * derivR σ r t)) * u r t +
          r * σ r t ^ 2 * derivR u r t) +
        c 8 * t * ((2 : ℕ) * u r t ^ (2 - 1) * derivR u r t) +
        c 9 * ((1 * σ r t + r * derivR σ r t) * u r t ^ 2 +
          r * σ r t * ((2 : ℕ) * u r t ^ (2 - 1) * derivR u r t)) +
        c 10 * (1 * u r t ^ 3 + r * ((3 : ℕ) * u r t ^ (3 - 1) * derivR u r t)) +
        c 11 * ((1 * u r t + r * derivR u r t) * derivT σ r t +
          r * u r t * derivRT σ r t)) r := by
    unfold candidateTrN1
    have h_id : HasDerivAt (fun r' : ℝ ↦ r') 1 r := hasDerivAt_id r
    have h_s : HasDerivAt (fun r' ↦ σ r' t) (derivR σ r t) r := hdσ.hasDerivAt
    have h_u : HasDerivAt (fun r' ↦ u r' t) (derivR u r t) r := hdu.hasDerivAt
    have h_st : HasDerivAt (fun r' ↦ derivT σ r' t) (derivRT σ r t) r := hdσt.hasDerivAt
    have hraw := ((((((((((((h_s.const_mul (c 0)).add (h_u.const_mul (c 1))).add
      ((h_id.mul h_s).const_mul (c 2 * β))).add
      ((h_s.pow 2).const_mul (c 3 * t))).add
      ((h_id.mul (h_s.pow 3)).const_mul (c 4))).add
      ((h_id.mul h_u).const_mul (c 5 * β))).add
      ((h_s.mul h_u).const_mul (c 6 * t))).add
      (((h_id.mul (h_s.pow 2)).mul h_u).const_mul (c 7))).add
      ((h_u.pow 2).const_mul (c 8 * t))).add
      (((h_id.mul h_s).mul (h_u.pow 2)).const_mul (c 9))).add
      ((h_id.mul (h_u.pow 3)).const_mul (c 10))).add
      (((h_id.mul h_u).mul h_st).const_mul (c 11)))
    convert hraw using 1
    ext r'; dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  rw [derivR_def, hsum.deriv]
  ring

/-- On-shell jet polynomial `P = D_r T^r` (`(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-on-system-n1})`)
for `n = 1` in jet coordinates `(r, t, σ, u, σ_t, u_tt, u_ttt)`. -/
@[expose] noncomputable def candidateDrTrOnSystemN1
    (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) : ℝ :=
  -(c 0 / r) * (2 * σ - δ * r * u_tt) +
    (c 1 / (r * δ)) * (δ * u + r * σ * (β + σ ^ 2)) +
    c 2 * β * (-σ + δ * r * u_tt) +
    c 3 * (-(4 * t / r) * σ ^ 2 + 2 * δ * t * σ * u_tt) +
    c 4 * (-5 * σ ^ 3 + 3 * δ * r * σ ^ 2 * u_tt) +
    c 5 * (2 * β * u + (r * β / δ) * σ * (β + σ ^ 2)) +
    c 6 * (-(t / r) * σ * u + δ * t * u * u_tt + (t / δ) * σ ^ 2 * (β + σ ^ 2)) +
    c 7 * (-2 * σ ^ 2 * u + 2 * δ * r * σ * u * u_tt + (r / δ) * σ ^ 3 * (β + σ ^ 2)) +
    c 8 * ((2 * t / r) * u ^ 2 + (2 * t / δ) * σ * u * (β + σ ^ 2)) +
    c 9 * (σ * u ^ 2 + δ * r * u ^ 2 * u_tt + (2 * r / δ) * σ ^ 2 * u * (β + σ ^ 2)) +
    c 10 * (4 * u ^ 3 + (3 * r / δ) * σ * u ^ 2 * (β + σ ^ 2)) +
    (c 11 * r / δ) * (σ * σ_t * (β + σ ^ 2) + δ ^ 2 * u * u_ttt)

/-- On solutions of the `n = 1` Kambapalli system, `derivR (candidateTrN1 c β σ u) r t`
equals `candidateDrTrOnSystemN1`. -/
theorem derivR_candidateTrN1_onshell (c : Fin 12 → ℝ) {δ β r t : ℝ} {σ u : ℝ → ℝ → ℝ}
    (hr : r ≠ 0) (hδ : δ ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (heq1 : ∀ t', IsKambapalliEquation1 δ σ u r t')
    (heq2 : IsKambapalliEquation2 1 δ β σ u r t) :
    derivR (candidateTrN1 c β σ u) r t =
      candidateDrTrOnSystemN1 c δ β r t (σ r t) (u r t) (derivT σ r t)
        (derivTT u r t) (derivTTT u r t) := by
  have hσr : derivR σ r t = -2 * σ r t / r + δ * derivTT u r t := by
    have h := (isKambapalliEquation1_iff δ σ u r t).mp (heq1 t)
    calc
      derivR σ r t = (derivR σ r t + 2 * σ r t / r) - 2 * σ r t / r := by ring
      _ = δ * derivTT u r t - 2 * σ r t / r := by rw [h]
      _ = -2 * σ r t / r + δ * derivTT u r t := by ring
  have hur : derivR u r t = u r t / r + (1 / δ) * σ r t * (β + σ r t ^ 2) := by
    have h := (isKambapalliEquation2_iff 1 δ β σ u r t).mp heq2
    rw [pow_one] at h
    calc
      derivR u r t = (derivR u r t - u r t / r) + u r t / r := by ring
      _ = (1 / δ) * σ r t * (β + σ r t ^ 2) + u r t / r := by rw [h]
      _ = u r t / r + (1 / δ) * σ r t * (β + σ r t ^ 2) := by ring
  have hfun : (fun t' ↦ derivR σ r t') = fun t' ↦ -2 * σ r t' / r + δ * derivTT u r t' := by
    ext t'
    have h := (isKambapalliEquation1_iff δ σ u r t').mp (heq1 t')
    calc
      derivR σ r t' = (derivR σ r t' + 2 * σ r t' / r) - 2 * σ r t' / r := by ring
      _ = δ * derivTT u r t' - 2 * σ r t' / r := by rw [h]
      _ = -2 * σ r t' / r + δ * derivTT u r t' := by ring
  have hdσt : DifferentiableAt ℝ (fun t' ↦ σ r t') t :=
    hσ.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 3) r t
  have hutt_sm : IsSmoothRT 1 (derivTT u) :=
    (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT le_rfl
  have hdutt : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    hutt_sm.differentiableAt_t le_rfl r t
  have hσtr : derivTR σ r t = -2 * derivT σ r t / r + δ * derivTTT u r t := by
    rw [derivTR_def, derivT_def, hfun]
    have h1 : HasDerivAt (fun t' ↦ -2 * σ r t' / r) (-2 * derivT σ r t / r) t := by
      simpa [derivT_def] using (hdσt.hasDerivAt.const_mul (-2)).div_const r
    have h2 : HasDerivAt (fun t' ↦ δ * derivTT u r t') (δ * derivTTT u r t) t :=
      hdutt.hasDerivAt.const_mul δ
    exact (h1.add h2).deriv
  have hσrt : derivRT σ r t = -2 * derivT σ r t / r + δ * derivTTT u r t := by
    rw [hσ.derivRT_eq_derivTR (by decide : (2 : ℕ∞) ≤ 3), hσtr]
  rw [derivR_candidateTrN1_offshell c β (smoothRT_of_le hσ (by decide : (2 : ℕ∞) ≤ 3))
    (smoothRT_of_le hu (by decide : (1 : ℕ∞) ≤ 3)), hσr, hur, hσrt]
  unfold candidateDrTrOnSystemN1
  field_simp [hr, hδ]
  ring

/-- Total time derivative `D_t` on jet functions `G(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)` evaluated
at `(r, t, σ, u, σ_t, σ_tt, u_t, u_tt, u_ttt, u_tttt)`. -/
noncomputable def jetDtN1 (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt : ℝ) : ℝ :=
  deriv (fun t' ↦ G r t' σ u σ_t u_t u_tt u_ttt) t +
    σ_t * deriv (fun s ↦ G r t s u σ_t u_t u_tt u_ttt) σ +
    σ_tt * deriv (fun s_t ↦ G r t σ u s_t u_t u_tt u_ttt) σ_t +
    u_t * deriv (fun w ↦ G r t σ w σ_t u_t u_tt u_ttt) u +
    u_tt * deriv (fun w_t ↦ G r t σ u σ_t w_t u_tt u_ttt) u_t +
    u_ttt * deriv (fun w_tt ↦ G r t σ u σ_t u_t w_tt u_ttt) u_tt +
    u_tttt * deriv (fun w_ttt ↦ G r t σ u σ_t u_t u_tt w_ttt) u_ttt

/-- Evaluation of an 8-variable jet function `G(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)` along the
degree-2 Taylor jet curve parameterized by time increment `s : ℝ`. -/
noncomputable def jetCurve2N1 (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt s : ℝ) : ℝ :=
  G r (t + s)
    (σ + σ_t * s + σ_tt * s ^ 2 / 2)
    (u + u_t * s + u_tt * s ^ 2 / 2)
    (σ_t + σ_tt * s + σ_ttt * s ^ 2 / 2)
    (u_t + u_tt * s + u_ttt * s ^ 2 / 2)
    (u_tt + u_ttt * s + u_tttt * s ^ 2 / 2)
    (u_ttt + u_tttt * s + u_ttttt * s ^ 2 / 2)

/-- Evaluation of an 8-variable jet function `G(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)` along the
degree-3 Taylor jet curve parameterized by time increment `s : ℝ`. -/
noncomputable def jetCurve3N1 (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt s : ℝ) : ℝ :=
  G r (t + s)
    (σ + σ_t * s + σ_tt * s ^ 2 / 2 + σ_ttt * s ^ 3 / 6)
    (u + u_t * s + u_tt * s ^ 2 / 2 + u_ttt * s ^ 3 / 6)
    (σ_t + σ_tt * s + σ_ttt * s ^ 2 / 2 + σ_tttt * s ^ 3 / 6)
    (u_t + u_tt * s + u_ttt * s ^ 2 / 2 + u_tttt * s ^ 3 / 6)
    (u_tt + u_ttt * s + u_tttt * s ^ 2 / 2 + u_ttttt * s ^ 3 / 6)
    (u_ttt + u_tttt * s + u_ttttt * s ^ 2 / 2 + u_tttttt * s ^ 3 / 6)

/-- Second total time derivative `D_t^2 G` on 8-variable jet functions
`G(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)`. -/
noncomputable def jetDt2N1 (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) : ℝ :=
  deriv (deriv (jetCurve2N1 G r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt)) 0

/-- Third total time derivative `D_t^3 G` on 8-variable jet functions
`G(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)`. -/
noncomputable def jetDt3N1 (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt : ℝ) : ℝ :=
  deriv (deriv (deriv
    (jetCurve3N1 G r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt))) 0

/-- Euler variational operator `ℰ_σ = ∂/∂σ - D_t (∂/∂σ_t)` (`(\ref{euler-sigma})`) for `K = 1`
on jet functions `P(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)`. -/
noncomputable def eulerSigmaN1 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt : ℝ) : ℝ :=
  deriv (fun s ↦ P r t s u σ_t u_t u_tt u_ttt) σ -
    jetDtN1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
      deriv (fun z ↦ P r' t' s w z w_t w_tt w_ttt) s_t)
      r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt

/-- Euler variational operator `ℰ_u = ∂/∂u - D_t (∂/∂u_t) + D_t^2 (∂/∂u_tt) - D_t^3 (∂/∂u_ttt)`
(`(\ref{euleru-on-P})`) for `K = 3` on jet functions `P(r, t, σ, u, σ_t, u_t, u_tt, u_ttt)`. -/
noncomputable def eulerUN1 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt : ℝ) : ℝ :=
  deriv (fun w ↦ P r t σ w σ_t u_t u_tt u_ttt) u -
    jetDtN1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
      deriv (fun z ↦ P r' t' s w s_t z w_tt w_ttt) w_t)
      r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt +
    jetDt2N1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
      deriv (fun z ↦ P r' t' s w s_t w_t z w_ttt) w_tt)
      r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt -
    jetDt3N1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
      deriv (fun z ↦ P r' t' s w s_t w_t w_tt z) w_ttt)
      r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt

private lemma deriv_deriv_poly4_zero (a4 a3 a2 a1 a0 : ℝ) :
    deriv (deriv (fun s : ℝ ↦
      a4 * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0)) 0 = 2 * a2 := by
  have h1 : deriv (fun s : ℝ ↦ a4 * s ^ 4 + a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0) =
      fun s ↦ (4 * a4) * s ^ 3 + (3 * a3) * s ^ 2 + (2 * a2) * s + a1 := by
    ext s; rw [deriv_quartic]
  rw [h1, deriv_cubic]; ring

private lemma deriv_deriv_deriv_cubic_zero (a3 a2 a1 a0 : ℝ) :
    deriv (deriv (deriv (fun s : ℝ ↦
      a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0))) 0 = 6 * a3 := by
  have h1 : deriv (fun s : ℝ ↦ a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0) =
      fun s ↦ 0 * s ^ 3 + (3 * a3) * s ^ 2 + (2 * a2) * s + a1 := by
    ext s; rw [deriv_cubic]; ring
  have h2 : deriv (fun s ↦ 0 * s ^ 3 + (3 * a3) * s ^ 2 + (2 * a2) * s + a1) =
      fun s ↦ (6 * a3) * s + 2 * a2 := by
    ext s; rw [deriv_cubic]; ring
  rw [h1, h2, deriv_linear]

private lemma deriv_candidate_sigma (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) :
    deriv (fun s ↦ candidateDrTrOnSystemN1 c δ β r t s u σ_t u_tt u_ttt) σ =
      -(2 * c 0 / r) + (c 1 / (r * δ)) * r * (β + 3 * σ ^ 2) - c 2 * β +
        c 3 * (-(8 * t / r) * σ + 2 * δ * t * u_tt) +
        c 4 * (-15 * σ ^ 2 + 6 * δ * r * σ * u_tt) +
        c 5 * (r * β / δ) * (β + 3 * σ ^ 2) +
        c 6 * (-(t / r) * u + (t / δ) * (2 * β * σ + 4 * σ ^ 3)) +
        c 7 * (-4 * σ * u + 2 * δ * r * u * u_tt + (r / δ) * (3 * β * σ ^ 2 + 5 * σ ^ 4)) +
        c 8 * (2 * t / δ) * u * (β + 3 * σ ^ 2) +
        c 9 * (u ^ 2 + (2 * r / δ) * u * (2 * β * σ + 4 * σ ^ 3)) +
        c 10 * (3 * r / δ) * u ^ 2 * (β + 3 * σ ^ 2) +
        (c 11 * r / δ) * σ_t * (β + 3 * σ ^ 2) := by
  have heq : (fun s ↦ candidateDrTrOnSystemN1 c δ β r t s u σ_t u_tt u_ttt) =
      fun s ↦ (c 7 * (r / δ)) * s ^ 5 +
        (c 6 * (t / δ) + c 9 * (2 * r / δ) * u) * s ^ 4 +
        (c 1 / (r * δ) * r + c 4 * (-5) + c 5 * (r * β / δ) + c 7 * (r / δ) * β +
          c 8 * (2 * t / δ) * u + c 10 * (3 * r / δ) * u ^ 2 + (c 11 * r / δ) * σ_t) * s ^ 3 +
        (c 3 * (-(4 * t / r)) + c 4 * (3 * δ * r * u_tt) + c 6 * (t / δ) * β +
          c 7 * (-2 * u) + c 9 * (2 * r / δ) * u * β) * s ^ 2 +
        (-(c 0 / r) * 2 + c 1 / (r * δ) * r * β - c 2 * β + c 3 * (2 * δ * t * u_tt) +
          c 5 * (r * β / δ) * β + c 6 * (-(t / r) * u) + c 7 * (2 * δ * r * u * u_tt) +
          c 8 * (2 * t / δ) * u * β + c 9 * u ^ 2 + c 10 * (3 * r / δ) * u ^ 2 * β +
          (c 11 * r / δ) * σ_t * β) * s +
        candidateDrTrOnSystemN1 c δ β r t 0 u σ_t u_tt u_ttt := by
    ext s; unfold candidateDrTrOnSystemN1; ring
  rw [heq, deriv_quintic]
  ring

private lemma deriv_candidate_sigma_t (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) :
    deriv (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u z u_tt u_ttt) σ_t =
      (c 11 * r / δ) * σ * (β + σ ^ 2) := by
  have heq : (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u z u_tt u_ttt) =
      fun z ↦ ((c 11 * r / δ) * σ * (β + σ ^ 2)) * z +
        candidateDrTrOnSystemN1 c δ β r t σ u 0 u_tt u_ttt := by
    ext z; unfold candidateDrTrOnSystemN1; ring
  rw [heq, deriv_linear]

private lemma deriv_candidate_u (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) :
    deriv (fun w ↦ candidateDrTrOnSystemN1 c δ β r t σ w σ_t u_tt u_ttt) u =
      (c 1 / (r * δ)) * δ + 2 * c 5 * β +
        c 6 * (-(t / r) * σ + δ * t * u_tt) +
        c 7 * (-2 * σ ^ 2 + 2 * δ * r * σ * u_tt) +
        c 8 * ((4 * t / r) * u + (2 * t / δ) * σ * (β + σ ^ 2)) +
        c 9 * (2 * σ * u + 2 * δ * r * u * u_tt + (2 * r / δ) * σ ^ 2 * (β + σ ^ 2)) +
        c 10 * (12 * u ^ 2 + (6 * r / δ) * σ * u * (β + σ ^ 2)) +
        (c 11 * r / δ) * δ ^ 2 * u_ttt := by
  have heq : (fun w ↦ candidateDrTrOnSystemN1 c δ β r t σ w σ_t u_tt u_ttt) =
      fun w ↦ (4 * c 10) * w ^ 3 +
        (c 8 * (2 * t / r) + c 9 * (σ + δ * r * u_tt) +
          c 10 * (3 * r / δ) * σ * (β + σ ^ 2)) * w ^ 2 +
        ((c 1 / (r * δ)) * δ + 2 * c 5 * β +
          c 6 * (-(t / r) * σ + δ * t * u_tt) +
          c 7 * (-2 * σ ^ 2 + 2 * δ * r * σ * u_tt) +
          c 8 * (2 * t / δ) * σ * (β + σ ^ 2) +
          c 9 * (2 * r / δ) * σ ^ 2 * (β + σ ^ 2) +
          (c 11 * r / δ) * δ ^ 2 * u_ttt) * w +
        candidateDrTrOnSystemN1 c δ β r t σ 0 σ_t u_tt u_ttt := by
    ext w; unfold candidateDrTrOnSystemN1; ring
  rw [heq, deriv_cubic]
  ring

private lemma deriv_candidate_u_t (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_t u_tt u_ttt : ℝ) :
    deriv (fun _z ↦ candidateDrTrOnSystemN1 c δ β r t σ u σ_t u_tt u_ttt) u_t = 0 :=
  deriv_const u_t _

private lemma deriv_candidate_u_tt (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) :
    deriv (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u σ_t z u_ttt) u_tt =
      -(c 0 / r) * (-(δ * r)) + δ * r * β * c 2 + 2 * δ * t * σ * c 3 + 3 * δ * r * σ ^ 2 * c 4 +
        δ * t * u * c 6 + 2 * δ * r * σ * u * c 7 + δ * r * u ^ 2 * c 9 := by
  have heq : (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u σ_t z u_ttt) =
      fun z ↦ (-(c 0 / r) * (-(δ * r)) + δ * r * β * c 2 + 2 * δ * t * σ * c 3 +
        3 * δ * r * σ ^ 2 * c 4 + δ * t * u * c 6 + 2 * δ * r * σ * u * c 7 +
        δ * r * u ^ 2 * c 9) * z +
        candidateDrTrOnSystemN1 c δ β r t σ u σ_t 0 u_ttt := by
    ext z; unfold candidateDrTrOnSystemN1; ring
  rw [heq, deriv_linear]

private lemma deriv_candidate_u_ttt (c : Fin 12 → ℝ) (δ β r t σ u σ_t u_tt u_ttt : ℝ) :
    deriv (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u σ_t u_tt z) u_ttt =
      (c 11 * r / δ) * δ ^ 2 * u := by
  have heq : (fun z ↦ candidateDrTrOnSystemN1 c δ β r t σ u σ_t u_tt z) =
      fun z ↦ ((c 11 * r / δ) * δ ^ 2 * u) * z +
        candidateDrTrOnSystemN1 c δ β r t σ u σ_t u_tt 0 := by
    ext z; unfold candidateDrTrOnSystemN1; ring
  rw [heq, deriv_linear]

/-- Explicit evaluation of `ℰ_σ P` (`(\ref{eulersigma-on-P})`) on `candidateDrTrOnSystemN1`. -/
theorem eulerSigmaN1_candidateDrTrOnSystemN1 (c : Fin 12 → ℝ)
    {δ r : ℝ} (hr : r ≠ 0) (hδ : δ ≠ 0)
    (β t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt : ℝ) :
    eulerSigmaN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
      candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
      r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt =
      -(2 * c 0 / r) + β * c 1 / δ - β * c 2 + r * β ^ 2 * c 5 / δ +
        (2 * t / (δ * r)) * (β * r * c 6 - 4 * δ * c 3) * σ +
        (3 * (c 1 - 5 * δ * c 4 + r * β * c 5 + r * β * c 7) / δ) * σ ^ 2 +
        (4 * t * c 6 / δ) * σ ^ 3 + (5 * r * c 7 / δ) * σ ^ 4 -
        (t * c 6 / r) * u + (2 * t * β * c 8 / δ) * u +
        (-4 * c 7 + 4 * r * β * c 9 / δ) * σ * u +
        (6 * t * c 8 / δ) * σ ^ 2 * u + (8 * r * c 9 / δ) * σ ^ 3 * u +
        (c 9 + 3 * r * β * c 10 / δ) * u ^ 2 + (9 * r * c 10 / δ) * σ ^ 2 * u ^ 2 +
        2 * δ * t * c 3 * u_tt + 6 * δ * r * c 4 * σ * u_tt + 2 * δ * r * c 7 * u * u_tt := by
  unfold eulerSigmaN1 jetDtN1
  dsimp only
  simp only [deriv_candidate_sigma, deriv_candidate_sigma_t, deriv_const,
    mul_zero, zero_add, add_zero]
  have hd_s : deriv (fun s ↦ (c 11 * r / δ) * s * (β + s ^ 2)) σ =
      (c 11 * r / δ) * (β + 3 * σ ^ 2) := by
    have heq : (fun s ↦ (c 11 * r / δ) * s * (β + s ^ 2)) =
        fun s ↦ (c 11 * r / δ) * s ^ 3 + 0 * s ^ 2 + ((c 11 * r / δ) * β) * s + 0 := by
      ext s; ring
    rw [heq, deriv_cubic]
    ring
  rw [hd_s]
  field_simp [hr, hδ]
  ring

/-- Explicit evaluation of `ℰ_u P` (`(\ref{euleru-on-P})`) on `candidateDrTrOnSystemN1`. -/
theorem eulerUN1_candidateDrTrOnSystemN1 (c : Fin 12 → ℝ)
    {δ r : ℝ} (hr : r ≠ 0) (hδ : δ ≠ 0)
    (β t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt : ℝ) :
    eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
      candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
      r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt =
      c 1 / r + 2 * β * c 5 +
        (t / (δ * r)) * (2 * β * r * c 8 - δ * c 6) * σ -
        2 * c 7 * σ ^ 2 + (2 * t * c 8 / δ) * σ ^ 3 +
        (2 * r * β * c 9 / δ) * σ ^ 2 + (2 * r * c 9 / δ) * σ ^ 4 +
        (4 * t * c 8 / r) * u + 2 * c 9 * σ * u + 12 * c 10 * u ^ 2 +
        (6 * r * c 10 / δ) * σ * u * (β + σ ^ 2) +
        2 * δ * t * c 6 * u_tt + 4 * δ * r * c 7 * σ * u_tt + 4 * δ * r * c 9 * u * u_tt +
        (4 * δ * c 3 + 6 * δ * r * c 4 * σ_t + 2 * δ * r * c 7 * u_t) * σ_t +
        (2 * δ * t * c 3 + 6 * δ * r * c 4 * σ + 2 * δ * r * c 7 * u) * σ_tt +
        (2 * δ * c 6 + 2 * δ * r * c 7 * σ_t + 2 * δ * r * c 9 * u_t) * u_t := by
  unfold eulerUN1 jetDtN1 jetDt2N1 jetDt3N1
  dsimp only
  simp only [deriv_candidate_u, deriv_candidate_u_tt, deriv_candidate_u_ttt,
    deriv_const, mul_zero, add_zero]
  have hj2 : jetCurve2N1 (fun r' t' s w _ _ _ _ ↦
      -(c 0 / r') * (-(δ * r')) + δ * r' * β * c 2 + 2 * δ * t' * s * c 3 +
        3 * δ * r' * s ^ 2 * c 4 + δ * t' * w * c 6 + 2 * δ * r' * s * w * c 7 +
        δ * r' * w ^ 2 * c 9)
      r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt =
      fun s : ℝ ↦
        (3 * δ * r * c 4 * (σ_tt / 2) ^ 2 + 2 * δ * r * c 7 * (σ_tt / 2) * (u_tt / 2) +
          δ * r * c 9 * (u_tt / 2) ^ 2) * s ^ 4 +
        (δ * c 3 * σ_tt + 3 * δ * r * c 4 * σ_t * σ_tt + δ * c 6 * (u_tt / 2) +
          2 * δ * r * c 7 * (σ_t * (u_tt / 2) + (σ_tt / 2) * u_t) +
          δ * r * c 9 * u_t * u_tt) * s ^ 3 +
        (δ * c 3 * (t * σ_tt + 2 * σ_t) + 3 * δ * r * c 4 * (σ_t ^ 2 + σ * σ_tt) +
          δ * c 6 * (t * (u_tt / 2) + u_t) +
          2 * δ * r * c 7 * (σ * (u_tt / 2) + σ_t * u_t + (σ_tt / 2) * u) +
          δ * r * c 9 * (u_t ^ 2 + u * u_tt)) * s ^ 2 +
        (2 * δ * c 3 * (t * σ_t + σ) + 6 * δ * r * c 4 * σ * σ_t +
          δ * c 6 * (t * u_t + u) + 2 * δ * r * c 7 * (σ * u_t + σ_t * u) +
          2 * δ * r * c 9 * u * u_t) * s +
        (-(c 0 / r) * (-(δ * r)) + δ * r * β * c 2 + 2 * δ * t * σ * c 3 +
          3 * δ * r * σ ^ 2 * c 4 + δ * t * u * c 6 + 2 * δ * r * σ * u * c 7 +
          δ * r * u ^ 2 * c 9) := by
    ext s; unfold jetCurve2N1; ring
  have hj3 : jetCurve3N1 (fun r' _ _ w _ _ _ _ ↦ (c 11 * r' / δ) * δ ^ 2 * w)
      r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt =
      fun s : ℝ ↦ ((c 11 * r / δ) * δ ^ 2 * u_ttt / 6) * s ^ 3 +
        ((c 11 * r / δ) * δ ^ 2 * u_tt / 2) * s ^ 2 +
        ((c 11 * r / δ) * δ ^ 2 * u_t) * s + ((c 11 * r / δ) * δ ^ 2 * u) := by
    ext s; unfold jetCurve3N1; ring
  rw [hj2, hj3, deriv_deriv_poly4_zero, deriv_deriv_deriv_cubic_zero]
  field_simp [hr, hδ]
  ring

/-- Step 2 uniqueness theorem (lines 806–816): vanishing of `ℰ_σ P` and `ℰ_u P` identically on
the jet space (`r ≠ 0`, `δ ≠ 0`, `β ≠ 0`) forces `c_1 = ... = c_{11} = 0` (`c 0 = ... = c 10 = 0`),
while `c_{12}` (`c 11`) remains completely arbitrary. -/
theorem candidateTrN1_coeff_uniqueness (c : Fin 12 → ℝ) {δ β : ℝ} (hδ : δ ≠ 0) (hβ : β ≠ 0)
    (hEσ : ∀ r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt, r ≠ 0 →
      eulerSigmaN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
        candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
        r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt = 0)
    (hEu : ∀ r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt, r ≠ 0 →
      eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
        candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
        r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt = 0) :
    ∀ i : Fin 11, c i.castSucc = 0 := by
  have eσ : ∀ r t σ u σ_t u_tt : ℝ, r ≠ 0 →
      -(2 * c 0 / r) + β * c 1 / δ - β * c 2 + r * β ^ 2 * c 5 / δ +
        (2 * t / (δ * r)) * (β * r * c 6 - 4 * δ * c 3) * σ +
        (3 * (c 1 - 5 * δ * c 4 + r * β * c 5 + r * β * c 7) / δ) * σ ^ 2 +
        (4 * t * c 6 / δ) * σ ^ 3 + (5 * r * c 7 / δ) * σ ^ 4 -
        (t * c 6 / r) * u + (2 * t * β * c 8 / δ) * u +
        (-4 * c 7 + 4 * r * β * c 9 / δ) * σ * u +
        (6 * t * c 8 / δ) * σ ^ 2 * u + (8 * r * c 9 / δ) * σ ^ 3 * u +
        (c 9 + 3 * r * β * c 10 / δ) * u ^ 2 + (9 * r * c 10 / δ) * σ ^ 2 * u ^ 2 +
        2 * δ * t * c 3 * u_tt + 6 * δ * r * c 4 * σ * u_tt + 2 * δ * r * c 7 * u * u_tt = 0 := by
    intro r t σ u σ_t u_tt hr
    have h := hEσ r t σ u σ_t 0 0 u_tt 0 0 hr
    rwa [eulerSigmaN1_candidateDrTrOnSystemN1 c hr hδ] at h
  have eu : ∀ r t σ u σ_t σ_tt u_t u_tt, r ≠ 0 →
      c 1 / r + 2 * β * c 5 +
        (t / (δ * r)) * (2 * β * r * c 8 - δ * c 6) * σ -
        2 * c 7 * σ ^ 2 + (2 * t * c 8 / δ) * σ ^ 3 +
        (2 * r * β * c 9 / δ) * σ ^ 2 + (2 * r * c 9 / δ) * σ ^ 4 +
        (4 * t * c 8 / r) * u + 2 * c 9 * σ * u + 12 * c 10 * u ^ 2 +
        (6 * r * c 10 / δ) * σ * u * (β + σ ^ 2) +
        2 * δ * t * c 6 * u_tt + 4 * δ * r * c 7 * σ * u_tt + 4 * δ * r * c 9 * u * u_tt +
        (4 * δ * c 3 + 6 * δ * r * c 4 * σ_t + 2 * δ * r * c 7 * u_t) * σ_t +
        (2 * δ * t * c 3 + 6 * δ * r * c 4 * σ + 2 * δ * r * c 7 * u) * σ_tt +
        (2 * δ * c 6 + 2 * δ * r * c 7 * σ_t + 2 * δ * r * c 9 * u_t) * u_t = 0 := by
    intro r t σ u σ_t σ_tt u_t u_tt hr
    have h := hEu r t σ u σ_t σ_tt 0 0 u_t u_tt 0 0 0 0 hr
    rwa [eulerUN1_candidateDrTrOnSystemN1 c hr hδ] at h
  have h01 := eσ 1 0 0 0 0 0 one_ne_zero
  have h02 := eσ 2 0 0 0 0 0 (by norm_num)
  have h03 := eσ 3 0 0 0 0 0 (by norm_num)
  field_simp [hδ] at h01 h02 h03
  have hc0 : c 0 = 0 := by
    have hlin : 2 * δ * c 0 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero hδ)
  have hc5 : c 5 = 0 := by
    have hlin : 2 * β ^ 2 * c 5 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hβ))
  have hu01 := eu 1 0 0 0 0 0 0 0 one_ne_zero
  norm_num [hc5] at hu01
  have hc1 : c 1 = 0 := hu01
  have hc2 : c 2 = 0 := by
    norm_num [hc0, hc1, hc5] at h01
    exact h01.resolve_left (not_or.mpr ⟨hβ, hδ⟩)
  have heσ_u01 := eσ 1 0 0 1 0 0 one_ne_zero
  have heσ_u02 := eσ 2 0 0 1 0 0 (by norm_num)
  norm_num [hc0, hc1, hc2, hc5] at heσ_u01 heσ_u02
  field_simp [hδ] at heσ_u01 heσ_u02
  have hc9 : c 9 = 0 := by
    have hlin : δ * c 9 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left hδ
  have hc10 : c 10 = 0 := by
    have hlin : 3 * β * c 10 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hβ)
  have heσ_u1 := eσ 1 0 0 1 0 1 one_ne_zero
  norm_num [hc0, hc1, hc2, hc5, hc9, hc10] at heσ_u1
  have hc7 : c 7 = 0 := heσ_u1.resolve_left hδ
  have heσ_s1 := eσ 1 0 1 0 0 0 one_ne_zero
  norm_num [hc0, hc1, hc2, hc5, hc7, hc9, hc10] at heσ_s1
  field_simp [hδ] at heσ_s1
  have hc4 : c 4 = 0 := (heσ_s1.resolve_right hδ).resolve_left hδ
  have heσ_ts1 := eσ 1 1 1 0 0 0 one_ne_zero
  have heσ_ts2 := eσ 1 1 2 0 0 0 one_ne_zero
  norm_num [hc0, hc1, hc2, hc4, hc5, hc7, hc9, hc10] at heσ_ts1 heσ_ts2
  field_simp [hδ] at heσ_ts1 heσ_ts2
  have hc6 : c 6 = 0 := by
    have hlin : 24 * c 6 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (by norm_num)
  have hc3 : c 3 = 0 := by
    norm_num [hc6] at heσ_ts1
    exact heσ_ts1.resolve_left hδ
  have heu_ts1 := eu 1 1 1 0 0 0 0 0 one_ne_zero
  have heu_ts2 := eu 1 1 2 0 0 0 0 0 one_ne_zero
  norm_num [hc1, hc3, hc4, hc5, hc6, hc7, hc9, hc10] at heu_ts1 heu_ts2
  field_simp [hδ] at heu_ts1 heu_ts2
  have hc8 : c 8 = 0 := by
    have hlin : 24 * c 8 = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (by norm_num)
  intro i
  fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]

/-- Converse to `candidateTrN1_coeff_uniqueness`: whenever `c_1 = ... = c_{11} = 0`, both Euler
operators `ℰ_σ P` and `ℰ_u P` vanish identically for arbitrary `c_{12}` (`c 11`). -/
theorem candidateTrN1_euler_vanish_of_only_c11 (c : Fin 12 → ℝ)
    (hc : ∀ i : Fin 11, c i.castSucc = 0) {δ r : ℝ} (hr : r ≠ 0) (hδ : δ ≠ 0)
    (β t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt : ℝ) :
    eulerSigmaN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
      candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
      r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt = 0 ∧
    eulerUN1 (fun r' t' s w s_t _ w_tt w_ttt ↦
      candidateDrTrOnSystemN1 c δ β r' t' s w s_t w_tt w_ttt)
      r t σ u σ_t σ_tt σ_ttt σ_tttt u_t u_tt u_ttt u_tttt u_ttttt u_tttttt = 0 := by
  have h0 : c 0 = 0 := hc 0
  have h1 : c 1 = 0 := hc 1
  have h2 : c 2 = 0 := hc 2
  have h3 : c 3 = 0 := hc 3
  have h4 : c 4 = 0 := hc 4
  have h5 : c 5 = 0 := hc 5
  have h6 : c 6 = 0 := hc 6
  have h7 : c 7 = 0 := hc 7
  have h8 : c 8 = 0 := hc 8
  have h9 : c 9 = 0 := hc 9
  have h10 : c 10 = 0 := hc 10
  rw [eulerSigmaN1_candidateDrTrOnSystemN1 c hr hδ, eulerUN1_candidateDrTrOnSystemN1 c hr hδ]
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-! ### Subsection 3.2, Step 3: Homotopy operator for `n = 1` -/

/-- Evaluated on-shell `P = (r / δ) (σ σ_t (β + σ^2) + δ^2 u u_{ttt})`
(`(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-n1-eval})`) obtained at `c_1 = ... = c_{11} = 0`,
`c_{12} = 1`. -/
@[expose] noncomputable def drTrEvalN1 (δ β r _t σ u σ_t _u_t _u_tt u_ttt : ℝ) : ℝ :=
  (r / δ) * (σ * σ_t * (β + σ ^ 2) + δ ^ 2 * u * u_ttt)

/-- Homotopy integrand `I_σ P` (`(\ref{integrandhomotopysigma-on-P})`) for `K = 1`:
`I_σ P = σ (∂P / ∂σ_t)`. -/
noncomputable def integrandSigmaN1 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t u_t u_tt u_ttt : ℝ) : ℝ :=
  σ * deriv (fun z ↦ P r t σ u z u_t u_tt u_ttt) σ_t

/-- Homotopy integrand `I_u P` (`(\ref{integrandhomotopysigma-on-P})`) for `K = 3`:
`I_u P = u (∂P/∂u_t) + (u_t - u D_t)(∂P/∂u_tt) + (u_tt - u_t D_t + u D_t^2)(∂P/∂u_ttt)`. -/
noncomputable def integrandUN1 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) : ℝ :=
  u * deriv (fun z ↦ P r t σ u σ_t z u_tt u_ttt) u_t +
    (u_t * deriv (fun z ↦ P r t σ u σ_t u_t z u_ttt) u_tt -
      u * jetDtN1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
        deriv (fun z ↦ P r' t' s w s_t w_t z w_ttt) w_tt)
        r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt) +
    (u_tt * deriv (fun z ↦ P r t σ u σ_t u_t u_tt z) u_ttt -
      u_t * jetDtN1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
        deriv (fun z ↦ P r' t' s w s_t w_t w_tt z) w_ttt)
        r t σ u σ_t σ_tt u_t u_tt u_ttt u_tttt +
      u * jetDt2N1 (fun r' t' s w s_t w_t w_tt w_ttt ↦
        deriv (fun z ↦ P r' t' s w s_t w_t w_tt z) w_ttt)
        r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt)

/-- Evaluation `(\ref{integrandhomotopysigma-on-P-eval})` of `I_σ P` on `drTrEvalN1`:
`I_σ P = (r / δ) σ^2 (β + σ^2)`. -/
theorem integrandSigmaN1_drTrEvalN1 (δ β r t σ u σ_t u_t u_tt u_ttt : ℝ) :
    integrandSigmaN1 (drTrEvalN1 δ β) r t σ u σ_t u_t u_tt u_ttt =
      (r / δ) * σ ^ 2 * (β + σ ^ 2) := by
  unfold integrandSigmaN1
  have hd : deriv (fun z ↦ drTrEvalN1 δ β r t σ u z u_t u_tt u_ttt) σ_t =
      (r / δ) * σ * (β + σ ^ 2) := by
    have heq : (fun z ↦ drTrEvalN1 δ β r t σ u z u_t u_tt u_ttt) =
        fun z ↦ ((r / δ) * σ * (β + σ ^ 2)) * z +
          drTrEvalN1 δ β r t σ u 0 u_t u_tt u_ttt := by
      ext z; unfold drTrEvalN1; ring
    rw [heq, deriv_linear]
  rw [hd]
  ring

/-- Evaluation `(\ref{integrandhomotopyu-on-P-eval})` of `I_u P` on `drTrEvalN1`:
`I_u P = -r δ (u_t^2 - 2 u u_{tt})`. -/
theorem integrandUN1_drTrEvalN1 {δ : ℝ} (hδ : δ ≠ 0)
    (β r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) :
    integrandUN1 (drTrEvalN1 δ β) r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt =
      -r * δ * (u_t ^ 2 - 2 * u * u_tt) := by
  unfold integrandUN1 jetDtN1 jetDt2N1
  have hd_ut : ∀ w_t : ℝ, deriv (fun z ↦ drTrEvalN1 δ β r t σ u σ_t z u_tt u_ttt) w_t = 0 :=
    fun w_t ↦ deriv_const w_t _
  have hd_utt : ∀ r' t' s w s_t w_t w_tt w_ttt,
      deriv (fun z ↦ drTrEvalN1 δ β r' t' s w s_t w_t z w_ttt) w_tt = 0 :=
    fun _ _ _ _ _ _ w_tt _ ↦ deriv_const w_tt _
  have hd_uttt : ∀ r' t' s w s_t w_t w_tt w_ttt,
      deriv (fun z ↦ drTrEvalN1 δ β r' t' s w s_t w_t w_tt z) w_ttt = (r' / δ) * δ ^ 2 * w := by
    intro r' t' s w s_t w_t w_tt w_ttt
    have heq : (fun z ↦ drTrEvalN1 δ β r' t' s w s_t w_t w_tt z) =
        fun z ↦ ((r' / δ) * δ ^ 2 * w) * z +
          drTrEvalN1 δ β r' t' s w s_t w_t w_tt 0 := by
      ext z; unfold drTrEvalN1; ring
    rw [heq, deriv_linear]
  simp only [hd_ut, hd_utt, hd_uttt, deriv_const, mul_zero, zero_add, add_zero]
  have hd_w1 : ∀ w : ℝ,
      deriv (fun w' ↦ (r / δ) * δ ^ 2 * w') w = (r / δ) * δ ^ 2 := by
    intro w
    have heq : (fun w' ↦ (r / δ) * δ ^ 2 * w') = fun w' ↦ ((r / δ) * δ ^ 2) * w' + 0 := by
      ext w'; ring
    rw [heq, deriv_linear]
  have hj2 : jetCurve2N1 (fun r' _ _ w _ _ _ _ ↦ (r' / δ) * δ ^ 2 * w)
      r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt =
      fun s : ℝ ↦ 0 * s ^ 4 + 0 * s ^ 3 + ((r / δ) * δ ^ 2 * u_tt / 2) * s ^ 2 +
        ((r / δ) * δ ^ 2 * u_t) * s + ((r / δ) * δ ^ 2 * u) := by
    ext s; unfold jetCurve2N1; ring
  have hcancel : r / δ * δ ^ 2 = r * δ := by
    rw [sq, ← mul_assoc, div_mul_cancel₀ r hδ]
  simp only [hd_w1, hj2, deriv_deriv_poly4_zero]
  simp only [hcancel]
  ring

/-- Homotopy operator `ℋ_u P = ∫_0^1 (I_σ P + I_u P)[λ u] dλ / λ` (`(\ref{homotopysigmau-on-P})`)
for `n = 1`. -/
noncomputable def homotopyOperatorN1 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) : ℝ :=
  ∫ l in (0 : ℝ)..1,
    (integrandSigmaN1 P r t (l * σ) (l * u) (l * σ_t) (l * u_t) (l * u_tt) (l * u_ttt) +
      integrandUN1 P r t (l * σ) (l * u) (l * σ_t) (l * σ_tt) (l * σ_ttt)
        (l * u_t) (l * u_tt) (l * u_ttt) (l * u_tttt) (l * u_ttttt)) / l

/-- Evaluation `(\ref{homotopysigmau-on-P-eval})` of `-ℋ_u P` on `drTrEvalN1`:
`-ℋ_u P = -(r / (4 δ)) (2 β σ^2 + σ^4 - 2 δ^2 (u_t^2 - 2 u u_{tt}))`. -/
theorem homotopyOperatorN1_drTrEvalN1 {δ : ℝ} (hδ : δ ≠ 0)
    (β r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) :
    -homotopyOperatorN1 (drTrEvalN1 δ β) r t σ u σ_t σ_tt σ_ttt
        u_t u_tt u_ttt u_tttt u_ttttt =
      -(r / (4 * δ)) * (2 * β * σ ^ 2 + σ ^ 4 - 2 * δ ^ 2 * (u_t ^ 2 - 2 * u * u_tt)) := by
  unfold homotopyOperatorN1
  have hcongr : Set.EqOn
      (fun l : ℝ ↦
        (integrandSigmaN1 (drTrEvalN1 δ β) r t (l * σ) (l * u) (l * σ_t)
            (l * u_t) (l * u_tt) (l * u_ttt) +
          integrandUN1 (drTrEvalN1 δ β) r t (l * σ) (l * u) (l * σ_t) (l * σ_tt) (l * σ_ttt)
            (l * u_t) (l * u_tt) (l * u_ttt) (l * u_tttt) (l * u_ttttt)) / l)
      (fun l : ℝ ↦
        ((r / δ) * β * σ ^ 2 - r * δ * (u_t ^ 2 - 2 * u * u_tt)) * l +
          ((r / δ) * σ ^ 4) * l ^ 3)
      (Set.uIcc 0 1) := by
    intro l _
    dsimp only
    by_cases hl0 : l = 0
    · subst hl0; simp [integrandSigmaN1, integrandUN1]
    · rw [integrandSigmaN1_drTrEvalN1, integrandUN1_drTrEvalN1 hδ]
      field_simp [hl0]
      ring
  have hint := intervalIntegral.integral_add (μ := MeasureTheory.volume)
    (f := fun l : ℝ ↦ ((r / δ) * β * σ ^ 2 - r * δ * (u_t ^ 2 - 2 * u * u_tt)) * l)
    (g := fun l : ℝ ↦ ((r / δ) * σ ^ 4) * l ^ 3)
    ((continuous_const.mul continuous_id).intervalIntegrable (0 : ℝ) 1)
    ((continuous_const.mul (continuous_pow 3)).intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_congr hcongr, hint,
    intervalIntegral.integral_const_mul (μ := MeasureTheory.volume),
    intervalIntegral.integral_const_mul (μ := MeasureTheory.volume),
    integral_id, integral_pow]
  field_simp [hδ]
  ring

/-- Adding the `t`-independent term `-(r β^2) / (4 δ)` to the homotopy-operator output yields the
flux `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n1})` for `n = 1`. -/
theorem homotopyFluxN1_shift_eq_conslaw3TtN1 {δ : ℝ} (hδ : δ ≠ 0)
    (β r t σ u σ_t σ_tt σ_ttt u_t u_tt u_ttt u_tttt u_ttttt : ℝ) :
    -homotopyOperatorN1 (drTrEvalN1 δ β) r t σ u σ_t σ_tt σ_ttt
        u_t u_tt u_ttt u_tttt u_ttttt -
      r * β ^ 2 / (4 * δ) =
    -(r / (4 * δ)) * ((β + σ ^ 2) ^ 2 - 2 * δ ^ 2 * (u_t ^ 2 - 2 * u * u_tt)) := by
  rw [homotopyOperatorN1_drTrEvalN1 hδ]
  ring

/-! ### Subsection 3.2, Step 4: Arbitrary-`n` density, flux, and conservation law -/

/-- Third conserved density `T^r = r u σ_t` (`(\ref{kam-(2.18)-(2.17)-conslaw3})`) for arbitrary
`n : ℕ`. -/
@[expose] noncomputable def conslaw3Tr (u σ : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  r * u r t * derivT σ r t

/-- Third conserved flux `T^t = -(r / (2(n+1)δ))((β + σ^2)^{n+1} - (n+1)δ^2(u_t^2 - 2 u u_{tt}))`
(`(\ref{kam-(2.18)-(2.17)-conslaw3})` / `(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})`) for arbitrary
`n : ℕ`. -/
@[expose] noncomputable def conslaw3Tt (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  -(r / (2 * ((n : ℝ) + 1) * δ)) *
    ((β + σ r t ^ 2) ^ (n + 1) -
      ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t ^ 2 - 2 * u r t * derivTT u r t))

theorem conslaw3Tr_def (u σ : ℝ → ℝ → ℝ) :
    conslaw3Tr u σ = fun r t ↦ r * u r t * derivT σ r t := rfl

@[simp]
theorem conslaw3Tr_apply (u σ : ℝ → ℝ → ℝ) (r t : ℝ) :
    conslaw3Tr u σ r t = r * u r t * derivT σ r t := rfl

theorem conslaw3Tt_def (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) :
    conslaw3Tt n δ β σ u =
      fun r t ↦ -(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r t ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t ^ 2 - 2 * u r t * derivTT u r t)) := rfl

@[simp]
theorem conslaw3Tt_apply (n : ℕ) (δ β : ℝ) (σ u : ℝ → ℝ → ℝ) (r t : ℝ) :
    conslaw3Tt n δ β σ u r t =
      -(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((β + σ r t ^ 2) ^ (n + 1) -
          ((n : ℝ) + 1) * δ ^ 2 * (derivT u r t ^ 2 - 2 * u r t * derivTT u r t)) := rfl

/-- Step 4 off-shell radial derivative `(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-n})`:
`D_r(r u σ_t) = u σ_t + r u_r σ_t + r u σ_{rt}`. -/
theorem derivR_conslaw3Tr_offshell {σ u : ℝ → ℝ → ℝ} (hσ : IsSmoothRT 2 σ) (hu : IsSmoothRT 1 u)
    (r t : ℝ) :
    derivR (conslaw3Tr u σ) r t =
      u r t * derivT σ r t + r * derivR u r t * derivT σ r t + r * u r t * derivRT σ r t := by
  have hdu : DifferentiableAt ℝ (fun r' ↦ u r' t) r := hu.differentiableAt_r le_rfl r t
  have hσt : IsSmoothRT 1 (derivT σ) := hσ.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hdσt : DifferentiableAt ℝ (fun r' ↦ derivT σ r' t) r :=
    hσt.differentiableAt_r le_rfl r t
  have hprod : HasDerivAt (fun r' ↦ r' * u r' t * derivT σ r' t)
      ((1 * u r t + r * derivR u r t) * derivT σ r t + r * u r t * derivRT σ r t) r :=
    ((hasDerivAt_id r).mul hdu.hasDerivAt).mul hdσt.hasDerivAt
  rw [conslaw3Tr_def, derivR_def, hprod.deriv]
  ring

/-- Step 4 on-shell radial derivative `(\ref{kam-(2.18)-(2.17)-conslaw3-DrTr-on-system-n})` for
arbitrary `n : ℕ`: `D_r(r u σ_t) = (r / δ)(σ σ_t (β + σ^2)^n + δ^2 u u_{ttt})`. -/
theorem derivR_conslaw3Tr_onshell {n : ℕ} {δ β r t : ℝ} {σ u : ℝ → ℝ → ℝ}
    (hr : r ≠ 0) (hδ : δ ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (heq1 : ∀ t', IsKambapalliEquation1 δ σ u r t')
    (heq2 : IsKambapalliEquation2 n δ β σ u r t) :
    derivR (conslaw3Tr u σ) r t =
      (r / δ) * (σ r t * derivT σ r t * (β + σ r t ^ 2) ^ n +
        δ ^ 2 * u r t * derivTTT u r t) := by
  have hur : derivR u r t = u r t / r + (1 / δ) * σ r t * (β + σ r t ^ 2) ^ n := by
    have h := (isKambapalliEquation2_iff n δ β σ u r t).mp heq2
    linarith
  have hfun : (fun t' ↦ derivR σ r t') = fun t' ↦ -2 * σ r t' / r + δ * derivTT u r t' := by
    ext t'
    have h := (isKambapalliEquation1_iff δ σ u r t').mp (heq1 t')
    calc
      derivR σ r t' = (derivR σ r t' + 2 * σ r t' / r) - 2 * σ r t' / r := by ring
      _ = δ * derivTT u r t' - 2 * σ r t' / r := by rw [h]
      _ = -2 * σ r t' / r + δ * derivTT u r t' := by ring
  have hdσt : DifferentiableAt ℝ (fun t' ↦ σ r t') t :=
    hσ.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 3) r t
  have hutt_sm : IsSmoothRT 1 (derivTT u) :=
    (hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)).smooth_derivT le_rfl
  have hdutt : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    hutt_sm.differentiableAt_t le_rfl r t
  have hσtr : derivTR σ r t = -2 * derivT σ r t / r + δ * derivTTT u r t := by
    rw [derivTR_def, derivT_def, hfun]
    have h1 : HasDerivAt (fun t' ↦ -2 * σ r t' / r) (-2 * derivT σ r t / r) t := by
      simpa [derivT_def] using (hdσt.hasDerivAt.const_mul (-2)).div_const r
    have h2 : HasDerivAt (fun t' ↦ δ * derivTT u r t') (δ * derivTTT u r t) t :=
      hdutt.hasDerivAt.const_mul δ
    exact (h1.add h2).deriv
  have hσrt : derivRT σ r t = -2 * derivT σ r t / r + δ * derivTTT u r t := by
    rw [hσ.derivRT_eq_derivTR (by decide : (2 : ℕ∞) ≤ 3), hσtr]
  rw [derivR_conslaw3Tr_offshell (smoothRT_of_le hσ (by decide : (2 : ℕ∞) ≤ 3))
    (smoothRT_of_le hu (by decide : (1 : ℕ∞) ≤ 3)), hur, hσrt]
  field_simp [hr, hδ]
  ring

/-- Temporal derivative of the general-`n` flux `conslaw3Tt`:
`D_t T^t = -(r / δ)(σ σ_t (β + σ^2)^n + δ^2 u u_{ttt})`. -/
theorem derivT_conslaw3Tt (n : ℕ) {δ β r t : ℝ} (hδ : δ ≠ 0) {σ u : ℝ → ℝ → ℝ}
    (hσ : IsSmoothRT 1 σ) (hu : IsSmoothRT 3 u) :
    derivT (conslaw3Tt n δ β σ u) r t =
      -(r / δ) * (σ r t * derivT σ r t * (β + σ r t ^ 2) ^ n +
        δ ^ 2 * u r t * derivTTT u r t) := by
  have hdσ : DifferentiableAt ℝ (fun t' ↦ σ r t') t := hσ.differentiableAt_t le_rfl r t
  have hdu : DifferentiableAt ℝ (fun t' ↦ u r t') t :=
    hu.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 3) r t
  have hut_sm : IsSmoothRT 2 (derivT u) := hu.smooth_derivT (by decide : (2 : ℕ∞) + 1 ≤ 3)
  have hdut : DifferentiableAt ℝ (fun t' ↦ derivT u r t') t :=
    hut_sm.differentiableAt_t (by decide : (1 : ℕ∞) ≤ 2) r t
  have hutt_sm : IsSmoothRT 1 (derivTT u) := hut_sm.smooth_derivT (by decide : (1 : ℕ∞) + 1 ≤ 2)
  have hdutt : DifferentiableAt ℝ (fun t' ↦ derivTT u r t') t :=
    hutt_sm.differentiableAt_t le_rfl r t
  have hterm1 : HasDerivAt (fun t' ↦ (β + σ r t' ^ 2) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (β + σ r t ^ 2) ^ n *
        ((2 : ℕ) * σ r t ^ (2 - 1) * derivT σ r t)) t :=
    (((hdσ.hasDerivAt.pow 2).const_add β).pow (n + 1))
  have hterm2 : HasDerivAt (fun t' ↦ derivT u r t' ^ 2 - 2 * u r t' * derivTT u r t')
      ((2 : ℕ) * derivT u r t ^ (2 - 1) * derivTT u r t -
        (2 * derivT u r t * derivTT u r t + 2 * u r t * derivTTT u r t)) t :=
    (hdut.hasDerivAt.pow 2).sub ((hdu.hasDerivAt.const_mul 2).mul hdutt.hasDerivAt)
  have hfull : HasDerivAt (fun t' ↦ conslaw3Tt n δ β σ u r t')
      (-(r / (2 * ((n : ℝ) + 1) * δ)) *
        ((((n + 1 : ℕ) : ℝ) * (β + σ r t ^ 2) ^ n *
          ((2 : ℕ) * σ r t ^ (2 - 1) * derivT σ r t)) -
          ((n : ℝ) + 1) * δ ^ 2 *
            ((2 : ℕ) * derivT u r t ^ (2 - 1) * derivTT u r t -
              (2 * derivT u r t * derivTT u r t + 2 * u r t * derivTTT u r t)))) t :=
    (hterm1.sub (hterm2.const_mul (((n : ℝ) + 1) * δ ^ 2))).const_mul
      (-(r / (2 * ((n : ℝ) + 1) * δ)))
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [derivT_def, hfull.deriv]
  push_cast
  field_simp [hδ, hn1]
  ring

/-- Third conservation law `(\ref{kam-(2.18)-(2.17)-conslaw3})` /
`(\ref{kam-(2.18)-(2.17)-conslaw3-Tt-n})` of the Kambapalli system for arbitrary `n : ℕ`. -/
theorem conslaw3_isConservationLawRT {n : ℕ} {δ β r t : ℝ} {σ u : ℝ → ℝ → ℝ}
    (hr : r ≠ 0) (hδ : δ ≠ 0) (hσ : IsSmoothRT 3 σ) (hu : IsSmoothRT 3 u)
    (heq1 : ∀ t', IsKambapalliEquation1 δ σ u r t')
    (heq2 : IsKambapalliEquation2 n δ β σ u r t) :
    IsConservationLawRT (conslaw3Tr u σ) (conslaw3Tt n δ β σ u) r t := by
  rw [isConservationLawRT_iff,
    derivR_conslaw3Tr_onshell hr hδ hσ hu heq1 heq2,
    derivT_conslaw3Tt n hδ (smoothRT_of_le hσ (by decide : (1 : ℕ∞) ≤ 3)) hu]
  ring

end

end Papers.arxiv_2512_13062
