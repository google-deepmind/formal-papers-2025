module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import Papers.arxiv_2506_12169.DegreeAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Wright–Fisher Diffusion Generator and Effective DCM Diffusion Parameter $\chi$

This module formalizes the limiting Wright–Fisher diffusion generator and the effective Directed
Configuration Model diffusion parameter $\chi$ from Sections V and VI of Avena, Capannoli,
Garlaschelli, and Hazra, *Voter model on heterogeneous directed networks* (`arXiv:2506.12169v3`),
under standard Lean axioms:

1. **Wright–Fisher diffusion generator and martingale problem** (`chiParabola`,
   `wrightFisherGenerator`, `scaledWrightFisherGenerator`): Itô SDE identification on $[0, 1]$,
   polynomial/Kingman moment action $L_{\mathrm{WF}}(x^k) = \binom{k}{2}(x^{k-1} - x^k)$, diffusion
   operator calculus, absorbing boundary solutions, and heterozygosity supermartingales.
2. **Effective DCM diffusion parameter** (`dcmChi`, `truncRho`, `truncChi`, `limitDcmChi`):
   conjugate-radical form and sharp bounds
   $\frac{1}{2} \le 1 - \frac{1}{\delta} < \chi < 1 - \frac{1}{2\delta} < 1$, regular identity
   $\chi \cdot \vartheta = 1$, Eulerian identity $\chi = \sqrt{1 - 1/\delta}$, and finite- and
   infinite-mean limits of `truncChi`.

## Main declarations

* `Papers.arxiv_2506_12169.chiParabola`,
  `Papers.arxiv_2506_12169.wrightFisherGenerator`,
  `Papers.arxiv_2506_12169.scaledWrightFisherGenerator`,
  `Papers.arxiv_2506_12169.isMartingaleProblemSolution_const_scaledWF`.
* `Papers.arxiv_2506_12169.dcmChi`,
  `Papers.arxiv_2506_12169.dcmChi_eq_one_sub_inv_mul`,
  `Papers.arxiv_2506_12169.dcmChi_bounds`,
  `Papers.arxiv_2506_12169.dcmChi_regular`,
  `Papers.arxiv_2506_12169.dcmChi_mul_dcmTheta_regular`,
  `Papers.arxiv_2506_12169.dcmChi_self`,
  `Papers.arxiv_2506_12169.truncRho`,
  `Papers.arxiv_2506_12169.truncChi`,
  `Papers.arxiv_2506_12169.limitDcmChi`,
  `Papers.arxiv_2506_12169.tendsto_truncChi_of_one_lt`,
  `Papers.arxiv_2506_12169.tendsto_truncChi_one`,
  `Papers.arxiv_2506_12169.tendsto_truncChi_of_lt_one`.

## Source correspondence

* Section V (`\label{sec: MFtheory: diffusions}`, lines 1463–1488): `chiParabola`,
  `wrightFisherGenerator`, `scaledWrightFisherGenerator`, Itô SDE identification, and absorbing
  boundary / moment identities.
* Section VI (`\label{eq: chi DCM}`, lines 1489–1569): `dcmChi`, unit-interval bounds,
  regular/Eulerian formulas, and truncated Pareto $\alpha$-DCM limits.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_12169

/-! ### Section 1: Wright–Fisher Generator, Itô Identification, and Martingale Problem -/

section WrightFisherGenerator

/-- Effective Wright–Fisher parabolic variance curve $x \mapsto \chi\,x\,(1 - x)$. -/
def chiParabola (χ x : ℝ) : ℝ := χ * x * (1 - x)

theorem chiParabola_def (χ x : ℝ) : chiParabola χ x = χ * x * (1 - x) := rfl
@[simp] theorem chiParabola_zero (χ : ℝ) : chiParabola χ 0 = 0 := by simp [chiParabola]
@[simp] theorem chiParabola_one (χ : ℝ) : chiParabola χ 1 = 0 := by simp [chiParabola]

theorem chiParabola_one_sub (χ x : ℝ) : chiParabola χ (1 - x) = chiParabola χ x := by
  rw [chiParabola_def, chiParabola_def]; ring

theorem chiParabola_half (χ : ℝ) : chiParabola χ (1 / 2) = χ / 4 := by
  rw [chiParabola_def]; ring

theorem chiParabola_eq_sub_sq (χ x : ℝ) : chiParabola χ x = χ * (1 / 4 - (x - 1 / 2) ^ 2) := by
  rw [chiParabola_def]; ring

theorem chiParabola_nonneg {χ x : ℝ} (hχ : 0 ≤ χ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ chiParabola χ x := mul_nonneg (mul_nonneg hχ hx0) (sub_nonneg.mpr hx1)

theorem chiParabola_pos {χ x : ℝ} (hχ : 0 < χ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < chiParabola χ x := mul_pos (mul_pos hχ hx0) (sub_pos.mpr hx1)

theorem chiParabola_le {χ : ℝ} (hχ : 0 ≤ χ) (x : ℝ) : chiParabola χ x ≤ χ / 4 := by
  rw [chiParabola_eq_sub_sq]
  have h1 : 1 / 4 - (x - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg (x - 1 / 2)]
  nlinarith

theorem chiParabola_lt_of_ne_half {χ x : ℝ} (hχ : 0 < χ) (hx : x ≠ 1 / 2) :
    chiParabola χ x < χ / 4 := by
  rw [chiParabola_eq_sub_sq]
  have hsq : 0 < (x - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  nlinarith

/-- Standard one-dimensional Wright–Fisher diffusion generator
$(L_{\mathrm{WF}} f)(x) = \frac{1}{2} x(1 - x) f''(x)$. -/
def wrightFisherGenerator (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator (fun _ ↦ 0) (fun y ↦ y * (1 - y)) f x

theorem wrightFisherGenerator_def (f : ℝ → ℝ) :
    wrightFisherGenerator f =
      ProbabilityTheory.diffusionGenerator (fun _ ↦ 0) (fun y ↦ y * (1 - y)) f := rfl

@[simp, grind =]
theorem wrightFisherGenerator_apply (f : ℝ → ℝ) (x : ℝ) :
    wrightFisherGenerator f x = (1 / 2 : ℝ) * (x * (1 - x)) * deriv (deriv f) x := by
  simp [wrightFisherGenerator, ProbabilityTheory.diffusionGenerator_apply]

/-- Effective $\chi$-scaled Wright–Fisher generator
$(L_{\mathrm{WF}, \chi} f)(x) = \frac{1}{2} \chi\,x\,(1 - x) f''(x)$. -/
def scaledWrightFisherGenerator (χ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator (fun _ ↦ 0) (fun y ↦ χ * y * (1 - y)) f x

theorem scaledWrightFisherGenerator_def (χ : ℝ) (f : ℝ → ℝ) :
    scaledWrightFisherGenerator χ f =
      ProbabilityTheory.diffusionGenerator (fun _ ↦ 0) (fun y ↦ χ * y * (1 - y)) f := rfl

@[simp, grind =]
theorem scaledWrightFisherGenerator_apply (χ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scaledWrightFisherGenerator χ f x =
      (1 / 2 : ℝ) * (χ * x * (1 - x)) * deriv (deriv f) x := by
  simp [scaledWrightFisherGenerator, ProbabilityTheory.diffusionGenerator_apply]

@[simp] theorem scaledWrightFisherGenerator_one :
    scaledWrightFisherGenerator 1 = wrightFisherGenerator := by ext f x; simp

theorem scaledWrightFisherGenerator_eq_smul (χ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    scaledWrightFisherGenerator χ f x = χ * wrightFisherGenerator f x := by simp; ring

/-- Exact SDE generator identification on $[0, 1]$: `wrightFisherGenerator` coincides with the Itô
generator of $\mathrm{d}Y_t = \sqrt{Y_t(1 - Y_t)}\,\mathrm{d}W_t$ on $[0, 1]$. -/
theorem wrightFisherGenerator_eq_itoGenerator_on_Icc (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wrightFisherGenerator f x =
      ProbabilityTheory.itoGenerator (fun _ ↦ 0) (fun y ↦ Real.sqrt (y * (1 - y))) f x := by
  rw [wrightFisherGenerator_apply, ProbabilityTheory.itoGenerator_apply,
    Real.sq_sqrt (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]; ring

theorem scaledWrightFisherGenerator_eq_itoGenerator_on_Icc {χ : ℝ} (hχ : 0 ≤ χ) (f : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    scaledWrightFisherGenerator χ f x =
      ProbabilityTheory.itoGenerator (fun _ ↦ 0) (fun y ↦ Real.sqrt (χ * y * (1 - y))) f x := by
  rw [scaledWrightFisherGenerator_apply, ProbabilityTheory.itoGenerator_apply,
    Real.sq_sqrt (mul_nonneg (mul_nonneg hχ hx.1) (sub_nonneg.mpr hx.2))]; ring

theorem scaledWrightFisherGenerator_const (χ c : ℝ) (x : ℝ) :
    scaledWrightFisherGenerator χ (fun _ ↦ c) x = 0 := by simp

theorem scaledWrightFisherGenerator_id (χ x : ℝ) :
    scaledWrightFisherGenerator χ id x = 0 := by simp

theorem scaledWrightFisherGenerator_sq (χ x : ℝ) :
    scaledWrightFisherGenerator χ (fun y : ℝ ↦ y ^ 2) x = chiParabola χ x := by
  have hd1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := funext fun y ↦ by simp
  have hd2 : deriv (deriv (fun y : ℝ ↦ y ^ 2)) x = 2 := by rw [hd1]; simp
  rw [scaledWrightFisherGenerator_apply, hd2, chiParabola_def]; ring

theorem scaledWrightFisherGenerator_heterozygosity (χ x : ℝ) :
    scaledWrightFisherGenerator χ (fun y : ℝ ↦ y * (1 - y)) x = -chiParabola χ x := by
  have hd1 : deriv (fun y : ℝ ↦ y * (1 - y)) = fun y ↦ 1 - 2 * y := funext fun y ↦
    (((hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))).congr_deriv
      (show 1 * (1 - y) + y * (0 - 1) = 1 - 2 * y by ring)).deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ y * (1 - y))) x = -2 := by rw [hd1]; simp
  rw [scaledWrightFisherGenerator_apply, hd2, chiParabola_def]; ring

/-- Polynomial / Kingman coalescent moment identity: for every $k \ge 2$ and $x \in \mathbb{R}$,
$L_{\mathrm{WF}}(x^k) = \binom{k}{2}(x^{k - 1} - x^k)$. -/
theorem wrightFisherGenerator_pow {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    wrightFisherGenerator (fun y : ℝ ↦ y ^ k) x =
      (Nat.choose k 2 : ℝ) * (x ^ (k - 1) - x ^ k) := by
  rcases (⟨k - 2, by omega⟩ : ∃ m : ℕ, k = m + 2) with ⟨m, rfl⟩
  have hd1 : deriv (fun y : ℝ ↦ y ^ (m + 2)) = fun y ↦ ((m + 2 : ℕ) : ℝ) * y ^ (m + 1) :=
    funext fun y ↦ by simp
  have hd2 : deriv (deriv (fun y : ℝ ↦ y ^ (m + 2))) x =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ m := by rw [hd1]; simp [mul_assoc]
  have hchoose : (Nat.choose (m + 2) 2 : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
    have hnat : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two,
        show m + 2 - 1 = m + 1 by omega] at h
      exact h.symm.trans (Nat.mul_comm _ _)
    have hcast : ((2 * Nat.choose (m + 2) 2 : ℕ) : ℝ) = (((m + 2) * (m + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast ⊢; linarith
  rw [wrightFisherGenerator_apply, hd2, hchoose]
  have hx1 : x ^ (m + 2 - 1) = x ^ (m + 1) := rfl
  have hx2 : x ^ (m + 2) = x ^ m * x * x := by ring
  have hx1' : x ^ (m + 1) = x ^ m * x := by ring
  rw [hx1, hx2, hx1']; ring

theorem bilinearCarreDuChamp_scaledWrightFisherGenerator_self (χ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp (scaledWrightFisherGenerator χ) f f x =
      (1 / 2 : ℝ) * (χ * x * (1 - x)) * deriv f x ^ 2 := by
  simpa [scaledWrightFisherGenerator] using
    ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator_self
      (fun _ ↦ 0) (fun y ↦ χ * y * (1 - y)) hf x

theorem wrightFisherGenerator_isDiffusionOperatorOn :
    ProbabilityTheory.IsDiffusionOperatorOn wrightFisherGenerator
      {f : ℝ → ℝ | ContDiff ℝ 2 f} :=
  ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator _ _

theorem scaledWrightFisherGenerator_isDiffusionOperatorOn (χ : ℝ) :
    ProbabilityTheory.IsDiffusionOperatorOn (scaledWrightFisherGenerator χ)
      {f : ℝ → ℝ | ContDiff ℝ 2 f} :=
  ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator _ _

/-- Absorbing boundary solutions: the constant processes $Y \equiv 0$ and $Y \equiv 1$ solve the
$\chi$-scaled Wright–Fisher martingale problem on all $C^2(\mathbb{R})$ observables. -/
theorem isMartingaleProblemSolution_const_scaledWF (χ : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ProbabilityTheory.IsMartingaleProblemSolution (scaledWrightFisherGenerator χ)
      {f : ℝ → ℝ | ContDiff ℝ 2 f} ℱ (fun _ _ ↦ (0 : ℝ)) P ∧
      ProbabilityTheory.IsMartingaleProblemSolution (scaledWrightFisherGenerator χ)
        {f : ℝ → ℝ | ContDiff ℝ 2 f} ℱ (fun _ _ ↦ (1 : ℝ)) P := by
  constructor <;> intro f _ <;> refine ⟨fun _ ↦ ae_of_all _ fun _ ↦ intervalIntegrable_const, ?_⟩
  · rw [show ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ)
        (fun _ _ ↦ (0 : ℝ)) f = 0 from funext₂ fun _ _ ↦ by
      simp [ProbabilityTheory.dynkinProcess_apply]]
    exact martingale_zero ℝ ℱ P
  · rw [show ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ)
        (fun _ _ ↦ (1 : ℝ)) f = 0 from funext₂ fun _ _ ↦ by
      simp [ProbabilityTheory.dynkinProcess_apply]]
    exact martingale_zero ℝ ℱ P

theorem martingale_of_isMartingaleProblemSolution_scaledWF {χ : ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒟 : Set (ℝ → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ProbabilityTheory.IsMartingaleProblemSolution (scaledWrightFisherGenerator χ) 𝒟 ℱ Y P)
    (hid : (id : ℝ → ℝ) ∈ 𝒟) (hadp : StronglyAdapted ℱ Y)
    (hY0 : Integrable (fun ω ↦ Y 0 ω) P) :
    Martingale Y ℱ P :=
  hY.martingale_comp_of_eq_zero hid hadp hY0 (funext fun x ↦ scaledWrightFisherGenerator_id χ x)

theorem martingale_sq_sub_of_isMartingaleProblemSolution_scaledWF {χ : ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒟 : Set (ℝ → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ProbabilityTheory.IsMartingaleProblemSolution (scaledWrightFisherGenerator χ) 𝒟 ℱ Y P)
    (hsq : (fun y : ℝ ↦ y ^ 2) ∈ 𝒟) :
    Martingale (fun t ω ↦ Y t ω ^ 2 - Y 0 ω ^ 2 -
      ∫ s in (0 : ℝ)..(t : ℝ), chiParabola χ (Y s.toNNReal ω)) ℱ P := by
  rw [show (fun t ω ↦ Y t ω ^ 2 - Y 0 ω ^ 2 -
      ∫ s in (0 : ℝ)..(t : ℝ), chiParabola χ (Y s.toNNReal ω)) =
    ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y (fun y : ℝ ↦ y ^ 2) from
    funext₂ fun t ω ↦ by
      rw [ProbabilityTheory.dynkinProcess_apply]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦
        (scaledWrightFisherGenerator_sq χ _).symm]
  exact hY.martingale_dynkinProcess hsq

/-- Heterozygosity supermartingale: for any $[0, 1]$-valued solution $Y$ of the $\chi$-scaled
Wright–Fisher martingale problem ($\chi \ge 0$) on a domain containing $y \mapsto y(1 - y)$,
$t \mapsto Y_t(1 - Y_t)$ is a supermartingale. -/
theorem supermartingale_heterozygosity_of_isMartingaleProblemSolution_scaledWF {χ : ℝ} (hχ : 0 ≤ χ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒟 : Set (ℝ → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY : ProbabilityTheory.IsMartingaleProblemSolution (scaledWrightFisherGenerator χ) 𝒟 ℱ Y P)
    (hhet : (fun y : ℝ ↦ y * (1 - y)) ∈ 𝒟)
    (hadp : StronglyAdapted ℱ (fun t ω ↦ Y t ω * (1 - Y t ω)))
    (hY01 : ∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) :
    Supermartingale (fun t ω ↦ Y t ω * (1 - Y t ω)) ℱ P := by
  let f : ℝ → ℝ := fun y ↦ y * (1 - y)
  have hint : ∀ t : ℝ≥0, Integrable (fun ω ↦ f (Y t ω)) P := fun t ↦
    Integrable.of_bound ((hadp t).mono (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have hx := hY01 t ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
      nlinarith [hx.1, hx.2])
  have hsub : Submartingale (fun t ω ↦ -(f (Y t ω))) ℱ P := by
    refine submartingale_of_condExp_sub_nonneg hadp.neg (fun t ↦ (hint t).neg) fun s t hst ↦ ?_
    have hM := hY.martingale_dynkinProcess hhet
    have hmono : -(ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f t -
          ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f s) ≤ᵐ[P]
        (fun ω ↦ -(f (Y t ω))) - (fun ω ↦ -(f (Y s ω))) := by
      filter_upwards [hY.ae_dynkinProcess_sub hhet hst] with ω hω
      simp only [Pi.sub_apply, Pi.neg_apply]
      have hint_nonpos : ∫ u in (s : ℝ)..(t : ℝ),
          scaledWrightFisherGenerator χ f (Y u.toNNReal ω) ≤ 0 := by
        have hneg : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ),
            -(scaledWrightFisherGenerator χ f (Y u.toNNReal ω)) :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst) fun u _ ↦ by
            rw [scaledWrightFisherGenerator_heterozygosity, neg_neg]
            exact chiParabola_nonneg hχ (hY01 u.toNNReal ω).1 (hY01 u.toNNReal ω).2
        rw [intervalIntegral.integral_neg] at hneg; linarith
      linarith
    have hce_dyn : P[-(ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f t -
        ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f s) | ℱ s] =ᵐ[P] 0 := by
      filter_upwards [condExp_neg (m := ℱ s)
          (ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f t -
            ProbabilityTheory.dynkinProcess (scaledWrightFisherGenerator χ) Y f s),
        hY.condExp_dynkinProcess_sub hhet hst] with ω h1 h2
      rw [h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero]
    have hce_le := condExp_mono (m := ℱ s) ((hM.integrable t).sub (hM.integrable s)).neg
      ((hint t).neg.sub (hint s).neg) hmono
    filter_upwards [hce_dyn, hce_le] with ω h0 hle
    rw [Pi.zero_apply] at h0; exact h0.symm.trans_le hle
  simpa [f, Pi.neg_def] using hsub.neg

end WrightFisherGenerator

/-! ### Section 2: Effective DCM Diffusion Parameter $\chi$ -/

section DcmChi

variable {V : Type*}

/-- Effective Wright–Fisher diffusion parameter $\chi$ in the Directed Configuration Model:
$\chi(\mathbf{d}^+, \mathbf{d}^-) = 1 - \frac{1 - \sqrt{1 - \rho}}{\delta\,\rho}$. -/
def dcmChi [Fintype V] (dOut dIn : V → ℕ) : ℝ :=
  1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / (dcmDelta dIn * dcmRho dOut dIn)

theorem dcmChi_def [Fintype V] (dOut dIn : V → ℕ) :
    dcmChi dOut dIn =
      1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / (dcmDelta dIn * dcmRho dOut dIn) := rfl

private theorem dcmDelta_ge_of_forall_le [Fintype V] [Nonempty V] {d : V → ℕ} {xMin : ℕ}
    (h : ∀ x : V, xMin ≤ d x) : (xMin : ℝ) ≤ dcmDelta d := by
  rw [dcmDelta_def, totalEdges_def, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc (xMin : ℝ) * (Fintype.card V : ℝ) = ∑ _x : V, (xMin : ℝ) := by simp [mul_comm]
    _ ≤ ∑ x : V, (d x : ℝ) := Finset.sum_le_sum fun x _ ↦ Nat.cast_le.mpr (h x)
    _ = ((∑ x : V, d x : ℕ) : ℝ) := by rw [Nat.cast_sum]

private theorem one_sub_div_mul_one_add_sqrt {δ r : ℝ} (hδ : 0 < δ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 - (1 - Real.sqrt (1 - r)) / (δ * r) = 1 - 1 / (δ * (1 + Real.sqrt (1 - r))) := by
  have hsqrt_pos : 0 < 1 + Real.sqrt (1 - r) := by linarith [Real.sqrt_nonneg (1 - r)]
  congr 1; rw [div_eq_div_iff (mul_pos hδ hr0).ne' (mul_pos hδ hsqrt_pos).ne']
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - r)
  have hconj : (1 - Real.sqrt (1 - r)) * (1 + Real.sqrt (1 - r)) = r := by
    nlinarith [show (1 - Real.sqrt (1 - r)) * (1 + Real.sqrt (1 - r)) =
      1 - (Real.sqrt (1 - r)) ^ 2 by ring]
  nlinarith [hconj]

private theorem sqrt_eq_one_sub_inv_mul {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hx_eq : 1 - x = 1 / δ) :
    Real.sqrt x = 1 - 1 / (δ * (1 + Real.sqrt x)) := by
  have hden : δ * (1 + Real.sqrt x) ≠ 0 := by have := Real.sqrt_nonneg x; positivity
  have hsq := Real.sq_sqrt hx
  have hconj : (1 + Real.sqrt x) * (1 - Real.sqrt x) = 1 / δ := by
    have : (1 + Real.sqrt x) * (1 - Real.sqrt x) = 1 - Real.sqrt x ^ 2 := by ring
    linarith
  have hsub : 1 - Real.sqrt x = 1 / (δ * (1 + Real.sqrt x)) := by
    rw [eq_div_iff hden, show (1 - Real.sqrt x) * (δ * (1 + Real.sqrt x)) =
      δ * ((1 + Real.sqrt x) * (1 - Real.sqrt x)) by ring, hconj, mul_one_div_cancel hδ.ne']
  linarith

/-- Conjugate-radical identity removing the $0/0$ removable singularity as $\rho \to 0$:
$\chi = 1 - \frac{1}{\delta (1 + \sqrt{1 - \rho})}$. -/
theorem dcmChi_eq_one_sub_inv_mul [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    dcmChi dOut dIn = 1 - 1 / (dcmDelta dIn * (1 + Real.sqrt (1 - dcmRho dOut dIn))) := by
  have hrho := dcmRho_pos_and_le_half hxMin hOut hIn
  have hdelta_pos : 0 < dcmDelta dIn :=
    lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < xMin)) (dcmDelta_ge_of_forall_le hIn)
  exact one_sub_div_mul_one_add_sqrt hdelta_pos hrho.1 (by linarith [hrho.2])

/-- Sharp deterministic sandwich for $\chi$ whenever $x_{\min} \ge 2$:
$\frac{1}{2} \le 1 - \frac{1}{\delta} < \chi < 1 - \frac{1}{2\delta} < 1$. -/
theorem dcmChi_bounds [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    (1 / 2 : ℝ) ≤ 1 - 1 / dcmDelta dIn ∧
      1 - 1 / dcmDelta dIn < dcmChi dOut dIn ∧
      dcmChi dOut dIn < 1 - 1 / (2 * dcmDelta dIn) ∧
      1 - 1 / (2 * dcmDelta dIn) < 1 := by
  have hrho := dcmRho_pos_and_le_half hxMin hOut hIn
  have hdelta_ge : (2 : ℝ) ≤ dcmDelta dIn :=
    (by exact_mod_cast hxMin : (2 : ℝ) ≤ (xMin : ℝ)).trans (dcmDelta_ge_of_forall_le hIn)
  have hdelta_pos : 0 < dcmDelta dIn := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - dcmRho dOut dIn) :=
    Real.sqrt_pos.mpr (by linarith [hrho.2])
  have hsqrt_lt : Real.sqrt (1 - dcmRho dOut dIn) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by linarith [hrho.1])
  have hinv_lo := one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith : dcmDelta dIn * (1 + Real.sqrt (1 - dcmRho dOut dIn)) < 2 * dcmDelta dIn)
  have hinv_hi := one_div_lt_one_div_of_lt hdelta_pos
    (by nlinarith : dcmDelta dIn < dcmDelta dIn * (1 + Real.sqrt (1 - dcmRho dOut dIn)))
  rw [dcmChi_eq_one_sub_inv_mul hxMin hOut hIn]
  have : 1 / dcmDelta dIn ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hdelta_ge
  have : 0 < 1 / (2 * dcmDelta dIn) := by positivity
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem dcmChi_mem_Ioo [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    dcmChi dOut dIn ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := dcmChi_bounds hxMin hOut hIn; exact ⟨by linarith, by linarith⟩

theorem tendsto_dcmChi_one_of_dcmDelta_atTop {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, Nonempty (V n)] (dOut dIn : ∀ n, V n → ℕ) {xMin : ℕ} (hxMin : 2 ≤ xMin)
    (hOut : ∀ n x, xMin ≤ dOut n x) (hIn : ∀ n x, xMin ≤ dIn n x)
    (hdelta : Tendsto (fun n : ℕ ↦ dcmDelta (dIn n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ dcmChi (dOut n) (dIn n)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n : ℕ ↦ 1 - 1 / dcmDelta (dIn n)) atTop (𝓝 1) := by
    have hinv0 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop hdelta
    simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub hinv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ (dcmChi_bounds hxMin (hOut n) (hIn n)).2.1.le)
    (fun n ↦ ((dcmChi_bounds hxMin (hOut n) (hIn n)).2.2.1.trans
      (dcmChi_bounds hxMin (hOut n) (hIn n)).2.2.2).le)

/-- Exact $d$-regular evaluation and reciprocal consistency with $\vartheta$ from Section III:
$\chi(d, d) = \sqrt{(d - 1)/d}$ and $\chi(d, d) \cdot \vartheta(d, d) = 1$. -/
theorem dcmChi_regular [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (hOut : ∀ x : V, dOut x = d) (hIn : ∀ x : V, dIn x = d) :
    dcmChi dOut dIn = Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdelta : dcmDelta dIn = (d : ℝ) := by
    rw [dcmDelta_def, totalEdges_def, Nat.cast_sum]; simp_rw [hIn]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn_pos.ne'
  have hrho : dcmRho dOut dIn = 1 / (d : ℝ) := by
    rw [dcmRho_def, totalEdges_def, Nat.cast_sum]; simp_rw [hOut, hIn]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_pos.ne', hd_pos.ne']
  rw [dcmChi_eq_one_sub_inv_mul hd (fun x ↦ (hOut x).ge) (fun x ↦ (hIn x).ge), hdelta, hrho]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']
  rw [h1]
  exact (sqrt_eq_one_sub_inv_mul hd_pos (div_nonneg hd1.le hd_pos.le) (by rw [← h1]; ring)).symm

theorem dcmChi_mul_dcmTheta_regular [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {d : ℕ}
    (hd : 2 ≤ d) (hOut : ∀ x : V, dOut x = d) (hIn : ∀ x : V, dIn x = d) :
    dcmChi dOut dIn * dcmTheta dOut dIn = 1 := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hmul : ((d : ℝ) - 1) / (d : ℝ) * ((d : ℝ) / ((d : ℝ) - 1)) = 1 := by
    field_simp [hd1.ne']
  rw [dcmChi_regular hd hOut hIn, dcmTheta_regular hd (fun x ↦ ⟨hOut x, hIn x⟩),
    ← Real.sqrt_mul (by positivity), hmul, Real.sqrt_one]

/-- Eulerian degree sequence identity ($d^+ = d^-$): $\rho = 1 / \delta$ and
$\chi(d, d) = \sqrt{1 - 1 / \delta}$. -/
theorem dcmRho_self [Fintype V] {d : V → ℕ} (hd : ∀ x : V, 0 < d x) :
    dcmRho d d = 1 / dcmDelta d := by
  rw [dcmRho_def, dcmDelta_def, one_div_div]
  simp_rw [show ∀ x : V, (d x : ℝ) / (d x : ℝ) = 1 from
      fun x ↦ div_self (Nat.cast_ne_zero.mpr (hd x).ne'),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem dcmChi_self [Fintype V] [Nonempty V] {d : V → ℕ} {xMin : ℕ} (hxMin : 2 ≤ xMin)
    (hd : ∀ x : V, xMin ≤ d x) :
    dcmChi d d = Real.sqrt (1 - 1 / dcmDelta d) := by
  have hd_pos : ∀ x : V, 0 < d x := fun x ↦ by have := hd x; omega
  have hdelta_ge : (2 : ℝ) ≤ dcmDelta d :=
    (by exact_mod_cast hxMin : (2 : ℝ) ≤ (xMin : ℝ)).trans (dcmDelta_ge_of_forall_le hd)
  have h1_pos : 0 < 1 - 1 / dcmDelta d := by
    have : 1 / dcmDelta d ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hdelta_ge
    linarith
  rw [dcmChi_eq_one_sub_inv_mul hxMin hd hd, dcmRho_self hd_pos]
  exact (sqrt_eq_one_sub_inv_mul (by linarith) h1_pos.le (by ring)).symm

/-- Truncated Pareto $\alpha$-DCM proxy for $\rho_n = m_{-1}^+(n)$ along Fréchet cutoffs
$M_n = Y n^{1/\alpha}$. -/
def truncRho (xMin Y α : ℝ) (n : ℕ) : ℝ :=
  truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α (-1)

theorem truncRho_def (xMin Y α : ℝ) (n : ℕ) :
    truncRho xMin Y α n = truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α (-1) := rfl

/-- Truncated Pareto $\alpha$-DCM proxy for $\chi_n$ along Fréchet cutoffs $M_n = Y n^{1/\alpha}$.
-/
def truncChi (xMin Y α : ℝ) (n : ℕ) : ℝ :=
  1 - (1 - Real.sqrt (1 - truncRho xMin Y α n)) /
    (truncDelta xMin Y α n * truncRho xMin Y α n)

theorem truncChi_def (xMin Y α : ℝ) (n : ℕ) :
    truncChi xMin Y α n =
      1 - (1 - Real.sqrt (1 - truncRho xMin Y α n)) /
        (truncDelta xMin Y α n * truncRho xMin Y α n) := rfl

/-- Closed-form finite-mean limit $\chi_\infty(\alpha, x_{\min})$ of `truncChi` for $\alpha > 1$. -/
def limitDcmChi (xMin α : ℝ) : ℝ :=
  1 - (α - 1) / (α * xMin * (1 + Real.sqrt (1 - α / ((α + 1) * xMin))))

theorem limitDcmChi_def (xMin α : ℝ) :
    limitDcmChi xMin α =
      1 - (α - 1) / (α * xMin * (1 + Real.sqrt (1 - α / ((α + 1) * xMin)))) := rfl

theorem limitDcmChi_mem_Ioo {xMin α : ℝ} (hxMin : 2 ≤ xMin) (hα : 1 < α) :
    limitDcmChi xMin α ∈ Set.Ioo (0 : ℝ) 1 := by
  have hα0 : 0 < α := by linarith
  have hρ_lt1 : α / ((α + 1) * xMin) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - α / ((α + 1) * xMin)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hden_gt : α * xMin < α * xMin * (1 + Real.sqrt (1 - α / ((α + 1) * xMin))) :=
    lt_mul_of_one_lt_right (by positivity) (by linarith)
  have hquot_pos : 0 < (α - 1) / (α * xMin * (1 + Real.sqrt (1 - α / ((α + 1) * xMin)))) :=
    div_pos (by linarith) (by positivity)
  have hquot_lt1 : (α - 1) / (α * xMin * (1 + Real.sqrt (1 - α / ((α + 1) * xMin)))) < 1 :=
    (div_lt_one (by positivity)).mpr ((by nlinarith : α - 1 < α * xMin).trans hden_gt)
  rw [limitDcmChi_def]; exact ⟨by linarith, by linarith⟩

private theorem tendsto_truncRho {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) (hα : 0 < α) :
    Tendsto (truncRho xMin Y α) atTop (𝓝 (α / ((α + 1) * xMin))) := by
  have h := tendsto_truncParetoMoment_of_lt (p := -1) hxMin hY hα (by linarith)
  rw [show α - (-1 : ℝ) = α + 1 by ring, Real.rpow_neg_one,
    show α / (α + 1) * xMin⁻¹ = α / ((α + 1) * xMin) by field_simp] at h
  exact h

/-- Finite-mean regime ($\alpha > 1$): `truncChi xMin Y α` converges to
`limitDcmChi xMin α ∈ (0, 1)` independently of the Fréchet cutoff scale $Y > 0$. -/
theorem tendsto_truncChi_of_one_lt {xMin Y α : ℝ} (hxMin : 2 ≤ xMin) (hY : 0 < Y) (hα : 1 < α) :
    Tendsto (truncChi xMin Y α) atTop (𝓝 (limitDcmChi xMin α)) := by
  have hx0 : 0 < xMin := by linarith
  have hα0 : 0 < α := by linarith
  have hρ := tendsto_truncRho hx0 hY hα0
  have hδ : Tendsto (truncDelta xMin Y α) atTop (𝓝 (α / (α - 1) * xMin)) := by
    rw [show truncDelta xMin Y α = fun n : ℕ ↦
        truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1 from funext fun n ↦ rfl]
    simpa [Real.rpow_one] using tendsto_truncParetoMoment_of_lt (p := 1) hx0 hY hα0 hα
  have hρ_lim_pos : 0 < α / ((α + 1) * xMin) := by positivity
  have hδ_lim_pos : 0 < α / (α - 1) * xMin := mul_pos (div_pos hα0 (by linarith)) hx0
  have hsqrt_pos : 0 < 1 + Real.sqrt (1 - α / ((α + 1) * xMin)) := by
    linarith [Real.sqrt_nonneg (1 - α / ((α + 1) * xMin))]
  have hlim_eq : 1 - (1 - Real.sqrt (1 - α / ((α + 1) * xMin))) /
      ((α / (α - 1) * xMin) * (α / ((α + 1) * xMin))) = limitDcmChi xMin α := by
    rw [one_sub_div_mul_one_add_sqrt hδ_lim_pos hρ_lim_pos
      (by rw [div_le_one (by positivity)]; nlinarith), limitDcmChi_def]
    congr 1; field_simp [(by linarith : α - 1 ≠ 0), hα0.ne', hx0.ne', hsqrt_pos.ne']
  rw [← hlim_eq]
  exact tendsto_const_nhds.sub ((tendsto_const_nhds.sub
    ((tendsto_const_nhds.sub hρ).sqrt)).div (hδ.mul hρ) (mul_pos hδ_lim_pos hρ_lim_pos).ne')

private theorem tendsto_truncChi_one_of_tendsto_delta_atTop {xMin Y α : ℝ} (hxMin : 2 ≤ xMin)
    (hY : 0 < Y) (hα : 0 < α) (hδ : Tendsto (truncDelta xMin Y α) atTop atTop) :
    Tendsto (truncChi xMin Y α) atTop (𝓝 1) := by
  have hx0 : 0 < xMin := by linarith
  have hρ := tendsto_truncRho hx0 hY hα
  have hnum : Tendsto (fun n : ℕ ↦ (1 - Real.sqrt (1 - truncRho xMin Y α n)) /
      truncRho xMin Y α n) atTop
      (𝓝 ((1 - Real.sqrt (1 - α / ((α + 1) * xMin))) / (α / ((α + 1) * xMin)))) :=
    (tendsto_const_nhds.sub ((tendsto_const_nhds.sub hρ).sqrt)).div hρ (by positivity)
  have hfrac0 := hnum.div_atTop hδ
  have heq : (fun n : ℕ ↦ 1 - ((1 - Real.sqrt (1 - truncRho xMin Y α n)) /
      truncRho xMin Y α n) / truncDelta xMin Y α n) = truncChi xMin Y α := funext fun n ↦ by
    rw [truncChi_def, div_div, mul_comm (truncRho xMin Y α n)]
  rw [← heq]; simpa using tendsto_const_nhds.sub hfrac0

/-- Cauchy infinite-mean threshold ($\alpha = 1$): `truncChi xMin Y 1 → 1`. -/
theorem tendsto_truncChi_one {xMin Y : ℝ} (hxMin : 2 ≤ xMin) (hY : 0 < Y) :
    Tendsto (truncChi xMin Y 1) atTop (𝓝 1) := by
  have hx0 : 0 < xMin := by linarith
  have hlog : Tendsto (fun n : ℕ ↦ truncDelta xMin Y 1 n / Real.log (n : ℝ)) atTop (𝓝 xMin) := by
    simp_rw [truncDelta_def]
    simpa [Real.rpow_one] using tendsto_truncParetoMoment_self_div_log (α := 1) hx0 hY one_pos
  have hδ : Tendsto (truncDelta xMin Y 1) atTop atTop := by
    refine (hlog.pos_mul_atTop hx0
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact tendsto_truncChi_one_of_tendsto_delta_atTop hxMin hY one_pos hδ

/-- Infinite-mean regime ($0 < \alpha < 1$): `truncChi xMin Y α → 1`. -/
theorem tendsto_truncChi_of_lt_one {xMin Y α : ℝ} (hxMin : 2 ≤ xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (truncChi xMin Y α) atTop (𝓝 1) := by
  have hx0 : 0 < xMin := by linarith
  have hpow : Tendsto (fun n : ℕ ↦ truncDelta xMin Y α n / (n : ℝ) ^ ((1 - α) / α)) atTop
      (𝓝 (α / (1 - α) * xMin ^ α * Y ^ (1 - α))) := by
    simp_rw [truncDelta_def]
    exact tendsto_truncParetoMoment_of_gt_div_rpow (p := 1) hx0 hY hα0 hα1
  have hc_pos : 0 < α / (1 - α) * xMin ^ α * Y ^ (1 - α) :=
    mul_pos (mul_pos (div_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hx0 α))
      (Real.rpow_pos_of_pos hY (1 - α))
  have hr_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - α) / α)) atTop atTop :=
    (tendsto_rpow_atTop (div_pos (by linarith) hα0)).comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto (truncDelta xMin Y α) atTop atTop := by
    refine (hpow.pos_mul_atTop hc_pos hr_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by exact_mod_cast hn1) _).ne'
  exact tendsto_truncChi_one_of_tendsto_delta_atTop hxMin hY hα0 hδ

end DcmChi

end Papers.arxiv_2506_12169

end
