module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2508_20339.Spectrum

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Coupled Morris–Lecar Neurons, Noisy Lorenz Dynamics, and Stochastic Asymptotic Phase

Formalizes the 4D coupled noisy Morris–Lecar neuron system, diagonal coordinate rescaling of the
backward SKO generator, the 3D noisy Lorenz system, and the stochastic asymptotic phase from
Sections 5.2–5.3 (`\label{eq: ml : 4D ML}`, lines 649–802 of
`sub1.tex`, `arXiv:2508.20339v1`) and Supplement SM5.5–SM6 under
standard Lean axioms.

## Source correspondence

- Coupled 4D Morris–Lecar SDE & SM6 kinetics (`sub1.tex`, lines 651–699; SM6 `(SM6.1)–(SM6.3)`):
  `mlMInfty`, `mlAlpha`, `mlBeta`, `mlChannelRate`, `ml2DOpenDomain`, `mlOpenDomain`,
  `mlCompBox_subset_mlOpenDomain`, `mlIonicCurrent`, `ml2DDrift`, `ml2DDiff`, `ml4DDrift`,
  `ml4DDiff`, `isSmoothItoSystem_ml2D`, `isSmoothItoSystem_ml4D`, `ml4D_benchmark_witness`,
  `mlNeuron1Proj`, `mlNeuron2Proj`, `mlSliceZero`, `backwardOpC_ml4D_uncoupled`,
  `isBackwardEigenpair_ml4D_of_ml2D`, `coordRescale`, `rescaledDrift`, `rescaledDiff`,
  `backwardOpC_coordRescale`, `isBackwardEigenpair_coordRescale`.
- Noisy 3D Lorenz SDE & stochastic asymptotic phase (`sub1.tex`, lines 705–801):
  `lorenzDrift`, `lorenzDiff`, `diffusionCov_lorenzDiff`, `isSmoothItoSystem_lorenz`,
  `divergence_lorenzDrift`, `forwardOp_lorenz_eq`, `lorenz_benchmark_witness`,
  `stochasticAsymptoticPhase`, `continuousOn_stochasticAsymptoticPhase`,
  `norm_mul_exp_stochasticAsymptoticPhase`, `exp_I_stochasticAsymptoticPhase_mode_evol`,
  `exists_int_stochasticAsymptoticPhase_mode_evol`.

## Formalization Notes

None for the Morris–Lecar or noisy Lorenz example systems (`sub1.tex`, lines 649–802).
-/

public section

namespace Papers.arxiv_2508_20339

open MeasureTheory Matrix Set Filter Topology

section MorrisLecarChannels

/-- Steady-state calcium activation $m_\infty(v) = \frac{1}{2}(1 + \tanh((v - v_A) / v_B))$. -/
noncomputable def mlMInfty (vA vB v : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + Real.tanh ((v - vA) / vB))
lemma mlMInfty_def (vA vB : ℝ) :
    mlMInfty vA vB = fun v ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((v - vA) / vB)) := by rfl
@[simp, grind =] lemma mlMInfty_apply (vA vB v : ℝ) :
    mlMInfty vA vB v = (1 / 2 : ℝ) * (1 + Real.tanh ((v - vA) / vB)) := by rfl

/-- Strict bounds $0 < m_\infty(v) < 1$ for all $v \in \mathbb{R}$. -/
theorem mlMInfty_mem_Ioo (vA vB v : ℝ) : mlMInfty vA vB v ∈ Set.Ioo 0 1 := by
  rw [mlMInfty_apply, Set.mem_Ioo]
  exact ⟨by linarith [Real.neg_one_lt_tanh ((v - vA) / vB)],
    by linarith [Real.tanh_lt_one ((v - vA) / vB)]⟩

/-- Global $C^r$ smoothness of `mlMInfty`. -/
theorem contDiff_mlMInfty {r : WithTop ℕ∞} (vA vB : ℝ) : ContDiff ℝ r (mlMInfty vA vB) := by
  rw [mlMInfty_def]
  exact contDiff_const.mul
    (contDiff_const.add (Real.contDiff_tanh.comp ((contDiff_id.sub contDiff_const).div_const vB)))

/-- Potassium opening rate $\alpha(v) = \phi \cosh(\zeta_1 / 2) / (1 + \exp(-2 \zeta_1))$
for $\zeta_1 = (v - v_C) / v_D$. -/
noncomputable def mlAlpha (φ vC vD v : ℝ) : ℝ :=
  φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (-2 * ((v - vC) / vD)))
lemma mlAlpha_def (φ vC vD : ℝ) : mlAlpha φ vC vD = fun v ↦
    φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (-2 * ((v - vC) / vD))) := by rfl
@[simp, grind =] lemma mlAlpha_apply (φ vC vD v : ℝ) : mlAlpha φ vC vD v =
    φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (-2 * ((v - vC) / vD))) := by rfl

/-- Potassium closing rate $\beta(v) = \phi \cosh(\zeta_1 / 2) / (1 + \exp(2 \zeta_1))$
for $\zeta_1 = (v - v_C) / v_D$. -/
noncomputable def mlBeta (φ vC vD v : ℝ) : ℝ :=
  φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (2 * ((v - vC) / vD)))
lemma mlBeta_def (φ vC vD : ℝ) : mlBeta φ vC vD = fun v ↦
    φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (2 * ((v - vC) / vD))) := by rfl
@[simp, grind =] lemma mlBeta_apply (φ vC vD v : ℝ) : mlBeta φ vC vD v =
    φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (2 * ((v - vC) / vD))) := by rfl

/-- Strict positivity of `mlAlpha φ vC vD v` when $\phi > 0$. -/
theorem mlAlpha_pos {φ : ℝ} (hφ : 0 < φ) (vC vD v : ℝ) : 0 < mlAlpha φ vC vD v := by
  rw [mlAlpha_apply]; exact div_pos (mul_pos hφ (Real.cosh_pos _)) (by positivity)
/-- Strict positivity of `mlBeta φ vC vD v` when $\phi > 0$. -/
theorem mlBeta_pos {φ : ℝ} (hφ : 0 < φ) (vC vD v : ℝ) : 0 < mlBeta φ vC vD v := by
  rw [mlBeta_apply]; exact div_pos (mul_pos hφ (Real.cosh_pos _)) (by positivity)

/-- Total gating transition rate $\alpha(v) + \beta(v) = \phi \cosh(((v - v_C) / v_D) / 2)$. -/
theorem mlAlpha_add_mlBeta (φ vC vD v : ℝ) :
    mlAlpha φ vC vD v + mlBeta φ vC vD v = φ * Real.cosh (((v - vC) / vD) / 2) := by
  rw [mlAlpha_apply, mlBeta_apply,
    show -2 * ((v - vC) / vD) = -(2 * ((v - vC) / vD)) by ring, Real.exp_neg]
  have hexp_ne : Real.exp (2 * ((v - vC) / vD)) ≠ 0 := (Real.exp_pos _).ne'
  have hne1 : 1 + (Real.exp (2 * ((v - vC) / vD)))⁻¹ ≠ 0 := by positivity
  have hne2 : 1 + Real.exp (2 * ((v - vC) / vD)) ≠ 0 := by positivity
  field_simp; ring

private lemma contDiff_mlRateAux {r : WithTop ℕ∞} (φ vC vD s : ℝ) :
    ContDiff ℝ r (fun v : ℝ ↦
      φ * Real.cosh (((v - vC) / vD) / 2) / (1 + Real.exp (s * ((v - vC) / vD)))) := by
  have hζ : ContDiff ℝ r (fun v : ℝ ↦ (v - vC) / vD) :=
    (contDiff_id.sub contDiff_const).div_const vD
  exact (contDiff_const.mul (Real.contDiff_cosh.comp (hζ.div_const 2))).div
    (contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul hζ))) fun _ ↦ by positivity

/-- Global $C^r$ smoothness of `mlAlpha`. -/
theorem contDiff_mlAlpha {r : WithTop ℕ∞} (φ vC vD : ℝ) : ContDiff ℝ r (mlAlpha φ vC vD) := by
  rw [mlAlpha_def]; exact contDiff_mlRateAux φ vC vD (-2)
/-- Global $C^r$ smoothness of `mlBeta`. -/
theorem contDiff_mlBeta {r : WithTop ℕ∞} (φ vC vD : ℝ) : ContDiff ℝ r (mlBeta φ vC vD) := by
  rw [mlBeta_def]; exact contDiff_mlRateAux φ vC vD 2

/-- State-dependent subunit diffusion rate $\alpha(v)(1 - n) + \beta(v) n$. -/
noncomputable def mlChannelRate (φ vC vD v n : ℝ) : ℝ :=
  mlAlpha φ vC vD v * (1 - n) + mlBeta φ vC vD v * n
lemma mlChannelRate_def (φ vC vD : ℝ) :
    mlChannelRate φ vC vD = fun v n ↦ mlAlpha φ vC vD v * (1 - n) + mlBeta φ vC vD v * n := by rfl
@[simp, grind =] lemma mlChannelRate_apply (φ vC vD v n : ℝ) :
    mlChannelRate φ vC vD v n = mlAlpha φ vC vD v * (1 - n) + mlBeta φ vC vD v * n := by rfl

private lemma contDiff_mlChannelRate_pair {r : WithTop ℕ∞} {d : ℕ}
    (φ vC vD : ℝ) (iv in_ : Fin d) :
    ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ mlChannelRate φ vC vD (x iv) (x in_)) := by
  have hv : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x iv) := contDiff_piLp_apply 2
  have hn : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x in_) := contDiff_piLp_apply 2
  simp only [mlChannelRate_apply]
  exact (((contDiff_mlAlpha φ vC vD).comp hv).mul (contDiff_const.sub hn)).add
    (((contDiff_mlBeta φ vC vD).comp hv).mul hn)

/-- Strict positivity of `mlChannelRate φ vC vD v n` for $\phi > 0$ and $n \in [0, 1]$. -/
theorem mlChannelRate_pos_of_mem_Icc {φ : ℝ} (hφ : 0 < φ) (vC vD v : ℝ) {n : ℝ}
    (hn : n ∈ Set.Icc 0 1) : 0 < mlChannelRate φ vC vD v n := by
  rw [mlChannelRate_apply]; rcases hn with ⟨hn0, hn1⟩
  have hα := mlAlpha_pos hφ vC vD v; have hβ := mlBeta_pos hφ vC vD v
  by_cases hhalf : n ≤ 1 / 2 <;> nlinarith

/-- Open planar state domain where $\alpha(x_0)(1 - x_1) + \beta(x_0) x_1 > 0$. -/
def ml2DOpenDomain (φ vC vD : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < mlChannelRate φ vC vD (x 0) (x 1)}
lemma ml2DOpenDomain_def (φ vC vD : ℝ) :
    ml2DOpenDomain φ vC vD = {x | 0 < mlChannelRate φ vC vD (x 0) (x 1)} := by rfl
@[simp, grind =] lemma mem_ml2DOpenDomain_iff (φ vC vD : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ml2DOpenDomain φ vC vD ↔ 0 < mlChannelRate φ vC vD (x 0) (x 1) := by rfl

/-- Openness of `ml2DOpenDomain φ vC vD`. -/
theorem isOpen_ml2DOpenDomain (φ vC vD : ℝ) : IsOpen (ml2DOpenDomain φ vC vD) :=
  isOpen_lt continuous_const (contDiff_mlChannelRate_pair (r := 1) φ vC vD 0 1).continuous

/-- Open 4D state domain where both neurons have strictly positive subunit diffusion rate. -/
def mlOpenDomain (φ vC vD : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | 0 < mlChannelRate φ vC vD (x 0) (x 1) ∧ 0 < mlChannelRate φ vC vD (x 2) (x 3)}
lemma mlOpenDomain_def (φ vC vD : ℝ) : mlOpenDomain φ vC vD =
    {x | 0 < mlChannelRate φ vC vD (x 0) (x 1) ∧ 0 < mlChannelRate φ vC vD (x 2) (x 3)} := by rfl
@[simp, grind =] lemma mem_mlOpenDomain_iff (φ vC vD : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ mlOpenDomain φ vC vD ↔
      0 < mlChannelRate φ vC vD (x 0) (x 1) ∧ 0 < mlChannelRate φ vC vD (x 2) (x 3) := by rfl

/-- Openness of `mlOpenDomain φ vC vD`. -/
theorem isOpen_mlOpenDomain (φ vC vD : ℝ) : IsOpen (mlOpenDomain φ vC vD) :=
  (isOpen_lt continuous_const (contDiff_mlChannelRate_pair (r := 1) φ vC vD 0 1).continuous).inter
    (isOpen_lt continuous_const (contDiff_mlChannelRate_pair (r := 1) φ vC vD 2 3).continuous)

/-- Containment $[-90, 90] \times [0, 1] \times [-90, 90] \times [0, 1] \subseteq
\mathrm{mlOpenDomain}\,\phi\,v_C\,v_D$ for $\phi > 0$. -/
theorem mlCompBox_subset_mlOpenDomain {φ : ℝ} (hφ : 0 < φ) (vC vD : ℝ) :
    rectBox ![-90, 0, -90, 0] ![90, 1, 90, 1] ⊆ mlOpenDomain φ vC vD := by
  intro x hx; rw [mem_rectBox_iff] at hx; rw [mem_mlOpenDomain_iff]
  exact ⟨mlChannelRate_pos_of_mem_Icc hφ vC vD (x 0) ⟨(hx 1).1, (hx 1).2⟩,
    mlChannelRate_pos_of_mem_Icc hφ vC vD (x 2) ⟨(hx 3).1, (hx 3).2⟩⟩

end MorrisLecarChannels

section MorrisLecarSystem

/-- Transmembrane ionic current $I - g_L(v-v_L) - g_K n(v-v_K) - g_{CA} m_\infty(v)(v-v_{CA})$. -/
noncomputable def mlIonicCurrent (I gL vL gK vK gCA vCA vA vB v n : ℝ) : ℝ :=
  I - gL * (v - vL) - gK * n * (v - vK) - gCA * mlMInfty vA vB v * (v - vCA)
lemma mlIonicCurrent_def (I gL vL gK vK gCA vCA vA vB : ℝ) :
    mlIonicCurrent I gL vL gK vK gCA vCA vA vB = fun v n ↦
      I - gL * (v - vL) - gK * n * (v - vK) - gCA * mlMInfty vA vB v * (v - vCA) := by rfl
@[simp, grind =] lemma mlIonicCurrent_apply (I gL vL gK vK gCA vCA vA vB v n : ℝ) :
    mlIonicCurrent I gL vL gK vK gCA vCA vA vB v n =
      I - gL * (v - vL) - gK * n * (v - vK) - gCA * mlMInfty vA vB v * (v - vCA) := by rfl
/-- Isolated single-neuron 2D Morris–Lecar drift vector field on $\mathbb{R}^2$. -/
noncomputable def ml2DDrift (ι C I gL vL gK vK gCA vCA vA vB φ vC vD : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(ι / C) * mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1),
    ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1)]
lemma ml2DDrift_def (ι C I gL vL gK vK gCA vCA vA vB φ vC vD : ℝ) :
    ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD = fun x ↦ WithLp.toLp 2
      ![(ι / C) * mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1),
        ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1)] := by rfl
@[simp, grind =] lemma ml2DDrift_apply (ι C I gL vL gK vK gCA vCA vA vB φ vC vD : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD x = WithLp.toLp 2
      ![(ι / C) * mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1),
        ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1)] := by rfl
/-- Isolated single-neuron 2D Morris–Lecar diagonal diffusion matrix. -/
noncomputable def ml2DDiff (Dv ε φ vC vD : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.sqrt (2 * Dv), ε * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1))]
lemma ml2DDiff_def (Dv ε φ vC vD : ℝ) : ml2DDiff Dv ε φ vC vD = fun x ↦ Matrix.diagonal
    ![Real.sqrt (2 * Dv), ε * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1))] := by rfl
@[simp, grind =] lemma ml2DDiff_apply (Dv ε φ vC vD : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ml2DDiff Dv ε φ vC vD x = Matrix.diagonal
      ![Real.sqrt (2 * Dv), ε * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1))] := by rfl
/-- Gap-junction-coupled two-neuron 4D Morris–Lecar drift vector field with coupling $\kappa$. -/
noncomputable def ml4DDrift (ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
  ![(ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1) + κ * (x 2 - x 0)),
    ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1),
    (ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 2) (x 3) + κ * (x 0 - x 2)),
    ι * (mlAlpha φ vC vD (x 2) * (1 - x 3) - mlBeta φ vC vD (x 2) * x 3)]
lemma ml4DDrift_def (ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ : ℝ) :
    ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ = fun x ↦ WithLp.toLp 2
      ![(ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1) + κ * (x 2 - x 0)),
        ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1),
        (ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 2) (x 3) + κ * (x 0 - x 2)),
        ι * (mlAlpha φ vC vD (x 2) * (1 - x 3) - mlBeta φ vC vD (x 2) * x 3)] := by rfl
@[simp, grind =] lemma ml4DDrift_apply (ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ x = WithLp.toLp 2
      ![(ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 0) (x 1) + κ * (x 2 - x 0)),
        ι * (mlAlpha φ vC vD (x 0) * (1 - x 1) - mlBeta φ vC vD (x 0) * x 1),
        (ι / C) * (mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x 2) (x 3) + κ * (x 0 - x 2)),
        ι * (mlAlpha φ vC vD (x 2) * (1 - x 3) - mlBeta φ vC vD (x 2) * x 3)] := by rfl
/-- State-dependent $4 \times 4$ diagonal diffusion matrix for the two-neuron Morris–Lecar SDE. -/
noncomputable def ml4DDiff (Dv1 Dv2 ε₁ ε₂ φ vC vD : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.sqrt (2 * Dv1), ε₁ * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1)),
    Real.sqrt (2 * Dv2), ε₂ * Real.sqrt (mlChannelRate φ vC vD (x 2) (x 3))]
lemma ml4DDiff_def (Dv1 Dv2 ε₁ ε₂ φ vC vD : ℝ) : ml4DDiff Dv1 Dv2 ε₁ ε₂ φ vC vD = fun x ↦
    Matrix.diagonal ![Real.sqrt (2 * Dv1), ε₁ * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1)),
      Real.sqrt (2 * Dv2), ε₂ * Real.sqrt (mlChannelRate φ vC vD (x 2) (x 3))] := by rfl
@[simp, grind =] lemma ml4DDiff_apply (Dv1 Dv2 ε₁ ε₂ φ vC vD : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ml4DDiff Dv1 Dv2 ε₁ ε₂ φ vC vD x = Matrix.diagonal
      ![Real.sqrt (2 * Dv1), ε₁ * Real.sqrt (mlChannelRate φ vC vD (x 0) (x 1)),
        Real.sqrt (2 * Dv2), ε₂ * Real.sqrt (mlChannelRate φ vC vD (x 2) (x 3))] := by rfl

private lemma contDiff_mlIonicCurrent_pair {r : WithTop ℕ∞} {d : ℕ}
    (I gL vL gK vK gCA vCA vA vB : ℝ) (iv in_ : Fin d) :
    ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦
      mlIonicCurrent I gL vL gK vK gCA vCA vA vB (x iv) (x in_)) := by
  have hv : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x iv) := contDiff_piLp_apply 2
  have hn : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x in_) := contDiff_piLp_apply 2
  simp only [mlIonicCurrent_apply]
  exact (((contDiff_const.sub (contDiff_const.mul (hv.sub contDiff_const))).sub
    ((contDiff_const.mul hn).mul (hv.sub contDiff_const))).sub
    ((contDiff_const.mul ((contDiff_mlMInfty vA vB).comp hv)).mul (hv.sub contDiff_const)))
private lemma contDiff_mlChanSub {r : WithTop ℕ∞} {d : ℕ} (φ vC vD : ℝ) (iv in_ : Fin d) :
    ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦
      mlAlpha φ vC vD (x iv) * (1 - x in_) - mlBeta φ vC vD (x iv) * x in_) := by
  have hv : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x iv) := contDiff_piLp_apply 2
  have hn : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin d) ↦ x in_) := contDiff_piLp_apply 2
  exact (((contDiff_mlAlpha φ vC vD).comp hv).mul (contDiff_const.sub hn)).sub
    (((contDiff_mlBeta φ vC vD).comp hv).mul hn)
private lemma isSmoothItoSystem_of_diagonal {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f)
    {diag : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hdiag : ∀ i, ContDiffOn ℝ 2 (fun x ↦ diag x i) Ω) (hne : ∀ x ∈ Ω, ∀ i, diag x i ≠ 0) :
    IsSmoothItoSystem Ω f (fun x ↦ Matrix.diagonal (diag x)) := by
  rw [isSmoothItoSystem_iff]
  refine ⟨hf.contDiffOn, fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa only [Matrix.diagonal_apply_eq] using hdiag i
    · simpa only [Matrix.diagonal_apply_ne _ hij] using contDiffOn_const
  · rw [diffusionCov_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ mul_ne_zero (hne x hx i) (hne x hx i)

/-- Global $C^r$ smoothness of `ml2DDrift`. -/
theorem contDiff_ml2DDrift {r : WithTop ℕ∞} (ι C I gL vL gK vK gCA vCA vA vB φ vC vD : ℝ) :
    ContDiff ℝ r (ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD) := by
  rw [contDiff_piLp 2]; intro i; fin_cases i <;> dsimp only [ml2DDrift_apply]
  · exact contDiff_const.mul (contDiff_mlIonicCurrent_pair I gL vL gK vK gCA vCA vA vB 0 1)
  · exact contDiff_const.mul (contDiff_mlChanSub φ vC vD 0 1)
/-- Global $C^r$ smoothness of `ml4DDrift`. -/
theorem contDiff_ml4DDrift {r : WithTop ℕ∞} (ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ : ℝ) :
    ContDiff ℝ r (ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ) := by
  rw [contDiff_piLp 2]
  have hp0 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) := contDiff_piLp_apply 2
  have hp2 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) := contDiff_piLp_apply 2
  intro i; fin_cases i <;> dsimp only [ml4DDrift_apply]
  · exact contDiff_const.mul ((contDiff_mlIonicCurrent_pair I gL vL gK vK gCA vCA vA vB 0 1).add
      (contDiff_const.mul (hp2.sub hp0)))
  · exact contDiff_const.mul (contDiff_mlChanSub φ vC vD 0 1)
  · exact contDiff_const.mul ((contDiff_mlIonicCurrent_pair I gL vL gK vK gCA vCA vA vB 2 3).add
      (contDiff_const.mul (hp0.sub hp2)))
  · exact contDiff_const.mul (contDiff_mlChanSub φ vC vD 2 3)
/-- `IsSmoothItoSystem` for the isolated 2D Morris–Lecar SDE when $D_v > 0$, $\varepsilon \ne 0$. -/
theorem isSmoothItoSystem_ml2D (ι C I gL vL gK vK gCA vCA vA vB φ vC vD : ℝ)
    {Dv : ℝ} (hDv : 0 < Dv) {ε : ℝ} (hε : ε ≠ 0) :
    IsSmoothItoSystem (ml2DOpenDomain φ vC vD)
      (ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD) (ml2DDiff Dv ε φ vC vD) := by
  refine isSmoothItoSystem_of_diagonal
    (contDiff_ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD) (fun i ↦ ?_) (fun x hx i ↦ ?_)
  · fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact contDiffOn_const
    · exact contDiffOn_const.mul ((contDiff_mlChannelRate_pair φ vC vD 0 1).contDiffOn.sqrt
        fun x hx ↦ ((mem_ml2DOpenDomain_iff φ vC vD x).mp hx).ne')
  · fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · exact mul_ne_zero hε (Real.sqrt_pos.mpr ((mem_ml2DOpenDomain_iff φ vC vD x).mp hx)).ne'
/-- `IsSmoothItoSystem` for the coupled 4D Morris–Lecar SDE when $D_{v_j} > 0$,
$\varepsilon_j \ne 0$. -/
theorem isSmoothItoSystem_ml4D (ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ : ℝ)
    {Dv1 Dv2 : ℝ} (hDv1 : 0 < Dv1) (hDv2 : 0 < Dv2) {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) :
    IsSmoothItoSystem (mlOpenDomain φ vC vD)
      (ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ)
      (ml4DDiff Dv1 Dv2 ε₁ ε₂ φ vC vD) := by
  refine isSmoothItoSystem_of_diagonal
    (contDiff_ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD κ) (fun i ↦ ?_) (fun x hx i ↦ ?_)
  · fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact contDiffOn_const
    · exact contDiffOn_const.mul ((contDiff_mlChannelRate_pair φ vC vD 0 1).contDiffOn.sqrt
        fun x hx ↦ ((mem_mlOpenDomain_iff φ vC vD x).mp hx).1.ne')
    · exact contDiffOn_const
    · exact contDiffOn_const.mul ((contDiff_mlChannelRate_pair φ vC vD 2 3).contDiffOn.sqrt
        fun x hx ↦ ((mem_mlOpenDomain_iff φ vC vD x).mp hx).2.ne')
  · have hx' := (mem_mlOpenDomain_iff φ vC vD x).mp hx
    fin_cases i <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · exact mul_ne_zero hε₁ (Real.sqrt_pos.mpr hx'.1).ne'
    · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    · exact mul_ne_zero hε₂ (Real.sqrt_pos.mpr hx'.2).ne'
/-- Benchmark instantiation of the 4D Morris–Lecar SDE at $I = 100$, $v_K = -84$, $v_L = -60$,
$v_{CA} = 120$, $g_K = 8$, $g_L = 2$, $g_{CA} = 22/5$, $C = 20$, $\phi = 1/25$, $v_A = -6/5$,
$v_B = 18$, $v_C = 2$, $v_D = 30$, $\iota = 20$, $D_{v_1} = 15$, $D_{v_2} = 50$,
$\varepsilon_1 = 3/10$, $\varepsilon_2 = 1$, and $\kappa = 0$. -/
theorem ml4D_benchmark_witness :
    IsOpen (mlOpenDomain (1 / 25) 2 30) ∧
      rectBox ![-90, 0, -90, 0] ![90, 1, 90, 1] ⊆ mlOpenDomain (1 / 25) 2 30 ∧
      IsSmoothItoSystem (mlOpenDomain (1 / 25) 2 30)
        (ml4DDrift 20 20 100 2 (-60) 8 (-84) (22 / 5) 120 (-6 / 5) 18 (1 / 25) 2 30 0)
        (ml4DDiff 15 50 (3 / 10) 1 (1 / 25) 2 30) :=
  ⟨isOpen_mlOpenDomain (1 / 25) 2 30, mlCompBox_subset_mlOpenDomain (by norm_num) 2 30,
    isSmoothItoSystem_ml4D 20 20 100 2 (-60) 8 (-84) (22 / 5) 120 (-6 / 5) 18
      (1 / 25) 2 30 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MorrisLecarSystem

section UncoupledProjection

private lemma coordDerivC_comp_clm_smul {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) {i : Fin d₁} {c : ℝ}
    {i' : Fin d₂} (hL : L (EuclideanSpace.single i 1) = c • EuclideanSpace.single i' 1)
    {u : EuclideanSpace ℝ (Fin d₂) → ℂ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hu : DifferentiableAt ℝ u (L x)) :
    coordDerivC i (fun z ↦ u (L z)) x = (c : ℂ) * coordDerivC i' u (L x) := by
  have hcomp : HasFDerivAt (fun z ↦ u (L z)) ((fderiv ℝ u (L x)).comp L) x :=
    hu.hasFDerivAt.comp x L.hasFDerivAt
  rw [coordDerivC_eq_fderiv i hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, hL, map_smul, ← coordDerivC_eq_fderiv i' hu, Complex.real_smul]

private lemma coordDerivC_two_comp_clm_smul {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) {i j : Fin d₁} {ci cj : ℝ}
    {i' j' : Fin d₂} (hLi : L (EuclideanSpace.single i 1) = ci • EuclideanSpace.single i' 1)
    (hLj : L (EuclideanSpace.single j 1) = cj • EuclideanSpace.single j' 1)
    {u : EuclideanSpace ℝ (Fin d₂) → ℂ} {x : EuclideanSpace ℝ (Fin d₁)}
    (hu : ContDiffAt ℝ 2 u (L x)) :
    coordDerivC i (coordDerivC j (fun z ↦ u (L z))) x =
      (ci : ℂ) * ((cj : ℂ) * coordDerivC i' (coordDerivC j' u) (L x)) := by
  have hloc : coordDerivC j (fun z ↦ u (L z)) =ᶠ[𝓝 x]
      fun z ↦ (cj : ℂ) * coordDerivC j' u (L z) := by
    filter_upwards [L.continuous.continuousAt.eventually (hu.eventually (by decide))] with z hz
    exact coordDerivC_comp_clm_smul L hLj (hz.differentiableAt (by decide))
  have hd_cd : DifferentiableAt ℝ (coordDerivC j' u) (L x) :=
    (contDiffAt_coordDerivC (k := 1) j' hu).differentiableAt one_ne_zero
  have hd_comp : DifferentiableAt ℝ (fun z ↦ coordDerivC j' u (L z)) x :=
    hd_cd.comp x L.differentiableAt
  have hd_rhs := hd_comp.const_mul (cj : ℂ)
  rw [coordDerivC_eq_fderiv i (hd_rhs.congr_of_eventuallyEq hloc), hloc.fderiv_eq,
    ← coordDerivC_eq_fderiv i hd_rhs,
    show (fun z ↦ (cj : ℂ) * coordDerivC j' u (L z)) =
      (cj : ℂ) • fun z ↦ coordDerivC j' u (L z) by rfl,
    coordDerivC_smul i (cj : ℂ) hd_comp, coordDerivC_comp_clm_smul L hLi hd_cd]; ring

private lemma sum_diagonal_cov_mul {n : ℕ} (d : Fin n → ℝ) (i : Fin n) (F : Fin n → ℂ) :
    (∑ j : Fin n, ((Matrix.diagonal d * (Matrix.diagonal d)ᵀ) i j : ℂ) * F j) =
      ((d i * d i : ℝ) : ℂ) * F i := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Fintype.sum_eq_single i fun j hji ↦
    by rw [Matrix.diagonal_apply_ne _ hji.symm]; simp, Matrix.diagonal_apply_eq]

/-- Coordinate projection $(v_1, n_1, v_2, n_2) \mapsto (v_1, n_1)$ onto neuron 1's state space. -/
noncomputable def mlNeuron1Proj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]
lemma mlNeuron1Proj_def : mlNeuron1Proj = fun x ↦ WithLp.toLp 2 ![x 0, x 1] := by rfl
@[simp, grind =] lemma mlNeuron1Proj_apply (x : EuclideanSpace ℝ (Fin 4)) :
    mlNeuron1Proj x = WithLp.toLp 2 ![x 0, x 1] := by rfl
/-- Coordinate projection $(v_1, n_1, v_2, n_2) \mapsto (v_2, n_2)$ onto neuron 2's state space. -/
noncomputable def mlNeuron2Proj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 2, x 3]
lemma mlNeuron2Proj_def : mlNeuron2Proj = fun x ↦ WithLp.toLp 2 ![x 2, x 3] := by rfl
@[simp, grind =] lemma mlNeuron2Proj_apply (x : EuclideanSpace ℝ (Fin 4)) :
    mlNeuron2Proj x = WithLp.toLp 2 ![x 2, x 3] := by rfl
/-- Slice embedding $(v_1, n_1) \mapsto (v_1, n_1, 0, 0)$ fixing $(v_2, n_2) = (0, 0)$. -/
noncomputable def mlSliceZero (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![y 0, y 1, 0, 0]
lemma mlSliceZero_def : mlSliceZero = fun y ↦ WithLp.toLp 2 ![y 0, y 1, 0, 0] := by rfl
@[simp, grind =] lemma mlSliceZero_apply (y : EuclideanSpace ℝ (Fin 2)) :
    mlSliceZero y = WithLp.toLp 2 ![y 0, y 1, 0, 0] := by rfl
/-- Left-inverse identity `mlNeuron1Proj (mlSliceZero y) = y`. -/
theorem mlNeuron1Proj_mlSliceZero (y : EuclideanSpace ℝ (Fin 2)) :
    mlNeuron1Proj (mlSliceZero y) = y := by ext j; fin_cases j <;> rfl
private noncomputable def mlNeuron1ProjCLM :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) 0, EuclideanSpace.proj (𝕜 := ℝ) 1])
private lemma mlNeuron1Proj_eq_clm : mlNeuron1Proj = ⇑mlNeuron1ProjCLM := by
  ext x j; fin_cases j <;> rfl

/-- Backward SKO generator decoupling at $\kappa = 0$ on $Q(z) = q_1(\mathrm{mlNeuron1Proj}(z))$. -/
theorem backwardOpC_ml4D_uncoupled (ι C I gL vL gK vK gCA vCA vA vB φ vC vD Dv1 Dv2 ε₁ ε₂ : ℝ)
    {q₁ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hq₁ : ContDiffAt ℝ 2 q₁ (mlNeuron1Proj x)) :
    backwardOpC (ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD 0)
        (ml4DDiff Dv1 Dv2 ε₁ ε₂ φ vC vD) (fun z ↦ q₁ (mlNeuron1Proj z)) x =
      backwardOpC (ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD)
        (ml2DDiff Dv1 ε₁ φ vC vD) q₁ (mlNeuron1Proj x) := by
  let L := mlNeuron1ProjCLM
  have hd : DifferentiableAt ℝ q₁ (L x) := mlNeuron1Proj_eq_clm ▸ hq₁.differentiableAt (by decide)
  have hq' : ContDiffAt ℝ 2 q₁ (L x) := mlNeuron1Proj_eq_clm ▸ hq₁
  have hs0 : L (EuclideanSpace.single 0 1) = (1 : ℝ) • EuclideanSpace.single 0 1 := by
    ext j; fin_cases j <;> simp [L, mlNeuron1ProjCLM, EuclideanSpace.equiv, EuclideanSpace.single]
  have hs1 : L (EuclideanSpace.single 1 1) = (1 : ℝ) • EuclideanSpace.single 1 1 := by
    ext j; fin_cases j <;> simp [L, mlNeuron1ProjCLM, EuclideanSpace.equiv, EuclideanSpace.single]
  have hs2 : L (EuclideanSpace.single 2 1) = (0 : ℝ) • EuclideanSpace.single 0 1 := by
    ext j; fin_cases j <;> simp [L, mlNeuron1ProjCLM, EuclideanSpace.equiv, EuclideanSpace.single]
  have hs3 : L (EuclideanSpace.single 3 1) = (0 : ℝ) • EuclideanSpace.single 0 1 := by
    ext j; fin_cases j <;> simp [L, mlNeuron1ProjCLM, EuclideanSpace.equiv, EuclideanSpace.single]
  conv_lhs => rw [mlNeuron1Proj_eq_clm]
  rw [backwardOpC_apply, backwardOpC_apply]
  simp only [diffusionCov_apply, ml4DDiff_apply, ml2DDiff_apply, sum_diagonal_cov_mul,
    Fin.sum_univ_four, Fin.sum_univ_two]
  rw [coordDerivC_comp_clm_smul L hs0 hd, coordDerivC_comp_clm_smul L hs1 hd,
    coordDerivC_comp_clm_smul L hs2 hd, coordDerivC_comp_clm_smul L hs3 hd,
    coordDerivC_two_comp_clm_smul L hs0 hs0 hq', coordDerivC_two_comp_clm_smul L hs1 hs1 hq',
    coordDerivC_two_comp_clm_smul L hs2 hs2 hq', coordDerivC_two_comp_clm_smul L hs3 hs3 hq',
    ← mlNeuron1Proj_eq_clm]
  simp only [ml4DDrift_apply, ml2DDrift_apply, mlNeuron1Proj_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
    zero_mul, one_mul, mul_zero, add_zero]

/-- Lifting of an isolated 2D backward eigenpair $(\lambda, q_1)$ on open $\Omega_1$ to an
uncoupled ($\kappa = 0$) 4D backward eigenpair with exact $(v_2, n_2) = (0, 0)$ slice recovery. -/
theorem isBackwardEigenpair_ml4D_of_ml2D
    (ι C I gL vL gK vK gCA vCA vA vB φ vC vD Dv1 Dv2 ε₁ ε₂ : ℝ)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : Ω₂.Nonempty)
    {lam : ℂ} {q₁ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hq₁ : IsBackwardEigenpair (ml2DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD)
      (ml2DDiff Dv1 ε₁ φ vC vD) Ω₁ lam q₁) :
    IsBackwardEigenpair (ml4DDrift ι C I gL vL gK vK gCA vCA vA vB φ vC vD 0)
      (ml4DDiff Dv1 Dv2 ε₁ ε₂ φ vC vD) {x | mlNeuron1Proj x ∈ Ω₁ ∧ mlNeuron2Proj x ∈ Ω₂}
      lam (fun x ↦ q₁ (mlNeuron1Proj x)) ∧
      (fun y ↦ (fun x ↦ q₁ (mlNeuron1Proj x)) (mlSliceZero y)) = q₁ := by
  rw [isBackwardEigenpair_iff] at hq₁
  rcases hq₁ with ⟨hc2, ⟨y₁, hy₁, hne⟩, heig⟩; obtain ⟨y₂, hy₂⟩ := hΩ₂
  refine ⟨(isBackwardEigenpair_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩,
    funext fun y ↦ congr_arg q₁ (mlNeuron1Proj_mlSliceZero y)⟩
  · have hproj_c2 : ContDiff ℝ 2 mlNeuron1Proj := mlNeuron1Proj_eq_clm ▸ mlNeuron1ProjCLM.contDiff
    exact hc2.comp hproj_c2.contDiffOn fun x hx ↦ hx.1
  · let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![y₁ 0, y₁ 1, y₂ 0, y₂ 1]
    have hx₀_1 : mlNeuron1Proj x₀ = y₁ := by ext j; fin_cases j <;> rfl
    have hx₀_2 : mlNeuron2Proj x₀ = y₂ := by ext j; fin_cases j <;> rfl
    exact ⟨x₀, ⟨hx₀_1.symm ▸ hy₁, hx₀_2.symm ▸ hy₂⟩, hx₀_1.symm ▸ hne⟩
  · intro x hx
    rw [backwardOpC_ml4D_uncoupled ι C I gL vL gK vK gCA vCA vA vB φ vC vD Dv1 Dv2 ε₁ ε₂
      (hc2.contDiffAt (hΩ₁.mem_nhds hx.1)), heig (mlNeuron1Proj x) hx.1]

end UncoupledProjection

section CoordinateRescaling

/-- Diagonal coordinate rescaling $T_s(x)_i = s_i x_i$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordRescale {n : ℕ} (s : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ s i * x i)
lemma coordRescale_def {n : ℕ} (s : Fin n → ℝ) :
    coordRescale s = fun x ↦ WithLp.toLp 2 (fun i ↦ s i * x i) := by rfl
@[simp, grind =] lemma coordRescale_apply {n : ℕ} (s : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : coordRescale s x i = s i * x i := by rfl
/-- Left-inverse identity `coordRescale s⁻¹ (coordRescale s x) = x` when `∀ i, s i ≠ 0`. -/
theorem coordRescale_inv_left {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : coordRescale (fun i ↦ (s i)⁻¹) (coordRescale s x) = x := by
  ext i; simp [coordRescale_apply, hs i]
/-- Right-inverse identity `coordRescale s (coordRescale s⁻¹ y) = y` when `∀ i, s i ≠ 0`. -/
theorem coordRescale_inv_right {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) : coordRescale s (coordRescale (fun i ↦ (s i)⁻¹) y) = y := by
  ext i; simp [coordRescale_apply, hs i]
/-- Transformed drift $\tilde{f}(y)_i = s_i f(T_s^{-1}(y))_i$ under diagonal rescaling. -/
noncomputable def rescaledDrift {n : ℕ} (s : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ s i * f (coordRescale (fun k ↦ (s k)⁻¹) y) i)
lemma rescaledDrift_def {n : ℕ} (s : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : rescaledDrift s f =
      fun y ↦ WithLp.toLp 2 (fun i ↦ s i * f (coordRescale (fun k ↦ (s k)⁻¹) y) i) := by rfl
@[simp, grind =] lemma rescaledDrift_apply {n : ℕ} (s : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    rescaledDrift s f y i = s i * f (coordRescale (fun k ↦ (s k)⁻¹) y) i := by rfl
/-- Transformed diffusion matrix $\tilde{g}(y)_{ik} = s_i g(T_s^{-1}(y))_{ik}$ under rescaling. -/
noncomputable def rescaledDiff {n m : ℕ} (s : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k ↦ s i * g (coordRescale (fun j ↦ (s j)⁻¹) y) i k
lemma rescaledDiff_def {n m : ℕ} (s : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) : rescaledDiff s g =
      fun y ↦ Matrix.of fun i k ↦ s i * g (coordRescale (fun j ↦ (s j)⁻¹) y) i k := by rfl
@[simp, grind =] lemma rescaledDiff_apply {n m : ℕ} (s : Fin n → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : Fin m) :
    rescaledDiff s g y i k = s i * g (coordRescale (fun j ↦ (s j)⁻¹) y) i k := by rfl
private noncomputable def coordRescaleCLM {n : ℕ} (s : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ s i • EuclideanSpace.proj (𝕜 := ℝ) i)
private lemma coordRescale_eq_clm {n : ℕ} (s : Fin n → ℝ) :
    coordRescale s = ⇑(coordRescaleCLM s) := by ext x i; rfl
private lemma coordRescaleCLM_single {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    coordRescaleCLM s (EuclideanSpace.single i 1) = s i • EuclideanSpace.single i 1 := by
  rw [← congr_fun (coordRescale_eq_clm s)]
  ext j; by_cases hji : j = i <;> simp [coordRescale_apply, EuclideanSpace.single, hji]

/-- Equivariance of `backwardOpC` under invertible diagonal coordinate rescaling ($s_i \ne 0$). -/
theorem backwardOpC_coordRescale {n m : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {Q : EuclideanSpace ℝ (Fin n) → ℂ} {y : EuclideanSpace ℝ (Fin n)}
    (hQ : ContDiffAt ℝ 2 Q (coordRescale (fun k ↦ (s k)⁻¹) y)) :
    backwardOpC (rescaledDrift s f) (rescaledDiff s g)
        (fun z ↦ Q (coordRescale (fun k ↦ (s k)⁻¹) z)) y =
      backwardOpC f g Q (coordRescale (fun k ↦ (s k)⁻¹) y) := by
  let sInv : Fin n → ℝ := fun k ↦ (s k)⁻¹
  have hQ' : ContDiffAt ℝ 2 Q (coordRescaleCLM sInv y) := coordRescale_eq_clm sInv ▸ hQ
  have hd : DifferentiableAt ℝ Q (coordRescaleCLM sInv y) := hQ'.differentiableAt (by decide)
  have hcov : ∀ i j : Fin n, diffusionCov (rescaledDiff s g) y i j =
      s i * s j * diffusionCov g (coordRescale sInv y) i j := fun i j ↦ by
    simp only [diffusionCov_apply, Matrix.mul_apply, Matrix.transpose_apply, rescaledDiff_apply,
      sInv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  conv_lhs => rw [show (fun z ↦ Q (coordRescale (fun k ↦ (s k)⁻¹) z)) =
    fun z ↦ Q (coordRescaleCLM sInv z) from funext fun z ↦ by rw [← coordRescale_eq_clm]]
  rw [backwardOpC_apply, backwardOpC_apply]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsi : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i)
    rw [rescaledDrift_apply,
      coordDerivC_comp_clm_smul (coordRescaleCLM sInv) (coordRescaleCLM_single sInv i) hd,
      ← congr_fun (coordRescale_eq_clm sInv)]
    simp only [sInv, Complex.ofReal_mul, Complex.ofReal_inv]
    linear_combination (f (coordRescale (fun k ↦ (s k)⁻¹) y) i : ℂ) *
      coordDerivC i Q (coordRescale (fun k ↦ (s k)⁻¹) y) * mul_inv_cancel₀ hsi
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsi : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i)
    have hsj : (s j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs j)
    rw [hcov i j, coordDerivC_two_comp_clm_smul (coordRescaleCLM sInv)
      (coordRescaleCLM_single sInv i) (coordRescaleCLM_single sInv j) hQ',
      ← congr_fun (coordRescale_eq_clm sInv)]
    simp only [sInv, Complex.ofReal_mul, Complex.ofReal_inv]
    linear_combination (diffusionCov g (coordRescale (fun k ↦ (s k)⁻¹) y) i j : ℂ) *
      coordDerivC i (coordDerivC j Q) (coordRescale (fun k ↦ (s k)⁻¹) y) *
      ((s j : ℂ) * (s j : ℂ)⁻¹ * mul_inv_cancel₀ hsi + mul_inv_cancel₀ hsj)

/-- Invertible diagonal coordinate rescaling ($s_i \ne 0$) preserves `IsBackwardEigenpair`. -/
theorem isBackwardEigenpair_coordRescale {n m : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {lam : ℂ}
    {Q : EuclideanSpace ℝ (Fin n) → ℂ} (hQ : IsBackwardEigenpair f g Ω lam Q) :
    IsBackwardEigenpair (rescaledDrift s f) (rescaledDiff s g)
      (coordRescale s '' Ω) lam (fun y ↦ Q (coordRescale (fun k ↦ (s k)⁻¹) y)) := by
  rw [isBackwardEigenpair_iff] at hQ ⊢; rcases hQ with ⟨hc2, ⟨x₀, hx₀, hne⟩, heig⟩
  refine ⟨?_, ⟨coordRescale s x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩, ?_⟩
  · have hsInv_c2 : ContDiff ℝ 2 (coordRescale (fun k ↦ (s k)⁻¹)) :=
      coordRescale_eq_clm (fun k ↦ (s k)⁻¹) ▸ (coordRescaleCLM (fun k ↦ (s k)⁻¹)).contDiff
    refine hc2.comp hsInv_c2.contDiffOn ?_
    rintro _ ⟨x, hx, rfl⟩; simpa [coordRescale_inv_left hs x] using hx
  · simpa [coordRescale_inv_left hs x₀] using hne
  · rintro _ ⟨x, hx, rfl⟩
    rw [backwardOpC_coordRescale hs f g
      (by simpa [coordRescale_inv_left hs x] using hc2.contDiffAt (hΩ.mem_nhds hx)),
      coordRescale_inv_left hs x, heig x hx]

end CoordinateRescaling

section NoisyLorenzSystem

/-- 3D Lorenz drift $(\sigma(x_1 - x_0),\, x_0(\rho - x_2) - x_1,\, x_0 x_1 - \beta x_2)$. -/
noncomputable def lorenzDrift (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]
lemma lorenzDrift_def (σ ρ β : ℝ) : lorenzDrift σ ρ β =
    fun x ↦ WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] := by rfl
@[simp, grind =] lemma lorenzDrift_apply (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzDrift σ ρ β x =
      WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] := by rfl
/-- Constant isotropic $3 \times 3$ diffusion matrix $\sqrt{2 D}\,I_3$ for the noisy Lorenz SDE. -/
noncomputable def lorenzDiff (D : ℝ) : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ Real.sqrt (2 * D) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
lemma lorenzDiff_def (D : ℝ) :
    lorenzDiff D = fun _ ↦ Real.sqrt (2 * D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] lemma lorenzDiff_apply (D : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzDiff D x = Real.sqrt (2 * D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
/-- Diffusion covariance matrix of `lorenzDiff D`: for $D \ge 0$, $g(x) g(x)^T = (2 D)\,I_3$. -/
theorem diffusionCov_lorenzDiff {D : ℝ} (hD : 0 ≤ D) (x : EuclideanSpace ℝ (Fin 3)) :
    diffusionCov (lorenzDiff D) x = (2 * D) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [diffusionCov_apply, lorenzDiff_apply, Matrix.transpose_smul, Matrix.transpose_one,
    smul_mul_smul_comm, mul_one, Real.mul_self_sqrt (by positivity)]
/-- Global $C^r$ smoothness of `lorenzDrift`. -/
theorem contDiff_lorenzDrift {r : WithTop ℕ∞} (σ ρ β : ℝ) : ContDiff ℝ r (lorenzDrift σ ρ β) := by
  rw [contDiff_piLp 2]
  have hp0 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := contDiff_piLp_apply 2
  have hp1 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := contDiff_piLp_apply 2
  have hp2 : ContDiff ℝ r (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := contDiff_piLp_apply 2
  intro i; fin_cases i
  · exact contDiff_const.mul (hp1.sub hp0)
  · exact (hp0.mul (contDiff_const.sub hp2)).sub hp1
  · exact (hp0.mul hp1).sub (contDiff_const.mul hp2)
/-- Uniform ellipticity (`IsSmoothItoSystem`) of the noisy Lorenz SDE on $\mathbb{R}^3$. -/
theorem isSmoothItoSystem_lorenz (σ ρ β : ℝ) {D : ℝ} (hD : 0 < D) :
    IsSmoothItoSystem Set.univ (lorenzDrift σ ρ β) (lorenzDiff D) := by
  rw [isSmoothItoSystem_iff]
  refine ⟨(contDiff_lorenzDrift σ ρ β).contDiffOn, fun _ _ ↦ contDiffOn_const, fun x _ ↦ ?_⟩
  rw [diffusionCov_lorenzDiff hD.le x, Matrix.isUnit_iff_isUnit_det]
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
  positivity
private lemma lorenz_coordDeriv_const_mul {n : ℕ} (i : Fin n) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) : coordDeriv i (fun y ↦ c * u y) x = c * coordDeriv i u x := by
  have hfd : HasFDerivAt (fun y ↦ c * u y) (c • fderiv ℝ u x) x := hu.hasFDerivAt.const_smul c
  rw [coordDeriv_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← coordDeriv_apply]
private lemma lorenz_coordDeriv_mul {n : ℕ} (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDeriv i (fun y ↦ u y * v y) x = coordDeriv i u x * v x + u x * coordDeriv i v x := by
  have hfd : HasFDerivAt (fun y ↦ u y * v y) (u x • fderiv ℝ v x + v x • fderiv ℝ u x) x :=
    hu.hasFDerivAt.mul hv.hasFDerivAt
  rw [coordDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_apply]; ring

/-- Constant divergence $\sum_{i=0}^2 \partial_{x_i} f_i(x) = -(\sigma + 1 + \beta)$. -/
theorem divergence_lorenzDrift (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, coordDeriv i (fun y ↦ lorenzDrift σ ρ β y i) x) = -(σ + 1 + β) := by
  let p (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) i
  have h0 : HasFDerivAt (fun y ↦ lorenzDrift σ ρ β y 0) (σ • (p 1 - p 0)) x :=
    ((p 1).hasFDerivAt.sub (p 0).hasFDerivAt).const_smul σ
  have h1 : HasFDerivAt (fun y ↦ lorenzDrift σ ρ β y 1)
      ((x 0 • (0 - p 2) + (ρ - x 2) • p 0) - p 1) x :=
    ((p 0).hasFDerivAt.mul ((hasFDerivAt_const ρ x).sub (p 2).hasFDerivAt)).sub (p 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ lorenzDrift σ ρ β y 2)
      ((x 0 • p 1 + x 1 • p 0) - β • p 2) x :=
    ((p 0).hasFDerivAt.mul (p 1).hasFDerivAt).sub ((p 2).hasFDerivAt.const_smul β)
  rw [Fin.sum_univ_three, coordDeriv_apply, h0.fderiv, coordDeriv_apply, h1.fderiv,
    coordDeriv_apply, h2.fderiv]
  simp [p, EuclideanSpace.single]; ring

/-- Expanded Fokker–Planck forward operator identity for the noisy Lorenz system ($D \ge 0$). -/
theorem forwardOp_lorenz_eq (σ ρ β : ℝ) {D : ℝ} (hD : 0 ≤ D)
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 2 p x) :
    forwardOp (lorenzDrift σ ρ β) (lorenzDiff D) p x =
      (σ + 1 + β) * p x - (∑ i : Fin 3, lorenzDrift σ ρ β x i * coordDeriv i p x) +
        D * ∑ i : Fin 3, coordDeriv i (coordDeriv i p) x := by
  have hdp : DifferentiableAt ℝ p x := hp.differentiableAt (by decide)
  have hdrift_i : ∀ i : Fin 3, coordDeriv i (fun y ↦ lorenzDrift σ ρ β y i * p y) x =
      coordDeriv i (fun y ↦ lorenzDrift σ ρ β y i) x * p x +
        lorenzDrift σ ρ β x i * coordDeriv i p x := fun i ↦
    lorenz_coordDeriv_mul i ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
      ((contDiff_lorenzDrift (r := 1) σ ρ β).differentiable one_ne_zero x)) hdp
  have hinner : ∀ i : Fin 3,
      (∑ j : Fin 3, coordDeriv i (coordDeriv j (fun y ↦ diffusionCov (lorenzDiff D) y i j * p y)) x)
        = (2 * D) * coordDeriv i (coordDeriv i p) x := fun i ↦ by
    rw [Fintype.sum_eq_single i fun j hji ↦ by
      have h0 : (fun y ↦ diffusionCov (lorenzDiff D) y i j * p y) = fun _ ↦ 0 := by
        ext y; rw [diffusionCov_lorenzDiff hD y]; simp [Matrix.one_apply_ne hji.symm]
      rw [h0, show coordDeriv j (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [coordDeriv_apply]]; simp [coordDeriv_apply]]
    have hdiag : (fun y ↦ diffusionCov (lorenzDiff D) y i i * p y) = fun y ↦ (2 * D) * p y := by
      ext y; rw [diffusionCov_lorenzDiff hD y]; simp
    have hloc : coordDeriv i (fun y ↦ (2 * D) * p y) =ᶠ[𝓝 x]
        fun y ↦ (2 * D) * coordDeriv i p y := by
      filter_upwards [hp.eventually (by decide)] with y hy
      exact lorenz_coordDeriv_const_mul i (2 * D) (hy.differentiableAt (by decide))
    have hd_cd : DifferentiableAt ℝ (coordDeriv i p) x := by
      rw [coordDeriv_def]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp x
        ((hp.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    rw [hdiag, coordDeriv_apply, hloc.fderiv_eq, ← coordDeriv_apply,
      lorenz_coordDeriv_const_mul i (2 * D) hd_cd]
  rw [forwardOp_apply]
  simp_rw [hdrift_i, hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    divergence_lorenzDrift]; ring

/-- Benchmark witness for the noisy Lorenz SDE at $\sigma = 10$, $\rho = 28$, $\beta = 8/3$,
$D = 5$. -/
theorem lorenz_benchmark_witness (x : EuclideanSpace ℝ (Fin 3)) :
    IsSmoothItoSystem Set.univ (lorenzDrift 10 28 (8 / 3)) (lorenzDiff 5) ∧
      (∑ i : Fin 3, coordDeriv i (fun y ↦ lorenzDrift 10 28 (8 / 3) y i) x) = -41 / 3 :=
  ⟨isSmoothItoSystem_lorenz 10 28 (8 / 3) (by norm_num),
    by rw [divergence_lorenzDrift]; norm_num⟩

end NoisyLorenzSystem

section StochasticAsymptoticPhase

/-- Stochastic asymptotic phase $\Psi(x) = \arg Q(x) \in (-\pi, \pi]$ of $Q$. -/
noncomputable def stochasticAsymptoticPhase {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := Complex.arg (Q x)
lemma stochasticAsymptoticPhase_def {n : ℕ} (Q : EuclideanSpace ℝ (Fin n) → ℂ) :
    stochasticAsymptoticPhase Q = fun x ↦ Complex.arg (Q x) := by rfl
@[simp, grind =] lemma stochasticAsymptoticPhase_apply {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticAsymptoticPhase Q x = Complex.arg (Q x) := by rfl
/-- Principal-branch range `stochasticAsymptoticPhase Q x ∈ (-π, π]`. -/
theorem stochasticAsymptoticPhase_mem_Ioc {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticAsymptoticPhase Q x ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [stochasticAsymptoticPhase_apply]; exact Complex.arg_mem_Ioc (Q x)
/-- Continuity of `stochasticAsymptoticPhase Q` where $Q$ is continuous into `Complex.slitPlane`. -/
theorem continuousOn_stochasticAsymptoticPhase {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℂ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : ContinuousOn Q S) (hS : ∀ x ∈ S, Q x ∈ Complex.slitPlane) :
    ContinuousOn (stochasticAsymptoticPhase Q) S :=
  fun x hx ↦ (Complex.continuousAt_arg (hS x hx)).comp_continuousWithinAt (hQ x hx)
/-- Exact polar reconstruction $\|Q(x)\| \exp(i \Psi(x)) = Q(x)$. -/
theorem norm_mul_exp_stochasticAsymptoticPhase {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    (‖Q x‖ : ℂ) * Complex.exp (Complex.I * (stochasticAsymptoticPhase Q x : ℂ)) = Q x := by
  rw [stochasticAsymptoticPhase_apply, mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I _

/-- Unit-circle phase evolution under $Q_t(z) = \exp((\mu_1 + i \omega_1) t) Q(z)$. -/
theorem exp_I_stochasticAsymptoticPhase_mode_evol {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} (hx : Q x ≠ 0)
    (μ₁ ω₁ t : ℝ) :
    Complex.exp (Complex.I * (stochasticAsymptoticPhase
        (fun z ↦ Complex.exp (((μ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * (t : ℂ)) * Q z) x : ℂ)) =
      Complex.exp (Complex.I * ((stochasticAsymptoticPhase Q x + ω₁ * t : ℝ) : ℂ)) := by
  let q_t : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun z ↦ Complex.exp (((μ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * (t : ℂ)) * Q z
  have hnorm_w : ‖q_t x‖ = Real.exp (μ₁ * t) * ‖Q x‖ := by simp [q_t, Complex.norm_exp]
  have hamp_ne : ((Real.exp (μ₁ * t) * ‖Q x‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)).ne'
  have hlhs : ((Real.exp (μ₁ * t) * ‖Q x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (stochasticAsymptoticPhase q_t x : ℂ)) = q_t x :=
    hnorm_w ▸ norm_mul_exp_stochasticAsymptoticPhase q_t x
  have hsplit : Complex.exp (((μ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * (t : ℂ)) =
      (Real.exp (μ₁ * t) : ℂ) * Complex.exp (Complex.I * ((ω₁ * t : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrhs : ((Real.exp (μ₁ * t) * ‖Q x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((stochasticAsymptoticPhase Q x + ω₁ * t : ℝ) : ℂ)) = q_t x := by
    calc ((Real.exp (μ₁ * t) * ‖Q x‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((stochasticAsymptoticPhase Q x + ω₁ * t : ℝ) : ℂ))
        = (Real.exp (μ₁ * t) : ℂ) * Complex.exp (Complex.I * ((ω₁ * t : ℝ) : ℂ)) *
            ((‖Q x‖ : ℂ) * Complex.exp (Complex.I * (stochasticAsymptoticPhase Q x : ℂ))) := by
          push_cast; rw [mul_add, Complex.exp_add]; ring
      _ = q_t x := by rw [norm_mul_exp_stochasticAsymptoticPhase Q x, ← hsplit]
  exact mul_left_cancel₀ hamp_ne (hlhs.trans hrhs.symm)

/-- $2\pi \mathbb{Z}$-congruence of `stochasticAsymptoticPhase` under SKO mode evolution. -/
theorem exists_int_stochasticAsymptoticPhase_mode_evol {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)} (hx : Q x ≠ 0)
    (μ₁ ω₁ t : ℝ) :
    ∃ k : ℤ, stochasticAsymptoticPhase
        (fun z ↦ Complex.exp (((μ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * (t : ℂ)) * Q z) x =
      stochasticAsymptoticPhase Q x + ω₁ * t + 2 * Real.pi * (k : ℝ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (exp_I_stochasticAsymptoticPhase_mode_evol hx μ₁ ω₁ t)
  exact ⟨k, by simpa [mul_assoc, mul_comm, mul_left_comm] using congr_arg Complex.im hk⟩

end StochasticAsymptoticPhase

end Papers.arxiv_2508_20339
