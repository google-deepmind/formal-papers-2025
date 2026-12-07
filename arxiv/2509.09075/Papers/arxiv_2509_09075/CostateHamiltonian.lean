module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.WellPosedness
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pontryagin Hamiltonian and Backward Costate Dynamics

Pontryagin Hamiltonian (`\eqref{eq:Hamiltonian}`), perturbed Sequential Quadratic Hamiltonian
(`\eqref{eq:newControls}`), state-drift Fréchet derivative, and backward costate ODE
(`\eqref{eq:costateDyn}`) with global Carathéodory well-posedness and uniform $L^\infty$ bound
for Ngo, Parkinson, and Wang (`arXiv:2509.09075v3`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09075».behavioralHamiltonian`, `Papers.«arxiv-2509.09075».auxHamiltonian`:
  Pontryagin Hamiltonian `\eqref{eq:Hamiltonian}` and SQH auxiliary Hamiltonian
  `\eqref{eq:newControls}`.
* `Papers.«arxiv-2509.09075».behavioralSIRStateFDeriv`,
  `Papers.«arxiv-2509.09075».behavioralHamiltonianGradX`: state Fréchet derivative $J_f(x, u)$ and
  Hamiltonian state gradient $\nabla_x \mathcal{H}(x, p, u) = (J_f(x, u))^\top p + \nabla r(x)$.
* `Papers.«arxiv-2509.09075».IsBehavioralCostateSol`,
  `Papers.«arxiv-2509.09075».existsUnique_behavioralCostateSol`,
  `Papers.«arxiv-2509.09075».costateSol`, `Papers.«arxiv-2509.09075».exists_norm_costateSol_le`:
  backward costate dynamics `\eqref{eq:costateDyn}`, global well-posedness, and uniform $L^\infty$
  bound across measurable admissible controls.

## Source correspondence

* `Revised_Manuscript1_clean.tex`:
  * Section 3 (`\label{sec:OptControl}`), `\eqref{eq:Hamiltonian}`–`\eqref{eq:costateDyn}`
    (lines 371–379): `behavioralHamiltonian`, `behavioralHamiltonianGradX`,
    `IsBehavioralCostateSol`, `existsUnique_behavioralCostateSol`, `costateSol`.
  * Section 4 (`\label{sec:numericalMethods}`), `\eqref{eq:newControls}` (line 387):
    `auxHamiltonian`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2509_09075

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-! ### 1. Pontryagin Hamiltonian and SQH Auxiliary Hamiltonian -/

/-- Pontryagin Hamiltonian $\mathcal{H}(x, p, u) = \langle p, f(x, u) \rangle + r(x) + \ell(u)$
(`\eqref{eq:Hamiltonian}`), constructed via `Dynamics.pontryaginHamiltonian`. -/
noncomputable def behavioralHamiltonian (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ)
    (x p : E₆) (u : E₄) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ x' u' ↦ behavioralSIRDrift b δ β γ ξ μStar x' u')
    (fun _ x' u' ↦ r x' + ℓ u') 0 x p u

theorem behavioralHamiltonian_def (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) :
    behavioralHamiltonian b δ β γ ξ μStar r ℓ = fun x p u ↦
      Dynamics.pontryaginHamiltonian (fun _ x' u' ↦ behavioralSIRDrift b δ β γ ξ μStar x' u')
        (fun _ x' u' ↦ r x' + ℓ u') 0 x p u := by rfl

@[simp] theorem behavioralHamiltonian_apply (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ)
    (x p : E₆) (u : E₄) :
    behavioralHamiltonian b δ β γ ξ μStar r ℓ x p u =
      inner ℝ p (behavioralSIRDrift b δ β γ ξ μStar x u) + r x + ℓ u := by
  simp only [behavioralHamiltonian, Dynamics.pontryaginHamiltonian_apply]; ring

/-- Perturbed SQH auxiliary Hamiltonian
$\mathcal{H}_\varepsilon(x, p, u, w) = \mathcal{H}(x, p, w) + \varepsilon \|u - w\|_2^2$
(`\eqref{eq:newControls}`). -/
noncomputable def auxHamiltonian (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ)
    (x p : E₆) (u w : E₄) : ℝ :=
  behavioralHamiltonian b δ β γ ξ μStar r ℓ x p w + ε * ‖u - w‖ ^ 2

theorem auxHamiltonian_def (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ) :
    auxHamiltonian b δ β γ ξ μStar r ℓ ε = fun x p u w ↦
      behavioralHamiltonian b δ β γ ξ μStar r ℓ x p w + ε * ‖u - w‖ ^ 2 := by rfl

@[simp] theorem auxHamiltonian_apply (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ)
    (x p : E₆) (u w : E₄) :
    auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w =
      inner ℝ p (behavioralSIRDrift b δ β γ ξ μStar x w) + r x + ℓ w + ε * ‖u - w‖ ^ 2 := by
  rw [auxHamiltonian, behavioralHamiltonian_apply]

theorem auxHamiltonian_self (b δ β γ ξ μStar : ℝ) (r : E₆ → ℝ) (ℓ : E₄ → ℝ) (ε : ℝ)
    (x p : E₆) (u : E₄) :
    auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u u =
      behavioralHamiltonian b δ β γ ξ μStar r ℓ x p u := by simp [auxHamiltonian]

theorem behavioralHamiltonian_sub_le_of_auxHamiltonian_le {b δ β γ ξ μStar : ℝ}
    {r : E₆ → ℝ} {ℓ : E₄ → ℝ} {ε : ℝ} {x p : E₆} {u w : E₄}
    (hle : auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u w ≤
      auxHamiltonian b δ β γ ξ μStar r ℓ ε x p u u) :
    behavioralHamiltonian b δ β γ ξ μStar r ℓ x p w -
      behavioralHamiltonian b δ β γ ξ μStar r ℓ x p u ≤ -ε * ‖w - u‖ ^ 2 := by
  rw [auxHamiltonian_self] at hle; unfold auxHamiltonian at hle; rw [norm_sub_rev] at hle; linarith

/-! ### 2. State-Drift Fréchet Derivative and Backward Costate Dynamics -/

private theorem isCompact_boxCube_nonneg {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (ODE.boxCube (Fin 6) (-R) R) := by
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 6) _ _)
    (isBounded_iff_forall_norm_le.mpr ⟨6 * R, fun x hx ↦ ?_⟩)
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_le_sum fun i _ ↦
    (by nlinarith [(hx i).1, (hx i).2, hR] : (x i) ^ 2 ≤ R ^ 2)).trans (by simp; nlinarith)

/-- State Fréchet derivative $J_f(x, u) = D_x f(x, u)$ of `behavioralSIRDrift` at `(x, u)`. -/
noncomputable def behavioralSIRStateFDeriv (b δ β γ ξ μStar : ℝ) (x : E₆) (u : E₄) : E₆ →L[ℝ] E₆ :=
  fderiv ℝ (fun y ↦ behavioralSIRDrift b δ β γ ξ μStar y u) x

theorem behavioralSIRStateFDeriv_def (b δ β γ ξ μStar : ℝ) :
    behavioralSIRStateFDeriv b δ β γ ξ μStar = fun x u ↦
      fderiv ℝ (fun y ↦ behavioralSIRDrift b δ β γ ξ μStar y u) x := by rfl

private theorem hasFDerivAt_drift_state_prod (b δ β γ ξ μStar : ℝ) (x : E₆) (u : E₄) :
    HasFDerivAt (fun y ↦ behavioralSIRDrift b δ β γ ξ μStar y u)
      ((fderiv ℝ (fun q : E₆ × E₄ ↦ behavioralSIRDrift b δ β γ ξ μStar q.1 q.2) (x, u)).comp
        ((ContinuousLinearMap.id ℝ E₆).prod (0 : E₆ →L[ℝ] E₄))) x := by
  have hF := ((contDiff_behavioralSIRDrift b δ β γ ξ μStar (n := (1 : ℕ))).differentiable
    one_ne_zero (x, u)).hasFDerivAt
  have hprod : HasFDerivAt (fun y : E₆ ↦ (y, u))
      ((ContinuousLinearMap.id ℝ E₆).prod (0 : E₆ →L[ℝ] E₄)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)
  exact hF.comp x hprod

theorem hasFDerivAt_behavioralSIRDrift_state (b δ β γ ξ μStar : ℝ) (x : E₆) (u : E₄) :
    HasFDerivAt (fun y ↦ behavioralSIRDrift b δ β γ ξ μStar y u)
      (behavioralSIRStateFDeriv b δ β γ ξ μStar x u) x :=
  (hasFDerivAt_drift_state_prod b δ β γ ξ μStar x u).differentiableAt.hasFDerivAt

theorem contDiff_behavioralSIRStateFDeriv (b δ β γ ξ μStar : ℝ) :
    ContDiff ℝ (1 : ℕ) (fun q : E₆ × E₄ ↦ behavioralSIRStateFDeriv b δ β γ ξ μStar q.1 q.2) := by
  let Lc := (ContinuousLinearMap.compL ℝ E₆ (E₆ × E₄) E₆).flip
    ((ContinuousLinearMap.id ℝ E₆).prod (0 : E₆ →L[ℝ] E₄))
  have heq : (fun q : E₆ × E₄ ↦ behavioralSIRStateFDeriv b δ β γ ξ μStar q.1 q.2) = fun q ↦
      Lc (fderiv ℝ (fun p : E₆ × E₄ ↦ behavioralSIRDrift b δ β γ ξ μStar p.1 p.2) q) := by
    ext q : 1
    rw [behavioralSIRStateFDeriv, (hasFDerivAt_drift_state_prod b δ β γ ξ μStar q.1 q.2).fderiv]
    rfl
  exact heq ▸ Lc.contDiff.comp ((contDiff_behavioralSIRDrift b δ β γ ξ μStar
    (n := (2 : ℕ))).fderiv_right (m := (1 : ℕ)) (by norm_num))

theorem continuous_behavioralSIRStateFDeriv (b δ β γ ξ μStar : ℝ) :
    Continuous (fun q : E₆ × E₄ ↦ behavioralSIRStateFDeriv b δ β γ ξ μStar q.1 q.2) :=
  (contDiff_behavioralSIRStateFDeriv b δ β γ ξ μStar).continuous

/-- Boundedness and joint Lipschitz continuity of `behavioralSIRStateFDeriv` on any bounded state
cube `ODE.boxCube (Fin 6) (-R) R` and `admissibleControlBox αMax ηMax μMax νMax`. -/
theorem exists_lipschitz_bound_behavioralSIRStateFDeriv
    (b δ β γ ξ μStar αMax ηMax μMax νMax R : ℝ) :
    ∃ L_J M_J : ℝ≥0,
      (∀ x ∈ ODE.boxCube (Fin 6) (-R) R, ∀ u ∈ admissibleControlBox αMax ηMax μMax νMax,
        ‖behavioralSIRStateFDeriv b δ β γ ξ μStar x u‖ ≤ M_J) ∧
      (∀ x ∈ ODE.boxCube (Fin 6) (-R) R, ∀ y ∈ ODE.boxCube (Fin 6) (-R) R,
        ∀ u ∈ admissibleControlBox αMax ηMax μMax νMax,
        ∀ v ∈ admissibleControlBox αMax ηMax μMax νMax,
        ‖behavioralSIRStateFDeriv b δ β γ ξ μStar x u -
          behavioralSIRStateFDeriv b δ β γ ξ μStar y v‖ ≤ L_J * (‖x - y‖ + ‖u - v‖)) := by
  have hSx : ODE.boxCube (Fin 6) (-R) R ⊆ ODE.boxCube (Fin 6) (-max 0 R) (max 0 R) := fun x hx i ↦
    ⟨(neg_le_neg (le_max_right 0 R)).trans (hx i).1, (hx i).2.trans (le_max_right 0 R)⟩
  have hK := (isCompact_boxCube_nonneg (le_max_left 0 R)).prod
    (isCompact_admissibleControlBox αMax ηMax μMax νMax)
  have hconv := (ODE.convex_boxCube (Fin 6) (-max 0 R) (max 0 R)).prod
    (convex_admissibleControlBox αMax ηMax μMax νMax)
  have hGc1 := contDiff_behavioralSIRStateFDeriv b δ β γ ξ μStar
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hGc1.continuous.norm.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.bddAbove_image (hGc1.continuous_fderiv one_ne_zero).norm.continuousOn
  refine ⟨⟨max 0 L₀, le_max_left 0 L₀⟩, ⟨max 0 M₀, le_max_left 0 M₀⟩,
    fun x hx u hu ↦ (hM₀ ⟨(x, u), Set.mk_mem_prod (hSx hx) hu, rfl⟩).trans (le_max_right 0 M₀),
    fun x hx y hy u hu v hv ↦ (hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ ↦ hGc1.differentiable one_ne_zero q)
      (fun q hq ↦ (hL₀ ⟨q, hq, rfl⟩).trans (le_max_right 0 L₀))
      (Set.mk_mem_prod (hSx hy) hv) (Set.mk_mem_prod (hSx hx) hu)).trans
      (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
        (le_max_left 0 L₀))⟩

/-- Matrix-unit expansion and difference-quotient `AEStronglyMeasurable` preservation for
`behavioralSIRStateFDeriv`, avoiding product second-countability synthesis. -/
theorem aestronglyMeasurable_behavioralSIRStateFDeriv (b δ β γ ξ μStar : ℝ)
    {μm : Measure ℝ} {x : ℝ → E₆} {u : ℝ → E₄}
    (hx : AEStronglyMeasurable x μm) (hu : AEStronglyMeasurable u μm) :
    AEStronglyMeasurable (fun t ↦ behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)) μm := by
  let unitCLM (i j : Fin 6) : E₆ →L[ℝ] E₆ :=
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hexp (A : E₆ →L[ℝ] E₆) :
      A = ∑ i : Fin 6, ∑ j : Fin 6, (A (EuclideanSpace.single j (1 : ℝ)) i) • unitCLM i j := by
    ext v k
    have hv : v = ∑ j : Fin 6, (v j) • EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    have hrhs : (∑ i : Fin 6, ∑ j : Fin 6,
        (A (EuclideanSpace.single j (1 : ℝ)) i) • unitCLM i j) v k =
        ∑ j : Fin 6, A (EuclideanSpace.single j (1 : ℝ)) k * v j := by
      simp [unitCLM, Pi.single_apply]
    rw [hrhs]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [show (fun t ↦ behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)) = fun t ↦
      ∑ i : Fin 6, ∑ j : Fin 6, (behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)
        (EuclideanSpace.single j (1 : ℝ)) i) • unitCLM i j from funext fun _ ↦ hexp _]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      AEStronglyMeasurable.smul_const ?_ (unitCLM i j)
  let e_j : E₆ := EuclideanSpace.single j (1 : ℝ)
  let dq (n : ℕ) (t : ℝ) := ((n : ℝ) + 1) •
    (behavioralSIRDrift b δ β γ ξ μStar (x t + ((n : ℝ) + 1)⁻¹ • e_j) (u t) -
      behavioralSIRDrift b δ β γ ξ μStar (x t) (u t))
  have hdq_meas (n : ℕ) : AEStronglyMeasurable (dq n) μm :=
    ((aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar
      (hx.add aestronglyMeasurable_const) hu).sub
      (aestronglyMeasurable_behavioralSIRDrift b δ β γ ξ μStar hx hu)).const_smul ((n : ℝ) + 1)
  have hdq_tend (t : ℝ) : Tendsto (fun n ↦ dq n t) atTop
      (𝓝 (behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t) e_j)) := by
    have hf : HasFDerivAt (fun y ↦ behavioralSIRDrift b δ β γ ξ μStar y (u t))
        (behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)) ((fun s : ℝ ↦ x t + s • e_j) 0) := by
      simpa using hasFDerivAt_behavioralSIRDrift_state b δ β γ ξ μStar (x t) (u t)
    have hs : HasDerivAt (fun s : ℝ ↦ x t + s • e_j) e_j (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_j).const_add (x t)
    have hline : HasDerivAt
        (fun s : ℝ ↦ behavioralSIRDrift b δ β γ ξ μStar (x t + s • e_j) (u t))
        (behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t) e_j) (0 : ℝ) := by
      simpa [Function.comp_def] using hf.comp_hasDerivAt (0 : ℝ) hs
    have ht0 := (hasDerivAt_iff_tendsto.mp hline).comp
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (ht0.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [Function.comp_apply, dq]
    rw [sub_zero, zero_smul, add_zero, norm_inv, Real.norm_of_nonneg hn.le, inv_inv,
      ← Real.norm_of_nonneg hn.le, ← norm_smul, Real.norm_of_nonneg hn.le, smul_sub, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]
  exact (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_of_tendsto_ae atTop hdq_meas (Eventually.of_forall hdq_tend))

/-- State gradient $\nabla_x \mathcal{H}(x, p, u) = (J_f(x, u))^\top p + \nabla r(x)$ of the
Pontryagin Hamiltonian (`\eqref{eq:costateDyn}`, line 450). -/
noncomputable def behavioralHamiltonianGradX (b δ β γ ξ μStar : ℝ) (gradR : E₆ → E₆)
    (x p : E₆) (u : E₄) : E₆ :=
  (behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p + gradR x

theorem behavioralHamiltonianGradX_def (b δ β γ ξ μStar : ℝ) (gradR : E₆ → E₆) :
    behavioralHamiltonianGradX b δ β γ ξ μStar gradR = fun x p u ↦
      (behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p + gradR x := by rfl

@[simp] theorem behavioralHamiltonianGradX_apply (b δ β γ ξ μStar : ℝ) (gradR : E₆ → E₆)
    (x p : E₆) (u : E₄) :
    behavioralHamiltonianGradX b δ β γ ξ μStar gradR x p u =
      (behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p + gradR x := by rfl

theorem hasGradientAt_behavioralHamiltonian_state (b δ β γ ξ μStar : ℝ) {r : E₆ → ℝ}
    {gradR : E₆ → E₆} (ℓ : E₄ → ℝ) {x : E₆} (hr : HasGradientAt r (gradR x) x) (p : E₆) (u : E₄) :
    HasGradientAt (fun y ↦ behavioralHamiltonian b δ β γ ξ μStar r ℓ y p u)
      (behavioralHamiltonianGradX b δ β γ ξ μStar gradR x p u) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (InnerProductSpace.toDual ℝ E₆ p).hasFDerivAt.comp x
    (hasFDerivAt_behavioralSIRDrift_state b δ β γ ξ μStar x u)
  have hclm : (InnerProductSpace.toDual ℝ E₆ p).comp
      (behavioralSIRStateFDeriv b δ β γ ξ μStar x u) = InnerProductSpace.toDual ℝ E₆
      ((behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p) := by
    ext h
    change inner ℝ p (behavioralSIRStateFDeriv b δ β γ ξ μStar x u h) =
      inner ℝ ((behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p) h
    rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : HasFDerivAt (fun y ↦ inner ℝ p (behavioralSIRDrift b δ β γ ξ μStar y u))
      (InnerProductSpace.toDual ℝ E₆ ((behavioralSIRStateFDeriv b δ β γ ξ μStar x u).adjoint p))
      x := by simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, hclm] using hcomp
  rw [behavioralHamiltonianGradX_apply, map_add]
  exact ((h1.add (hasGradientAt_iff_hasFDerivAt.mp hr)).add_const (ℓ u)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp only [behavioralHamiltonian_apply, Pi.add_apply])

/-- Backward Carathéodory solution predicate for the costate equation `\eqref{eq:costateDyn}`:
$dp/dt = -\nabla_x \mathcal{H}(x, p, u)$, $p(T) = 0$ on `[0, T]`. -/
def IsBehavioralCostateSol (b δ β γ ξ μStar T : ℝ) (gradR : E₆ → E₆)
    (x : ℝ → E₆) (u : ℝ → E₄) (p : ℝ → E₆) : Prop :=
  0 ≤ T ∧ p T = 0 ∧ AbsolutelyContinuousOnInterval p 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p
      (-(behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)).adjoint (p t) - gradR (x t)) t

theorem isBehavioralCostateSol_def (b δ β γ ξ μStar T : ℝ) (gradR : E₆ → E₆)
    (x : ℝ → E₆) (u : ℝ → E₄) (p : ℝ → E₆) :
    IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p =
      (0 ≤ T ∧ p T = 0 ∧ AbsolutelyContinuousOnInterval p 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p
          (-(behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)).adjoint (p t) -
            gradR (x t)) t) := by rfl

@[grind =] theorem isBehavioralCostateSol_iff {b δ β γ ξ μStar T : ℝ} {gradR : E₆ → E₆}
    {x p : ℝ → E₆} {u : ℝ → E₄} :
    IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p ↔
      0 ≤ T ∧ p T = 0 ∧ AbsolutelyContinuousOnInterval p 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p
          (-(behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)).adjoint (p t) -
            gradR (x t)) t := by rfl

theorem IsBehavioralCostateSol.nonneg_horizon {b δ β γ ξ μStar T : ℝ} {gradR : E₆ → E₆}
    {x p : ℝ → E₆} {u : ℝ → E₄} (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    0 ≤ T := hp.1

theorem IsBehavioralCostateSol.terminal {b δ β γ ξ μStar T : ℝ} {gradR : E₆ → E₆}
    {x p : ℝ → E₆} {u : ℝ → E₄} (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    p T = 0 := hp.2.1

theorem IsBehavioralCostateSol.absolutelyContinuousOnInterval {b δ β γ ξ μStar T : ℝ}
    {gradR : E₆ → E₆} {x p : ℝ → E₆} {u : ℝ → E₄}
    (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    AbsolutelyContinuousOnInterval p 0 T := hp.2.2.1

theorem IsBehavioralCostateSol.ae_hasDerivAt_neg_gradX {b δ β γ ξ μStar T : ℝ} {gradR : E₆ → E₆}
    {x p : ℝ → E₆} {u : ℝ → E₄} (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt p (-behavioralHamiltonianGradX b δ β γ ξ μStar gradR (x t) (p t) (u t)) t := by
  filter_upwards [hp.2.2.2] with t ht
  exact ht.congr_deriv (by simp [behavioralHamiltonianGradX_apply]; abel)

theorem IsBehavioralCostateSol.continuousOn {b δ β γ ξ μStar T : ℝ} {gradR : E₆ → E₆}
    {x p : ℝ → E₆} {u : ℝ → E₄} (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    ContinuousOn p (Icc 0 T) := uIcc_of_le hp.1 ▸ hp.2.2.1.continuousOn

/-- Integrability of the state-drift Fréchet derivative norm along `(x, u)` on `[0, T]`. -/
theorem integrableOn_norm_stateFDeriv {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {x : ℝ → E₆} {u : ℝ → E₄} (hx : ContinuousOn x (Icc 0 T))
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IntegrableOn (fun t ↦ ‖behavioralSIRStateFDeriv b δ β γ ξ μStar (x t) (u t)‖) (Icc 0 T) := by
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hx.norm
  obtain ⟨_, M_J, hM_J, _⟩ :=
    exists_lipschitz_bound_behavioralSIRStateFDeriv b δ β γ ξ μStar αMax ηMax μMax νMax (max 0 R₀)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (M_J : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst.mono' ((aestronglyMeasurable_behavioralSIRStateFDeriv b δ β γ ξ μStar
    (hx.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable).norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hM_J (x t) (fun i ↦ abs_le.mp <| (PiLp.norm_apply_le (x t) i).trans <|
    (hR₀ ⟨t, ht, rfl⟩).trans (le_max_right 0 R₀)) (u t) hut

theorem IsBehavioralCostateSol.eq_intervalIntegral {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    {gradR : E₆ → E₆} {x p : ℝ → E₆} {u : ℝ → E₄} (hx : ContinuousOn x (Icc 0 T))
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) (hgradR : Continuous gradR)
    (hp : IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p) :
    ∀ t ∈ Icc 0 T, p t = ∫ s in t..T,
      ((behavioralSIRStateFDeriv b δ β γ ξ μStar (x s) (u s)).adjoint (p s) + gradR (x s)) := by
  have hg_int : IntegrableOn (fun t ↦ gradR (x t)) (Icc 0 T) :=
    (hgradR.comp_continuousOn hx).integrableOn_Icc
  have hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint hp.1
    (aestronglyMeasurable_behavioralSIRStateFDeriv b δ β γ ξ μStar
      (hx.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable)
    (integrableOn_norm_stateFDeriv hx hu) hg_int
  have hiff :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hp.1 (hf.integrableOn_comp hp.continuousOn)).mp ⟨hp.2.2.1, hp.2.2.2⟩
  intro t ht
  rw [hiff t ht, hp.2.1, zero_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ by abel

/-- Global existence and uniqueness of the Carathéodory costate trajectory solving
`\eqref{eq:costateDyn}` on `[0, T]`. -/
theorem existsUnique_behavioralCostateSol {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ} (hT : 0 ≤ T)
    {gradR : E₆ → E₆} (hgradR : Continuous gradR) {x : ℝ → E₆} (hx : ContinuousOn x (Icc 0 T))
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    ∃ p : ℝ → E₆, IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p ∧
      (∀ t ∈ Icc 0 T, p t = ∫ s in t..T,
        ((behavioralSIRStateFDeriv b δ β γ ξ μStar (x s) (u s)).adjoint (p s) + gradR (x s))) ∧
      ∀ q : ℝ → E₆, IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u q → EqOn q p (Icc 0 T) := by
  have hg_int : IntegrableOn (fun t ↦ gradR (x t)) (Icc 0 T) :=
    (hgradR.comp_continuousOn hx).integrableOn_Icc
  obtain ⟨p, hp_ac, hp_T, hp_int, hp_deriv, huniq⟩ := ODE.existsUnique_backwardAdjointSol hT
    (aestronglyMeasurable_behavioralSIRStateFDeriv b δ β γ ξ μStar
      (hx.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable)
    (integrableOn_norm_stateFDeriv hx hu) hg_int 0
  exact ⟨p, ⟨hT, hp_T, hp_ac, hp_deriv⟩, fun t ht ↦ by simpa only [zero_add] using hp_int t ht,
    fun q hq ↦ huniq q hq.continuousOn fun t ht ↦ by
      simpa only [zero_add] using hq.eq_intervalIntegral hx hu hgradR t ht⟩

/-- Canonical costate trajectory solving `\eqref{eq:costateDyn}` on `[0, T]` along `(x, u)`. -/
noncomputable def costateSol (b δ β γ ξ μStar T : ℝ) (gradR : E₆ → E₆)
    (x : ℝ → E₆) (u : ℝ → E₄) : ℝ → E₆ :=
  Classical.epsilon fun p ↦ IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u p

theorem isBehavioralCostateSol_costateSol (b δ β γ ξ μStar : ℝ) {αMax ηMax μMax νMax T : ℝ}
    (hT : 0 ≤ T) {gradR : E₆ → E₆} (hgradR : Continuous gradR)
    {x : ℝ → E₆} (hx : ContinuousOn x (Icc 0 T))
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u
      (costateSol b δ β γ ξ μStar T gradR x u) := by
  obtain ⟨p, hp, _, _⟩ := existsUnique_behavioralCostateSol
    (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ) (μStar := μStar) hT hgradR hx hu
  exact Classical.epsilon_spec (p := fun q ↦ IsBehavioralCostateSol b δ β γ ξ μStar T gradR x u q)
    ⟨p, hp⟩

/-- `costateSol` depends only on the values of `x` on `[0, T]` and the a.e. equivalence class of
`u` on `[0, T]`. -/
theorem costateSol_eqOn_of_ae_eq {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ} (hT : 0 ≤ T)
    {gradR : E₆ → E₆} (hgradR : Continuous gradR) {x y : ℝ → E₆} (hx : ContinuousOn x (Icc 0 T))
    (hxy : EqOn x y (Icc 0 T)) {u v : ℝ → E₄}
    (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u)
    (huv : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    EqOn (costateSol b δ β γ ξ μStar T gradR x u)
      (costateSol b δ β γ ξ μStar T gradR y v) (Icc 0 T) := by
  have hpu := isBehavioralCostateSol_costateSol b δ β γ ξ μStar hT hgradR hx hu
  have hpv := isBehavioralCostateSol_costateSol b δ β γ ξ μStar hT hgradR
    (hx.congr fun _ ht ↦ (hxy ht).symm) (hu.congr_ae huv)
  obtain ⟨_, _, _, huniq⟩ := existsUnique_behavioralCostateSol
    (b := b) (δ := δ) (β := β) (γ := γ) (ξ := ξ) (μStar := μStar) hT hgradR hx hu
  refine fun t ht ↦ (huniq _ hpu ht).trans (huniq _ ⟨hT, hpv.2.1, hpv.2.2.1, ?_⟩ ht).symm
  filter_upwards [hpv.2.2.2, huv, ae_restrict_mem measurableSet_Icc] with s hderiv huvs hs
  rwa [hxy hs, huvs]

/-- Uniform box bound on `controlToState` trajectories in `ODE.boxCube (Fin 6) (-R) R`. -/
theorem controlToState_mem_boxCube {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) {x₀ : E₆} (hx₀ : x₀ ∈ ODE.nonnegOrthant _)
    {u : ℝ → E₄} (hu : IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u) :
    let R := max (totalPop x₀) (b / δ)
    IsBehavioralCaratheodorySol b δ β γ ξ μStar T x₀ u (controlToState b δ β γ ξ μStar T x₀ u) ∧
    ∀ s ∈ Icc 0 T, controlToState b δ β γ ξ μStar T x₀ u s ∈ ODE.boxCube (Fin 6) (-R) R := by
  intro R
  have hR0 : 0 ≤ R := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨hx_sol, hx_nn, _, hx_tot⟩ := isBehavioralCaratheodorySol_controlToState
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  exact ⟨hx_sol, fun s hs i ↦
    ⟨by linarith [hx_nn s hs i, hR0], (coord_le_totalPop (hx_nn s hs) i).trans (hx_tot s hs)⟩⟩

/-- **Uniform $L^\infty$ bound on the costate trajectory** across measurable admissible controls. -/
theorem exists_norm_costateSol_le {b δ β γ ξ μStar αMax ηMax μMax νMax T : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hβ : 0 < β) (hγ : 0 < γ) (hξ : ξ ∈ Icc 0 1)
    (hα0 : 0 ≤ αMax) (hα1 : αMax ≤ 1) (hη0 : 0 ≤ ηMax) (hμ0 : 0 ≤ μMax)
    (hμS : μMax ≤ μStar) (hν0 : 0 ≤ νMax) (hT : 0 ≤ T) {x₀ : E₆}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) {gradR : E₆ → E₆} (hgradR : Continuous gradR) :
    ∃ P_max : ℝ≥0, ∀ {u : ℝ → E₄}, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u →
      ∀ t ∈ Icc 0 T,
        ‖costateSol b δ β γ ξ μStar T gradR (controlToState b δ β γ ξ μStar T x₀ u) u t‖ ≤
          P_max := by
  let R : ℝ := max (totalPop x₀) (b / δ)
  have hR0 : 0 ≤ R := (totalPop_nonneg hx₀).trans (le_max_left _ _)
  obtain ⟨_, M_J, hM_J, _⟩ :=
    exists_lipschitz_bound_behavioralSIRStateFDeriv b δ β γ ξ μStar αMax ηMax μMax νMax R
  obtain ⟨M_g0, hM_g0⟩ := (isCompact_boxCube_nonneg hR0).bddAbove_image hgradR.norm.continuousOn
  let M_g : ℝ := max 0 M_g0
  have hMg : 0 ≤ M_g := le_max_left 0 M_g0
  refine ⟨⟨M_g * T * Real.exp ((M_J : ℝ) * T), by positivity⟩, fun {u} hu t ht ↦ ?_⟩
  obtain ⟨hx_sol, hx_box⟩ := controlToState_mem_boxCube
    hb hδ hβ hγ hξ hα0 hα1 hη0 hμ0 hμS hν0 hT hx₀ hu
  let x := controlToState b δ β γ ξ μStar T x₀ u
  let p := costateSol b δ β γ ξ μStar T gradR x u
  have hp_sol := isBehavioralCostateSol_costateSol b δ β γ ξ μStar hT hgradR hx_sol.continuousOn hu
  have hconst_MJ : IntegrableOn (fun _ : ℝ ↦ (M_J : ℝ)) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hp_cont_int : IntegrableOn (fun s ↦ (M_J : ℝ) * ‖p s‖) (Icc 0 T) :=
    (hp_sol.continuousOn.norm.const_mul (M_J : ℝ)).integrableOn_Icc
  have hle_gr : ∀ r ∈ Icc 0 T, ‖p r‖ ≤ M_g * T + ∫ s in r..T, (M_J : ℝ) * ‖p s‖ := by
    intro r hr
    rw [show p r = ∫ s in r..T, ((behavioralSIRStateFDeriv b δ β γ ξ μStar (x s) (u s)).adjoint
      (p s) + gradR (x s)) from hp_sol.eq_intervalIntegral hx_sol.continuousOn hu hgradR r hr]
    have hp_iv : IntervalIntegrable (fun s ↦ (M_J : ℝ) * ‖p s‖) volume r T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hp_cont_int.mono_set (Icc_subset_Icc_left hr.1))
    have hpt : ∀ᵐ s ∂volume, s ∈ Ioc r T →
        ‖(behavioralSIRStateFDeriv b δ β γ ξ μStar (x s) (u s)).adjoint (p s) + gradR (x s)‖ ≤
          (M_J : ℝ) * ‖p s‖ + M_g := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem] with s hus hsr
      have hsT : s ∈ Icc 0 T := ⟨hr.1.trans hsr.1.le, hsr.2⟩
      refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        ((hM_g0 ⟨x s, hx_box s hsT, rfl⟩).trans (le_max_right 0 M_g0)))
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM_J (x s) (hx_box s hsT) (u s) (hus hsT)) (norm_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hr.2 hpt
      (hp_iv.add intervalIntegrable_const)
    rw [intervalIntegral.integral_add hp_iv intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith [show (T - r) * M_g ≤ M_g * T by nlinarith [hr.1, hMg]]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
    hp_sol.continuousOn.norm hconst_MJ (Eventually.of_forall fun _ ↦ M_J.coe_nonneg) hle_gr t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [ht.1, M_J.coe_nonneg])) (mul_nonneg hMg hT))

end Papers.arxiv_2509_09075
