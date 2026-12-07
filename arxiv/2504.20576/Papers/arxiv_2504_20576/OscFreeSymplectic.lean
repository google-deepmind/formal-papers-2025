module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Dimensional Symplectomorphism Normal Form for Oscillators and Free Particles

This module formalizes the coordinate-free finite-dimensional canonical symplectic normal-form
theorem for systems of unit-frequency harmonic oscillators coupled to unit-mass free particles on
`OscFreePhase V_osc V_free` equipped with `TauCeti.stdSymplecticForm` under standard Lean axioms
(`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli).

## Main declarations

- `Papers.«arxiv-2504.20576».OscFreeConfig`, `Papers.«arxiv-2504.20576».OscFreePhase`,
  `Papers.«arxiv-2504.20576».oscFreeSymplectic`, `Papers.«arxiv-2504.20576».oscHam`,
  `Papers.«arxiv-2504.20576».freeHam`, `Papers.«arxiv-2504.20576».oscFreeH0`,
  `Papers.«arxiv-2504.20576».oscLinearFlow`, `Papers.«arxiv-2504.20576».freeLinearFlow`
- `Papers.«arxiv-2504.20576».oscAvg`, `Papers.«arxiv-2504.20576».oscDev`,
  `Papers.«arxiv-2504.20576».oscLieInv`, `Papers.«arxiv-2504.20576».oscFreeZ1`,
  `Papers.«arxiv-2504.20576».oscFreeG1`, `Papers.«arxiv-2504.20576».oscFreeF2`,
  `Papers.«arxiv-2504.20576».oscFreeZ2`, `Papers.«arxiv-2504.20576».oscFreeG2`
- `Papers.«arxiv-2504.20576».oscFreeCanonicalInv`, `Papers.«arxiv-2504.20576».oscFreeCanonicalFwd`,
  `Papers.«arxiv-2504.20576».oscFreeSymplectic_fderiv_oscFreeCanonicalInv`,
  `Papers.«arxiv-2504.20576».oscFree_normalForm_order_two_isBigO`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 1 (lines 244--250) and Subsection 3.3 (`\label{sec:harmOscFreeParti}`, lines 619--642):
  coupled unit-frequency harmonic oscillators and unit-mass free particles on unbounded cylinder
  phase space.
- Section 3 (`\label{thm:normalForm}`, `\eqref{eq:hamNormForm_mainRes}`, lines 430--449) and
  Section 4 (`\eqref{eq:KGW_canonicalTransf}`--`\eqref{eq:KGW_secondOrdHomol}`, lines 655--683):
  smooth canonical transformation `\mathcal{C}^{-1} = \Phi_{G_1}^\varepsilon \circ
  \Phi_{G_2}^{\varepsilon^2}`, exact preservation of the canonical symplectic form, first- and
  second-order homological equations, and `O(\varepsilon^3)` normal-form remainder under literal
  flow composition.

-/

public section
noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics Set
open scoped Topology InnerProductSpace NNReal

/-! ### Canonical Phase Space and Unperturbed Cylinder Dynamics -/

/-- Configuration space `WithLp 2 (V_osc × V_free)` of oscillator positions `u ∈ V_osc` and
free-particle positions `q ∈ V_free`, equipped with the orthogonal direct-sum `L²` inner product. -/
abbrev OscFreeConfig (V_osc V_free : Type*) := WithLp 2 (V_osc × V_free)

/-- Canonical cotangent phase space `(V_osc × V_free) × (V_osc × V_free)` of configurations
`(u, q)` and conjugate momenta `(p_u, p_q)`. -/
abbrev OscFreePhase (V_osc V_free : Type*) :=
  OscFreeConfig V_osc V_free × OscFreeConfig V_osc V_free

/-- Phase-space constructor assembling `(u, q, p_u, p_q)` into `OscFreePhase V_osc V_free`. -/
def mkOscFreePhase {V_osc V_free : Type*} (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    OscFreePhase V_osc V_free := (WithLp.toLp 2 (u, q), WithLp.toLp 2 (pu, pq))
theorem mkOscFreePhase_def {V_osc V_free : Type*}
    (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    mkOscFreePhase u q pu pq = (WithLp.toLp 2 (u, q), WithLp.toLp 2 (pu, pq)) := by rfl

section PhaseSpace
variable {V_osc V_free : Type*} [NormedAddCommGroup V_osc] [InnerProductSpace ℝ V_osc]
  [NormedAddCommGroup V_free] [InnerProductSpace ℝ V_free]
local notation "P" => OscFreePhase V_osc V_free

/-- Canonical symplectic form `ω₀` on `OscFreePhase V_osc V_free`. -/
def oscFreeSymplectic : TauCeti.SymplecticForm (P) := TauCeti.stdSymplecticForm
theorem oscFreeSymplectic_def :
    (oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)) = TauCeti.stdSymplecticForm := by rfl

/-- Continuous linear projection `((u, q), (p_u, p_q)) ↦ u` onto oscillator position. -/
def oscU : P →L[ℝ] V_osc := (WithLp.fstL 2 ℝ V_osc V_free).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Continuous linear projection `((u, q), (p_u, p_q)) ↦ q` onto free-particle position. -/
def freeQ : P →L[ℝ] V_free := (WithLp.sndL 2 ℝ V_osc V_free).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Continuous linear projection `((u, q), (p_u, p_q)) ↦ p_u` onto oscillator momentum. -/
def oscP : P →L[ℝ] V_osc := (WithLp.fstL 2 ℝ V_osc V_free).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Continuous linear projection `((u, q), (p_u, p_q)) ↦ p_q` onto free-particle momentum. -/
def freeP : P →L[ℝ] V_free := (WithLp.sndL 2 ℝ V_osc V_free).comp (ContinuousLinearMap.snd ℝ _ _)
theorem oscU_apply (x : P) : oscU x = (WithLp.ofLp x.1).1 := by rfl
theorem freeQ_apply (x : P) : freeQ x = (WithLp.ofLp x.1).2 := by rfl
theorem oscP_apply (x : P) : oscP x = (WithLp.ofLp x.2).1 := by rfl
theorem freeP_apply (x : P) : freeP x = (WithLp.ofLp x.2).2 := by rfl
@[simp] theorem oscU_mk (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    oscU (mkOscFreePhase u q pu pq) = u := by rfl
@[simp] theorem freeQ_mk (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    freeQ (mkOscFreePhase u q pu pq) = q := by rfl
@[simp] theorem oscP_mk (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    oscP (mkOscFreePhase u q pu pq) = pu := by rfl
@[simp] theorem freeP_mk (u : V_osc) (q : V_free) (pu : V_osc) (pq : V_free) :
    freeP (mkOscFreePhase u q pu pq) = pq := by rfl
@[ext] theorem oscFreePhase_ext {x y : P} (hu : oscU x = oscU y) (hq : freeQ x = freeQ y)
    (hpu : oscP x = oscP y) (hpq : freeP x = freeP y) : x = y :=
  Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hu hq)) (WithLp.ofLp_injective 2 (Prod.ext hpu hpq))
private def mkOscFreeCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (lu : W →L[ℝ] V_osc) (lq : W →L[ℝ] V_free) (lpu : W →L[ℝ] V_osc) (lpq : W →L[ℝ] V_free) :
    W →L[ℝ] P :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap).comp
    (lu.prod lq)).prod
  (((WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap).comp
    (lpu.prod lpq))

/-- Continuous linear map zeroing `p_q`: `((u, q), (p_u, p_q)) ↦ ((u, q), (p_u, 0))`. -/
def noFreePCLM : P →L[ℝ] P := mkOscFreeCLM oscU freeQ oscP 0

/-- Continuous linear map retaining only `p_q`: `((u, q), (p_u, p_q)) ↦ ((0, 0), (0, p_q))`. -/
def onlyFreePCLM : P →L[ℝ] P := mkOscFreeCLM 0 0 0 freeP

/-- Continuous linear inclusion `dq ↦ ((0, dq), (0, 0))` of free-particle position variations. -/
def inFreeQCLM : V_free →L[ℝ] P := mkOscFreeCLM 0 (ContinuousLinearMap.id ℝ V_free) 0 0
@[simp] theorem noFreePCLM_apply (x : P) :
    noFreePCLM x = mkOscFreePhase (oscU x) (freeQ x) (oscP x) 0 := by rfl
@[simp] theorem onlyFreePCLM_apply (x : P) :
    onlyFreePCLM x = mkOscFreePhase 0 0 0 (freeP x) := by rfl
@[simp] theorem inFreeQCLM_apply (q : V_free) :
    inFreeQCLM (V_osc := V_osc) q = mkOscFreePhase 0 q 0 0 := by rfl
@[simp] theorem oscFreeSymplectic_apply (x y : P) :
    oscFreeSymplectic x y = (⟪oscU x, oscP y⟫_ℝ - ⟪oscP x, oscU y⟫_ℝ) +
      (⟪freeQ x, freeP y⟫_ℝ - ⟪freeP x, freeQ y⟫_ℝ) := by
  simp only [oscFreeSymplectic, TauCeti.stdSymplecticForm_apply, WithLp.prod_inner_apply,
    oscU_apply, freeQ_apply, oscP_apply, freeP_apply]; ring

/-- Unit-frequency harmonic-oscillator Hamiltonian `h(u, q, p_u, p_q) = (‖u‖² + ‖p_u‖²) / 2`. -/
def oscHam (x : P) : ℝ := (‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.2).1‖ ^ 2) / 2
theorem oscHam_def (x : P) : oscHam x = (‖oscU x‖ ^ 2 + ‖oscP x‖ ^ 2) / 2 := by rfl

/-- Unit-mass free-particle kinetic Hamiltonian `k(u, q, p_u, p_q) = ‖p_q‖² / 2`. -/
def freeHam (x : P) : ℝ := ‖(WithLp.ofLp x.2).2‖ ^ 2 / 2
theorem freeHam_def (x : P) : freeHam x = ‖freeP x‖ ^ 2 / 2 := by rfl

/-- Decoupled unperturbed oscillator-plus-free-particle Hamiltonian `H_0 = h + k`. -/
def oscFreeH0 (x : P) : ℝ := oscHam x + freeHam x
omit [InnerProductSpace ℝ V_osc] [InnerProductSpace ℝ V_free] in
theorem oscFreeH0_def : (oscFreeH0 (V_osc := V_osc) (V_free := V_free)) = oscHam + freeHam := by
  rfl
omit [InnerProductSpace ℝ V_osc] [InnerProductSpace ℝ V_free] in
@[simp] theorem oscFreeH0_apply (x : P) : oscFreeH0 x = oscHam x + freeHam x := by rfl
theorem contDiff_oscHam : ContDiff ℝ (⊤ : ℕ∞) (oscHam (V_osc := V_osc) (V_free := V_free)) := by
  let uL := oscU (V_osc := V_osc) (V_free := V_free)
  let puL := oscP (V_osc := V_osc) (V_free := V_free)
  rw [show (oscHam (V_osc := V_osc) (V_free := V_free)) =
      fun x ↦ (⟪uL x, uL x⟫_ℝ + ⟪puL x, puL x⟫_ℝ) / 2 from
    funext fun _ ↦ by simp only [oscHam_def, uL, puL, real_inner_self_eq_norm_sq]]
  exact (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V_osc)).contDiff.comp
      (uL.contDiff.prodMk uL.contDiff)).add
    ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V_osc)).contDiff.comp
      (puL.contDiff.prodMk puL.contDiff))).div_const 2
theorem contDiff_freeHam : ContDiff ℝ (⊤ : ℕ∞) (freeHam (V_osc := V_osc) (V_free := V_free)) := by
  let pqL := freeP (V_osc := V_osc) (V_free := V_free)
  rw [show (freeHam (V_osc := V_osc) (V_free := V_free)) = fun x ↦ ⟪pqL x, pqL x⟫_ℝ / 2 from
    funext fun _ ↦ by simp only [freeHam_def, pqL, real_inner_self_eq_norm_sq]]
  exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := V_free)).contDiff.comp
    (pqL.contDiff.prodMk pqL.contDiff)).div_const 2
theorem contDiff_oscFreeH0 : ContDiff ℝ (⊤ : ℕ∞) (oscFreeH0 (V_osc := V_osc) (V_free := V_free)) :=
  contDiff_oscHam.add contDiff_freeHam
theorem hasFDerivAt_oscHam (x : P) :
    HasFDerivAt oscHam ((innerSL ℝ (oscU x)).comp oscU + (innerSL ℝ (oscP x)).comp oscP) x :=
  ((((oscU.hasFDerivAt (x := x)).norm_sq.add (oscP.hasFDerivAt (x := x)).norm_sq).const_mul
    (2 : ℝ)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [oscHam_def, div_eq_inv_mul])).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply,
        smul_eq_mul]; ring)
theorem hasFDerivAt_freeHam (x : P) : HasFDerivAt freeHam ((innerSL ℝ (freeP x)).comp freeP) x :=
  ((((freeP.hasFDerivAt (x := x)).norm_sq).const_mul (2 : ℝ)⁻¹).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [freeHam_def, div_eq_inv_mul])).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
      ring)

/-- Explicit `2π`-periodic linear harmonic-oscillator flow
`((u, q), (p_u, p_q)) ↦ ((cos s • u + sin s • p_u, q), (-sin s • u + cos s • p_u, p_q))`. -/
def oscLinearFlow (s : ℝ) : P →L[ℝ] P :=
  mkOscFreeCLM (Real.cos s • oscU + Real.sin s • oscP) freeQ
    ((-Real.sin s) • oscU + Real.cos s • oscP) freeP
theorem oscLinearFlow_apply (s : ℝ) (x : P) :
    oscLinearFlow s x = mkOscFreePhase (Real.cos s • oscU x + Real.sin s • oscP x) (freeQ x)
      ((-Real.sin s) • oscU x + Real.cos s • oscP x) (freeP x) := by rfl

/-- Explicit linear free-particle drift flow
`((u, q), (p_u, p_q)) ↦ ((u, q + s • p_q), (p_u, p_q))`. -/
def freeLinearFlow (s : ℝ) : P →L[ℝ] P := mkOscFreeCLM oscU (freeQ + s • freeP) oscP freeP
theorem freeLinearFlow_apply (s : ℝ) (x : P) :
    freeLinearFlow s x = mkOscFreePhase (oscU x) (freeQ x + s • freeP x) (oscP x) (freeP x) := by
  rfl
@[simp] theorem oscU_oscLinearFlow (s : ℝ) (x : P) :
    oscU (oscLinearFlow s x) = Real.cos s • oscU x + Real.sin s • oscP x := by rfl
@[simp] theorem freeQ_oscLinearFlow (s : ℝ) (x : P) :
    freeQ (oscLinearFlow s x) = freeQ x := by rfl
@[simp] theorem oscP_oscLinearFlow (s : ℝ) (x : P) :
    oscP (oscLinearFlow s x) = (-Real.sin s) • oscU x + Real.cos s • oscP x := by rfl
@[simp] theorem freeP_oscLinearFlow (s : ℝ) (x : P) :
    freeP (oscLinearFlow s x) = freeP x := by rfl
@[simp] theorem oscU_freeLinearFlow (s : ℝ) (x : P) : oscU (freeLinearFlow s x) = oscU x := by rfl
@[simp] theorem freeQ_freeLinearFlow (s : ℝ) (x : P) :
    freeQ (freeLinearFlow s x) = freeQ x + s • freeP x := by rfl
@[simp] theorem oscP_freeLinearFlow (s : ℝ) (x : P) : oscP (freeLinearFlow s x) = oscP x := by rfl
@[simp] theorem freeP_freeLinearFlow (s : ℝ) (x : P) :
    freeP (freeLinearFlow s x) = freeP x := by rfl
@[simp] theorem oscLinearFlow_zero :
    oscLinearFlow (V_osc := V_osc) (V_free := V_free) 0 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext (by simp) (by simp) (by simp) (by simp)
theorem oscLinearFlow_add (s t : ℝ) : oscLinearFlow (V_osc := V_osc) (V_free := V_free) (s + t) =
      (oscLinearFlow s).comp (oscLinearFlow t) := by
  refine ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext ?_ (by simp) ?_ (by simp) <;>
    · simp only [ContinuousLinearMap.comp_apply, oscU_oscLinearFlow, oscP_oscLinearFlow,
        Real.cos_add, Real.sin_add]; module
@[simp] theorem oscLinearFlow_comp_apply (s t : ℝ) (x : P) :
    oscLinearFlow s (oscLinearFlow t x) = oscLinearFlow (s + t) x := by
  rw [oscLinearFlow_add, ContinuousLinearMap.comp_apply]

/-- Exact `2π`-periodicity of `oscLinearFlow`. -/
theorem oscLinearFlow_periodic :
    Function.Periodic (oscLinearFlow (V_osc := V_osc) (V_free := V_free)) (2 * Real.pi) := fun _ ↦
  ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext
    (by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]) (by simp)
    (by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]) (by simp)
@[simp] theorem oscLinearFlow_two_pi :
    oscLinearFlow (V_osc := V_osc) (V_free := V_free) (2 * Real.pi) = ContinuousLinearMap.id ℝ _ :=
  by simpa using oscLinearFlow_periodic (V_osc := V_osc) (V_free := V_free) 0
@[simp] theorem freeLinearFlow_zero :
    freeLinearFlow (V_osc := V_osc) (V_free := V_free) 0 = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext (by simp) (by simp) (by simp) (by simp)
theorem freeLinearFlow_add (s t : ℝ) :
    freeLinearFlow (V_osc := V_osc) (V_free := V_free) (s + t) =
      (freeLinearFlow s).comp (freeLinearFlow t) :=
  ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext (by simp) (by simp [add_smul]; abel)
    (by simp) (by simp)
@[simp] theorem freeLinearFlow_comp_apply (s t : ℝ) (x : P) :
    freeLinearFlow s (freeLinearFlow t x) = freeLinearFlow (s + t) x := by
  rw [freeLinearFlow_add, ContinuousLinearMap.comp_apply]

/-- Commutation `Φ_h^s ∘ Φ_k^t = Φ_k^t ∘ Φ_h^s` of the oscillator and free-particle flows. -/
theorem oscLinearFlow_comm_freeLinearFlow (s t : ℝ) :
    (oscLinearFlow (V_osc := V_osc) (V_free := V_free) s).comp (freeLinearFlow t) =
      (freeLinearFlow t).comp (oscLinearFlow s) :=
  ContinuousLinearMap.ext fun _ ↦ oscFreePhase_ext (by simp) (by simp) (by simp) (by simp)
theorem oscLinearFlow_freeLinearFlow_apply (s t : ℝ) (x : P) :
    oscLinearFlow s (freeLinearFlow t x) = freeLinearFlow t (oscLinearFlow s x) :=
  congrArg (· x) (oscLinearFlow_comm_freeLinearFlow s t)
theorem contDiff_oscLinearFlow_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : P × ℝ ↦ oscLinearFlow p.2 p.1) := by
  let toCfg := (WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap
  change ContDiff ℝ (⊤ : ℕ∞) fun p : P × ℝ ↦
    (toCfg (Real.cos p.2 • oscU p.1 + Real.sin p.2 • oscP p.1, freeQ p.1),
      toCfg ((-Real.sin p.2) • oscU p.1 + Real.cos p.2 • oscP p.1, freeP p.1))
  fun_prop
theorem continuous_oscLinearFlow_orbit (x : P) :
    Continuous (fun s : ℝ ↦ oscLinearFlow s x) := by
  let toCfg := (WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap
  change Continuous fun s : ℝ ↦ (toCfg (Real.cos s • oscU x + Real.sin s • oscP x, freeQ x),
      toCfg ((-Real.sin s) • oscU x + Real.cos s • oscP x, freeP x))
  fun_prop
theorem hasDerivAt_oscLinearFlow (x : P) (s : ℝ) : HasDerivAt (fun τ ↦ oscLinearFlow τ x)
      (mkOscFreePhase (oscP (oscLinearFlow s x)) 0 (-oscU (oscLinearFlow s x)) 0) s := by
  let toCfg := (WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap
  have h1 := ((Real.hasDerivAt_cos s).smul_const (oscU x)).add
    ((Real.hasDerivAt_sin s).smul_const (oscP x))
  have h3 : HasDerivAt (fun τ ↦ (-Real.sin τ) • oscU x + Real.cos τ • oscP x)
      (-(Real.cos s • oscU x + Real.sin s • oscP x)) s :=
    ((((Real.hasDerivAt_sin s).neg).smul_const (oscU x)).add
      ((Real.hasDerivAt_cos s).smul_const (oscP x))).congr_deriv (by simp [neg_smul, add_comm])
  exact ((toCfg.hasFDerivAt.comp_hasDerivAt s (h1.prodMk (hasDerivAt_const s _))).prodMk
    (toCfg.hasFDerivAt.comp_hasDerivAt s (h3.prodMk (hasDerivAt_const s _)))).congr_deriv rfl
theorem hasDerivAt_freeLinearFlow (x : P) (s : ℝ) :
    HasDerivAt (fun τ ↦ freeLinearFlow τ x) (mkOscFreePhase 0 (freeP x) 0 0) s := by
  let toCfg := (WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap
  have h2 : HasDerivAt (fun τ : ℝ ↦ freeQ x + τ • freeP x) (freeP x) s := by
    simpa using ((hasDerivAt_id s).smul_const (freeP x)).const_add (freeQ x)
  exact ((toCfg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s _).prodMk h2)).prodMk
    (toCfg.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s _).prodMk (hasDerivAt_const s _)))).congr_deriv rfl

/-! ### Smooth Periodic Averaging and Homological Inversion along `oscLinearFlow` -/

/-- Periodic time average `⟨F⟩(x) = (2π)⁻¹ ∫_0^{2π} F(Φ_h^s x) ds` along the oscillator flow. -/
def oscAvg (F : P → ℝ) (x : P) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), F (oscLinearFlow s x)
theorem oscAvg_def (F : P → ℝ) (x : P) :
    oscAvg F x = (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), F (oscLinearFlow s x) := by rfl

/-- Mean-zero oscillatory deviation `F - ⟨F⟩` from the oscillator flow average. -/
def oscDev (F : P → ℝ) (x : P) : ℝ := F x - oscAvg F x
theorem oscDev_def (F : P → ℝ) (x : P) : oscDev F x = F x - oscAvg F x := by rfl

/-- Time-weighted periodic integral operator `(L_h⁻¹ F)(x) = (2π)⁻¹ ∫_0^{2π} s F(Φ_h^s x) ds`. -/
def oscLieInv (F : P → ℝ) (x : P) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), s * F (oscLinearFlow s x)
theorem oscLieInv_def (F : P → ℝ) (x : P) :
    oscLieInv F x = (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), s * F (oscLinearFlow s x) :=
  by rfl
private theorem contDiff_intervalIntegral_two_pi {g : P → ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : P ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), g x s) := by
  rw [show (fun x : P ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), g x s) =
      fun x ↦ ∫ s in Ioc (0 : ℝ) (2 * Real.pi), g x s from
    funext fun _ ↦ intervalIntegral.integral_of_le (by positivity)]
  exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hg
theorem contDiff_oscAvg {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (oscAvg F) :=
  contDiff_const.mul (contDiff_intervalIntegral_two_pi (hF.comp contDiff_oscLinearFlow_uncurry))
theorem contDiff_oscDev {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (oscDev F) := hF.sub (contDiff_oscAvg hF)
theorem contDiff_oscLieInv {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (oscLieInv F) :=
  contDiff_const.mul (contDiff_intervalIntegral_two_pi
    (contDiff_snd.mul (hF.comp contDiff_oscLinearFlow_uncurry)))
@[simp] theorem oscAvg_oscLinearFlow (F : P → ℝ) (t : ℝ)
    (x : P) : oscAvg F (oscLinearFlow t x) = oscAvg F x := by
  let φ : ℝ → ℝ := fun s ↦ F (oscLinearFlow s x)
  have hper : Function.Periodic φ (2 * Real.pi) := fun s ↦ by
    dsimp [φ]; rw [congrArg (fun L ↦ F (L x)) (oscLinearFlow_periodic s)]
  simp only [oscAvg_def, oscLinearFlow_comp_apply]; congr 1
  rw [show (fun s ↦ F (oscLinearFlow (s + t) x)) = fun s ↦ φ (s + t) from rfl,
    intervalIntegral.integral_comp_add_right φ t, zero_add, add_comm (2 * Real.pi) t]
  simpa [zero_add] using hper.intervalIntegral_add_eq t 0
@[simp] theorem oscAvg_const (c : ℝ) (x : P) : oscAvg (fun _ ↦ c) x = c := by
  simp only [oscAvg_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
@[simp] theorem oscAvg_oscAvg (F : P → ℝ) (x : P) : oscAvg (oscAvg F) x = oscAvg F x := by
  rw [oscAvg_def, show (fun s : ℝ ↦ oscAvg F (oscLinearFlow s x)) = fun _ ↦ oscAvg F x from
    funext fun s ↦ oscAvg_oscLinearFlow F s x]
  exact oscAvg_const (oscAvg F x) x
@[simp] theorem oscAvg_oscDev {F : P → ℝ} (hF : Continuous F)
    (x : P) : oscAvg (oscDev F) x = 0 := by
  have hcont : Continuous (fun s ↦ F (oscLinearFlow s x)) :=
    hF.comp (continuous_oscLinearFlow_orbit x)
  rw [oscAvg_def, show (fun s : ℝ ↦ oscDev F (oscLinearFlow s x)) =
      fun s ↦ F (oscLinearFlow s x) - oscAvg F x from funext fun _ ↦ by simp [oscDev_def],
    intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, oscAvg_def]
  field_simp [Real.pi_ne_zero]; ring
@[simp] theorem oscDev_oscAvg (F : P → ℝ) (x : P) :
    oscDev (oscAvg F) x = 0 := by simp [oscDev_def]
theorem oscAvg_oscLieInv {F : P → ℝ} (hF : Continuous F)
    (x : P) : oscAvg (oscLieInv F) x = Real.pi * oscAvg F x := by
  let φ : ℝ → ℝ := fun u ↦ F (oscLinearFlow u x)
  have hφ : Continuous φ := hF.comp (continuous_oscLinearFlow_orbit x)
  have hper : Function.Periodic φ (2 * Real.pi) := fun u ↦ by
    dsimp [φ]; rw [congrArg (fun L ↦ F (L x)) (oscLinearFlow_periodic u)]
  let G : ℝ → ℝ → ℝ := fun t s ↦ s * φ (s + t)
  have hintG : IntegrableOn (Function.uncurry G)
      (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (2 * Real.pi)) volume :=
    ((continuous_snd.mul (hφ.comp (continuous_snd.add continuous_fst))).continuousOn
      |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hinner : ∀ s : ℝ, (∫ t in (0 : ℝ)..(2 * Real.pi), G t s) =
      s * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u := fun s ↦ by
    dsimp [G]; rw [intervalIntegral.integral_const_mul,
      show (fun t ↦ φ (s + t)) = fun t ↦ φ (t + s) from funext fun _ ↦ by rw [add_comm],
      intervalIntegral.integral_comp_add_right φ s, zero_add, add_comm (2 * Real.pi) s]
    congr 1; simpa [zero_add] using hper.intervalIntegral_add_eq s 0
  simp only [oscAvg_def, oscLieInv_def, oscLinearFlow_comp_apply,
    intervalIntegral.integral_const_mul]
  change (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi), G t s) = _
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hintG,
    intervalIntegral.integral_congr fun s _ ↦ hinner s,
    intervalIntegral.integral_mul_const, integral_id]
  dsimp [φ]; field_simp [Real.pi_ne_zero]; ring
@[simp] theorem oscAvg_oscLieInv_oscDev {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    oscAvg (oscLieInv (oscDev F)) x = 0 := by
  rw [oscAvg_oscLieInv (contDiff_oscDev hF).continuous, oscAvg_oscDev hF.continuous, mul_zero]
private theorem oscDev_eq_zero_of_onlyFreeP {K : P → ℝ}
    (honly : ∀ x, K x = K (onlyFreePCLM x)) (x : P) : oscDev K x = 0 := by
  have hconst : (fun s : ℝ ↦ K (oscLinearFlow s x)) = fun _ ↦ K x := funext fun s ↦ by
    rw [honly (oscLinearFlow s x), honly x]
    exact congrArg K (oscFreePhase_ext (by simp) (by simp) (by simp) (by simp))
  rw [oscDev_def, oscAvg_def, hconst, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]; field_simp [Real.pi_ne_zero]; ring
private theorem contDiff_free_osc_orbit (x : P) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ freeLinearFlow p.1 (oscLinearFlow p.2 x)) := by
  let toCfg := (WithLp.prodContinuousLinearEquiv 2 ℝ V_osc V_free).symm.toContinuousLinearMap
  change ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ ↦
    (toCfg (Real.cos p.2 • oscU x + Real.sin p.2 • oscP x, freeQ x + p.1 • freeP x),
      toCfg ((-Real.sin p.2) • oscU x + Real.cos p.2 • oscP x, freeP x))
  fun_prop

end PhaseSpace

section FiniteDimPhaseSpace
variable {V_osc V_free : Type*}
  [NormedAddCommGroup V_osc] [InnerProductSpace ℝ V_osc] [FiniteDimensional ℝ V_osc]
  [NormedAddCommGroup V_free] [InnerProductSpace ℝ V_free] [FiniteDimensional ℝ V_free]
local notation "P" => OscFreePhase V_osc V_free
local notation "pb" => oscFreeSymplectic.poissonBracket
/-- Local finite-dimensionality of `OscFreeConfig V_osc V_free`. -/
local instance instFiniteDimensionalOscFreeConfig :
    FiniteDimensional ℝ (OscFreeConfig V_osc V_free) :=
  (WithLp.linearEquiv 2 ℝ (V_osc × V_free)).symm.finiteDimensional

/-- Explicit Hamiltonian vector field `X_h((u, q), (p_u, p_q)) = ((p_u, 0), (-u, 0))`. -/
@[simp] theorem hamiltonianVectorField_oscHam (x : P) :
    oscFreeSymplectic.hamiltonianVectorField oscHam x = mkOscFreePhase (oscP x) 0 (-oscU x) 0 := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, (hasFDerivAt_oscHam x).fderiv]
  intro v; simp [oscFreeSymplectic_apply]; ring

/-- Explicit Hamiltonian vector field `X_k((u, q), (p_u, p_q)) = ((0, p_q), (0, 0))`. -/
@[simp] theorem hamiltonianVectorField_freeHam (x : P) :
    oscFreeSymplectic.hamiltonianVectorField freeHam x = mkOscFreePhase 0 (freeP x) 0 0 := by
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, (hasFDerivAt_freeHam x).fderiv]
  intro v; simp [oscFreeSymplectic_apply]
@[simp] theorem hamiltonianVectorField_oscFreeH0 (x : P) :
    oscFreeSymplectic.hamiltonianVectorField oscFreeH0 x =
      mkOscFreePhase (oscP x) (freeP x) (-oscU x) 0 := by
  have h := oscFreeSymplectic.hamiltonianVectorField_const_mul_add_const_mul
    (contDiff_oscHam.differentiable (by simp) x) (contDiff_freeHam.differentiable (by simp) x) 1 1
  rw [show (fun y : P ↦ 1 * oscHam y + 1 * freeHam y) = oscFreeH0 from
    funext fun y ↦ by simp [oscFreeH0_apply]] at h
  rw [h, one_smul, one_smul, hamiltonianVectorField_oscHam, hamiltonianVectorField_freeHam]
  ext <;> simp

/-- Exact Poisson decoupling `{h, k}_ω = 0` of the oscillator and free-particle Hamiltonians. -/
@[simp] theorem poissonBracket_oscHam_freeHam (x : P) : pb oscHam freeHam x = 0 := by
  simp [TauCeti.SymplecticForm.poissonBracket_def]
@[simp] theorem poissonBracket_oscFreeH0_oscHam (x : P) : pb oscFreeH0 oscHam x = 0 := by
  simp only [TauCeti.SymplecticForm.poissonBracket_def, hamiltonianVectorField_oscFreeH0,
    hamiltonianVectorField_oscHam, oscFreeSymplectic_apply, oscU_mk, freeQ_mk, oscP_mk, freeP_mk,
    inner_zero_right, inner_neg_left, inner_neg_right, sub_zero, add_zero]
  rw [real_inner_comm (oscP x) (oscU x)]; ring
theorem poissonBracket_oscFreeH0_right (G : P → ℝ) (x : P) : pb G oscFreeH0 x = pb G oscHam x +
        pb G freeHam x := by
  have hX : oscFreeSymplectic.hamiltonianVectorField oscFreeH0 x =
      oscFreeSymplectic.hamiltonianVectorField oscHam x +
        oscFreeSymplectic.hamiltonianVectorField freeHam x := by ext <;> simp
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hX, map_add,
    ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
theorem hasDerivAt_comp_oscLinearFlow {F : P → ℝ} {s : ℝ}
    {x : P} (hF : DifferentiableAt ℝ F (oscLinearFlow s x)) :
    HasDerivAt (fun τ ↦ F (oscLinearFlow τ x)) (pb F oscHam (oscLinearFlow s x)) s := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_oscHam]
  exact hF.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_oscLinearFlow x s)
theorem hasDerivAt_comp_freeLinearFlow {F : P → ℝ} {s : ℝ}
    {x : P} (hF : DifferentiableAt ℝ F (freeLinearFlow s x)) :
    HasDerivAt (fun τ ↦ F (freeLinearFlow τ x)) (pb F freeHam (freeLinearFlow s x)) s := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_freeHam]
  exact hF.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_freeLinearFlow x s)

/-- Every smooth flow-averaged observable `oscAvg F` Poisson-commutes with `oscHam`. -/
@[simp] theorem poissonBracket_oscAvg_oscHam {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (oscAvg F) oscHam x = 0 := by
  have hd1 := hasDerivAt_comp_oscLinearFlow (s := 0) (x := x)
    (by simpa using (contDiff_oscAvg hF).differentiable (by simp) x)
  simp only [oscLinearFlow_zero, ContinuousLinearMap.id_apply] at hd1
  exact hd1.unique (by simpa [oscAvg_oscLinearFlow] using hasDerivAt_const (0 : ℝ) (oscAvg F x))

/-- Exact homological inversion formula `{oscLieInv F, oscHam}_ω = oscDev F`. -/
theorem poissonBracket_oscLieInv_oscHam {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (oscLieInv F) oscHam x = oscDev F x := by
  let φ : ℝ → ℝ := fun u ↦ F (oscLinearFlow u x)
  have hφ : Continuous φ := hF.continuous.comp (continuous_oscLinearFlow_orbit x)
  have hper : Function.Periodic φ (2 * Real.pi) := fun u ↦ by
    dsimp [φ]; rw [congrArg (fun L ↦ F (L x)) (oscLinearFlow_periodic u)]
  let ψ : ℝ → ℝ := fun u ↦ u * φ u
  have hψ : Continuous ψ := continuous_id.mul hφ
  have heval : ∀ t : ℝ, oscLieInv F (oscLinearFlow t x) =
      (2 * Real.pi)⁻¹ * (((∫ u in (0 : ℝ)..(2 * Real.pi + t), ψ u) -
        (∫ u in (0 : ℝ)..t, ψ u)) - t * ∫ u in (0 : ℝ)..(2 * Real.pi), φ u) := fun t ↦ by
    simp only [oscLieInv_def, oscLinearFlow_comp_apply]; congr 1
    have hper_t : (∫ s in (0 : ℝ)..(2 * Real.pi), φ (s + t)) =
        ∫ u in (0 : ℝ)..(2 * Real.pi), φ u := by
      rw [intervalIntegral.integral_comp_add_right φ t, zero_add, add_comm (2 * Real.pi) t]
      simpa [zero_add] using hper.intervalIntegral_add_eq t 0
    have hadj : (∫ s in (0 : ℝ)..(2 * Real.pi), ψ (s + t)) =
        (∫ u in (0 : ℝ)..(2 * Real.pi + t), ψ u) - ∫ u in (0 : ℝ)..t, ψ u := by
      rw [intervalIntegral.integral_comp_add_right ψ t, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hψ.intervalIntegrable 0 t) (hψ.intervalIntegrable t (2 * Real.pi + t))]; ring
    rw [show (fun s : ℝ ↦ s * F (oscLinearFlow (s + t) x)) =
          fun s ↦ ψ (s + t) - t * φ (s + t) from funext fun s ↦ by dsimp [ψ, φ]; ring,
      intervalIntegral.integral_sub (f := fun s ↦ ψ (s + t)) (g := fun s ↦ t * φ (s + t))
        ((hψ.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
        ((continuous_const.mul (hφ.comp (continuous_id.add continuous_const))).intervalIntegrable
          _ _),
      intervalIntegral.integral_const_mul, hadj, hper_t]
  have hd_lhs := hasDerivAt_comp_oscLinearFlow (s := 0) (x := x)
    (by simpa using (contDiff_oscLieInv hF).differentiable (by simp) x)
  simp only [oscLinearFlow_zero, ContinuousLinearMap.id_apply] at hd_lhs
  have hd1 : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..(2 * Real.pi + t), ψ u) (ψ (2 * Real.pi)) 0 :=
    (((hψ.integral_hasStrictDerivAt 0 (2 * Real.pi + 0)).hasDerivAt.comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add (2 * Real.pi))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hd_rhs := (((hd1.sub (hψ.integral_hasStrictDerivAt 0 0).hasDerivAt).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const _)).const_mul (2 * Real.pi)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall heval)
  rw [hd_lhs.unique hd_rhs]
  have hφ2pi : φ (2 * Real.pi) = F x := by simp [φ]
  simp only [ψ, hφ2pi, zero_mul, sub_zero, one_mul, oscDev_def, oscAvg_def, φ]
  field_simp [Real.pi_ne_zero]
private theorem hasDerivAt_intervalIntegral_two_pi {g g' : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g))
    (hderiv : ∀ t s, HasDerivAt (fun τ ↦ g τ s) (g' t s) t) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), g t s)
      (∫ s in (0 : ℝ)..(2 * Real.pi), g' 0 s) 0 := by
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have heq : ∀ t : ℝ, (∫ s in (0 : ℝ)..(2 * Real.pi), g t s) = ∫ s, g t s ∂μI := fun _ ↦
    intervalIntegral.integral_of_le (by positivity)
  have hcg' : Continuous (fun p : ℝ × ℝ ↦ g' p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ g' p.1 p.2) = fun p ↦ fderiv ℝ (Function.uncurry g) p (1, 0) from
      funext fun p ↦ (hderiv p.1 p.2).unique
        ((hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl)]
    exact (((hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
      one_ne_zero).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))
    |>.exists_bound_of_continuousOn hcg'.continuousOn
  have hg0_int : Integrable (g 0) μI := IntegrableOn.integrable
    (((hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
    (F := g) (F' := g') (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ ↦ M)
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun _ ↦ (hg.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hg0_int (hcg'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs t ht ↦
      hM (t, s) ⟨ht, Ioc_subset_Icc_self hs⟩)
    (integrable_const M) (Eventually.of_forall fun s t _ ↦ hderiv t s)).2
  simp_rw [← heq] at hd
  exact hd.congr_deriv (intervalIntegral.integral_of_le (by positivity)).symm
private theorem poissonBracket_oscWeightedInt_freeHam
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w) {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (fun y ↦ (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w s * F (oscLinearFlow s y))
        freeHam x =
      (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
        w s * pb F freeHam (oscLinearFlow s x) := by
  let op (G : P → ℝ) (y : P) : ℝ :=
    (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), w s * G (oscLinearFlow s y)
  have hopF : ContDiff ℝ (⊤ : ℕ∞) (op F) := contDiff_const.mul (contDiff_intervalIntegral_two_pi
      ((hw.comp contDiff_snd).mul (hF.comp contDiff_oscLinearFlow_uncurry)))
  have hd_lhs := hasDerivAt_comp_freeLinearFlow (s := 0) (x := x)
    (by simpa using hopF.differentiable (by simp) x)
  simp only [freeLinearFlow_zero, ContinuousLinearMap.id_apply] at hd_lhs
  let g : ℝ → ℝ → ℝ := fun t s ↦ w s * F (freeLinearFlow t (oscLinearFlow s x))
  let g' : ℝ → ℝ → ℝ := fun t s ↦ w s * pb F freeHam (freeLinearFlow t (oscLinearFlow s x))
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) :=
    (hw.comp contDiff_snd).mul (hF.comp (contDiff_free_osc_orbit x))
  have hd_int := (hasDerivAt_intervalIntegral_two_pi hg fun t s ↦
    (hasDerivAt_comp_freeLinearFlow (hF.differentiable (by simp) _)).const_mul (w s)).const_mul
    (2 * Real.pi)⁻¹
  rw [← show (fun t ↦ op F (freeLinearFlow t x)) =
      fun t ↦ (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), g t s from
    funext fun t ↦ by simp [op, g, oscLinearFlow_freeLinearFlow_apply]] at hd_int
  simpa [op, g'] using hd_lhs.unique hd_int
theorem contDiff_oscFreePoissonBracket {F G : P → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (pb F G) := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  rw [show pb F G = fun x ↦ ω.toBilinForm.toContinuousBilinearMap (ω.hamiltonianVectorField F x)
        (ω.hamiltonianVectorField G x) from
    funext fun _ ↦ by rw [TauCeti.SymplecticForm.poissonBracket_def]; rfl]
  exact (ω.toBilinForm.toContinuousBilinearMap.contDiff.comp
    (ω.contDiff_hamiltonianVectorField (n := (⊤ : ℕ∞)) (by simpa using hF))).clm_apply
    (ω.contDiff_hamiltonianVectorField (n := (⊤ : ℕ∞)) (by simpa using hG))
theorem poissonBracket_oscAvg_freeHam {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (oscAvg F) freeHam x = oscAvg (pb F freeHam) x := by
  have h := poissonBracket_oscWeightedInt_freeHam (fun _ ↦ 1) contDiff_const hF x
  rw [show (fun y ↦ (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), 1 * F (oscLinearFlow s y)) =
    oscAvg F from funext fun _ ↦ by simp [oscAvg_def]] at h
  simpa [oscAvg_def] using h
theorem poissonBracket_oscDev_freeHam {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (oscDev F) freeHam x = oscDev (pb F freeHam) x := by
  change pb (F - oscAvg F) freeHam x = _
  rw [oscFreeSymplectic.poissonBracket_sub_left freeHam
    (hF.differentiable (by simp) x) ((contDiff_oscAvg hF).differentiable (by simp) x),
    poissonBracket_oscAvg_freeHam hF x, oscDev_def]
theorem poissonBracket_oscLieInv_freeHam {F : P → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : P) :
    pb (oscLieInv F) freeHam x = oscLieInv (pb F freeHam) x :=
  poissonBracket_oscWeightedInt_freeHam id contDiff_id hF x

/-! ### Homological Equations and Smooth Compact-Cutoff Symplectomorphism Normal Form -/
private theorem pb_add_left {F₁ F₂ : P → ℝ} (G : P → ℝ) {x : P}
    (h₁ : DifferentiableAt ℝ F₁ x) (h₂ : DifferentiableAt ℝ F₂ x) :
    pb (fun y ↦ F₁ y + F₂ y) G x = pb F₁ G x + pb F₂ G x := by
  have h := oscFreeSymplectic.poissonBracket_sub_left G h₁ h₂.neg
  rw [show F₁ - -F₂ = fun y ↦ F₁ y + F₂ y from funext fun y ↦ sub_neg_eq_add (F₁ y) (F₂ y)] at h
  simpa [sub_neg_eq_add] using h
private theorem poissonBracket_nested_eq_hessian {A B C : P → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (x : P) :
    pb (pb A B) C x = fderiv ℝ (fderiv ℝ A) x (oscFreeSymplectic.hamiltonianVectorField C x)
        (oscFreeSymplectic.hamiltonianVectorField B x) -
      fderiv ℝ (fderiv ℝ B) x (oscFreeSymplectic.hamiltonianVectorField C x)
        (oscFreeSymplectic.hamiltonianVectorField A x) := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  let Bω := ω.toBilinForm.toContinuousBilinearMap
  have hXA := (ω.contDiff_hamiltonianVectorField (n := (⊤ : ℕ∞))
    (by simpa using hA)).differentiable (by simp) x
  have hXB := (ω.contDiff_hamiltonianVectorField (n := (⊤ : ℕ∞))
    (by simpa using hB)).differentiable (by simp) x
  have hdA := (hA.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  have hdB := (hB.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x
  change (ω.poissonBracket (ω.poissonBracket A B) C) x = _
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, show ω.poissonBracket A B =
      fun y ↦ Bω (ω.hamiltonianVectorField A y) (ω.hamiltonianVectorField B y) from
    funext fun _ ↦ by rw [TauCeti.SymplecticForm.poissonBracket_def]; rfl,
    (Bω.hasFDerivAt_of_bilinear hXA.hasFDerivAt hXB.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    LinearMap.toContinuousBilinearMap_apply, Bω]
  change ω (ω.hamiltonianVectorField A x)
      (fderiv ℝ (ω.hamiltonianVectorField B) x (ω.hamiltonianVectorField C x)) +
    ω (fderiv ℝ (ω.hamiltonianVectorField A) x (ω.hamiltonianVectorField C x))
      (ω.hamiltonianVectorField B x) = _
  rw [← ω.neg_eq (fderiv ℝ (ω.hamiltonianVectorField B) x _) _,
    ω.apply_fderiv_hamiltonianVectorField hdB, ω.apply_fderiv_hamiltonianVectorField hdA]; ring

/-- Jacobi identity `{{A, B}, C} = {{A, C}, B} + {A, {B, C}}` on `OscFreePhase V_osc V_free`. -/
theorem poissonBracket_jacobi_oscFree {A B C : P → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) (hC : ContDiff ℝ (⊤ : ℕ∞) C)
    (x : P) :
    pb (pb A B) C x = pb (pb A C) B x + pb A (pb B C) x := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  have hm : minSmoothness ℝ 2 ≤ (⊤ : ℕ∞) := by simp [minSmoothness_of_isRCLikeNormedField]
  rw [← ω.neg_poissonBracket A (ω.poissonBracket B C) x,
    poissonBracket_nested_eq_hessian hA hB x, poissonBracket_nested_eq_hessian hA hC x,
    poissonBracket_nested_eq_hessian hB hC x]
  linarith [(hA.contDiffAt (x := x)).isSymmSndFDerivAt hm
      (ω.hamiltonianVectorField C x) (ω.hamiltonianVectorField B x),
    (hB.contDiffAt (x := x)).isSymmSndFDerivAt hm
      (ω.hamiltonianVectorField C x) (ω.hamiltonianVectorField A x),
    (hC.contDiffAt (x := x)).isSymmSndFDerivAt hm
      (ω.hamiltonianVectorField B x) (ω.hamiltonianVectorField A x)]

/-- Single homological step operator `(L_h⁻¹ L_k F)(x) = oscLieInv {F, k}_ω (x)`. -/
def oscFreeHomolStep (F : P → ℝ) : P → ℝ := oscLieInv (pb F freeHam)
theorem oscFreeHomolStep_def (F : P → ℝ) (x : P) :
    oscFreeHomolStep F x = oscLieInv (pb F freeHam) x := by rfl
theorem contDiff_oscFreeHomolStep {F : P → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (oscFreeHomolStep F) :=
  contDiff_oscLieInv (contDiff_oscFreePoissonBracket hF contDiff_freeHam)

/-- First-order normal-form Hamiltonian `Z_1 = ⟨H_1⟩`. -/
def oscFreeZ1 (H₁ : P → ℝ) : P → ℝ := oscAvg H₁
omit [FiniteDimensional ℝ V_osc] [FiniteDimensional ℝ V_free] in
theorem oscFreeZ1_def (H₁ : P → ℝ) : oscFreeZ1 H₁ = oscAvg H₁ := by rfl

/-- First-order generating Hamiltonian `G_1 = (1 - L_h⁻¹ L_k) L_h⁻¹ (H_1 - ⟨H_1⟩)`. -/
def oscFreeG1 (H₁ : P → ℝ) (x : P) : ℝ :=
  oscLieInv (oscDev H₁) x - oscFreeHomolStep (oscLieInv (oscDev H₁)) x
theorem oscFreeG1_def (H₁ : P → ℝ) (x : P) :
    oscFreeG1 H₁ x = oscLieInv (oscDev H₁) x - oscFreeHomolStep (oscLieInv (oscDev H₁)) x := by rfl

/-- Second-order source term `F_2 = {H_1, G_1}_ω + (1 / 2) {{H_0, G_1}_ω, G_1}_ω`. -/
def oscFreeF2 (H₁ : P → ℝ) (x : P) : ℝ := pb H₁ (oscFreeG1 H₁) x + (1 / 2 : ℝ) * pb
      (pb oscFreeH0 (oscFreeG1 H₁)) (oscFreeG1 H₁) x
theorem oscFreeF2_def (H₁ : P → ℝ) (x : P) : oscFreeF2 H₁ x = pb H₁ (oscFreeG1 H₁) x +
      (1 / 2 : ℝ) * pb (pb oscFreeH0 (oscFreeG1 H₁)) (oscFreeG1 H₁) x := by rfl

/-- Second-order normal-form Hamiltonian `Z_2 = ⟨F_2⟩`. -/
def oscFreeZ2 (H₁ : P → ℝ) : P → ℝ := oscAvg (oscFreeF2 H₁)
theorem oscFreeZ2_def (H₁ : P → ℝ) : oscFreeZ2 H₁ = oscAvg (oscFreeF2 H₁) := by rfl

/-- Second-order generating Hamiltonian
`G_2 = (1 - L_h⁻¹ L_k + (L_h⁻¹ L_k)²) L_h⁻¹ (F_2 - ⟨F_2⟩)`. -/
def oscFreeG2 (H₁ : P → ℝ) (x : P) : ℝ := oscLieInv (oscDev (oscFreeF2 H₁)) x -
    oscFreeHomolStep (oscLieInv (oscDev (oscFreeF2 H₁))) x +
    oscFreeHomolStep (oscFreeHomolStep (oscLieInv (oscDev (oscFreeF2 H₁)))) x
theorem oscFreeG2_def (H₁ : P → ℝ) (x : P) :
    oscFreeG2 H₁ x = oscLieInv (oscDev (oscFreeF2 H₁)) x -
      oscFreeHomolStep (oscLieInv (oscDev (oscFreeF2 H₁))) x +
      oscFreeHomolStep (oscFreeHomolStep (oscLieInv (oscDev (oscFreeF2 H₁)))) x := by rfl
omit [FiniteDimensional ℝ V_osc] [FiniteDimensional ℝ V_free] in
theorem contDiff_oscFreeZ1 {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) :
    ContDiff ℝ (⊤ : ℕ∞) (oscFreeZ1 H₁) := contDiff_oscAvg hH₁
theorem contDiff_oscFreeG1 {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) :
    ContDiff ℝ (⊤ : ℕ∞) (oscFreeG1 H₁) :=
  (contDiff_oscLieInv (contDiff_oscDev hH₁)).sub
    (contDiff_oscFreeHomolStep (contDiff_oscLieInv (contDiff_oscDev hH₁)))
theorem contDiff_oscFreeF2 {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) :
    ContDiff ℝ (⊤ : ℕ∞) (oscFreeF2 H₁) :=
  (contDiff_oscFreePoissonBracket hH₁ (contDiff_oscFreeG1 hH₁)).add
    (contDiff_const.mul (contDiff_oscFreePoissonBracket
      (contDiff_oscFreePoissonBracket contDiff_oscFreeH0 (contDiff_oscFreeG1 hH₁))
      (contDiff_oscFreeG1 hH₁)))
theorem contDiff_oscFreeZ2 {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) :
    ContDiff ℝ (⊤ : ℕ∞) (oscFreeZ2 H₁) := contDiff_oscAvg (contDiff_oscFreeF2 hH₁)
theorem contDiff_oscFreeG2 {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) :
    ContDiff ℝ (⊤ : ℕ∞) (oscFreeG2 H₁) := by
  have h0 := contDiff_oscLieInv (contDiff_oscDev (contDiff_oscFreeF2 hH₁))
  exact (h0.sub (contDiff_oscFreeHomolStep h0)).add
    (contDiff_oscFreeHomolStep (contDiff_oscFreeHomolStep h0))
@[simp] theorem poissonBracket_oscFreeZ1_oscHam {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (x : P) :
    pb (oscFreeZ1 H₁) oscHam x = 0 :=
  poissonBracket_oscAvg_oscHam hH₁ x
@[simp] theorem poissonBracket_oscFreeZ2_oscHam {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (x : P) :
    pb (oscFreeZ2 H₁) oscHam x = 0 :=
  poissonBracket_oscAvg_oscHam (contDiff_oscFreeF2 hH₁) x
private theorem homolStep_avg_and_lh {W : P → ℝ}
    (hW : ContDiff ℝ (⊤ : ℕ∞) W) (havg : ∀ y, oscAvg W y = 0) :
    (∀ y, oscAvg (oscFreeHomolStep W) y = 0) ∧ (∀ y, pb (oscFreeHomolStep W) oscHam y =
        pb W freeHam y) := by
  have havg_lk : ∀ y, oscAvg (pb W freeHam) y = 0 := fun y ↦ by
    rw [← poissonBracket_oscAvg_freeHam hW, show oscAvg W = fun _ ↦ 0 from funext havg]
    simp [TauCeti.SymplecticForm.poissonBracket_def]
  exact ⟨fun y ↦ by
      rw [oscFreeHomolStep,
        oscAvg_oscLieInv (contDiff_oscFreePoissonBracket hW contDiff_freeHam).continuous,
        havg_lk, mul_zero],
    fun y ↦ by
      rw [oscFreeHomolStep,
        poissonBracket_oscLieInv_oscHam (contDiff_oscFreePoissonBracket hW contDiff_freeHam),
        oscDev_def, havg_lk, sub_zero]⟩
private theorem poissonBracket_freeHam_eq_zero_of_onlyFreeP
    {K : P → ℝ} (hK : Differentiable ℝ K) (honly : ∀ x, K x = K (onlyFreePCLM x)) (x : P) :
    pb K freeHam x = 0 := by
  have hd1 := hasDerivAt_comp_freeLinearFlow (s := 0) (x := x) (by simpa using hK x)
  simp only [freeLinearFlow_zero, ContinuousLinearMap.id_apply] at hd1
  have heq : (fun τ : ℝ ↦ K (freeLinearFlow τ x)) = fun _ ↦ K (onlyFreePCLM x) := funext fun τ ↦ by
    rw [honly (freeLinearFlow τ x)]
    exact congrArg K (oscFreePhase_ext (by simp) (by simp) (by simp) (by simp))
  exact hd1.unique (by rw [heq]; exact hasDerivAt_const 0 _)
private theorem lk2_oscDev_eq_zero {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (hQuadQ : ∀ x,
      pb (pb H₁ freeHam) freeHam x =
      pb (pb H₁ freeHam) freeHam (onlyFreePCLM x))
    (x : P) :
    pb (pb (oscDev H₁) freeHam) freeHam x = 0 := by
  rw [show pb (oscDev H₁) freeHam = oscDev (pb H₁ freeHam) from
      funext (poissonBracket_oscDev_freeHam hH₁),
    poissonBracket_oscDev_freeHam (contDiff_oscFreePoissonBracket hH₁ contDiff_freeHam) x]
  exact oscDev_eq_zero_of_onlyFreeP hQuadQ x
private theorem lk2_oscLieInv_oscDev_eq_zero {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hQuadQ : ∀ x, pb (pb H₁ freeHam) freeHam x = pb (pb H₁ freeHam) freeHam (onlyFreePCLM x)) :
    pb (pb (oscLieInv (oscDev H₁)) freeHam) freeHam = fun _ ↦ 0 := by
  ext y
  rw [show pb (oscLieInv (oscDev H₁)) freeHam = oscLieInv (pb (oscDev H₁) freeHam) from
      funext (poissonBracket_oscLieInv_freeHam (contDiff_oscDev hH₁)),
    poissonBracket_oscLieInv_freeHam
      (contDiff_oscFreePoissonBracket (contDiff_oscDev hH₁) contDiff_freeHam),
    show pb (pb (oscDev H₁) freeHam) freeHam = fun _ ↦ 0 from
      funext (lk2_oscDev_eq_zero hH₁ hQuadQ)]
  simp [oscLieInv_def]

/-- **First-order homological equation**: `- {G_1, H_0}_ω + H_1 = Z_1`. -/
theorem oscFreeG1_homological_eq {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (hQuadQ : ∀ x,
      pb (pb H₁ freeHam) freeHam x =
      pb (pb H₁ freeHam) freeHam (onlyFreePCLM x))
    (x : P) :
    -pb (oscFreeG1 H₁) oscFreeH0 x + H₁ x = oscFreeZ1 H₁ x := by
  let A := oscLieInv (oscDev H₁); let B := oscFreeHomolStep A
  have hA := contDiff_oscLieInv (contDiff_oscDev hH₁); have hB := contDiff_oscFreeHomolStep hA
  have hLhA : pb A oscHam x = oscDev H₁ x := by
    rw [poissonBracket_oscLieInv_oscHam (contDiff_oscDev hH₁), oscDev_def,
      oscAvg_oscDev hH₁.continuous, sub_zero]
  have hLkB : pb B freeHam x = 0 := by
    rw [show B = oscLieInv (pb A freeHam) from rfl,
      poissonBracket_oscLieInv_freeHam (contDiff_oscFreePoissonBracket hA contDiff_freeHam),
      lk2_oscLieInv_oscDev_eq_zero hH₁ hQuadQ]; simp [oscLieInv_def]
  change -pb (A - B) oscFreeH0 x + H₁ x = _
  rw [poissonBracket_oscFreeH0_right,
    oscFreeSymplectic.poissonBracket_sub_left oscHam (hA.differentiable (by simp) x)
      (hB.differentiable (by simp) x),
    oscFreeSymplectic.poissonBracket_sub_left freeHam (hA.differentiable (by simp) x)
      (hB.differentiable (by simp) x),
    hLhA, (homolStep_avg_and_lh hA (oscAvg_oscLieInv_oscDev hH₁)).2 x, hLkB, oscFreeZ1_def,
    oscDev_def]; ring
private theorem lk_invariant_inFreeQ_of_noFreeP_lk2_zero {D : P → ℝ} (hD : ContDiff ℝ (⊤ : ℕ∞) D)
    (hNoP : ∀ y, D (noFreePCLM y) = D y)
    (hLk2 : ∀ y, pb (pb D freeHam) freeHam y = 0)
    (x : P) (dq : V_free) :
    pb D freeHam (x + inFreeQCLM dq) = pb D freeHam x := by
  let inQ := inFreeQCLM (V_osc := V_osc) (V_free := V_free)
  let shiftQ : V_free → P := fun q ↦ noFreePCLM x + inQ (q - freeQ x)
  let φ : V_free → ℝ := fun q ↦ D (shiftQ q)
  have hφ_diff : Differentiable ℝ φ := (hD.comp
    (contDiff_const.add (inQ.contDiff.comp (contDiff_id.sub contDiff_const)))).differentiable
      (by simp)
  have hz_eq : ∀ q w : V_free, D (mkOscFreePhase (oscU x) q (oscP x) w) = φ q := fun q w ↦ by
    rw [← hNoP (mkOscFreePhase (oscU x) q (oscP x) w)]
    exact congrArg D (oscFreePhase_ext (by simp [shiftQ, inQ]) (by simp [shiftQ, inQ])
      (by simp [shiftQ, inQ]) (by simp [shiftQ, inQ]))
  have hlk_eq : ∀ q w : V_free, pb D freeHam (mkOscFreePhase (oscU x) q (oscP x) w) =
        fderiv ℝ φ q w := fun q w ↦ by
    let z := mkOscFreePhase (oscU x) q (oscP x) w
    have hd1 := hasDerivAt_comp_freeLinearFlow (s := 0) (x := z)
      (by simpa using hD.differentiable (by simp) z)
    simp only [freeLinearFlow_zero, ContinuousLinearMap.id_apply] at hd1
    have hpath : (fun τ : ℝ ↦ D (freeLinearFlow τ z)) = fun τ ↦ φ (q + τ • w) := funext fun τ ↦ by
      rw [show freeLinearFlow τ z = mkOscFreePhase (oscU x) (q + τ • w) (oscP x) w from
        oscFreePhase_ext (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z]), hz_eq]
    have hlin0 : HasDerivAt (fun τ : ℝ ↦ q + τ • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    exact hd1.unique (by
      rw [hpath]; exact (hφ_diff q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin0 (by simp))
  have hφ_aff : ∀ q w : V_free, φ (q + w) = φ q + fderiv ℝ φ q w := fun q w ↦ by
    let z := mkOscFreePhase (oscU x) q (oscP x) w
    have hconst_lk : ∀ τ : ℝ, pb D freeHam (freeLinearFlow τ z) = fderiv ℝ φ q w := fun τ ↦ by
      have hd : ∀ s : ℝ, HasDerivAt
          (fun t ↦ pb D freeHam (freeLinearFlow t z)) 0 s := fun s ↦ by
        simpa [hLk2] using hasDerivAt_comp_freeLinearFlow (s := s) (x := z)
          ((contDiff_oscFreePoissonBracket hD contDiff_freeHam).differentiable (by simp) _)
      simpa [z, hlk_eq q w] using is_const_of_deriv_eq_zero
        (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) τ 0
    have hd_lin : ∀ τ : ℝ, HasDerivAt (fun t ↦ φ (q + t • w) - t * fderiv ℝ φ q w) 0 τ := fun τ ↦ by
      have hlin_τ : HasDerivAt (fun t : ℝ ↦ q + t • w) w τ := by
        simpa using ((hasDerivAt_id τ).smul_const w).const_add q
      have hd1 := (hφ_diff (q + τ • w)).hasFDerivAt.comp_hasDerivAt_of_eq τ hlin_τ rfl
      have hfz : freeLinearFlow τ z = mkOscFreePhase (oscU x) (q + τ • w) (oscP x) w :=
        oscFreePhase_ext (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z])
      rw [← hlk_eq (q + τ • w) w, ← hfz, hconst_lk τ] at hd1
      exact (hd1.fun_sub ((hasDerivAt_id τ).mul_const (fderiv ℝ φ q w))).congr_deriv (by simp)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd_lin s).differentiableAt)
      (fun s ↦ (hd_lin s).deriv) 1 0
    simp only [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at hc; linarith
  have hfderiv_const : ∀ q : V_free, fderiv ℝ φ q = fderiv ℝ φ 0 := fun q ↦ by
    rw [show φ = fun w ↦ φ 0 + fderiv ℝ φ 0 w from funext fun w ↦ by simpa using hφ_aff 0 w]
    exact (((hasFDerivAt_const (φ 0) q).add (fderiv ℝ φ 0).hasFDerivAt).congr_fderiv
      (by simp)).fderiv
  rw [show x + inFreeQCLM dq = mkOscFreePhase (oscU x) (freeQ x + dq) (oscP x) (freeP x) from
    oscFreePhase_ext (by simp) (by simp) (by simp) (by simp), hlk_eq, hfderiv_const]
  conv_rhs => rw [show x = mkOscFreePhase (oscU x) (freeQ x) (oscP x) (freeP x) from
    oscFreePhase_ext (by simp) (by simp) (by simp) (by simp), hlk_eq, hfderiv_const]
private theorem poissonBracket_eq_zero_of_onlyFreeP_and_inFreeQ_inv
    {K L : P → ℝ} (hK : Differentiable ℝ K) (hL : Differentiable ℝ L)
    (honly : ∀ y, K y = K (onlyFreePCLM y)) (hinv : ∀ y dq, L (y + inFreeQCLM dq) = L y) (x : P) :
    pb K L x = 0 := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  let inP : V_free →L[ℝ] P := mkOscFreeCLM 0 0 0 (ContinuousLinearMap.id ℝ V_free)
  let freePL := freeP (V_osc := V_osc) (V_free := V_free)
  let α : StrongDual ℝ V_free := fderiv ℝ (K ∘ inP) (freePL x)
  let g : V_free := (InnerProductSpace.toDual ℝ V_free).symm α
  have hXK : ω.hamiltonianVectorField K x = inFreeQCLM g := by
    symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff,
      show K = (K ∘ inP) ∘ freePL from funext fun y ↦ by rw [honly y]; rfl,
      ((hK.comp inP.differentiable (freePL x)).hasFDerivAt.comp x
        (freePL.hasFDerivAt (x := x))).fderiv]
    intro v; have hα : α (freePL v) = ⟪g, freePL v⟫_ℝ := by simp [g]
    simp [ω, oscFreeSymplectic_apply, freePL, α, ← hα]
  change ω.poissonBracket K L x = 0
  rw [← ω.neg_poissonBracket K L x, neg_eq_zero,
    TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hXK]
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • inFreeQCLM g) (inFreeQCLM g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (inFreeQCLM g)).const_add x
  have hd1 : HasDerivAt (fun t : ℝ ↦ L (x + t • inFreeQCLM g)) (fderiv ℝ L x (inFreeQCLM g)) 0 :=
    (hL x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hpath (by simp)
  have hconst : (fun t : ℝ ↦ L (x + t • inFreeQCLM g)) = fun _ ↦ L x := funext fun t ↦ by
    rw [← map_smul inFreeQCLM t g, hinv]
  exact hd1.unique (by rw [hconst]; exact hasDerivAt_const 0 (L x))
private theorem lk_lin {A B : P → ℝ} (a b : ℝ)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) :
    pb (fun y ↦ a * A y + b * B y) freeHam = fun y ↦ a * pb A freeHam y +
        b * pb B freeHam y := funext fun y ↦ by
  rw [pb_add_left freeHam ((contDiff_const.mul hA).differentiable (by simp) y)
      ((contDiff_const.mul hB).differentiable (by simp) y),
    TauCeti.SymplecticForm.poissonBracket_const_mul_left (V := P),
    TauCeti.SymplecticForm.poissonBracket_const_mul_left (V := P)]
private theorem lk_jacobi {A B : P → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hB : ContDiff ℝ (⊤ : ℕ∞) B) :
    pb (pb A B) freeHam = fun y ↦ pb (pb A freeHam) B y + pb A (pb B freeHam) y :=
  funext (poissonBracket_jacobi_oscFree hA hB contDiff_freeHam)
private theorem lk3_oscFreeF2_eq_zero {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hNoFreeP : ∀ x, H₁ (noFreePCLM x) = H₁ x)
    (hQuadQ : ∀ x, pb (pb H₁ freeHam) freeHam x = pb (pb H₁ freeHam) freeHam (onlyFreePCLM x))
    (x : P) :
    pb (pb (pb (oscFreeF2 H₁) freeHam) freeHam) freeHam x = 0 := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  let lk (F : P → ℝ) := ω.poissonBracket F freeHam
  have hlk_sm : ∀ {F}, ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) (lk F) :=
    fun hF ↦ contDiff_oscFreePoissonBracket hF contDiff_freeHam
  let M : P → ℝ := fun y ↦ (1 / 2 : ℝ) * H₁ y + (1 / 2 : ℝ) * oscFreeZ1 H₁ y
  let G₁ := oscFreeG1 H₁
  have hG₁ := contDiff_oscFreeG1 hH₁
  have hM : ContDiff ℝ (⊤ : ℕ∞) M :=
    (contDiff_const.mul hH₁).add (contDiff_const.mul (contDiff_oscFreeZ1 hH₁))
  have hF2_eq : oscFreeF2 H₁ = ω.poissonBracket M G₁ := funext fun y ↦ by
    have hhom : ω.poissonBracket oscFreeH0 G₁ = oscFreeZ1 H₁ - H₁ := funext fun z ↦ by
      have hh := oscFreeG1_homological_eq hH₁ hQuadQ z
      have hanti := ω.neg_poissonBracket G₁ oscFreeH0 z; dsimp [ω, G₁] at hh hanti ⊢; linarith
    dsimp [oscFreeF2, M, G₁, ω]
    rw [hhom, oscFreeSymplectic.poissonBracket_sub_left G₁
      ((contDiff_oscFreeZ1 hH₁).differentiable (by simp) y) (hH₁.differentiable (by simp) y),
      pb_add_left G₁ ((contDiff_const.mul hH₁).differentiable (by simp) y)
        ((contDiff_const.mul (contDiff_oscFreeZ1 hH₁)).differentiable (by simp) y),
      TauCeti.SymplecticForm.poissonBracket_const_mul_left (V := P) _,
      TauCeti.SymplecticForm.poissonBracket_const_mul_left (V := P) _]; ring
  have hLkG1 : lk G₁ = oscLieInv (lk (oscDev H₁)) := funext fun z ↦ by
    let A := oscLieInv (oscDev H₁); have hA := contDiff_oscLieInv (contDiff_oscDev hH₁)
    change ω.poissonBracket (A - oscFreeHomolStep A) freeHam z = _
    rw [ω.poissonBracket_sub_left freeHam (hA.differentiable (by simp) z)
      ((contDiff_oscFreeHomolStep hA).differentiable (by simp) z)]
    have hLkB : ω.poissonBracket (oscFreeHomolStep A) freeHam z = 0 := by
      rw [show oscFreeHomolStep A = oscLieInv (ω.poissonBracket A freeHam) from rfl,
        poissonBracket_oscLieInv_freeHam (hlk_sm hA), lk2_oscLieInv_oscDev_eq_zero hH₁ hQuadQ]
      simp [oscLieInv_def]
    rw [hLkB, sub_zero]; exact poissonBracket_oscLieInv_freeHam (contDiff_oscDev hH₁) z
  have hLk2G1 : lk (lk G₁) = fun _ ↦ 0 := by
    rw [show lk G₁ = lk (oscLieInv (oscDev H₁)) from
      hLkG1.trans (funext (poissonBracket_oscLieInv_freeHam (contDiff_oscDev hH₁))).symm]
    exact lk2_oscLieInv_oscDev_eq_zero hH₁ hQuadQ
  have hLk2M_only : ∀ y, lk (lk M) y = lk (lk M) (onlyFreePCLM y) := by
    have hLk2Z1 : lk (lk (oscFreeZ1 H₁)) = oscAvg (lk (lk H₁)) := by
      rw [show lk (oscFreeZ1 H₁) = oscAvg (lk H₁) from funext (poissonBracket_oscAvg_freeHam hH₁)]
      exact funext (poissonBracket_oscAvg_freeHam (hlk_sm hH₁))
    have hLk2M_eq : lk (lk M) =
        fun y ↦ (1 / 2 : ℝ) * lk (lk H₁) y + (1 / 2 : ℝ) * oscAvg (lk (lk H₁)) y := by
      change lk (pb M freeHam) = _; rw [lk_lin (1 / 2) (1 / 2) hH₁ (contDiff_oscFreeZ1 hH₁)]
      change pb (fun y ↦ (1 / 2 : ℝ) * lk H₁ y + (1 / 2 : ℝ) * lk (oscFreeZ1 H₁) y) freeHam = _
      rw [lk_lin (1 / 2) (1 / 2) (hlk_sm hH₁) (hlk_sm (contDiff_oscFreeZ1 hH₁))]
      ext y; have h2 := congrFun hLk2Z1 y; dsimp [lk] at h2 ⊢; rw [h2]
    intro y
    have havg_eq : ∀ z, oscAvg (lk (lk H₁)) z = lk (lk H₁) z := fun z ↦ by
      have hc := oscDev_eq_zero_of_onlyFreeP hQuadQ z
      dsimp [lk, ω] at *; rw [oscDev_def] at hc; linarith
    rw [hLk2M_eq]; dsimp only; rw [havg_eq y, havg_eq (onlyFreePCLM y)]
    dsimp [lk, ω]; rw [hQuadQ y]
  have hLk3M : lk (lk (lk M)) = fun _ ↦ 0 := funext (poissonBracket_freeHam_eq_zero_of_onlyFreeP
    ((hlk_sm (hlk_sm hM)).differentiable (by simp)) hLk2M_only)
  have hNoP_dev : ∀ y, oscDev H₁ (noFreePCLM y) = oscDev H₁ y := fun y ↦ by
    have hcomm : ∀ s, oscLinearFlow s (noFreePCLM y) = noFreePCLM (oscLinearFlow s y) :=
      fun _ ↦ oscFreePhase_ext (by simp) (by simp) (by simp) (by simp)
    simp only [oscDev_def, oscAvg_def, hcomm, hNoFreeP]
  have hInv_LkG1 : ∀ y dq, lk G₁ (y + inFreeQCLM dq) = lk G₁ y := fun y dq ↦ by
    rw [hLkG1]; simp only [oscLieInv_def]; congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hlin : oscLinearFlow s (y + inFreeQCLM dq) = oscLinearFlow s y + inFreeQCLM dq := by
      rw [map_add]; congr 1; exact oscFreePhase_ext (by simp) (by simp) (by simp) (by simp)
    rw [hlin]; dsimp [lk, ω]
    rw [lk_invariant_inFreeQ_of_noFreeP_lk2_zero (contDiff_oscDev hH₁) hNoP_dev
      (lk2_oscDev_eq_zero hH₁ hQuadQ)]
  have hCross : ω.poissonBracket (lk (lk M)) (lk G₁) = fun _ ↦ 0 :=
    funext (poissonBracket_eq_zero_of_onlyFreeP_and_inFreeQ_inv
      ((hlk_sm (hlk_sm hM)).differentiable (by simp))
      ((hlk_sm hG₁).differentiable (by simp)) hLk2M_only hInv_LkG1)
  have h1 : lk (oscFreeF2 H₁) = fun y ↦
      1 * ω.poissonBracket (lk M) G₁ y + 1 * ω.poissonBracket M (lk G₁) y := by
    change pb (oscFreeF2 H₁) freeHam = _
    rw [hF2_eq, lk_jacobi hM hG₁]; ext y; dsimp [lk, ω]; ring
  have h2 : lk (lk (oscFreeF2 H₁)) = fun y ↦
      1 * ω.poissonBracket (lk (lk M)) G₁ y + 2 * ω.poissonBracket (lk M) (lk G₁) y := by
    change pb (lk (oscFreeF2 H₁)) freeHam = _
    rw [h1, lk_lin 1 1 (contDiff_oscFreePoissonBracket (hlk_sm hM) hG₁)
      (contDiff_oscFreePoissonBracket hM (hlk_sm hG₁))]
    ext y; change 1 * pb (pb (lk M) G₁) freeHam y + 1 * pb (pb M (lk G₁)) freeHam y = _
    rw [lk_jacobi (hlk_sm hM) hG₁, lk_jacobi hM (hlk_sm hG₁)]
    change 1 * (ω.poissonBracket (lk (lk M)) G₁ y + ω.poissonBracket (lk M) (lk G₁) y) +
      1 * (ω.poissonBracket (lk M) (lk G₁) y + ω.poissonBracket M (lk (lk G₁)) y) = _
    rw [hLk2G1]; simp only [TauCeti.SymplecticForm.poissonBracket_const_right]; ring
  change pb (lk (lk (oscFreeF2 H₁))) freeHam x = 0
  rw [h2, lk_lin 1 2 (contDiff_oscFreePoissonBracket (hlk_sm (hlk_sm hM)) hG₁)
    (contDiff_oscFreePoissonBracket (hlk_sm hM) (hlk_sm hG₁))]
  change 1 * pb (pb (lk (lk M)) G₁) freeHam x + 2 * pb (pb (lk M) (lk G₁)) freeHam x = 0
  rw [lk_jacobi (hlk_sm (hlk_sm hM)) hG₁, lk_jacobi (hlk_sm hM) (hlk_sm hG₁)]
  change 1 * (ω.poissonBracket (lk (lk (lk M))) G₁ x + ω.poissonBracket (lk (lk M)) (lk G₁) x) +
    2 * (ω.poissonBracket (lk (lk M)) (lk G₁) x + ω.poissonBracket (lk M) (lk (lk G₁)) x) = 0
  rw [hLk3M, hCross, hLk2G1]; simp

/-- **Second-order homological equation**: `- {G_2, H_0}_ω + F_2 = Z_2`. -/
theorem oscFreeG2_homological_eq {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (hNoFreeP : ∀ x, H₁ (noFreePCLM x) = H₁ x)
    (hQuadQ : ∀ x, pb (pb H₁ freeHam) freeHam x = pb (pb H₁ freeHam) freeHam (onlyFreePCLM x))
    (x : P) :
    -pb (oscFreeG2 H₁) oscFreeH0 x + oscFreeF2 H₁ x = oscFreeZ2 H₁ x := by
  let lk (F : P → ℝ) := pb F freeHam
  have hlk_sm : ∀ {F}, ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) (lk F) :=
    fun hF ↦ contDiff_oscFreePoissonBracket hF contDiff_freeHam
  have hlk_dev : ∀ {F}, ContDiff ℝ (⊤ : ℕ∞) F → lk (oscDev F) = oscDev (lk F) :=
    fun hF ↦ funext (poissonBracket_oscDev_freeHam hF)
  have hlk_inv : ∀ {F}, ContDiff ℝ (⊤ : ℕ∞) F → lk (oscLieInv F) = oscLieInv (lk F) :=
    fun hF ↦ funext (poissonBracket_oscLieInv_freeHam hF)
  have hF2 := contDiff_oscFreeF2 hH₁
  let D₂ := oscDev (oscFreeF2 H₁)
  let W₀ := oscLieInv D₂; let W₁ := oscFreeHomolStep W₀; let W₂ := oscFreeHomolStep W₁
  have hD₂ := contDiff_oscDev hF2; have hW₀ := contDiff_oscLieInv hD₂
  have hW₁ := contDiff_oscFreeHomolStep hW₀; have hW₂ := contDiff_oscFreeHomolStep hW₁
  have hs₁ := homolStep_avg_and_lh hW₀ (oscAvg_oscLieInv_oscDev hF2)
  have hs₂ := homolStep_avg_and_lh hW₁ hs₁.1
  have hLh₀ : pb W₀ oscHam x = D₂ x := by
    rw [poissonBracket_oscLieInv_oscHam hD₂, oscDev_def, oscAvg_oscDev hF2.continuous, sub_zero]
  have hLk₃D₂ : lk (lk (lk D₂)) = fun _ ↦ 0 := by
    rw [hlk_dev hF2, hlk_dev (hlk_sm hF2), hlk_dev (hlk_sm (hlk_sm hF2)),
      show lk (lk (lk (oscFreeF2 H₁))) = fun _ ↦ 0 from
        funext (lk3_oscFreeF2_eq_zero hH₁ hNoFreeP hQuadQ)]
    ext y; simp [oscDev_def]
  have hLkW₂ : lk W₂ x = 0 := by
    have hc0 : lk W₀ = oscLieInv (lk D₂) := hlk_inv hD₂
    have hc1 : lk W₁ = oscLieInv (oscLieInv (lk (lk D₂))) := by
      change lk (oscLieInv (lk W₀)) = _; rw [hlk_inv (hlk_sm hW₀), hc0, hlk_inv (hlk_sm hD₂)]
    have hc2 : lk W₂ = oscLieInv (oscLieInv (oscLieInv (lk (lk (lk D₂))))) := by
      change lk (oscLieInv (lk W₁)) = _
      rw [hlk_inv (hlk_sm hW₁), hc1, hlk_inv (contDiff_oscLieInv (hlk_sm (hlk_sm hD₂))),
        hlk_inv (hlk_sm (hlk_sm hD₂))]
    rw [hc2, hLk₃D₂]; simp [oscLieInv_def]
  let W₀₁ : P → ℝ := fun y ↦ W₀ y - W₁ y
  have hW₀₁ := hW₀.sub hW₁; change -pb (fun y ↦ W₀₁ y + W₂ y) oscFreeH0 x + oscFreeF2 H₁ x = _
  rw [poissonBracket_oscFreeH0_right,
    pb_add_left oscHam (hW₀₁.differentiable (by simp) x) (hW₂.differentiable (by simp) x),
    pb_add_left freeHam (hW₀₁.differentiable (by simp) x) (hW₂.differentiable (by simp) x),
    show pb W₀₁ oscHam x = pb (W₀ - W₁) oscHam x from rfl,
    show pb W₀₁ freeHam x = pb (W₀ - W₁) freeHam x from rfl,
    oscFreeSymplectic.poissonBracket_sub_left oscHam
      (hW₀.differentiable (by simp) x) (hW₁.differentiable (by simp) x),
    oscFreeSymplectic.poissonBracket_sub_left freeHam
      (hW₀.differentiable (by simp) x) (hW₁.differentiable (by simp) x),
    hLh₀, hs₁.2 x, hs₂.2 x, show pb W₂ freeHam x = 0 from hLkW₂,
    oscFreeZ2_def]
  dsimp [D₂]; rw [oscDev_def]; ring

/-- Smooth radial cutoff bump equal to `1` on `closedBall 0 (2 * R)` and supported in
`ball 0 (3 * R)`. -/
def oscFreeBump {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : P) where
  rIn := 2 * R
  rOut := 3 * R
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Compactly supported smooth cutoff `(oscFreeBump hR x) * G x` of a generating Hamiltonian `G`. -/
def oscFreeCutoffGen {R : ℝ} (hR : 0 < R) (G : P → ℝ) (x : P) : ℝ :=
  (oscFreeBump (V_osc := V_osc) (V_free := V_free) hR) x * G x
theorem oscFreeCutoffGen_def {R : ℝ} (hR : 0 < R) (G : P → ℝ) (x : P) :
    oscFreeCutoffGen hR G x = (oscFreeBump (V_osc := V_osc) (V_free := V_free) hR) x * G x := by rfl
theorem contDiff_oscFreeCutoffGen {R : ℝ} (hR : 0 < R) {G : P → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : ContDiff ℝ (⊤ : ℕ∞) (oscFreeCutoffGen hR G) :=
  (by simpa using (oscFreeBump (V_osc := V_osc) (V_free := V_free) hR).contDiff (n := (⊤ : ℕ∞)) :
    ContDiff ℝ (⊤ : ℕ∞) ⇑(oscFreeBump (V_osc := V_osc) (V_free := V_free) hR)).mul hG
theorem hasCompactSupport_oscFreeCutoffGen {R : ℝ} (hR : 0 < R)
    (G : P → ℝ) : HasCompactSupport (oscFreeCutoffGen hR G) := by
  change HasCompactSupport (⇑(oscFreeBump (V_osc := V_osc) (V_free := V_free) hR) * G)
  exact (oscFreeBump (V_osc := V_osc) (V_free := V_free) hR).hasCompactSupport.mul_right
theorem oscFreeCutoffGen_eq_on_ball {R : ℝ} (hR : 0 < R) (G : P → ℝ)
    {x : P} (hx : x ∈ Metric.ball 0 (2 * R)) :
    oscFreeCutoffGen hR G x = G x := by
  rw [oscFreeCutoffGen_def,
    (oscFreeBump (V_osc := V_osc) (V_free := V_free) hR).one_of_mem_closedBall
      (Metric.ball_subset_closedBall hx), one_mul]

/-- Global autonomous Hamiltonian flow of the compactly supported cutoff generator
`oscFreeCutoffGen hR G`. -/
def oscFreeCutoffFlow {R : ℝ} (hR : 0 < R) {G : P → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : Flow ℝ (P) :=
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  let hex := ω.exists_lipschitzWith_hamiltonianVectorField
    ((contDiff_oscFreeCutoffGen hR hG).of_le (by simp))
    (hasCompactSupport_oscFreeCutoffGen hR G)
  ω.hamiltonianFlow (oscFreeCutoffGen hR G) hex.choose_spec
theorem contDiff_oscFreeCutoffFlow_uncurry {R : ℝ} (hR : 0 < R)
    {G : P → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (oscFreeCutoffFlow hR hG)) := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  let hex := ω.exists_lipschitzWith_hamiltonianVectorField
    ((contDiff_oscFreeCutoffGen hR hG).of_le (by simp))
    (hasCompactSupport_oscFreeCutoffGen hR G)
  have hX := ω.contDiff_hamiltonianVectorField (n := (⊤ : ℕ∞))
    (by simpa using contDiff_oscFreeCutoffGen hR hG)
  refine contDiff_infty.mpr fun n ↦ ?_
  have hflow := TauCeti.contDiff_flowOfLipschitz n _ hex.choose_spec
    (hX.of_le (by exact_mod_cast le_top))
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  simpa only [oscFreeCutoffFlow, TauCeti.SymplecticForm.hamiltonianFlow_eq] using hflow.of_le hle
theorem contDiff_oscFreeCutoffFlow_apply {R : ℝ} (hR : 0 < R) {G : P → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (oscFreeCutoffFlow hR hG t) :=
  (contDiff_oscFreeCutoffFlow_uncurry hR hG).comp (contDiff_const.prodMk contDiff_id)
theorem oscFreeSymplectic_fderiv_oscFreeCutoffFlow {R : ℝ} (hR : 0 < R)
    {G : P → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (t : ℝ)
    (x u v : P) :
    oscFreeSymplectic (fderiv ℝ (oscFreeCutoffFlow hR hG t) x u)
      (fderiv ℝ (oscFreeCutoffFlow hR hG t) x v) = oscFreeSymplectic u v :=
  (oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)).apply_fderiv_hamiltonianFlow
    (oscFreeCutoffGen hR G) _ ((contDiff_oscFreeCutoffGen hR hG).of_le (by simp)) t x u v
theorem hasDerivAt_comp_oscFreeCutoffFlow {R : ℝ} (hR : 0 < R)
    {A G : P → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (x : P) (t : ℝ) :
    HasDerivAt (fun τ ↦ A (oscFreeCutoffFlow hR hG τ x)) (pb A (oscFreeCutoffGen hR G)
        (oscFreeCutoffFlow hR hG t x)) t := by
  let ω := oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]; dsimp [oscFreeCutoffFlow]
  exact (hA.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (ω.hasDerivAt_hamiltonianFlow (H := oscFreeCutoffGen hR G) _ x t)

/-- Smooth canonical normal-form transformation
`\mathcal{C}^{-1}_ε = Φ_{Ĝ_1}^ε ∘ Φ_{Ĝ_2}^{ε²}` on `P`. -/
def oscFreeCanonicalInv {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) :
    P → P :=
  (oscFreeCutoffFlow hR (contDiff_oscFreeG1 hH₁) ε) ∘
    (oscFreeCutoffFlow hR (contDiff_oscFreeG2 hH₁) (ε ^ 2))
theorem oscFreeCanonicalInv_apply {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) (x : P) :
    oscFreeCanonicalInv hR hH₁ ε x = oscFreeCutoffFlow hR (contDiff_oscFreeG1 hH₁) ε
        (oscFreeCutoffFlow hR (contDiff_oscFreeG2 hH₁) (ε ^ 2) x) := by rfl

/-- Smooth two-sided inverse `\mathcal{C}_ε = Φ_{Ĝ_2}^{-ε²} ∘ Φ_{Ĝ_1}^{-ε}` of
`oscFreeCanonicalInv`. -/
def oscFreeCanonicalFwd {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) :
    P → P :=
  (oscFreeCutoffFlow hR (contDiff_oscFreeG2 hH₁) (-(ε ^ 2))) ∘
    (oscFreeCutoffFlow hR (contDiff_oscFreeG1 hH₁) (-ε))
theorem oscFreeCanonicalFwd_apply {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) (x : P) :
    oscFreeCanonicalFwd hR hH₁ ε x = oscFreeCutoffFlow hR (contDiff_oscFreeG2 hH₁) (-(ε ^ 2))
        (oscFreeCutoffFlow hR (contDiff_oscFreeG1 hH₁) (-ε) x) := by rfl
theorem contDiff_oscFreeCanonicalInv {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (oscFreeCanonicalInv hR hH₁ ε) :=
  (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG1 hH₁) ε).comp
    (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG2 hH₁) (ε ^ 2))
theorem contDiff_oscFreeCanonicalFwd {R : ℝ} (hR : 0 < R) {H₁ : P → ℝ}
    (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (oscFreeCanonicalFwd hR hH₁ ε) :=
  (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG2 hH₁) (-(ε ^ 2))).comp
    (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG1 hH₁) (-ε))
@[simp] theorem oscFreeCanonicalFwd_comp_inv {R : ℝ} (hR : 0 < R)
    {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ)
    (x : P) :
    oscFreeCanonicalFwd hR hH₁ ε (oscFreeCanonicalInv hR hH₁ ε x) = x := by
  rw [oscFreeCanonicalFwd_apply, oscFreeCanonicalInv_apply, Flow.map_neg_apply_map,
    Flow.map_neg_apply_map]
@[simp] theorem oscFreeCanonicalInv_comp_fwd {R : ℝ} (hR : 0 < R)
    {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ)
    (x : P) :
    oscFreeCanonicalInv hR hH₁ ε (oscFreeCanonicalFwd hR hH₁ ε x) = x := by
  rw [oscFreeCanonicalInv_apply, oscFreeCanonicalFwd_apply, Flow.map_apply_map_neg,
    Flow.map_apply_map_neg]

/-- **Exact symplectomorphism property**: for every `ε : ℝ`, `oscFreeCanonicalInv hR hH₁ ε`
preserves the canonical symplectic form `oscFreeSymplectic` on all tangent vectors. -/
theorem oscFreeSymplectic_fderiv_oscFreeCanonicalInv {R : ℝ} (hR : 0 < R)
    {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁) (ε : ℝ)
    (x u v : P) :
    oscFreeSymplectic (fderiv ℝ (oscFreeCanonicalInv hR hH₁ ε) x u)
      (fderiv ℝ (oscFreeCanonicalInv hR hH₁ ε) x v) = oscFreeSymplectic u v := by
  have hd1 := (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG1 hH₁) ε).differentiable
    (by simp) (oscFreeCutoffFlow hR (contDiff_oscFreeG2 hH₁) (ε ^ 2) x)
  have hd2 := (contDiff_oscFreeCutoffFlow_apply hR (contDiff_oscFreeG2 hH₁) (ε ^ 2)).differentiable
    (by simp) x
  rw [oscFreeCanonicalInv, fderiv_comp x hd1 hd2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, oscFreeSymplectic_fderiv_oscFreeCutoffFlow,
    oscFreeSymplectic_fderiv_oscFreeCutoffFlow]
private theorem isBigO_pow_three_of_deriv_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (h0 : g 0 = 0) (h1 : deriv g 0 = 0) (h2 : deriv (deriv g) 0 = 0) :
    g =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  have hg₀d := (contDiff_infty_iff_deriv.mp hg).1
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2
  have hg₁d := (contDiff_infty_iff_deriv.mp hg₁).1
  have hg₂ := (contDiff_infty_iff_deriv.mp hg₁).2
  have hg₂d := (contDiff_infty_iff_deriv.mp hg₂).1
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
    |>.exists_bound_of_continuousOn (contDiff_infty_iff_deriv.mp hg₂).2.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  refine isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with ε hε
  let J := Icc (-|ε|) |ε|
  have hJ_sub : J ⊆ Icc (-1 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1, abs_le.mpr hε], by linarith [ht.2, abs_le.mpr hε]⟩
  have h0J : (0 : ℝ) ∈ J := ⟨neg_nonpos.mpr (abs_nonneg ε), abs_nonneg ε⟩
  have hεJ : ε ∈ J := ⟨neg_abs_le ε, le_abs_self ε⟩
  have hnorm_t : ∀ t ∈ J, ‖t - (0 : ℝ)‖ ≤ |ε| := fun t ht ↦ by
    rw [sub_zero, Real.norm_eq_abs]; exact abs_le.mpr ht
  have hb₂ : ∀ t ∈ J, ‖deriv (deriv g) t‖ ≤ M * |ε| := fun t ht ↦ by
    have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun s _ ↦ hg₂d s) (fun s hs ↦ hM s (hJ_sub hs)) (convex_Icc _ _) h0J ht).trans
      (mul_le_mul_of_nonneg_left (hnorm_t t ht) hM0)
    rwa [h2, sub_zero] at hle
  have hb₁ : ∀ t ∈ J, ‖deriv g t‖ ≤ M * |ε| ^ 2 := fun t ht ↦ by
    have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun s _ ↦ hg₁d s) hb₂ (convex_Icc _ _) h0J ht).trans
      (mul_le_mul_of_nonneg_left (hnorm_t t ht) (by positivity))
    rw [h1, sub_zero] at hle; exact hle.trans_eq (by ring)
  have hle := (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun s _ ↦ hg₀d s) hb₁ (convex_Icc _ _) h0J hεJ).trans
    (mul_le_mul_of_nonneg_left (hnorm_t ε hεJ) (by positivity))
  rw [h0, sub_zero] at hle; exact hle.trans_eq (by rw [Real.norm_eq_abs, abs_pow]; ring)
private theorem deriv_two_var_parabola {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    let h : ℝ → ℝ := fun ε ↦ u (ε, ε ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) h ∧ deriv h 0 = deriv (fun t ↦ u (t, 0)) 0 ∧ deriv (deriv h) 0 =
        deriv (fun t ↦ deriv (fun τ ↦ u (τ, 0)) t) 0 + 2 * deriv (fun s ↦ u (0, s)) 0 := by
  intro h
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := hu.comp (contDiff_id.prodMk (contDiff_id.pow 2))
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (1, 0)
  let u₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (0, 1)
  have hu₁ : ContDiff ℝ (⊤ : ℕ∞) u₁ := (hu.fderiv_right le_rfl).clm_apply contDiff_const
  have hu₂ : ContDiff ℝ (⊤ : ℕ∞) u₂ := (hu.fderiv_right le_rfl).clm_apply contDiff_const
  have hderiv_eq : deriv h = fun ε ↦ u₁ (ε, ε ^ 2) + (2 * ε) * u₂ (ε, ε ^ 2) := funext fun ε ↦ by
    have hdγ : HasDerivAt (fun τ : ℝ ↦ (τ, τ ^ 2)) (1, 2 * ε) ε :=
      (hasDerivAt_id ε).prodMk (by simpa using hasDerivAt_pow 2 ε)
    refine (((hu.differentiable (by simp) (ε, ε ^ 2)).hasFDerivAt.comp_hasDerivAt ε hdγ).congr_deriv
      ?_).deriv
    have hv : ((1 : ℝ), 2 * ε) = (1, 0) + (2 * ε) • ((0 : ℝ), 1) := by ext <;> simp
    rw [hv, map_add, map_smul, smul_eq_mul]
  have hu₁_t : ∀ t : ℝ, deriv (fun τ ↦ u (τ, 0)) t = u₁ (t, 0) := fun t ↦
    ((hu.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv
  have hu₂_0 : deriv (fun s ↦ u (0, s)) 0 = u₂ (0, 0) :=
    ((hu.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))).deriv
  have hdγ0 : HasDerivAt (fun τ : ℝ ↦ (τ, τ ^ 2)) (1, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (by simpa using hasDerivAt_pow 2 (0 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hd_u₁0 : HasDerivAt (fun ε ↦ u₁ (ε, ε ^ 2))
      (deriv (fun t ↦ deriv (fun τ ↦ u (τ, 0)) t) 0) 0 := by
    have hc1 : HasDerivAt (fun ε ↦ u₁ (ε, ε ^ 2)) (fderiv ℝ u₁ (0, 0) (1, 0)) 0 :=
      (hu₁.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hdγ0 (by simp)
    have hc2 : HasDerivAt (fun t ↦ u₁ (t, 0)) (fderiv ℝ u₁ (0, 0) (1, 0)) 0 :=
      (hu₁.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline rfl
    rw [show (fun t ↦ deriv (fun τ ↦ u (τ, 0)) t) = fun t ↦ u₁ (t, 0) from funext hu₁_t, hc2.deriv]
    exact hc1
  have hd_u₂0 : HasDerivAt (fun ε ↦ (2 * ε) * u₂ (ε, ε ^ 2)) (2 * u₂ (0, 0)) 0 := by
    have hc := (hu₂.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hdγ0
      (by simp)
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (by ring)).fun_mul hc
  exact ⟨hh, by rw [hderiv_eq, hu₁_t 0]; simp,
    by rw [hderiv_eq, (hd_u₁0.fun_add hd_u₂0).deriv, hu₂_0]⟩
private theorem cutoffBracket_eq_on_ball {R : ℝ} (hR : 0 < R)
    {A G : P → ℝ} {y : P} (hy : y ∈ Metric.ball 0 (2 * R)) :
    pb A (oscFreeCutoffGen hR G) y = pb A G y := by
  have hev : oscFreeCutoffGen hR G =ᶠ[𝓝 y] G := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball 0 (2 * R), Metric.isOpen_ball.mem_nhds hy,
      fun _ hz ↦ oscFreeCutoffGen_eq_on_ball hR G hz⟩
  simp only [TauCeti.SymplecticForm.poissonBracket_def,
    oscFreeSymplectic.hamiltonianVectorField_congr_of_eventuallyEq hev]

/-- **Finite-dimensional canonical normal-form theorem**: under the smooth canonical
transformation `oscFreeCanonicalInv hR hH₁ ε = Φ_{Ĝ_1}^ε ∘ Φ_{Ĝ_2}^{ε²}`, the perturbed
Hamiltonian `oscFreeH0 + ε • H₁` transforms on `Metric.ball 0 R` into the second-order normal form
`oscFreeH0 + ε • Z₁ + ε² • Z₂` up to an `O(ε³)` remainder as `ε → 0`. -/
theorem oscFree_normalForm_order_two_isBigO {R : ℝ} (hR : 0 < R)
    {H₁ : P → ℝ} (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hNoFreeP : ∀ x, H₁ (noFreePCLM x) = H₁ x)
    (hQuadQ : ∀ x, pb (pb H₁ freeHam) freeHam x = pb (pb H₁ freeHam) freeHam (onlyFreePCLM x))
    {x : P} (hx : x ∈ Metric.ball 0 R) :
    (fun ε : ℝ ↦ oscFreeH0 (oscFreeCanonicalInv hR hH₁ ε x) +
        ε * H₁ (oscFreeCanonicalInv hR hH₁ ε x) -
        (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x))
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 3) := by
  have hx2 : x ∈ Metric.ball 0 (2 * R) := Metric.ball_subset_ball (by linarith) hx
  let hG₁ := contDiff_oscFreeG1 hH₁; let hG₂ := contDiff_oscFreeG2 hH₁
  let Φ₁ := oscFreeCutoffFlow hR hG₁; let Φ₂ := oscFreeCutoffFlow hR hG₂
  have hcomp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Φ₁ p.1 (Φ₂ p.2 x)) :=
    (contDiff_oscFreeCutoffFlow_uncurry hR hG₁).comp (contDiff_fst.prodMk
      ((contDiff_oscFreeCutoffFlow_uncurry hR hG₂).comp (contDiff_snd.prodMk contDiff_const)))
  let u₀ : ℝ × ℝ → ℝ := fun p ↦ oscFreeH0 (Φ₁ p.1 (Φ₂ p.2 x))
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ H₁ (Φ₁ p.1 (Φ₂ p.2 x))
  have hu₀ : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_oscFreeH0.comp hcomp_sm
  have hu₁ : ContDiff ℝ (⊤ : ℕ∞) u₁ := hH₁.comp hcomp_sm
  obtain ⟨hk₀_sm, hk₀_d1, hk₀_d2⟩ := deriv_two_var_parabola hu₀
  obtain ⟨hk₁_sm, hk₁_d1, _⟩ := deriv_two_var_parabola hu₁
  let k₀ : ℝ → ℝ := fun ε ↦ u₀ (ε, ε ^ 2); let k₁ : ℝ → ℝ := fun ε ↦ u₁ (ε, ε ^ 2)
  have hmem_t : ∀ᶠ t : ℝ in 𝓝 0, Φ₁ t x ∈ Metric.ball 0 (2 * R) :=
    ((contDiff_oscFreeCutoffFlow_uncurry hR hG₁).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [Φ₁, Flow.map_zero_apply] using Metric.isOpen_ball.mem_nhds hx2)
  have hd_u₀_t : ∀ t : ℝ, deriv (fun τ ↦ u₀ (τ, 0)) t =
      pb oscFreeH0 (oscFreeCutoffGen hR (oscFreeG1 H₁)) (Φ₁ t x) :=
    fun t ↦ by simpa [u₀, Φ₁, Φ₂, Flow.map_zero_apply] using
      (hasDerivAt_comp_oscFreeCutoffFlow hR contDiff_oscFreeH0 hG₁ x t).deriv
  have hd_u₀_0 : deriv (fun τ ↦ u₀ (τ, 0)) 0 = pb oscFreeH0 (oscFreeG1 H₁) x := by
    rw [hd_u₀_t 0]; simpa [Φ₁, Flow.map_zero_apply] using cutoffBracket_eq_on_ball hR hx2
  have hd_u₀_tt : deriv (fun t ↦ deriv (fun τ ↦ u₀ (τ, 0)) t) 0 = pb
        (pb oscFreeH0 (oscFreeG1 H₁)) (oscFreeG1 H₁) x := by
    have hev : (fun t ↦ deriv (fun τ ↦ u₀ (τ, 0)) t) =ᶠ[𝓝 0]
        fun t ↦ pb oscFreeH0 (oscFreeG1 H₁) (Φ₁ t x) := by
      filter_upwards [hmem_t] with t ht; rw [hd_u₀_t t, cutoffBracket_eq_on_ball hR ht]
    rw [hev.deriv_eq, (hasDerivAt_comp_oscFreeCutoffFlow hR
      (contDiff_oscFreePoissonBracket contDiff_oscFreeH0 hG₁) hG₁ x 0).deriv]
    simpa [Φ₁, Flow.map_zero_apply] using cutoffBracket_eq_on_ball hR hx2
  have hd_u₀_s0 : deriv (fun s ↦ u₀ (0, s)) 0 = pb oscFreeH0 (oscFreeG2 H₁) x := by
    rw [show (fun s ↦ u₀ (0, s)) = fun s ↦ oscFreeH0 (Φ₂ s x) from
        funext fun _ ↦ by simp [u₀, Φ₁, Flow.map_zero_apply],
      (hasDerivAt_comp_oscFreeCutoffFlow hR contDiff_oscFreeH0 hG₂ x 0).deriv]
    simpa [Φ₂, Flow.map_zero_apply] using cutoffBracket_eq_on_ball hR hx2
  have hd_u₁_0 : deriv (fun τ ↦ u₁ (τ, 0)) 0 = pb H₁ (oscFreeG1 H₁) x := by
    rw [show (fun τ ↦ u₁ (τ, 0)) = fun τ ↦ H₁ (Φ₁ τ x) from
        funext fun _ ↦ by simp [u₁, Φ₂, Flow.map_zero_apply],
      (hasDerivAt_comp_oscFreeCutoffFlow hR hH₁ hG₁ x 0).deriv]
    simpa [Φ₁, Flow.map_zero_apply] using cutoffBracket_eq_on_ball hR hx2
  let g : ℝ → ℝ := fun ε ↦
    (k₀ ε + ε * k₁ ε) - (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x)
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := (hk₀_sm.add (contDiff_id.mul hk₁_sm)).sub
    ((contDiff_const.add (contDiff_id.mul contDiff_const)).add
      ((contDiff_id.pow 2).mul contDiff_const))
  have hk₁_diff := (contDiff_infty_iff_deriv.mp hk₁_sm).1
  have hk₁'_diff := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hk₁_sm).2).1
  have hk₀_diff := (contDiff_infty_iff_deriv.mp hk₀_sm).1
  have hk₀'_diff := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hk₀_sm).2).1
  have hderiv_g_eq : deriv g = fun ε ↦
      (deriv k₀ ε + (k₁ ε + ε * deriv k₁ ε)) - (oscFreeZ1 H₁ x + 2 * ε * oscFreeZ2 H₁ x) := by
    ext ε
    have hm1 : HasDerivAt (fun τ ↦ τ * k₁ τ) (k₁ ε + ε * deriv k₁ ε) ε := by
      simpa [one_mul] using (hasDerivAt_id ε).fun_mul (hk₁_diff ε).hasDerivAt
    have hp1 : HasDerivAt (fun τ ↦ oscFreeH0 x + τ * oscFreeZ1 H₁ x + τ ^ 2 * oscFreeZ2 H₁ x)
        (oscFreeZ1 H₁ x + 2 * ε * oscFreeZ2 H₁ x) ε :=
      (((hasDerivAt_id ε).mul_const (oscFreeZ1 H₁ x)).const_add (oscFreeH0 x) |>.fun_add
        ((hasDerivAt_pow 2 ε).mul_const (oscFreeZ2 H₁ x))).congr_deriv (by push_cast; ring)
    exact (((hk₀_diff ε).hasDerivAt.fun_add hm1).fun_sub hp1).deriv
  have hg0 : g 0 = 0 := by simp [g, k₀, k₁, u₀, Φ₁, Φ₂, Flow.map_zero_apply]
  have hhom1 := oscFreeG1_homological_eq hH₁ hQuadQ x
  have hhom2 := oscFreeG2_homological_eq hH₁ hNoFreeP hQuadQ x
  have hanti1 := (oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)).neg_poissonBracket
    (oscFreeG1 H₁) oscFreeH0 x
  have hanti2 := (oscFreeSymplectic (V_osc := V_osc) (V_free := V_free)).neg_poissonBracket
    (oscFreeG2 H₁) oscFreeH0 x
  have hg1_0 : deriv g 0 = 0 := by
    rw [hderiv_g_eq]; dsimp only
    have hk₁0 : k₁ 0 = H₁ x := by simp [k₁, u₁, Φ₁, Φ₂, Flow.map_zero_apply]
    rw [hk₁0, hk₀_d1, hd_u₀_0]; linarith
  have hg2_0 : deriv (deriv g) 0 = 0 := by
    rw [hderiv_g_eq]
    have hd_m : HasDerivAt (fun ε : ℝ ↦ ε * deriv k₁ ε) (deriv k₁ 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hk₁'_diff 0).hasDerivAt
    have hp2 : HasDerivAt (fun ε : ℝ ↦ oscFreeZ1 H₁ x + 2 * ε * oscFreeZ2 H₁ x)
        (2 * oscFreeZ2 H₁ x) 0 := by
      simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
        (oscFreeZ2 H₁ x)).const_add (oscFreeZ1 H₁ x)
    have hd_lhs := ((hk₀'_diff 0).hasDerivAt.fun_add
      ((hk₁_diff 0).hasDerivAt.fun_add hd_m)).fun_sub hp2
    rw [hd_lhs.deriv, hk₀_d2, hd_u₀_tt, hd_u₀_s0, hk₁_d1, hd_u₁_0]
    rw [oscFreeF2_def] at hhom2; linarith
  rw [show (fun ε : ℝ ↦ oscFreeH0 (oscFreeCanonicalInv hR hH₁ ε x) +
        ε * H₁ (oscFreeCanonicalInv hR hH₁ ε x) -
        (oscFreeH0 x + ε * oscFreeZ1 H₁ x + ε ^ 2 * oscFreeZ2 H₁ x)) = g from
    funext fun _ ↦ by simp [g, k₀, k₁, u₀, u₁, oscFreeCanonicalInv_apply, Φ₁, Φ₂]]
  exact isBigO_pow_three_of_deriv_eq_zero hg_sm hg0 hg1_0 hg2_0

end FiniteDimPhaseSpace

end Papers.arxiv_2504_20576
