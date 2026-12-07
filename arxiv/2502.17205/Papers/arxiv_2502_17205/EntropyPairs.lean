module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.RiemannInvariants
public import Papers.arxiv_2502_17205.Diagonalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entropy/Entropy-Flux Pairs and Riemann-Invariant Compatibility

Formalizes Section 4 (`entropy`) and Section 4.2 Theorem 4.3 (`theo1`, `eq:entropyclass`,
`eq: 4.6Relations`) of Barthwal–Rohde (`arXiv:2502.17205`): `IsEntropyPair`,
`smooth_entropy_conservation`, the $C^1$ family `(familyEntropy, familyEntropyFlux)` and its
square-root ratio form `(familyEntropySqrt, familyEntropyFluxSqrt)`
(`familyEntropySqrt_isEntropyPair`), `hasFDerivAt_invRiemannInvMap`, `hasDerivAt_solveV_partial`,
and `rtransformed_entropy_relations`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix Topology

private abbrev proj4 (i : Fin 4) : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

private lemma hasFDerivAt_coord_ep (i : Fin 4) (U : State) :
    HasFDerivAt (fun V : State ↦ V i) (proj4 i) U := (proj4 i).hasFDerivAt

private lemma hasFDerivAt_mul_coords (i j : Fin 4) (U : State) :
    HasFDerivAt (fun V : State ↦ V i * V j) (U i • proj4 j + U j • proj4 i) U :=
  (hasFDerivAt_coord_ep i U).mul (hasFDerivAt_coord_ep j U)

private lemma hasFDerivAt_div_coords {i j : Fin 4} {U : State} (hj : U j ≠ 0) :
    HasFDerivAt (fun V : State ↦ V i / V j)
      ((U j)⁻¹ • proj4 i + (-(U j ^ 2)⁻¹ * U i) • proj4 j) U := by
  refine (((hasFDerivAt_coord_ep i U).mul ((hasDerivAt_inv hj).comp_hasFDerivAt U
    (hasFDerivAt_coord_ep j U))).congr_of_eventuallyEq (f₁ := fun V : State ↦ V i / V j)
    (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    smul_eq_mul]; ring

/-- Injectivity of `dotCLM : State → (State →L[ℝ] ℝ)`. -/
theorem dotCLM_injective : Function.Injective dotCLM := fun _ _ hxy ↦ by
  ext i; simpa [dotCLM_apply, dotProduct_single] using
    congrArg (fun f : State →L[ℝ] ℝ ↦ f (Pi.single i 1)) hxy

/-! ### Entropy/entropy-flux pairs and smooth conservation (`entropy`) -/

/-- Compatibility condition (`entropy`): $\nabla E(\mathbf{U})^\top \mathbf{DF}(\mathbf{U}) =
\nabla Q(\mathbf{U})^\top$ on $\mathcal{U}$. -/
def IsEntropyPair (E Q : State → ℝ) : Prop :=
  ∀ U : State, InStateSpace U →
    ∃ dE dQ : State, HasFDerivAt E (dotCLM dE) U ∧ HasFDerivAt Q (dotCLM dQ) U ∧
      Matrix.vecMul dE (fluxJacobian U) = dQ

lemma isEntropyPair_iff (E Q : State → ℝ) :
    IsEntropyPair E Q ↔
      ∀ U : State, InStateSpace U →
        ∃ dE dQ : State, HasFDerivAt E (dotCLM dE) U ∧ HasFDerivAt Q (dotCLM dQ) U ∧
          Matrix.vecMul dE (fluxJacobian U) = dQ := Iff.rfl

/-- Any explicit Fréchet gradients of an entropy pair satisfy
$\nabla E(\mathbf{U})^\top \mathbf{DF}(\mathbf{U}) = \nabla Q(\mathbf{U})^\top$. -/
theorem IsEntropyPair.vecMul_fluxJacobian {E Q : State → ℝ} (hEQ : IsEntropyPair E Q)
    {U dE dQ : State} (hU : InStateSpace U)
    (hE : HasFDerivAt E (dotCLM dE) U) (hQ : HasFDerivAt Q (dotCLM dQ) U) :
    Matrix.vecMul dE (fluxJacobian U) = dQ := by
  obtain ⟨dE', dQ', hE', hQ', hcompat⟩ := hEQ U hU
  rwa [← dotCLM_injective (hE'.unique hE), ← dotCLM_injective (hQ'.unique hQ)]

/-- Smooth entropy conservation (`entropy`): any smooth solution $\mathbf{U}(x, t) \in
\mathcal{U}$ of $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ satisfies
$E(\mathbf{U})_t + Q(\mathbf{U})_x = 0$. -/
theorem smooth_entropy_conservation
    {E Q : State → ℝ} (hEQ : IsEntropyPair E Q) {U : ℝ → ℝ → State} {x t : ℝ} {Ut Ux : State}
    (hU : InStateSpace (U x t)) (hUt : HasDerivAt (fun s ↦ U x s) Ut t)
    (hUx : HasDerivAt (fun y ↦ U y t) Ux x) (hsol : Ut + fluxJacobian (U x t) *ᵥ Ux = 0) :
    deriv (fun s ↦ E (U x s)) t + deriv (fun y ↦ Q (U y t)) x = 0 := by
  obtain ⟨dE, dQ, hE, hQ, hcompat⟩ := hEQ (U x t) hU
  have hEt : deriv (fun s ↦ E (U x s)) t = dotProduct dE Ut := by
    simpa only [Function.comp_def, dotCLM_apply] using (hE.comp_hasDerivAt t hUt).deriv
  have hQx : deriv (fun y ↦ Q (U y t)) x = dotProduct dQ Ux := by
    simpa only [Function.comp_def, dotCLM_apply] using (hQ.comp_hasDerivAt x hUx).deriv
  rw [hEt, hQx, ← hcompat, ← Matrix.dotProduct_mulVec, ← dotProduct_add, hsol, dotProduct_zero]

/-! ### General $C^1$ family of entropy/entropy-flux pairs (`theo1`, `eq:entropyclass`) -/

/-- General family of entropies (`theo1`, Riemann-ratio parameterization):
$E(f,b,g,q) = \rho(fb) + \sqrt{fb}\,\mu(b/f) + \sqrt{gq}\,\nu(q/g) + \frac{1}{fb + gq}$. -/
def familyEntropy (rho mu nu : ℝ → ℝ) (U : State) : ℝ :=
  rho (U 0 * U 1) + Real.sqrt (U 0 * U 1) * mu (U 1 / U 0) +
    Real.sqrt (U 2 * U 3) * nu (U 3 / U 2) + 1 / (U 0 * U 1 + U 2 * U 3)

lemma familyEntropy_def (rho mu nu : ℝ → ℝ) (U : State) :
    familyEntropy rho mu nu U = rho (U 0 * U 1) + Real.sqrt (U 0 * U 1) * mu (U 1 / U 0) +
      Real.sqrt (U 2 * U 3) * nu (U 3 / U 2) + 1 / (U 0 * U 1 + U 2 * U 3) := by
  unfold familyEntropy; rfl

/-- General family of entropy fluxes (`theo1`, repaired `1/2` coefficients). -/
def familyEntropyFlux (psi mu nu : ℝ → ℝ) (U : State) : ℝ :=
  psi (U 0 * U 1) + (1 / 2 : ℝ) * (U 0 * U 1) ^ (3 / 2 : ℝ) * mu (U 1 / U 0) +
    (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3)) * Real.sqrt (U 2 * U 3) * nu (U 3 / U 2) -
    (3 / 2 : ℝ) * Real.log (U 0 * U 1 + U 2 * U 3) - (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3))

lemma familyEntropyFlux_def (psi mu nu : ℝ → ℝ) (U : State) :
    familyEntropyFlux psi mu nu U =
      psi (U 0 * U 1) + (1 / 2 : ℝ) * (U 0 * U 1) ^ (3 / 2 : ℝ) * mu (U 1 / U 0) +
        (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3)) * Real.sqrt (U 2 * U 3) * nu (U 3 / U 2) -
        (3 / 2 : ℝ) * Real.log (U 0 * U 1 + U 2 * U 3) -
        (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3)) := by unfold familyEntropyFlux; rfl

/-- Square-root ratio parameterization (`eq:entropyclass`) with $b/\sqrt{fb}$, $q/\sqrt{gq}$. -/
def familyEntropySqrt (rho muTilde nuTilde : ℝ → ℝ) (U : State) : ℝ :=
  rho (U 0 * U 1) + Real.sqrt (U 0 * U 1) * muTilde (U 1 / Real.sqrt (U 0 * U 1)) +
    Real.sqrt (U 2 * U 3) * nuTilde (U 3 / Real.sqrt (U 2 * U 3)) + 1 / (U 0 * U 1 + U 2 * U 3)

lemma familyEntropySqrt_def (rho muTilde nuTilde : ℝ → ℝ) (U : State) :
    familyEntropySqrt rho muTilde nuTilde U =
      rho (U 0 * U 1) + Real.sqrt (U 0 * U 1) * muTilde (U 1 / Real.sqrt (U 0 * U 1)) +
        Real.sqrt (U 2 * U 3) * nuTilde (U 3 / Real.sqrt (U 2 * U 3)) +
        1 / (U 0 * U 1 + U 2 * U 3) := by
  unfold familyEntropySqrt; rfl

/-- Square-root ratio flux parameterization (`eq:entropyclass` with repaired `1/2` factors). -/
def familyEntropyFluxSqrt (psi muTilde nuTilde : ℝ → ℝ) (U : State) : ℝ :=
  psi (U 0 * U 1) +
    (1 / 2 : ℝ) * (U 0 * U 1) ^ (3 / 2 : ℝ) * muTilde (U 1 / Real.sqrt (U 0 * U 1)) +
    (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3)) * Real.sqrt (U 2 * U 3) *
      nuTilde (U 3 / Real.sqrt (U 2 * U 3)) -
    (3 / 2 : ℝ) * Real.log (U 0 * U 1 + U 2 * U 3) - (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3))

lemma familyEntropyFluxSqrt_def (psi muTilde nuTilde : ℝ → ℝ) (U : State) :
    familyEntropyFluxSqrt psi muTilde nuTilde U =
      psi (U 0 * U 1) +
        (1 / 2 : ℝ) * (U 0 * U 1) ^ (3 / 2 : ℝ) * muTilde (U 1 / Real.sqrt (U 0 * U 1)) +
        (U 0 * U 1 + (1 / 2 : ℝ) * (U 2 * U 3)) * Real.sqrt (U 2 * U 3) *
          nuTilde (U 3 / Real.sqrt (U 2 * U 3)) -
        (3 / 2 : ℝ) * Real.log (U 0 * U 1 + U 2 * U 3) -
        (U 0 * U 1) / (2 * (U 0 * U 1 + U 2 * U 3)) := by
  unfold familyEntropyFluxSqrt; rfl

/-- Equivalence between `(b/f, q/g)` and `(b/√(fb), q/√(gq))` when
$\tilde\mu(y) = \mu(y^2)$ and $\tilde\nu(z) = \nu(z^2)$ on $(0, \infty)$. -/
theorem familyEntropy_reparameterization {rho psi mu nu muTilde nuTilde : ℝ → ℝ}
    (hmu : ∀ y > 0, muTilde y = mu (y ^ 2)) (hnu : ∀ z > 0, nuTilde z = nu (z ^ 2))
    {U : State} (hf : 0 < U 0) (hb : 0 < U 1) (hg : 0 < U 2) (hq : 0 < U 3) :
    familyEntropySqrt rho muTilde nuTilde U = familyEntropy rho mu nu U ∧
      familyEntropyFluxSqrt psi muTilde nuTilde U = familyEntropyFlux psi mu nu U := by
  have hfb : 0 < U 0 * U 1 := mul_pos hf hb; have hgq : 0 < U 2 * U 3 := mul_pos hg hq
  have hy : (U 1 / Real.sqrt (U 0 * U 1)) ^ 2 = U 1 / U 0 := by
    rw [div_pow, Real.sq_sqrt hfb.le]; field_simp [hf.ne', hb.ne']
  have hz : (U 3 / Real.sqrt (U 2 * U 3)) ^ 2 = U 3 / U 2 := by
    rw [div_pow, Real.sq_sqrt hgq.le]; field_simp [hg.ne', hq.ne']
  unfold familyEntropySqrt familyEntropyFluxSqrt
  rw [familyEntropy_def, familyEntropyFlux_def, hmu _ (div_pos hb (Real.sqrt_pos.mpr hfb)),
    hnu _ (div_pos hq (Real.sqrt_pos.mpr hgq)), hy, hz]; exact ⟨rfl, rfl⟩

/-- Explicit gradient $\nabla_{\mathbf{U}} E(\mathbf{U})$ of `familyEntropy`. -/
def gradFamilyEntropy (rho' mu mu' nu nu' : ℝ → ℝ) (U : State) : State :=
  let u := U 0 * U 1; let v := U 2 * U 3; let s := u + v
  let xi := U 1 / U 0; let tau := U 3 / U 2
  mkState
    (rho' u * U 1 + U 1 / (2 * Real.sqrt u) * mu xi - Real.sqrt u * (U 1 / U 0 ^ 2) * mu' xi -
      U 1 / s ^ 2)
    (rho' u * U 0 + U 0 / (2 * Real.sqrt u) * mu xi + Real.sqrt u * (1 / U 0) * mu' xi -
      U 0 / s ^ 2)
    (U 3 / (2 * Real.sqrt v) * nu tau - Real.sqrt v * (U 3 / U 2 ^ 2) * nu' tau - U 3 / s ^ 2)
    (U 2 / (2 * Real.sqrt v) * nu tau + Real.sqrt v * (1 / U 2) * nu' tau - U 2 / s ^ 2)

/-- Explicit gradient $\nabla_{\mathbf{U}} Q^*(\mathbf{U})$ of `familyEntropyFlux`. -/
def gradFamilyEntropyFlux (psi' mu mu' nu nu' : ℝ → ℝ) (U : State) : State :=
  let u := U 0 * U 1; let v := U 2 * U 3; let s := u + v
  let xi := U 1 / U 0; let tau := U 3 / U 2
  mkState
    (psi' u * U 1 + (3 / 4 : ℝ) * Real.sqrt u * U 1 * mu xi -
      (1 / 2 : ℝ) * u * Real.sqrt u * (U 1 / U 0 ^ 2) * mu' xi +
      U 1 * Real.sqrt v * nu tau - (3 / 2 : ℝ) * U 1 / s - U 1 * v / (2 * s ^ 2))
    (psi' u * U 0 + (3 / 4 : ℝ) * Real.sqrt u * U 0 * mu xi +
      (1 / 2 : ℝ) * u * Real.sqrt u * (1 / U 0) * mu' xi +
      U 0 * Real.sqrt v * nu tau - (3 / 2 : ℝ) * U 0 / s - U 0 * v / (2 * s ^ 2))
    ((u + v / 2) * (U 3 / (2 * Real.sqrt v)) * nu tau + (1 / 2 : ℝ) * U 3 * Real.sqrt v * nu tau -
      (u + v / 2) * Real.sqrt v * (U 3 / U 2 ^ 2) * nu' tau - (3 / 2 : ℝ) * U 3 / s +
      u * U 3 / (2 * s ^ 2))
    ((u + v / 2) * (U 2 / (2 * Real.sqrt v)) * nu tau + (1 / 2 : ℝ) * U 2 * Real.sqrt v * nu tau +
      (u + v / 2) * Real.sqrt v * (1 / U 2) * nu' tau - (3 / 2 : ℝ) * U 2 / s +
      u * U 2 / (2 * s ^ 2))

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private lemma hasFDerivAt_familyEntropy {rho mu nu : ℝ → ℝ} {U : State}
    (hf : 0 < U 0) (hb : 0 < U 1) (hg : 0 < U 2) (hq : 0 < U 3)
    (hrho : HasDerivAt rho (deriv rho (U 0 * U 1)) (U 0 * U 1))
    (hmu : HasDerivAt mu (deriv mu (U 1 / U 0)) (U 1 / U 0))
    (hnu : HasDerivAt nu (deriv nu (U 3 / U 2)) (U 3 / U 2)) :
    HasFDerivAt (familyEntropy rho mu nu)
      (dotCLM (gradFamilyEntropy (deriv rho) mu (deriv mu) nu (deriv nu) U)) U := by
  have hu : 0 < U 0 * U 1 := mul_pos hf hb; have hv : 0 < U 2 * U 3 := mul_pos hg hq
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := (add_pos hu hv).ne'
  have hdu := hasFDerivAt_mul_coords 0 1 U; have hdv := hasFDerivAt_mul_coords 2 3 U
  refine (((((hrho.comp_hasFDerivAt U hdu).add (((Real.hasDerivAt_sqrt hu.ne').comp_hasFDerivAt
    U hdu).mul (hmu.comp_hasFDerivAt U (hasFDerivAt_div_coords hf.ne')))).add
    (((Real.hasDerivAt_sqrt hv.ne').comp_hasFDerivAt U hdv).mul
      (hnu.comp_hasFDerivAt U (hasFDerivAt_div_coords hg.ne')))).add
    ((hasDerivAt_inv hs).comp_hasFDerivAt U (hdu.add hdv))).congr_of_eventuallyEq
    (f₁ := familyEntropy rho mu nu)
    (Filter.Eventually.of_forall fun _ ↦ by simp [familyEntropy_def])).congr_fderiv ?_
  ext w; simp only [gradFamilyEntropy, dotCLM_apply, dotProduct, Fin.sum_univ_four, mkState_zero,
    mkState_one, mkState_two, mkState_three, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, smul_eq_mul]
  field_simp [hf.ne', hg.ne', hs, (Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']; ring

private lemma hasFDerivAt_familyEntropyFlux {psi mu nu : ℝ → ℝ} {U : State}
    (hf : 0 < U 0) (hb : 0 < U 1) (hg : 0 < U 2) (hq : 0 < U 3)
    (hpsi : HasDerivAt psi (deriv psi (U 0 * U 1)) (U 0 * U 1))
    (hmu : HasDerivAt mu (deriv mu (U 1 / U 0)) (U 1 / U 0))
    (hnu : HasDerivAt nu (deriv nu (U 3 / U 2)) (U 3 / U 2)) :
    HasFDerivAt (familyEntropyFlux psi mu nu)
      (dotCLM (gradFamilyEntropyFlux (deriv psi) mu (deriv mu) nu (deriv nu) U)) U := by
  have hu : 0 < U 0 * U 1 := mul_pos hf hb; have hv : 0 < U 2 * U 3 := mul_pos hg hq
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := (add_pos hu hv).ne'
  have hdu := hasFDerivAt_mul_coords 0 1 U; have hdv := hasFDerivAt_mul_coords 2 3 U
  have hds := hdu.add hdv
  have ht2 := ((hdu.mul ((Real.hasDerivAt_sqrt hu.ne').comp_hasFDerivAt U hdu)).const_mul
    (1 / 2 : ℝ)).mul (hmu.comp_hasFDerivAt U (hasFDerivAt_div_coords hf.ne'))
  have ht3 := ((hdu.add (hdv.const_mul (1 / 2 : ℝ))).mul
    ((Real.hasDerivAt_sqrt hv.ne').comp_hasFDerivAt U hdv)).mul
    (hnu.comp_hasFDerivAt U (hasFDerivAt_div_coords hg.ne'))
  have ht4 := ((Real.hasDerivAt_log hs).comp_hasFDerivAt U hds).const_mul (3 / 2 : ℝ)
  have ht5 := hdu.mul
    ((hasDerivAt_inv (mul_ne_zero two_ne_zero hs)).comp_hasFDerivAt U (hds.const_mul 2))
  refine (((((hpsi.comp_hasFDerivAt U hdu).add ht2).add ht3).sub ht4).sub
    ht5).congr_of_eventuallyEq (f₁ := familyEntropyFlux psi mu nu) (by
      filter_upwards [(isOpen_lt continuous_const
        ((continuous_apply 0).mul (continuous_apply 1))).mem_nhds hu] with V hV
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply,
        familyEntropyFlux_def, rpow_three_halves_eq_mul_sqrt (show 0 ≤ V 0 * V 1 from hV.le),
        div_eq_mul_inv (V 0 * V 1)]) |>.congr_fderiv ?_
  ext w; simp only [gradFamilyEntropyFlux, dotCLM_apply, dotProduct, Fin.sum_univ_four,
    mkState_zero, mkState_one, mkState_two, mkState_three, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hf.ne', hg.ne', hs, (Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']
  ring_nf; simp only [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]; ring

private lemma vecMul_fluxJacobian (d U : State) :
    Matrix.vecMul d (fluxJacobian U) 0 =
      d 0 * (U 0 * U 1) + d 1 * ((1 / 2 : ℝ) * U 1 ^ 2) + U 1 * (U 2 * d 2 + U 3 * d 3) ∧
    Matrix.vecMul d (fluxJacobian U) 1 =
      d 0 * ((1 / 2 : ℝ) * U 0 ^ 2) + d 1 * (U 0 * U 1) + U 0 * (U 2 * d 2 + U 3 * d 3) ∧
    Matrix.vecMul d (fluxJacobian U) 2 =
      d 2 * (U 0 * U 1 + U 2 * U 3) + d 3 * ((1 / 2 : ℝ) * U 3 ^ 2) ∧
    Matrix.vecMul d (fluxJacobian U) 3 =
      d 2 * ((1 / 2 : ℝ) * U 2 ^ 2) + d 3 * (U 0 * U 1 + U 3 * U 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, fluxJacobian_apply] <;> ring

/-- **Theorem 4.3 (`theo1`)**: for differentiable $\rho, \mu, \nu, \psi$ on $(0, \infty)$ with
$\psi'(w) = \frac{3}{2} w \rho'(w)$, `(familyEntropy rho mu nu, familyEntropyFlux psi mu nu)` is
an entropy/entropy-flux pair on $\mathcal{U}$. -/
theorem familyEntropy_isEntropyPair {rho psi mu nu : ℝ → ℝ}
    (hrho : ∀ x > 0, DifferentiableAt ℝ rho x)
    (hpsi : ∀ x > 0, HasDerivAt psi ((3 / 2 : ℝ) * x * deriv rho x) x)
    (hmu : ∀ x > 0, DifferentiableAt ℝ mu x) (hnu : ∀ x > 0, DifferentiableAt ℝ nu x) :
    IsEntropyPair (familyEntropy rho mu nu) (familyEntropyFlux psi mu nu) := by
  intro U hU; rw [inStateSpace_iff] at hU; rcases hU with ⟨hf, hb, hg, hq, _⟩
  have hu : 0 < U 0 * U 1 := mul_pos hf hb; have hv : 0 < U 2 * U 3 := mul_pos hg hq
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := (add_pos hu hv).ne'
  have hpsid := hpsi (U 0 * U 1) hu; have hpsi_eq := hpsid.deriv
  set dE := gradFamilyEntropy (deriv rho) mu (deriv mu) nu (deriv nu) U
  set dQ := gradFamilyEntropyFlux (deriv psi) mu (deriv mu) nu (deriv nu) U
  refine ⟨dE, dQ,
    hasFDerivAt_familyEntropy hf hb hg hq (hrho _ hu).hasDerivAt
      (hmu _ (div_pos hb hf)).hasDerivAt (hnu _ (div_pos hq hg)).hasDerivAt,
    hasFDerivAt_familyEntropyFlux hf hb hg hq (hpsid.deriv ▸ hpsid)
      (hmu _ (div_pos hb hf)).hasDerivAt (hnu _ (div_pos hq hg)).hasDerivAt, ?_⟩
  have hr1 : Real.sqrt (U 1 * U 0) ^ 2 = U 1 * U 0 := Real.sq_sqrt (by positivity)
  have hr2 : Real.sqrt (U 3 * U 2) ^ 2 = U 3 * U 2 := Real.sq_sqrt (by positivity)
  have h23 : U 2 * dE 2 + U 3 * dE 3 =
      Real.sqrt (U 2 * U 3) * nu (U 3 / U 2) - 2 * (U 2 * U 3) / (U 0 * U 1 + U 2 * U 3) ^ 2 := by
    simp only [dE, gradFamilyEntropy, mkState_two, mkState_three]
    field_simp [hg.ne', hs, (Real.sqrt_pos.mpr hv).ne']; ring_nf; rw [hr2]; ring
  obtain ⟨vm0, vm1, vm2, vm3⟩ := vecMul_fluxJacobian dE U
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (first | rw [vm0, h23] | rw [vm1, h23] | rw [vm2] | rw [vm3]) <;>
    (simp only [dE, dQ, gradFamilyEntropy, gradFamilyEntropyFlux, mkState_zero, mkState_one,
      mkState_two, mkState_three, hpsi_eq]
     field_simp [hf.ne', hg.ne', hs, (Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']
     ring_nf; first | (rw [hr1]; ring) | (rw [hr2]; ring))

/-- **Theorem 4.3 (`theo1`, $C^1(0, \infty)$ statement)**. -/
theorem familyEntropy_isEntropyPair_of_contDiffOn {rho psi mu nu : ℝ → ℝ}
    (hrho : ContDiffOn ℝ 1 rho (Set.Ioi 0))
    (hpsi : ∀ x > 0, HasDerivAt psi ((3 / 2 : ℝ) * x * deriv rho x) x)
    (hmu : ContDiffOn ℝ 1 mu (Set.Ioi 0)) (hnu : ContDiffOn ℝ 1 nu (Set.Ioi 0)) :
    IsEntropyPair (familyEntropy rho mu nu) (familyEntropyFlux psi mu nu) :=
  let d (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) (x : ℝ) (hx : 0 < x) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)
  familyEntropy_isEntropyPair (d rho hrho) hpsi (d mu hmu) (d nu hnu)

/-- **Theorem 4.3 (`theo1`, square-root ratio form `eq:entropyclass`)**: for differentiable
$\rho, \tilde\mu, \tilde\nu, \psi$ on $(0, \infty)$ with $\psi'(w) = \frac{3}{2} w \rho'(w)$,
`(familyEntropySqrt rho muTilde nuTilde, familyEntropyFluxSqrt psi muTilde nuTilde)` is an
entropy/entropy-flux pair on $\mathcal{U}$. -/
theorem familyEntropySqrt_isEntropyPair {rho psi muTilde nuTilde : ℝ → ℝ}
    (hrho : ∀ x > 0, DifferentiableAt ℝ rho x)
    (hpsi : ∀ x > 0, HasDerivAt psi ((3 / 2 : ℝ) * x * deriv rho x) x)
    (hmu : ∀ x > 0, DifferentiableAt ℝ muTilde x)
    (hnu : ∀ x > 0, DifferentiableAt ℝ nuTilde x) :
    IsEntropyPair (familyEntropySqrt rho muTilde nuTilde)
      (familyEntropyFluxSqrt psi muTilde nuTilde) := by
  let mu : ℝ → ℝ := fun x ↦ muTilde (Real.sqrt x)
  let nu : ℝ → ℝ := fun x ↦ nuTilde (Real.sqrt x)
  have hmu' : ∀ x > 0, DifferentiableAt ℝ mu x := fun x hx ↦
    (hmu _ (Real.sqrt_pos.mpr hx)).comp x (Real.hasDerivAt_sqrt hx.ne').differentiableAt
  have hnu' : ∀ x > 0, DifferentiableAt ℝ nu x := fun x hx ↦
    (hnu _ (Real.sqrt_pos.mpr hx)).comp x (Real.hasDerivAt_sqrt hx.ne').differentiableAt
  have hfam := familyEntropy_isEntropyPair hrho hpsi hmu' hnu'
  rw [isEntropyPair_iff] at hfam ⊢
  intro U hU
  obtain ⟨dE, dQ, hE, hQ, hc⟩ := hfam U hU
  refine ⟨dE, dQ, hE.congr_of_eventuallyEq ?_, hQ.congr_of_eventuallyEq ?_, hc⟩ <;>
    filter_upwards [isOpen_inStateSpace.mem_nhds hU] with V hV <;>
    rcases (inStateSpace_iff _).mp hV with ⟨hf, hb, hg, hq, _⟩
  · exact (familyEntropy_reparameterization (psi := psi)
      (fun y hy ↦ by simp only [mu, Real.sqrt_sq hy.le])
      (fun z hz ↦ by simp only [nu, Real.sqrt_sq hz.le]) hf hb hg hq).1
  · exact (familyEntropy_reparameterization (rho := rho)
      (fun y hy ↦ by simp only [mu, Real.sqrt_sq hy.le])
      (fun z hz ↦ by simp only [nu, Real.sqrt_sq hz.le]) hf hb hg hq).2

/-- **Theorem 4.3 (`theo1`, square-root ratio $C^1(0, \infty)$ statement)**. -/
theorem familyEntropySqrt_isEntropyPair_of_contDiffOn {rho psi muTilde nuTilde : ℝ → ℝ}
    (hrho : ContDiffOn ℝ 1 rho (Set.Ioi 0))
    (hpsi : ∀ x > 0, HasDerivAt psi ((3 / 2 : ℝ) * x * deriv rho x) x)
    (hmu : ContDiffOn ℝ 1 muTilde (Set.Ioi 0)) (hnu : ContDiffOn ℝ 1 nuTilde (Set.Ioi 0)) :
    IsEntropyPair (familyEntropySqrt rho muTilde nuTilde)
      (familyEntropyFluxSqrt psi muTilde nuTilde) :=
  let d (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) (x : ℝ) (hx : 0 < x) :=
    (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)
  familyEntropySqrt_isEntropyPair (d rho hrho) hpsi (d muTilde hmu) (d nuTilde hnu)

/-! ### Riemann-invariant coordinates and transformed relations (`eq: 4.6Relations`) -/

/-- The Riemann-invariant image domain $\mathcal{W}$ is open in $\mathbb{R}^4$. -/
theorem isOpen_inRiemannSpace : IsOpen {W : State | InRiemannSpace W} := by
  rw [show {W : State | InRiemannSpace W} = {W : State | (0 : ℝ) < W 0} ∩
      ({W : State | (0 : ℝ) < W 1} ∩ ({W : State | (0 : ℝ) < W 2} ∩
        {W : State | 2 * (W 1) ^ (3 / 4 : ℝ) < W 3})) by ext W; simp [inRiemannSpace_iff]]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt continuous_const (continuous_apply 1)).inter <|
      (isOpen_lt continuous_const (continuous_apply 2)).inter <| isOpen_lt (continuous_const.mul
        ((continuous_apply 1).rpow_const fun _ ↦ Or.inr (by norm_num))) (continuous_apply 3)

private lemma phi_lt_phi_of_lt {u v1 v2 : ℝ} (hu : 0 < u) (hv1 : u < v1) (h12 : v1 < v2) :
    (u + v1) / v1 ^ (1 / 4 : ℝ) < (u + v2) / v2 ^ (1 / 4 : ℝ) := by
  have h1 : 0 < v1 := lt_trans hu hv1; have h2 : 0 < v2 := lt_trans h1 h12
  set a := u ^ (1 / 4 : ℝ); set c1 := v1 ^ (1 / 4 : ℝ); set c2 := v2 ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hu _
  have hc1 : 0 < c1 := Real.rpow_pos_of_pos h1 _; have hc2 : 0 < c2 := Real.rpow_pos_of_pos h2 _
  have hac1 : a < c1 := Real.rpow_lt_rpow hu.le hv1 (by norm_num)
  have hc12 : c1 < c2 := Real.rpow_lt_rpow h1.le h12 (by norm_num)
  have h4 : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := fun hx ↦ by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx]; norm_num
  rw [div_lt_div_iff₀ hc1 hc2, ← h4 hu.le, ← h4 h1.le, ← h4 h2.le]
  have : a ^ 4 < c1 * c2 * (c1 ^ 2 + c1 * c2 + c2 ^ 2) := by
    nlinarith [sq_pos_of_pos ha, mul_pos hc1 hc2, show a ^ 2 < c1 * c2 by nlinarith,
      show 3 * a ^ 2 < c1 ^ 2 + c1 * c2 + c2 ^ 2 by nlinarith]
  nlinarith [sub_pos.mpr hc12]

/-- Continuity of `W ↦ solveV (W 1) (W 3)` on $\mathcal{W}$. -/
theorem continuousAt_solveV_on_riemannSpace {W : State} (hW : InRiemannSpace W) :
    ContinuousAt (fun V : State ↦ solveV (V 1) (V 3)) W := by
  rw [Metric.continuousAt_iff]; intro eps heps
  have hW' := hW; rw [inRiemannSpace_iff] at hW; rcases hW with ⟨_, hu, _, heta⟩
  obtain ⟨huv, heq⟩ := solveV_spec hu heta
  set v0 := solveV (W 1) (W 3); set delta := min (eps / 2) ((v0 - W 1) / 2)
  have hdelta : 0 < delta := lt_min (half_pos heps) (half_pos (sub_pos.mpr huv))
  set v1 := v0 - delta; set v2 := v0 + delta
  have hv1_u : W 1 < v1 := by have : delta ≤ (v0 - W 1) / 2 := min_le_right _ _; linarith
  have hm1 : (W 1 + v1) / v1 ^ (1 / 4 : ℝ) < W 3 := heq ▸ phi_lt_phi_of_lt hu hv1_u (by linarith)
  have hm2 : W 3 < (W 1 + v2) / v2 ^ (1 / 4 : ℝ) := heq ▸ phi_lt_phi_of_lt hu huv (by linarith)
  let g := fun (c : ℝ) (V : State) ↦ (V 1 + c) / c ^ (1 / 4 : ℝ)
  have hg : ∀ c, Continuous (g c) := fun _ ↦
    ((continuous_apply 1).add continuous_const).div_const _
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (isOpen_inRiemannSpace.mem_nhds hW') (Filter.inter_mem
      ((isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hv1_u)
      (Filter.inter_mem ((isOpen_lt (hg v1) (continuous_apply 3)).mem_nhds hm1)
        ((isOpen_lt (continuous_apply 3) (hg v2)).mem_nhds hm2)))
  refine ⟨r, hr, fun {V} hV ↦ ?_⟩
  obtain ⟨(hVW : InRiemannSpace V), (hV1 : V 1 < v1), (hVp1 : g v1 V < V 3),
    (hVp2 : V 3 < g v2 V)⟩ := hrsub hV
  rw [inRiemannSpace_iff] at hVW; have hVs := solveV_spec hVW.2.1 hVW.2.2.2
  have hlt1 : v1 < solveV (V 1) (V 3) := by
    by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with h | h
    · simp only [g] at hVp1; exact lt_irrefl _ (by rwa [← h, hVs.2] at hVp1)
    · have := phi_lt_phi_of_lt hVW.2.1 hVs.1 h
      rw [hVs.2] at this; simp only [g] at hVp1; linarith
  have hlt2 : solveV (V 1) (V 3) < v2 := by
    by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with h | h
    · simp only [g] at hVp2; exact lt_irrefl _ (by rwa [h, hVs.2] at hVp2)
    · have := phi_lt_phi_of_lt hVW.2.1 (lt_trans hV1 (by linarith)) h
      rw [hVs.2] at this; simp only [g] at hVp2; linarith
  rw [Real.dist_eq, abs_lt]; have : delta ≤ eps / 2 := min_le_left _ _; constructor <;> linarith

/-- Continuity of $\mathbf{U}(\mathbf{W})$ on $\mathcal{W}$. -/
theorem continuousAt_invRiemannInvMap {W : State} (hW : InRiemannSpace W) :
    ContinuousAt invRiemannInvMap W := by
  have hW' := hW; rw [inRiemannSpace_iff] at hW; rw [continuousAt_pi]; intro i
  have hc : ∀ (k : Fin 4) (g : State → ℝ), ContinuousAt g W →
      (∀ V, invRiemannInvMap V k = g V) → ContinuousAt (fun V ↦ invRiemannInvMap V k) W :=
    fun _ _ hg heq ↦ hg.congr (Filter.Eventually.of_forall fun V ↦ (heq V).symm)
  fin_cases i
  · exact hc 0 _ (((continuousAt_apply 1 W).div (continuousAt_apply 0 W) hW.1.ne').sqrt)
      invRiemannInvMap_zero
  · exact hc 1 _ ((continuousAt_apply 1 W).mul (continuousAt_apply 0 W)).sqrt invRiemannInvMap_one
  · exact hc 2 _ (((continuousAt_solveV_on_riemannSpace hW').div (continuousAt_apply 2 W)
      hW.2.2.1.ne').sqrt) invRiemannInvMap_two
  · exact hc 3 _ (((continuousAt_solveV_on_riemannSpace hW').mul (continuousAt_apply 2 W)).sqrt)
      invRiemannInvMap_three

/-- Invertible continuous linear derivative of $\mathbf{W}$ at $\mathbf{U} \in \mathcal{U}$. -/
def riemannInvCLE {U : State} (hU : InStateSpace U) : State ≃L[ℝ] State :=
  let J := riemannInvJacobian U
  have hdet : IsUnit J.det := isUnit_iff_ne_zero.mpr (riemannInvJacobian_det hU).2.ne'
  (LinearEquiv.ofLinearMap (Matrix.toLin' J) (Matrix.toLin' J⁻¹)
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet])
    (LinearMap.ext fun _ ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet])).toContinuousLinearEquiv

/-- Exact Fréchet derivative of $\mathbf{U}(\mathbf{W})$ on $\mathcal{W}$. -/
theorem hasFDerivAt_invRiemannInvMap {W : State} (hW : InRiemannSpace W) :
    HasFDerivAt invRiemannInvMap
      ((riemannInvCLE (invRiemannInvMap_mem_inStateSpace hW)).symm : State →L[ℝ] State) W := by
  have hU := invRiemannInvMap_mem_inStateSpace hW
  refine HasFDerivAt.of_local_left_inverse (continuousAt_invRiemannInvMap hW)
    ((hasFDerivAt_riemannInvMap hU).congr_fderiv (by ext v i; rfl)) <| by
      filter_upwards [isOpen_inRiemannSpace.mem_nhds hW] with V hV
      exact riemannInvMap_invRiemannInvMap hV

private lemma riemannInvCLE_apply_coord {U : State} (hU : InStateSpace U) (v : State)
    (i : Fin 4) :
    (riemannInvCLE hU) v i =
      match i with
      | 0 => dotProduct (gradRiemannInv1 U) v | 1 => dotProduct (gradRiemannInv2 U) v
      | 2 => dotProduct (gradRiemannInv3 U) v | 3 => dotProduct (gradRiemannInv4 U) v := by
  have hc := (proj4 i).hasFDerivAt.comp U ((hasFDerivAt_riemannInvMap hU).congr_fderiv
    (by ext w j; rfl) :
      HasFDerivAt riemannInvMap ((riemannInvCLE hU : State ≃L[ℝ] State) : State →L[ℝ] State) U)
  have hdot : ∀ {g f}, (∀ V, riemannInvMap V i = f V) → HasFDerivAt f (dotCLM g) U →
      (riemannInvCLE hU) v i = dotProduct g v := fun hf hg ↦ by
    simpa [dotCLM_apply] using congrArg (fun φ : State →L[ℝ] ℝ ↦ φ v)
      (hc.unique (hg.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun V ↦ by simp [hf V]))
  fin_cases i <;> first
    | exact hdot riemannInvMap_zero (hasFDerivAt_riemannInv1 hU)
    | exact hdot riemannInvMap_one (hasFDerivAt_riemannInv2 U)
    | exact hdot riemannInvMap_two (hasFDerivAt_riemannInv3 hU)
    | exact hdot riemannInvMap_three (hasFDerivAt_riemannInv4 hU)

theorem riemannInvCLE_symm_single {U : State} (hU : InStateSpace U) (k : Fin 4) :
    (riemannInvCLE hU).symm (Pi.single k 1) = match k with
      | 0 => (1 / dotProduct (gradRiemannInv1 U) (rightEigenvector1 U)) • rightEigenvector1 U
      | 1 => (1 / dotProduct (gradRiemannInv2 U) (rightEigenvector2 U)) • rightEigenvector2 U
      | 2 => (1 / dotProduct (gradRiemannInv3 U) (rightEigenvector3 U)) • rightEigenvector3 U
      | 3 =>
        (1 / dotProduct (gradRiemannInv4 U) (rightEigenvector4 U)) • rightEigenvector4 U := by
  obtain ⟨⟨_, hd0, o01, o02, o03⟩, ⟨o10, _, hd1, o12, o13⟩,
    ⟨o20, o21, _, hd2, o23⟩, ⟨o30, o31, o32, _, hd3⟩⟩ := riemannInv_biorthogonal hU
  apply (riemannInvCLE hU).injective; rw [ContinuousLinearEquiv.apply_symm_apply]
  ext i; rw [riemannInvCLE_apply_coord hU _ i]
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.single_apply,
      dotProduct_smul, smul_eq_mul, o01, o02, o03, o10, o12, o13, o20, o21, o23, o30, o31, o32,
      mul_zero, Fin.reduceEq, ↓reduceIte] <;>
    first | exact (one_div_mul_cancel hd0.ne').symm | exact (one_div_mul_cancel hd1.ne).symm |
      exact (one_div_mul_cancel hd2.ne').symm | exact (one_div_mul_cancel hd3.ne').symm

private lemma hasDerivAt_comp_update {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {g : State → α} {g' : State →L[ℝ] α} {W : State} (hg : HasFDerivAt g g' W) (k : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ g (Function.update W k t)) (g' (Pi.single k 1)) (W k) := by
  have hu : HasDerivAt (fun t : ℝ ↦ Function.update W k t) (Pi.single k 1) (W k) := by
    rw [show (fun t : ℝ ↦ Function.update W k t) = fun t ↦ W + (t - W k) • Pi.single k (1 : ℝ)
      by funext t; ext i; by_cases hi : i = k <;> simp [hi]]
    simpa using (((hasDerivAt_id (W k)).sub_const (W k)).smul_const _).const_add W
  exact (by rwa [Function.update_eq_self] :
    HasFDerivAt g g' (Function.update W k (W k))).comp_hasDerivAt (W k) hu

private lemma invRiemannInvMap_mul_zero_one {V : State} (hV : InRiemannSpace V) :
    invRiemannInvMap V 0 * invRiemannInvMap V 1 = V 1 := by
  simpa [riemannInvMap_one, riemannInv2_apply] using
    congrFun (riemannInvMap_invRiemannInvMap hV) 1

private lemma invRiemannInvMap_mul_two_three {V : State} (hV : InRiemannSpace V) :
    invRiemannInvMap V 2 * invRiemannInvMap V 3 = solveV (V 1) (V 3) := by
  rw [inRiemannSpace_iff] at hV; have hv := lt_trans hV.2.1 (solveV_spec hV.2.1 hV.2.2.2).1
  have htau0 : V 2 ≠ 0 := hV.2.2.1.ne'; simp only [invRiemannInvMap_two, invRiemannInvMap_three]
  rw [← Real.sqrt_mul (div_pos hv hV.2.2.1).le, show solveV (V 1) (V 3) / V 2 *
    (solveV (V 1) (V 3) * V 2) = solveV (V 1) (V 3) ^ 2 by field_simp, Real.sqrt_sq hv.le]

/-- Transformed compatibility relations (`eq: 4.6Relations`) at $\mathbf{W} \in \mathcal{W}$:
$Q_\xi = \frac{u}{2} E_\xi$, $Q_u = \frac{3u}{2} E_u$,
$Q_\tau = (u + \frac{v}{2}) E_\tau$, $Q_\eta = (u + \frac{3v}{2}) E_\eta$. -/
theorem rtransformed_entropy_relations {E Q : State → ℝ} (hEQ : IsEntropyPair E Q)
    {W : State} (hW : InRiemannSpace W) :
    let u := W 1; let v := solveV (W 1) (W 3)
    deriv (fun t ↦ Q (invRiemannInvMap (Function.update W 0 t))) (W 0) =
      (u / 2) * deriv (fun t ↦ E (invRiemannInvMap (Function.update W 0 t))) (W 0) ∧
    deriv (fun t ↦ Q (invRiemannInvMap (Function.update W 1 t))) (W 1) =
      (3 * u / 2) * deriv (fun t ↦ E (invRiemannInvMap (Function.update W 1 t))) (W 1) ∧
    deriv (fun t ↦ Q (invRiemannInvMap (Function.update W 2 t))) (W 2) =
      (u + v / 2) * deriv (fun t ↦ E (invRiemannInvMap (Function.update W 2 t))) (W 2) ∧
    deriv (fun t ↦ Q (invRiemannInvMap (Function.update W 3 t))) (W 3) =
      (u + 3 * v / 2) * deriv (fun t ↦ E (invRiemannInvMap (Function.update W 3 t))) (W 3) := by
  dsimp only; set U := invRiemannInvMap W
  have hU : InStateSpace U := invRiemannInvMap_mem_inStateSpace hW
  obtain ⟨dE, dQ, hE, hQ, hcompat⟩ := hEQ U hU; have hinv := hasFDerivAt_invRiemannInvMap hW
  have hu_eq : U 0 * U 1 = W 1 := invRiemannInvMap_mul_zero_one hW
  have hv_eq : U 2 * U 3 = solveV (W 1) (W 3) := invRiemannInvMap_mul_two_three hW
  have hder : ∀ (k : Fin 4) {F : State → ℝ} {dF : State}, HasFDerivAt F (dotCLM dF) U →
      deriv (fun t ↦ F (invRiemannInvMap (Function.update W k t))) (W k) =
        dotProduct dF ((riemannInvCLE hU).symm (Pi.single k 1)) := fun k {F dF} hF ↦ by
    simpa only [Function.comp_def, dotCLM_apply, ContinuousLinearEquiv.coe_coe] using
      ((show HasFDerivAt F (dotCLM dF) (invRiemannInvMap (Function.update W k (W k))) by
        rwa [Function.update_eq_self]).comp_hasDerivAt (W k)
          (hasDerivAt_comp_update hinv k)).deriv
  have hpart : ∀ (k : Fin 4) (lam c : ℝ) (r : State),
      (riemannInvCLE hU).symm (Pi.single k 1) = c • r → fluxJacobian U *ᵥ r = lam • r →
      deriv (fun t ↦ Q (invRiemannInvMap (Function.update W k t))) (W k) =
        lam * deriv (fun t ↦ E (invRiemannInvMap (Function.update W k t))) (W k) := by
    intro k lam c r hsym heig
    rw [hder k hQ, hder k hE, hsym, ← hcompat, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← Matrix.dotProduct_mulVec, heig, dotProduct_smul, smul_eq_mul]; ring
  obtain ⟨he1, he2, he3, he4⟩ := fluxJacobian_mulVec_rightEigenvector hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hpart 0 _ _ _ (riemannInvCLE_symm_single hU 0) he1 using 2
    rw [eigenval1_apply, mul_assoc, hu_eq]; ring
  · convert hpart 1 _ _ _ (riemannInvCLE_symm_single hU 1) he2 using 2
    rw [eigenval2_apply, mul_assoc, hu_eq]; ring
  · convert hpart 2 _ _ _ (riemannInvCLE_symm_single hU 2) he3 using 2
    rw [eigenval3_apply, hu_eq, mul_assoc, hv_eq]; ring
  · convert hpart 3 _ _ _ (riemannInvCLE_symm_single hU 3) he4 using 2
    rw [eigenval4_apply, hu_eq, mul_assoc, hv_eq]; ring

/-- Implicit partial derivatives of $v(u, \eta) = \mathrm{solveV}(u, \eta)$:
$v_u = \frac{4v}{u - 3v}$ and $v_\eta = \frac{v^{5/4}}{\frac{3}{4}v - \frac{1}{4}u}$. -/
theorem hasDerivAt_solveV_partial {W : State} (hW : InRiemannSpace W) :
    let v := solveV (W 1) (W 3)
    HasDerivAt (fun u' ↦ solveV u' (W 3)) (4 * v / (W 1 - 3 * v)) (W 1) ∧
      HasDerivAt (fun eta' ↦ solveV (W 1) eta')
        (v ^ (5 / 4 : ℝ) / ((3 / 4 : ℝ) * v - (1 / 4 : ℝ) * W 1)) (W 3) := by
  dsimp only; set U := invRiemannInvMap W
  have hU : InStateSpace U := invRiemannInvMap_mem_inStateSpace hW
  have hU' := hU; rw [inStateSpace_iff] at hU'; rcases hU' with ⟨_, _, hg, hq, _⟩
  have hinv := hasFDerivAt_invRiemannInvMap hW
  have hdiff_ne : U 0 * U 1 - 3 * U 2 * U 3 ≠ 0 := by have := mul_pos hg hq; linarith
  have hu_eq : U 0 * U 1 = W 1 := invRiemannInvMap_mul_zero_one hW
  have hv_eq : U 2 * U 3 = solveV (W 1) (W 3) := invRiemannInvMap_mul_two_three hW
  have hfv := (((proj4 2).hasFDerivAt.comp W hinv).mul
    ((proj4 3).hasFDerivAt.comp W hinv)).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ solveV (V 1) (V 3))
    (by filter_upwards [isOpen_inRiemannSpace.mem_nhds hW] with V hV
        exact (invRiemannInvMap_mul_two_three hV).symm)
  have hd_u := (hasDerivAt_comp_update hfv 1).congr_of_eventuallyEq
    (f₁ := fun u' ↦ solveV u' (W 3)) (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hd_eta := (hasDerivAt_comp_update hfv 3).congr_of_eventuallyEq
    (f₁ := fun eta' ↦ solveV (W 1) eta') (Filter.Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨_, ⟨_, d1, _, _, _⟩, _, ⟨_, _, _, d3, _⟩⟩ := riemannInv_biorthogonal hU
  have hWU : invRiemannInvMap W = U := rfl
  refine ⟨hd_u.congr_deriv ?_, hd_eta.congr_deriv ?_⟩
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul,
      riemannInvCLE_symm_single hU 1, Pi.smul_apply, hWU]
    rw [d1, ← hv_eq, ← hu_eq]; simp only [rightEigenvector2_apply, mkState_two, mkState_three]
    field_simp [hq.ne', hdiff_ne]; ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, smul_eq_mul,
      riemannInvCLE_symm_single hU 3, Pi.smul_apply, hWU]
    rw [d3, ← hv_eq, ← hu_eq]; simp only [rightEigenvector4_apply, mkState_two, mkState_three]
    have hr5 : (U 3 * U 2) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hq hg) _).ne'
    rw [show (U 2 * U 3) ^ (5 / 4 : ℝ) = (U 3 * U 2) ^ (5 / 4 : ℝ) by rw [mul_comm],
      show (3 / 4 : ℝ) * (U 2 * U 3) - (1 / 4 : ℝ) * (U 0 * U 1) =
        -(U 0 * U 1 - 3 * U 2 * U 3) / 4 by ring]
    field_simp [hq.ne', hg.ne', hdiff_ne, hr5]; ring

end Papers.arxiv_2502_17205
