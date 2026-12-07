module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2508_00775.Nonsmooth

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Condensed Linear-Quadratic Model Predictive Control Instantiation

This module formalizes the finite-horizon linear-quadratic Model Predictive Control (MPC) condensed
quadratic-program reformulation, box input constraints, and double-integrator instantiation from
Section 4.3 of Andrea Martin, Ian R. Manchester, and Luca Furieri, *Learning to Optimize with
Guarantees: A Complete Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».mpcRollout`, `Papers.«arxiv-2508.00775».mpcStateMap`,
  `Papers.«arxiv-2508.00775».mpcControlMap`: open-loop discrete-time state rollout
  $x_{k+1} = A x_k + B u_k$, condensed free-response operator $\mathbf{F}$, and forced-response
  Markov convolution operator $\mathbf{G}$.
* `Papers.«arxiv-2508.00775».mpcCondensedObj`,
  `Papers.«arxiv-2508.00775».mpcCondensedObj_eq_quad_expansion`,
  `Papers.«arxiv-2508.00775».mpcCondensedObj_eq_unrolled_cost`, and
  `Papers.«arxiv-2508.00775».mpcCondensedObj_mem_stronglyConvexSmoothClass`: condensed objective
  $J_{x_0}(\mathbf{u}) = \|\mathbf{F} x_0 + \mathbf{G} \mathbf{u}\|^2 + \|\mathbf{u}\|^2$, its
  exact expanded quadratic form, equivalence with the unrolled stage-plus-terminal quadratic cost,
  and uniform membership in `StronglyConvexSmoothClass` with $\mu = 2$ and
  $\beta = 2 (1 + \|\mathbf{G}\|^2)$.
* `Papers.«arxiv-2508.00775».mpcBoxNormals`, `Papers.«arxiv-2508.00775».mpcBoxBounds`,
  `Papers.«arxiv-2508.00775».doubleIntegratorA`, `Papers.«arxiv-2508.00775».doubleIntegratorB`, and
  `Papers.«arxiv-2508.00775».doubleIntegrator_mpc_instantiation`: polyhedral box actuation
  constraints $\|\mathbf{u}\|_\infty \le r$, double-integrator state-space matrices, and the full
  projected gradient descent characterization for horizon $T = 20$ and actuation bound $r = 0.25$.

## Source correspondence

* Section 4.3, equations (21)–(23) (`main.tex`, lines 443–490): `mpcRollout`, `mpcStateMap`,
  `mpcControlMap`, `mpcCondensedObj`, `mpcCondensedObj_eq_quad_expansion`,
  `mpcCondensedObj_eq_unrolled_cost`, `mpcCondensedObj_mem_stronglyConvexSmoothClass`,
  `mpcBoxNormals`, `mpcBoxBounds`, `doubleIntegratorA`, `doubleIntegratorB`, and
  `doubleIntegrator_mpc_instantiation`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_00775

/-- Finite-horizon open-loop linear state rollout $x_{k+1} = A x_k + B u_k$ over `Fin (T + 1)`. -/
noncomputable def mpcRollout (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T + 1)) : EuclideanSpace ℝ (Fin 2) :=
  Nat.rec x₀ (fun k xk ↦ A xk + (if hk : k < T then u ⟨k, hk⟩ else 0) • B) i.1

/-- Unfolding equation for `mpcRollout`. -/
theorem mpcRollout_def (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T + 1)) :
    mpcRollout A B T x₀ u i =
      Nat.rec x₀ (fun k xk ↦ A xk + (if hk : k < T then u ⟨k, hk⟩ else 0) • B) i.1 := rfl

private theorem mpcRollout_natRec_linear
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (c₁ c₂ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (u₁ u₂ : EuclideanSpace ℝ (Fin T)) :
    ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ EuclideanSpace ℝ (Fin 2)) (c₁ • x₁ + c₂ • x₂)
          (fun j xj ↦ A xj + (if hj : j < T then (c₁ • u₁ + c₂ • u₂) ⟨j, hj⟩ else 0) • B) k =
        c₁ • Nat.rec x₁ (fun j xj ↦ A xj + (if hj : j < T then u₁ ⟨j, hj⟩ else 0) • B) k +
          c₂ • Nat.rec x₂ (fun j xj ↦ A xj + (if hj : j < T then u₂ ⟨j, hj⟩ else 0) • B) k
  | 0 => rfl
  | k + 1 => by
    dsimp only
    rw [mpcRollout_natRec_linear A B T c₁ c₂ x₁ x₂ u₁ u₂ k, map_add, map_smul, map_smul]
    split_ifs with hk
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; module
    · simp only [zero_smul, add_zero]

/-- Initial condition `mpcRollout A B T x₀ u 0 = x₀`. -/
@[simp, grind =]
theorem mpcRollout_zero (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) :
    mpcRollout A B T x₀ u 0 = x₀ := rfl

/-- One-step dynamics
`mpcRollout A B T x₀ u t.succ = A (mpcRollout A B T x₀ u t.castSucc) + u t • B` for `t : Fin T`. -/
@[simp, grind =]
theorem mpcRollout_succ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) (t : Fin T) :
    mpcRollout A B T x₀ u t.succ = A (mpcRollout A B T x₀ u t.castSucc) + u t • B := by
  change A (mpcRollout A B T x₀ u t.castSucc) + (if hk : t.1 < T then u ⟨t.1, hk⟩ else 0) • B = _
  simp [t.2]

/-- Condensed free-response state operator $\mathbf{F} : \mathbb{R}^2 \to (\mathbb{R}^2)^{T+1}$. -/
noncomputable def mpcStateMap (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] PiLp 2 (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x₀ ↦ WithLp.toLp 2 (mpcRollout A B T x₀ 0)
      map_add' := fun x₁ x₂ ↦ by
        ext i j
        have h := congrArg (fun v ↦ v j) (mpcRollout_natRec_linear A B T 1 1 x₁ x₂ 0 0 i.1)
        simpa [mpcRollout] using h
      map_smul' := fun c x ↦ by
        ext i j
        have h := congrArg (fun v ↦ v j) (mpcRollout_natRec_linear A B T c 0 x 0 0 0 i.1)
        simpa [mpcRollout] using h }

/-- Condensed forced-response Markov operator
$\mathbf{G} : \mathbb{R}^T \to (\mathbb{R}^2)^{T+1}$. -/
noncomputable def mpcControlMap (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] PiLp 2 (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (mpcRollout A B T 0 u)
      map_add' := fun u₁ u₂ ↦ by
        ext i j
        have h := congrArg (fun v ↦ v j) (mpcRollout_natRec_linear A B T 1 1 0 0 u₁ u₂ i.1)
        simpa [mpcRollout] using h
      map_smul' := fun c u ↦ by
        ext i j
        have h := congrArg (fun v ↦ v j) (mpcRollout_natRec_linear A B T c 0 0 0 u 0 i.1)
        simpa [mpcRollout] using h }

/-- Condensed state-prediction identity $\mathbf{x} = \mathbf{F} x_0 + \mathbf{G} \mathbf{u}$. -/
theorem mpcStateMap_add_mpcControlMap_apply
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T + 1)) :
    (mpcStateMap A B T x₀ + mpcControlMap A B T u) i = mpcRollout A B T x₀ u i := by
  simpa [mpcStateMap, mpcControlMap, mpcRollout] using
    (mpcRollout_natRec_linear A B T 1 1 x₀ 0 0 u i.1).symm

/-- Condensed linear-quadratic MPC objective
$J_{x_0}(\mathbf{u}) = \|\mathbf{F} x_0 + \mathbf{G} \mathbf{u}\|^2 + \|\mathbf{u}\|^2$ with
identity state and control weights $Q = I_2$, $R = 1$, $Q_T = I_2$. -/
noncomputable def mpcCondensedObj (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ‖mpcStateMap A B T x₀ + mpcControlMap A B T u‖ ^ 2 + ‖u‖ ^ 2

/-- Unfolding equation for `mpcCondensedObj`. -/
theorem mpcCondensedObj_def (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) :
    mpcCondensedObj A B T x₀ u =
      ‖mpcStateMap A B T x₀ + mpcControlMap A B T u‖ ^ 2 + ‖u‖ ^ 2 := rfl

/-- Exact condensed quadratic-program expansion:
$J_{x_0}(\mathbf{u}) = \langle \mathbf{u}, (\mathbf{G}^\dagger \mathbf{G} + I) \mathbf{u} \rangle +
2 \langle x_0, \mathbf{F}^\dagger \mathbf{G} \mathbf{u} \rangle +
\langle x_0, \mathbf{F}^\dagger \mathbf{F} x_0 \rangle$. -/
theorem mpcCondensedObj_eq_quad_expansion
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) :
    let F := mpcStateMap A B T
    let G := mpcControlMap A B T
    mpcCondensedObj A B T x₀ u =
      ⟪u, ((G.adjoint.comp G) + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin T))) u⟫_ℝ +
        2 * ⟪x₀, (F.adjoint.comp G) u⟫_ℝ + ⟪x₀, (F.adjoint.comp F) x₀⟫_ℝ := by
  intro F G
  rw [mpcCondensedObj_def, norm_add_sq_real, add_apply, ContinuousLinearMap.id_apply,
    inner_add_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Equivalence between `mpcCondensedObj` and the unrolled stage-plus-terminal cost
$\sum_{t=0}^{T-1} (\|x_t\|^2 + u_t^2) + \|x_T\|^2$. -/
theorem mpcCondensedObj_eq_unrolled_cost
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin T)) :
    mpcCondensedObj A B T x₀ u =
      (∑ t : Fin T, (‖mpcRollout A B T x₀ u t.castSucc‖ ^ 2 + (u t) ^ 2)) +
        ‖mpcRollout A B T x₀ u (Fin.last T)‖ ^ 2 := by
  rw [mpcCondensedObj_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc,
    Finset.sum_add_distrib]
  simp only [mpcStateMap_add_mpcControlMap_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Uniform strong convexity (`μ = 2`) and smoothness (`β = 2 * (1 + ‖mpcControlMap A B T‖ ^ 2)`)
of `mpcCondensedObj A B T x₀` across all initial states `x₀ ∈ ℝ²`. -/
theorem mpcCondensedObj_mem_stronglyConvexSmoothClass
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2)) (T : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    mpcCondensedObj A B T x₀ ∈
      StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin T))
        (2 * (1 + ‖mpcControlMap A B T‖ ^ 2)) 2 := by
  let F := mpcStateMap A B T
  let G := mpcControlMap A B T
  let β : ℝ := 2 * (1 + ‖G‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) :=
    fun u ↦ (2 : ℝ) • (G.adjoint (F x₀ + G u) + u)
  have hderiv : ∀ u : EuclideanSpace ℝ (Fin T),
      HasFDerivAt (mpcCondensedObj A B T x₀) (innerSL ℝ (g u)) u := by
    intro u
    have haff : HasFDerivAt (fun v ↦ F x₀ + G v) G u := G.hasFDerivAt.const_add (F x₀)
    have hnorm : HasFDerivAt (fun z : PiLp 2 (fun _ : Fin (T + 1) ↦ EuclideanSpace ℝ (Fin 2)) ↦
        ‖z‖ ^ 2) (2 • innerSL ℝ (F x₀ + G u)) (F x₀ + G u) :=
      (hasStrictFDerivAt_norm_sq (F x₀ + G u)).hasFDerivAt
    have h1 : HasFDerivAt (fun v ↦ ‖F x₀ + G v‖ ^ 2) ((2 • innerSL ℝ (F x₀ + G u)).comp G) u := by
      simpa [Function.comp_def] using hnorm.comp u haff
    have h2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin T) ↦ ‖v‖ ^ 2) (2 • innerSL ℝ u) u :=
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    refine (h1.add h2).congr_fderiv ?_
    ext v
    simp only [g, add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hgrad_eq : gradient (mpcCondensedObj A B T x₀) = g := by
    ext u i; rw [(hasFDerivAt_innerSL_iff_hasGradientAt'.mp (hderiv u)).gradient]
  have hsmooth : TauCeti.HasLipschitzGrad β (mpcCondensedObj A B T x₀)
      (gradient (mpcCondensedObj A B T x₀)) := by
    rw [hgrad_eq, TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, hderiv, fun u v ↦ ?_⟩
    have hdiff : g u - g v = (2 : ℝ) • (G.adjoint (G (u - v)) + (u - v)) := by
      dsimp only [g]; rw [← smul_sub, map_add, map_add, map_sub, map_sub]; module
    rw [hdiff, norm_smul, Real.norm_of_nonneg zero_le_two]
    have hnorm_G : ‖G.adjoint (G (u - v))‖ ≤ ‖G‖ ^ 2 * ‖u - v‖ := calc
      ‖G.adjoint (G (u - v))‖ ≤ ‖G.adjoint‖ * ‖G (u - v)‖ := G.adjoint.le_opNorm _
      _ ≤ ‖G‖ * (‖G‖ * ‖u - v‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg G)
      _ = ‖G‖ ^ 2 * ‖u - v‖ := by ring
    have htri : ‖G.adjoint (G (u - v)) + (u - v)‖ ≤ (1 + ‖G‖ ^ 2) * ‖u - v‖ :=
      (norm_add_le _ _).trans (by linarith)
    dsimp only [β]; linarith
  have hsc : StrongConvexOn Set.univ 2 (mpcCondensedObj A B T x₀) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hpar : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E),
        ‖a • p + b • q‖ ^ 2 + a * b * ‖p - q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 := by
      intro E _ _ p q
      have ha2 : a ^ 2 + a * b = a := by nlinarith
      have hb2 : b ^ 2 + a * b = b := by nlinarith
      calc ‖a • p + b • q‖ ^ 2 + a * b * ‖p - q‖ ^ 2
          = (a ^ 2 + a * b) * ‖p‖ ^ 2 + (b ^ 2 + a * b) * ‖q‖ ^ 2 := by
            rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
              Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, mul_pow,
              mul_pow]
            ring
        _ = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 := by rw [ha2, hb2]
    have hcomb_FG : F x₀ + G (a • u + b • v) = a • (F x₀ + G u) + b • (F x₀ + G v) := by
      calc F x₀ + G (a • u + b • v)
          = (a + b) • F x₀ + (a • G u + b • G v) := by
            rw [hab, one_smul, map_add, map_smul, map_smul]
        _ = a • (F x₀ + G u) + b • (F x₀ + G v) := by
          rw [add_smul, smul_add, smul_add]; abel
    have h1 := hpar (F x₀ + G u) (F x₀ + G v)
    have h2 := hpar u v
    have hnn : 0 ≤ a * b * ‖(F x₀ + G u) - (F x₀ + G v)‖ ^ 2 := by positivity
    simp only [mpcCondensedObj_def, smul_eq_mul]
    rw [show mpcStateMap A B T = F from rfl, show mpcControlMap A B T = G from rfl, hcomb_FG]
    linarith
  exact mem_stronglyConvexSmoothClass_iff.mpr ⟨zero_lt_two, by positivity, hsmooth, hsc⟩

/-- Half-space normals encoding the box input constraint $\boldsymbol{\mathcal{U}} =
\{\mathbf{u} \in \mathbb{R}^T : \|\mathbf{u}\|_\infty \le r\}$ as `2 * T` linear inequalities. -/
noncomputable def mpcBoxNormals (T : ℕ) (i : Fin (2 * T)) : EuclideanSpace ℝ (Fin T) :=
  if h : i.1 < T then EuclideanSpace.single ⟨i.1, h⟩ (1 : ℝ)
  else EuclideanSpace.single ⟨i.1 - T, by omega⟩ (-1 : ℝ)

/-- Constant right-hand side vector for the box input constraint $\|\mathbf{u}\|_\infty \le r$. -/
def mpcBoxBounds (T : ℕ) (r : ℝ) : Fin (2 * T) → ℝ := fun _ ↦ r

/-- `polyhedralSet (mpcBoxNormals T) (mpcBoxBounds T r)` equals the $\ell_\infty$ box
$\{\mathbf{u} \in \mathbb{R}^T : \forall t,\, |u_t| \le r\}$. -/
theorem mem_polyhedralSet_mpcBox_iff (T : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin T)) :
    u ∈ polyhedralSet (mpcBoxNormals T) (mpcBoxBounds T r) ↔ ∀ t : Fin T, |u t| ≤ r := by
  rw [mem_polyhedralSet_iff]
  constructor
  · intro hu t
    have hpos := hu ⟨t.1, by omega⟩
    have hneg := hu ⟨t.1 + T, by omega⟩
    have h1 : ⟪mpcBoxNormals T ⟨t.1, by omega⟩, u⟫_ℝ = u t := by
      simp [mpcBoxNormals, t.2, PiLp.inner_apply]
    have h2 : ⟪mpcBoxNormals T ⟨t.1 + T, by omega⟩, u⟫_ℝ = -u t := by
      have hnot : ¬ (t.1 + T < T) := by omega
      have hsub : t.1 + T - T = t.1 := by omega
      simp [mpcBoxNormals, hnot, hsub, PiLp.inner_apply]
    rw [h1, mpcBoxBounds] at hpos; rw [h2, mpcBoxBounds] at hneg
    exact abs_le.mpr ⟨by linarith, hpos⟩
  · intro hu i
    rw [mpcBoxBounds]; dsimp only [mpcBoxNormals]
    split_ifs with h
    · rw [show ⟪EuclideanSpace.single ⟨i.1, h⟩ (1 : ℝ), u⟫_ℝ = u ⟨i.1, h⟩ by
        simp [PiLp.inner_apply]]
      exact (le_abs_self _).trans (hu ⟨i.1, h⟩)
    · rw [show ⟪EuclideanSpace.single ⟨i.1 - T, by omega⟩ (-1 : ℝ), u⟫_ℝ =
          -u ⟨i.1 - T, by omega⟩ by simp [PiLp.inner_apply]]
      exact (neg_le_abs _).trans (hu ⟨i.1 - T, by omega⟩)

/-- For `0 ≤ r`, the MPC box constraint set is nonempty (containing `0`). -/
theorem nonempty_polyhedralSet_mpcBox (T : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (polyhedralSet (mpcBoxNormals T) (mpcBoxBounds T r)).Nonempty :=
  ⟨0, (mem_polyhedralSet_mpcBox_iff T r 0).mpr fun _ ↦ by simp [hr]⟩

/-- Double-integrator state transition operator $A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$
on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleIntegratorA :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp ; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp ; ring }

/-- Double-integrator input vector $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleIntegratorB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else 1

/-- Action of the double-integrator dynamics $x^+ = A x + B u$ in coordinates:
$(A x + u B)_0 = x_0 + x_1$ and $(A x + u B)_1 = x_1 + u$. -/
theorem doubleIntegrator_step_coords (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (doubleIntegratorA x + u • doubleIntegratorB) 0 = x 0 + x 1 ∧
      (doubleIntegratorA x + u • doubleIntegratorB) 1 = x 1 + u := by
  constructor <;> simp [doubleIntegratorA, doubleIntegratorB]

/-- For any positive horizon `0 < T`, `mpcControlMap doubleIntegratorA doubleIntegratorB T` is
nonzero, giving strict condition-number separation `2 < 2 * (1 + ‖G‖ ^ 2)`. -/
theorem two_lt_smoothness_doubleIntegrator {T : ℕ} (hT : 0 < T) :
    2 < 2 * (1 + ‖mpcControlMap doubleIntegratorA doubleIntegratorB T‖ ^ 2) := by
  let G := mpcControlMap doubleIntegratorA doubleIntegratorB T
  let t₀ : Fin T := ⟨0, hT⟩
  let u₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single t₀ (1 : ℝ)
  have hGu_ne : G u₀ ≠ 0 := by
    intro h0
    have h1 : (G u₀) t₀.succ 1 = 0 := by rw [h0]; rfl
    have h2 : (G u₀) t₀.succ =
        mpcRollout doubleIntegratorA doubleIntegratorB T 0 u₀ t₀.succ := by
      simpa using mpcStateMap_add_mpcControlMap_apply doubleIntegratorA doubleIntegratorB T 0 u₀
        t₀.succ
    have hcs : t₀.castSucc = 0 := Fin.ext rfl
    have hu0 : u₀ t₀ = 1 := by simp [u₀]
    rw [h2, mpcRollout_succ, hcs, mpcRollout_zero, map_zero, zero_add, hu0, one_smul] at h1
    simp [doubleIntegratorB] at h1
  have hG_pos : 0 < ‖G‖ := norm_pos_iff.mpr fun hG0 ↦ hGu_ne (by rw [hG0]; rfl)
  nlinarith [sq_pos_of_pos hG_pos]

/-- **Section 4.3 Double-Integrator Condensed MPC Instantiation** (`T = 20`, box bound `r = 1 / 4`,
step size `η = 1 / β`): every initial state `x₀ ∈ ℝ²` induces a condensed objective in
`StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin 20)) β 2`, projected gradient descent with step
size `η = 1 / β` contracts monotonically at rate `γ = 1 - 2 / β ∈ (0, 1)`, and every feasible
augmentation (`IsFeasiblePolyhedralAug`) preserves `|u_t| ≤ 1 / 4` at every iterate and satisfies
the Corollary 4 characterization. -/
theorem doubleIntegrator_mpc_instantiation :
    let T : ℕ := 20
    let G := mpcControlMap doubleIntegratorA doubleIntegratorB T
    let β : ℝ := 2 * (1 + ‖G‖ ^ 2)
    let η : ℝ := 1 / β
    let γ : ℝ := 1 - η * 2
    let a := mpcBoxNormals T
    let b := mpcBoxBounds T (1 / 4 : ℝ)
    let π := projGradBaseline η a b
    let ℱ := StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin T)) β 2
    (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      mpcCondensedObj doubleIntegratorA doubleIntegratorB T x₀ ∈ ℱ) ∧
      γ ∈ Set.Ioo 0 1 ∧
      MemExp π ℱ γ (ofBaseline π) ∧
      (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (EuclideanSpace ℝ (Fin T) → ℝ)
          (EuclideanSpace ℝ (Fin T))),
        pv ∈ PolyClass m → IsFeasiblePolyhedralAug η a b ℱ v →
        (∀ f₀ ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → EuclideanSpace ℝ (Fin T)),
          ‖v t f₀ hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π f₀)) →
        MemPExpHat π ℱ γ (augmentedAlg π v) ∧
          ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin T)),
            (∀ s : Fin T, |u₀ s| ≤ (1 / 4 : ℝ)) →
            ∀ (t : ℕ) (s : Fin T),
              |iterates (augmentedAlg π v)
                (mpcCondensedObj doubleIntegratorA doubleIntegratorB T x₀) u₀ t s| ≤
                (1 / 4 : ℝ)) := by
  intro T G β η γ a b π ℱ
  have hne : (polyhedralSet a b).Nonempty := nonempty_polyhedralSet_mpcBox T (by norm_num)
  have h2lt : 2 < β := two_lt_smoothness_doubleIntegrator (by decide : 0 < 20)
  have hη_mem : η ∈ Set.Ioc 0 (1 / β) := ⟨one_div_pos.mpr (zero_lt_two.trans h2lt), le_rfl⟩
  have hExp : MemExp π ℱ γ (ofBaseline π) :=
    projGradBaseline_memExp_of_lt hne zero_lt_two h2lt hη_mem
  have hγ_mem : γ ∈ Set.Ioo 0 1 := ((memExp_ofBaseline_iff _ _ _).mp hExp).1
  rcases corollary4_polyhedral_constrained hne zero_lt_two h2lt.le hη_mem (by linarith [hγ_mem.1])
    with ⟨_, hfeas_traj, hhat⟩
  refine ⟨mpcCondensedObj_mem_stronglyConvexSmoothClass doubleIntegratorA doubleIntegratorB T,
    hγ_mem, hExp, fun m pv v hpv hv_feas hscale ↦ ⟨hhat m pv v hpv hv_feas hscale, ?_⟩⟩
  intro x₀ u₀ hu₀ t s
  have hf₀ := mpcCondensedObj_mem_stronglyConvexSmoothClass doubleIntegratorA doubleIntegratorB T x₀
  have hu₀_mem := (mem_polyhedralSet_mpcBox_iff T (1 / 4) u₀).mpr hu₀
  exact (mem_polyhedralSet_mpcBox_iff T (1 / 4) _).mp
    ((hfeas_traj m v hv_feas).1 _ hf₀ u₀ hu₀_mem t) s

end Papers.arxiv_2508_00775
