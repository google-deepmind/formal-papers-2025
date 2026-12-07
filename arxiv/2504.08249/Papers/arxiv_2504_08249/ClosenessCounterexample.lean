module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damola Ajeyemi, Saber Jafarpour, Emiliano
   Dall'Anese, "Neural Network-assisted Interval Reachability for Systems with Control Barrier
   Function-Based Safe Controllers", arXiv:2504.08249 (v1), https://arxiv.org/abs/2504.08249.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08249.TrajectoryCloseness

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# 1D ReLU Neural-Network Counterexample to Unperturbed Trajectory Closeness

Formalization in Lean under standard Lean axioms of a scalar ($n = m = N = L = 1$) control-affine
safety-filter system and 1-hidden-layer ReLU feedforward neural network satisfying every standing
assumption of Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability
for Systems with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`), while
refuting the unperturbed local-slope closeness bound of Theorem 1 and Minkowski-sum enclosure of
Theorem 2 in Section 3.2.

## Main declarations

- **1D control-affine safety-filter instance and standing-assumption certificates**:
  `counterexSys`, `counterexKappa`, `counterexH`, `counterexAlpha`, `counterexEll`,
  `counterexSys_isC1`, `counterex_isNominalStabilizing`, `counterex_isCBF`,
  `counterex_assumption1`, `counterex_assumption2`, `counterex_cbfFilter_eq`,
  `counterex_cbfFilter_continuous`, `counterex_cbfFilter_eq_one`,
  `counterex_inputMatrixNormSup_eq_one`.
- **1-hidden-layer ReLU FNN and Assumption 3 certificate**: `counterexReLUNN`,
  `counterexReLUNN_hasSlopeBoundedActivations`, `counterex_assumption3`, `counterexReLUNN_eval_eq`,
  `counterexReLUNN_sub_cbfFilter_norm_le_one`.
- **Closed-form trajectories and disproofs of unperturbed Theorems 1 and 2**: `counterexX`,
  `counterexXNN`, `counterexX_hasDerivAt`, `counterexXNN_hasDerivAt`, `counterexC`,
  `counterex_source_osLip_le`, `counterex_closenessGain_one`, `counterex_not_closeness_bound`,
  `counterex_not_minkowskiSum_point`, `counterex_not_minkowskiSum_box`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.2
  (Assumption 3, Theorem 1 Eqs. (9)–(10), and Theorem 2 Eq. (11), lines 264–321).
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Pointwise

namespace Papers.arxiv_2504_08249

/-! ### 1. 1D Control-Affine Safety-Filter System and Standing Assumptions 1–2 -/

section CounterexampleSystem

/-- 1D control-affine system `x' = -2 x + u` (`n = 1, m = 1`) for the counterexample. -/
def counterexSys : ControlAffineSystem 1 1 where
  drift x := fun _ ↦ -2 * x 0
  inputMatrix _ := 1

@[simp, grind =]
theorem counterexSys_drift_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    counterexSys.drift x i = -2 * x 0 := by rfl

@[simp, grind =]
theorem counterexSys_inputMatrix (x : Fin 1 → ℝ) :
    counterexSys.inputMatrix x = 1 := by rfl

/-- Zero nominal controller `κ(x) = 0` for the 1D counterexample. -/
def counterexKappa : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0

/-- Definitional unfolding of `counterexKappa`. -/
theorem counterexKappa_def : counterexKappa = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem counterexKappa_apply (x : Fin 1 → ℝ) : counterexKappa x = 0 := by rfl

/-- Control barrier function `h_1(x) = x_0 + 1` defining safe set `[-1, ∞)`. -/
def counterexH : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0 + 1

/-- Definitional unfolding of `counterexH`. -/
theorem counterexH_def (i : Fin 1) (x : Fin 1 → ℝ) : counterexH i x = x 0 + 1 := by rfl

@[simp, grind =]
theorem counterexH_apply (i : Fin 1) (x : Fin 1 → ℝ) : counterexH i x = x 0 + 1 := by rfl

/-- Linear extended class-$\mathcal{K}_\infty$ function `α_1(s) = s`. -/
def counterexAlpha : Fin 1 → ℝ → ℝ := fun _ s ↦ s

/-- Definitional unfolding of `counterexAlpha`. -/
theorem counterexAlpha_def (i : Fin 1) (s : ℝ) : counterexAlpha i s = s := by rfl

@[simp, grind =]
theorem counterexAlpha_apply (i : Fin 1) (s : ℝ) : counterexAlpha i s = s := by rfl

/-- Performance constraint `ℓ_1(θ, x) = 1 - θ_0 ≤ 0` enforcing `θ_0 ≥ 1`. -/
def counterexEll : Fin 1 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ θ _ ↦ 1 - θ 0

/-- Definitional unfolding of `counterexEll`. -/
theorem counterexEll_def (j : Fin 1) (θ x : Fin 1 → ℝ) : counterexEll j θ x = 1 - θ 0 := by rfl

@[simp, grind =]
theorem counterexEll_apply (j : Fin 1) (θ x : Fin 1 → ℝ) : counterexEll j θ x = 1 - θ 0 := by rfl

private lemma counterexSys_nominalField (x : Fin 1 → ℝ) :
    counterexSys.nominalField counterexKappa x = fun _ ↦ -2 * x 0 := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [ControlAffineSystem.nominalField_apply, ControlAffineSystem.field_apply]

/-- `counterexSys` is continuously differentiable (`C^1`). -/
theorem counterexSys_isC1 : counterexSys.IsC1 := by
  rw [ControlAffineSystem.isC1_iff]
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  refine ⟨contDiff_pi.mpr fun _ ↦ ?_, contDiff_const⟩
  exact ((-2 : ℝ) • p₀).contDiff

/-- `counterexKappa = 0` renders the origin globally exponentially and asymptotically stable for
`counterexSys`. -/
theorem counterex_isNominalStabilizing : IsNominalStabilizing counterexSys counterexKappa := by
  let V : (Fin 1 → ℝ) → ℝ := fun z ↦ (z 0) ^ 2
  have hnorm_eq : ∀ z : Fin 1 → ℝ, ‖z‖ ^ 2 = V z := by
    intro z
    have hpi : ‖z‖ = |z 0| := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro i
        rw [Subsingleton.elim i 0]
        exact le_rfl
      · simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 0
    rw [hpi, sq_abs]
  have hV_cont : Continuous V := by
    change Continuous (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2)
    fun_prop
  refine isNominalStabilizing_of_quadratic_lyapunov (LipschitzWith.const 0).locallyLipschitz
    (fun x ↦ ?_) V (c₁ := 1) (c₂ := 1) (c₃ := 4) zero_lt_one zero_lt_one (by norm_num) hV_cont
    (fun z ↦ by rw [one_mul, hnorm_eq z]; exact ⟨le_rfl, le_rfl⟩)
    (fun x₀ x hx t ht ↦ ?_)
  · rw [counterexSys_nominalField]
    constructor
    · intro h0
      ext i
      rw [Subsingleton.elim i 0, Pi.zero_apply]
      have hval := congrFun h0 0
      rw [Pi.zero_apply] at hval
      linarith
    · rintro rfl
      ext i
      rw [Subsingleton.elim i 0]
      simp
  · have hd : HasDerivWithinAt x (fun _ ↦ -2 * x t 0) (Set.Ici t) t := by
      simpa only [counterexSys_nominalField] using hx.hasDerivWithinAt_Ici ht
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
    have hd0 : HasDerivWithinAt (fun s ↦ x s 0) (-2 * x t 0) (Set.Ici t) t :=
      p₀.hasFDerivAt.comp_hasDerivWithinAt t hd
    have hsq : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2) (-4 * (x t 0) ^ 2) (Set.Ici t) t := by
      convert hd0.pow 2 using 1
      ring
    refine ⟨-4 * V (x t), hsq, ?_⟩
    rw [hnorm_eq (x t)]

private lemma fderiv_counterexH_zero (x : Fin 1 → ℝ) :
    fderiv ℝ (counterexH 0) x = ContinuousLinearMap.proj (0 : Fin 1) := by
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have heq : counterexH 0 = fun z : Fin 1 → ℝ ↦ p₀ z + 1 := by ext z; rfl
  have hd : HasFDerivAt (fun z : Fin 1 → ℝ ↦ p₀ z + 1) p₀ x := p₀.hasFDerivAt.add_const 1
  rw [heq, hd.fderiv]

private lemma counterex_cbf_eval (θ x : Fin 1 → ℝ) :
    fderiv ℝ (counterexH 0) x (counterexSys.field (counterexKappa x + θ) x) +
      counterexAlpha 0 (counterexH 0 x) = θ 0 - x 0 + 1 := by
  rw [fderiv_counterexH_zero]
  simp only [ContinuousLinearMap.proj_apply, ControlAffineSystem.field_apply,
    counterexSys_drift_apply, counterexSys_inputMatrix, counterexKappa_apply,
    counterexAlpha_apply, counterexH_apply, Matrix.one_mulVec, zero_add, Pi.add_apply]
  ring

/-- `counterexH 0` is a valid control barrier function for `counterexSys`. -/
theorem counterex_isCBF :
    IsControlBarrierFunction counterexSys {x | 0 ≤ counterexH 0 x} (counterexH 0) := by
  rw [isControlBarrierFunction_iff]
  have hcont : Continuous (counterexH 0) := by
    change Continuous (fun x : Fin 1 → ℝ ↦ x 0 + 1)
    fun_prop
  have hcl : closure {x : Fin 1 → ℝ | 0 ≤ counterexH 0 x} = {x : Fin 1 → ℝ | 0 ≤ counterexH 0 x} :=
    (isClosed_Ici.preimage hcont).closure_eq
  have hint :
      interior {x : Fin 1 → ℝ | 0 ≤ counterexH 0 x} = {x : Fin 1 → ℝ | 0 < counterexH 0 x} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      let y : Fin 1 → ℝ := fun _ ↦ x 0 - r / 2
      have hy_dist : dist y x < r := by
        rw [dist_pi_lt_iff hr]
        intro i
        rw [Subsingleton.elim i 0]
        change |y 0 - x 0| < r
        have hsub : y 0 - x 0 = -(r / 2) := by dsimp [y]; ring
        rw [hsub, abs_neg, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      have hy_mem : 0 ≤ counterexH 0 y := hball hy_dist
      change 0 ≤ y 0 + 1 at hy_mem
      have hy0 : y 0 = x 0 - r / 2 := rfl
      change 0 < x 0 + 1
      linarith
    · refine interior_maximal (fun x (hx : 0 < counterexH 0 x) ↦ le_of_lt hx)
        (isOpen_Ioi.preimage hcont)
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  refine ⟨p₀.contDiff.add contDiff_const, rfl, ?_, counterexAlpha 0, ?_,
    fun x _ ↦ ⟨fun _ ↦ x 0, ?_⟩⟩
  · ext x
    simp only [frontier, hcl, hint, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h0 ↦ ⟨le_of_eq h0.symm, le_of_eq h0⟩⟩
  · have hα_eq : counterexAlpha 0 = id := by ext s; rfl
    rw [hα_eq]
    exact isExtendedClassKInf_id
  · rw [fderiv_counterexH_zero]
    simp only [ContinuousLinearMap.proj_apply, ControlAffineSystem.field_apply,
      counterexSys_drift_apply, counterexSys_inputMatrix, counterexAlpha_apply, counterexH_apply,
      Matrix.one_mulVec, Pi.add_apply]
    linarith

/-- `counterexH` satisfies boundary regularity and interior origin containment
(`SatisfiesAssumption1`). -/
theorem counterex_assumption1 : SatisfiesAssumption1 counterexH := by
  rw [satisfiesAssumption1_iff]
  refine ⟨fun i x _ ↦ ?_, ⟨0, ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, fderiv_counterexH_zero]
    intro h0
    have hval := DFunLike.congr_fun h0 (fun _ ↦ 1)
    simp at hval
  · rw [mem_cbfSafeSet_iff]
    intro i
    rw [Subsingleton.elim i 0, counterexH_apply]
    norm_num
  · have hcont : Continuous (counterexH 0) := by
      change Continuous (fun x : Fin 1 → ℝ ↦ x 0 + 1)
      fun_prop
    have hsub : {x : Fin 1 → ℝ | 0 < counterexH 0 x} ⊆ cbfSafeSet counterexH := by
      intro x hx
      rw [mem_cbfSafeSet_iff]
      intro i
      rw [Subsingleton.elim i 0]
      exact le_of_lt hx
    refine interior_mono hsub (mem_interior_iff_mem_nhds.mpr ?_)
    exact (isOpen_Ioi.preimage hcont).mem_nhds
      (by change (0 : ℝ) < (0 : Fin 1 → ℝ) 0 + 1; norm_num)

private lemma counterex_mem_feasible_iff (x : Fin 1 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ cbfFeasibleSet counterexSys counterexKappa counterexH counterexAlpha counterexEll x ↔
      max 1 (x 0 - 1) ≤ θ.ofLp 0 := by
  rw [mem_cbfFeasibleSet_iff]
  constructor
  · intro ⟨h1, h2⟩
    have h1' : 1 - θ.ofLp 0 ≤ 0 := h1 0
    have h2' := h2 0
    rw [counterex_cbf_eval] at h2'
    exact max_le (by linarith) (by linarith)
  · intro hmax
    have h1 : 1 ≤ θ.ofLp 0 := (le_max_left _ _).trans hmax
    have h2 : x 0 - 1 ≤ θ.ofLp 0 := (le_max_right _ _).trans hmax
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [Subsingleton.elim j 0, counterexEll_apply]; linarith
    · rw [Subsingleton.elim i 0, counterex_cbf_eval]; linarith

private lemma counterex_grad_inl (θ d x : Fin 1 → ℝ) :
    constraintGradTheta counterexSys counterexKappa counterexH counterexAlpha counterexEll
      (Sum.inl 0) θ x d = -(d 0) := by
  rw [constraintGradTheta_inl]
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have heq : (fun θ' : Fin 1 → ℝ ↦ counterexEll 0 θ' x) =
      fun θ' : Fin 1 → ℝ ↦ 1 - p₀ θ' := by ext θ'; rfl
  have hd : HasFDerivAt (fun θ' : Fin 1 → ℝ ↦ 1 - p₀ θ') (0 - p₀) θ :=
    (hasFDerivAt_const (1 : ℝ) θ).sub p₀.hasFDerivAt
  rw [heq, hd.fderiv]
  simp [p₀]

private lemma counterex_grad_inr (θ d x : Fin 1 → ℝ) :
    constraintGradTheta counterexSys counterexKappa counterexH counterexAlpha counterexEll
      (Sum.inr 0) θ x d = -(d 0) := by
  rw [constraintGradTheta_inr_apply, fderiv_counterexH_zero]
  simp

/-- The 1D counterexample satisfies global feasibility, MFCQ, and CRCQ (`SatisfiesAssumption2`) on
`ℝ`. -/
theorem counterex_assumption2 :
    SatisfiesAssumption2 counterexSys counterexKappa counterexH counterexAlpha counterexEll := by
  rw [satisfiesAssumption2_iff]
  intro x
  let θ_feas : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max 1 (x 0 - 1))
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  refine ⟨fun j ↦ ?_, ⟨θ_feas, ?_⟩, fun θ _ ↦ ⟨?_, ?_⟩⟩
  · rw [Subsingleton.elim j 0]
    have hfun : (fun θ' : Fin 1 → ℝ ↦ counterexEll 0 θ' x) = fun θ' ↦ 1 - p₀ θ' := by
      ext θ'; rfl
    rw [hfun]
    refine ⟨⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩, contDiff_const.sub p₀.contDiff⟩
    change 1 - (a * u 0 + b * v 0) ≤ a * (1 - u 0) + b * (1 - v 0)
    have h1 : a * (1 : ℝ) + b * (1 : ℝ) = 1 := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [counterex_mem_feasible_iff]
  · rw [satisfiesMFCQAt_iff]
    refine ⟨fun _ ↦ 1, fun k _ ↦ ?_⟩
    rcases k with j | i
    · rw [Subsingleton.elim j 0, counterex_grad_inl]; norm_num
    · rw [Subsingleton.elim i 0, counterex_grad_inr]; norm_num
  · rw [satisfiesCRCQAt_iff]
    refine ⟨Set.univ, Filter.univ_mem, fun J _ p _ ↦ ?_⟩
    have hfun : (fun k : J ↦
        constraintGradTheta counterexSys counterexKappa counterexH counterexAlpha counterexEll
          k p.1 p.2) =
        fun k : J ↦
        constraintGradTheta counterexSys counterexKappa counterexH counterexAlpha counterexEll
          k θ x := by
      ext ⟨k, _⟩ d
      rcases k with j | i
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [counterex_grad_inl, counterex_grad_inl]
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [counterex_grad_inr, counterex_grad_inr]
    rw [hfun]

/-- Exact closed-form evaluation `cbfFilter ... x = fun _ ↦ max 1 (x 0 - 1)` for all `x`. -/
theorem counterex_cbfFilter_eq (x : Fin 1 → ℝ) :
    cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll x =
      fun _ ↦ max 1 (x 0 - 1) := by
  let θStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ max 1 (x 0 - 1))
  refine cbfFilter_eq_of_min_half_norm_sq counterexSys counterexKappa counterexH counterexAlpha
    counterexEll x (counterex_assumption2.convex_cbfFeasibleSet x)
    ((counterex_mem_feasible_iff x θStar).mpr le_rfl) fun w hw ↦ ?_
  have hw0 : max 1 (x 0 - 1) ≤ w.ofLp 0 := (counterex_mem_feasible_iff x w).mp hw
  have hpos : 0 ≤ max 1 (x 0 - 1) := zero_le_one.trans (le_max_left 1 (x 0 - 1))
  have hnormStar : ‖θStar‖ ^ 2 = (max 1 (x 0 - 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [θStar]
  have hnormW : (max 1 (x 0 - 1)) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ hpos hw0 2
  linarith

@[simp, grind =]
theorem counterex_cbfFilter_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll x i =
      max 1 (x 0 - 1) := by
  rw [counterex_cbfFilter_eq]

/-- Global continuity of the closed-form safety filter `v(x) = max 1 (x_0 - 1)` on `ℝ`. -/
theorem counterex_cbfFilter_continuous :
    Continuous
      (cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll) := by
  have heq :
      cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll =
        fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ max 1 (x 0 - 1) :=
    funext counterex_cbfFilter_eq
  rw [heq]
  exact continuous_pi fun _ ↦
    continuous_const.max ((continuous_apply (0 : Fin 1)).sub continuous_const)

/-- Whenever `x 0 ≤ 2` (in particular on `[0, 1/2]`), the safety filter evaluates to `1`. -/
theorem counterex_cbfFilter_eq_one {x : Fin 1 → ℝ} (hx : x 0 ≤ 2) :
    cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll x = fun _ ↦ 1 := by
  rw [counterex_cbfFilter_eq]
  ext _
  exact max_eq_left (by linarith)

/-- Exact evaluation `inputMatrixNormSup ... counterexSys [0, 1/2] = 1` under the standard
$\ell_\infty$ norm on $\mathbb{R}$. -/
theorem counterex_inputMatrixNormSup_eq_one :
    inputMatrixNormSup (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      counterexSys (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) = 1 := by
  rw [inputMatrixNormSup_def]
  have h1 : inducedMatrixNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    apply le_antisymm
    · refine inducedMatrixNorm_le_of_forall _ _ 1 zero_le_one fun v ↦ ?_
      simp
    · have hv := norm_eX_mulVec_le (LinearEquiv.refl ℝ (Fin 1 → ℝ))
        (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 1)
      have hone : ‖(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by simp [pi_norm_const]
      simp only [LinearEquiv.refl_apply, Matrix.one_mulVec, hone, mul_one] at hv
      exact hv
  have hne : (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)).Nonempty :=
    ⟨0, fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
  have himg : ((fun z ↦ inducedMatrixNorm (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (counterexSys.inputMatrix z)) ''
        Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2)) = {1} := by
    ext r
    simp only [Set.mem_image, counterexSys_inputMatrix, h1, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ let ⟨z, hz⟩ := hne; ⟨z, hz, hr.symm⟩⟩
  rw [himg, csSup_singleton]

end CounterexampleSystem

/-! ### 2. 1-Hidden-Layer ReLU FNN and Assumption 3 Certificate -/

section CounterexampleNetwork

/-- 1-hidden-layer ReLU feedforward neural network (`1 → 3 → 1`) realizing
`N(x) = -10 ReLU(x + 1) + 20 ReLU(x - 1/10) - 10 ReLU(x - 2/10) + 11`. -/
noncomputable def counterexReLUNN : FeedforwardNN 1 1 1 where
  hiddenDim _ := 3
  weights _ _ _ := 1
  biases _ j := if j.val = 0 then 1 else if j.val = 1 then -(1 / 10) else -(2 / 10)
  activations _ z j := max (z j) 0
  outWeight _ j := if j.val = 0 then -10 else if j.val = 1 then 20 else -10
  outBias _ := 11

/-- All activations of `counterexReLUNN` are slope-bounded (`ReLU`). -/
theorem counterexReLUNN_hasSlopeBoundedActivations :
    counterexReLUNN.HasSlopeBoundedActivations := by
  rw [FeedforwardNN.hasSlopeBoundedActivations_iff]
  intro i
  rw [Subsingleton.elim i 0]
  exact relu_isSlopeBoundedActivation (d := 3)

/-- `counterexReLUNN.eval` satisfies compact-set uniform approximation (`SatisfiesAssumption3`)
with respect to `counterexSys` and `cbfFilter`. -/
theorem counterex_assumption3 :
    SatisfiesAssumption3 counterexSys counterexKappa counterexH counterexAlpha counterexEll
      counterexReLUNN.eval :=
  satisfiesAssumption3_of_continuous
    (counterexReLUNN.continuous_eval counterexReLUNN_hasSlopeBoundedActivations)
    counterex_cbfFilter_continuous

/-- Closed-form evaluation of `counterexReLUNN.eval x 0` in terms of `ReLU` hinges. -/
theorem counterexReLUNN_eval_eq (x : Fin 1 → ℝ) :
    counterexReLUNN.eval x 0 =
      -10 * max (x 0 + 1) 0 + 20 * max (x 0 - 1 / 10) 0 - 10 * max (x 0 - 2 / 10) 0 + 11 := by
  have hlayer : counterexReLUNN.evalLayer x (Fin.last 1) =
      counterexReLUNN.activations 0
        (counterexReLUNN.weights 0 *ᵥ x + counterexReLUNN.biases 0) := by
    have hsucc := FeedforwardNN.evalLayer_succ counterexReLUNN x (0 : Fin 1)
    have h0 : counterexReLUNN.evalLayer x (Fin.castSucc (0 : Fin 1)) = x :=
      FeedforwardNN.evalLayer_zero counterexReLUNN x
    rw [h0] at hsucc
    exact hsucc
  rw [FeedforwardNN.eval_apply, hlayer]
  change (∑ j : Fin 3,
      counterexReLUNN.outWeight 0 j *
        max ((∑ k : Fin 1, counterexReLUNN.weights 0 j k * x k) + counterexReLUNN.biases 0 j) 0) +
    counterexReLUNN.outBias 0 = _
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_one]
  change (-10 : ℝ) * max (1 * x 0 + 1) 0 + 20 * max (1 * x 0 + -(1 / 10)) 0 +
    (-10) * max (1 * x 0 + -(2 / 10)) 0 + 11 = _
  simp only [one_mul, ← sub_eq_add_neg]
  ring

/-- On `[-1, 1/10]`, `counterexReLUNN.eval x 0 = -10 * x 0 + 1`. -/
theorem counterexReLUNN_eval_on_left {x : Fin 1 → ℝ} (hlo : -1 ≤ x 0) (hhi : x 0 ≤ 1 / 10) :
    counterexReLUNN.eval x 0 = -10 * x 0 + 1 := by
  rw [counterexReLUNN_eval_eq, max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)]
  ring

/-- On `[1/10, 2/10]`, `counterexReLUNN.eval x 0 = 10 * x 0 - 1`. -/
theorem counterexReLUNN_eval_on_mid {x : Fin 1 → ℝ} (hlo : 1 / 10 ≤ x 0) (hhi : x 0 ≤ 2 / 10) :
    counterexReLUNN.eval x 0 = 10 * x 0 - 1 := by
  rw [counterexReLUNN_eval_eq, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith)]
  ring

/-- On `[2/10, ∞)`, `counterexReLUNN.eval x 0 = 1`. -/
theorem counterexReLUNN_eval_on_right {x : Fin 1 → ℝ} (hlo : 2 / 10 ≤ x 0) :
    counterexReLUNN.eval x 0 = 1 := by
  rw [counterexReLUNN_eval_eq, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith)]
  ring

/-- On `C = [0, 1/2]`, the approximation error between `counterexReLUNN.eval` and `cbfFilter` is
at most `M_C = 1`. -/
theorem counterexReLUNN_sub_cbfFilter_norm_le_one :
    ∀ z ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2),
      ‖LinearEquiv.refl ℝ (Fin 1 → ℝ)
        (counterexReLUNN.eval z -
          cbfFilter counterexSys counterexKappa counterexH counterexAlpha counterexEll z)‖ ≤ 1 := by
  intro z hz
  have hz0 : 0 ≤ z 0 := hz.1 0
  have hz1 : z 0 ≤ 1 / 2 := hz.2 0
  rw [counterex_cbfFilter_eq_one (by linarith), LinearEquiv.refl_apply,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Subsingleton.elim i 0, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  rcases le_or_gt (z 0) (1 / 10) with h1 | h1
  · rw [counterexReLUNN_eval_on_left (by linarith) h1]; constructor <;> linarith
  · rcases le_or_gt (z 0) (2 / 10) with h2 | h2
    · rw [counterexReLUNN_eval_on_mid h1.le h2]; constructor <;> linarith
    · rw [counterexReLUNN_eval_on_right h2.le]; constructor <;> linarith

end CounterexampleNetwork

/-! ### 3. Closed-Form Trajectories and Refutation of Unperturbed Theorems 1 and 2 -/

section CounterexampleTrajectories

/-- Exact filtered trajectory `x(t) = (1/2)(1 - e^{-2t})` starting from `x(0) = 0`. -/
noncomputable def counterexX (t : ℝ) (_ : Fin 1) : ℝ := (1 / 2) * (1 - Real.exp (-2 * t))

/-- Definitional unfolding of `counterexX`. -/
theorem counterexX_def (t : ℝ) :
    counterexX t = fun _ ↦ (1 / 2) * (1 - Real.exp (-2 * t)) := by rfl

@[simp, grind =]
theorem counterexX_apply (t : ℝ) (i : Fin 1) :
    counterexX t i = (1 / 2) * (1 - Real.exp (-2 * t)) := by rfl

/-- Exact FNN-controlled trajectory `x_nn(t) = (1/12)(1 - e^{-12t})` starting from `x_nn(0) = 0`. -/
noncomputable def counterexXNN (t : ℝ) (_ : Fin 1) : ℝ := (1 / 12) * (1 - Real.exp (-12 * t))

/-- Definitional unfolding of `counterexXNN`. -/
theorem counterexXNN_def (t : ℝ) :
    counterexXNN t = fun _ ↦ (1 / 12) * (1 - Real.exp (-12 * t)) := by rfl

@[simp, grind =]
theorem counterexXNN_apply (t : ℝ) (i : Fin 1) :
    counterexXNN t i = (1 / 12) * (1 - Real.exp (-12 * t)) := by rfl

/-- Initial conditions `counterexX 0 = 0` and `counterexXNN 0 = 0`. -/
theorem counterexTraj_init : counterexX 0 = 0 ∧ counterexXNN 0 = 0 :=
  ⟨funext fun i ↦ by rw [Subsingleton.elim i 0]; simp,
    funext fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩

/-- For all `t ≥ 0`, `counterexX t ∈ [0, 1/2]`. -/
theorem counterexX_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    counterexX t ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2) := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Subsingleton.elim i 0, Pi.zero_apply, counterexX_apply]; linarith
  · rw [Subsingleton.elim i 0, counterexX_apply]; linarith

/-- For all `t ≥ 0`, `counterexXNN t ∈ [0, 1/10]`. -/
theorem counterexXNN_mem_Icc_small {t : ℝ} (ht : 0 ≤ t) :
    counterexXNN t ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 10) := by
  have hexp_pos : 0 < Real.exp (-12 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-12 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Subsingleton.elim i 0, Pi.zero_apply, counterexXNN_apply]; linarith
  · rw [Subsingleton.elim i 0, counterexXNN_apply]; linarith

/-- For all `t ≥ 0`, `counterexXNN t ∈ [0, 1/2]`. -/
theorem counterexXNN_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    counterexXNN t ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 2) := by
  have h := counterexXNN_mem_Icc_small ht
  refine ⟨h.1, fun i ↦ (h.2 i).trans ?_⟩
  rw [Subsingleton.elim i 0]; norm_num

/-- `counterexX` solves the CBF-filtered ODE for all `t ≥ 0`. -/
theorem counterexX_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt counterexX
      (filteredField counterexSys counterexKappa counterexH counterexAlpha counterexEll
        (counterexX t)) t := by
  have hx_le : counterexX t 0 ≤ 2 := by
    have h := (counterexX_mem_Icc ht).2 0
    linarith
  rw [filteredField_apply, counterex_cbfFilter_eq_one hx_le, counterexSys_nominalField]
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t :=
    ((hasDerivAt_id t).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-2 * s)) (0 - Real.exp (-2 * t) * (-2)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h1.exp
  refine (h2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [counterexX_apply, counterexSys_inputMatrix, Matrix.one_mulVec, Pi.add_apply]
  ring

/-- `counterexXNN` solves the FNN-controlled ODE for all `t ≥ 0`. -/
theorem counterexXNN_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt counterexXNN
      (nnControlledField (counterexSys.nominalField counterexKappa) counterexSys.inputMatrix
        counterexReLUNN.eval (counterexXNN t)) t := by
  have hmem := counterexXNN_mem_Icc_small ht
  have h0 : 0 ≤ counterexXNN t 0 := hmem.1 0
  have hlo : -1 ≤ counterexXNN t 0 := by linarith
  have hhi : counterexXNN t 0 ≤ 1 / 10 := hmem.2 0
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [Subsingleton.elim i 0, nnControlledField_apply, counterexSys_nominalField]
  have h1 : HasDerivAt (fun s : ℝ ↦ -12 * s) (-12) t :=
    ((hasDerivAt_id t).const_mul (-12 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-12 * s))
      (0 - Real.exp (-12 * t) * (-12)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h1.exp
  refine (h2.const_mul (1 / 12 : ℝ)).congr_deriv ?_
  simp only [counterexSys_inputMatrix, Matrix.one_mulVec]
  rw [counterexReLUNN_eval_on_left hlo hhi, counterexXNN_apply]
  ring

/-- Local affine slope matrix `C = [-10]` of `counterexReLUNN.eval` on `[0, 1/10]`. -/
def counterexC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -10

/-- Definitional unfolding of `counterexC`. -/
theorem counterexC_def : counterexC = Matrix.of fun _ _ ↦ -10 := by rfl

@[simp, grind =]
theorem counterexC_apply (i j : Fin 1) : counterexC i j = -10 := by rfl

/-- On `[0, 1/10]`, `counterexReLUNN.eval z` coincides exactly with `counterexC *ᵥ z + 1`. -/
theorem counterexReLUNN_exact_affine_on_small {z : Fin 1 → ℝ}
    (hz : z ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 10)) :
    counterexReLUNN.eval z = counterexC *ᵥ z + fun _ ↦ 1 := by
  ext i
  rw [Subsingleton.elim i 0]
  have h0 : 0 ≤ z 0 := hz.1 0
  have hlo : -1 ≤ z 0 := by linarith
  have hhi : z 0 ≤ 1 / 10 := hz.2 0
  rw [counterexReLUNN_eval_on_left hlo hhi]
  simp [Matrix.mulVec, dotProduct]

/-- The source paper's affine-substituted field `z ↦ f̃(z) + C z = -12 z` has global one-sided
Lipschitz constant at most `-12`. -/
theorem counterex_source_osLip_le :
    osLipOn (fun z : Fin 1 → ℝ ↦ counterexSys.nominalField counterexKappa z + counterexC *ᵥ z)
      Set.univ ≤ ((-12 : ℝ) : EReal) := by
  rw [osLipOn_le_coe_iff]
  intro x _ y _
  have hdiff :
      (counterexSys.nominalField counterexKappa x + counterexC *ᵥ x) -
        (counterexSys.nominalField counterexKappa y + counterexC *ᵥ y) =
      (-12 : ℝ) • (x - y) := by
    ext i
    rw [Subsingleton.elim i 0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      counterexSys_nominalField, counterexSys_nominalField]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, counterexC_apply,
      Pi.sub_apply]
    ring
  rw [hdiff]
  have hstep : (x - y) + (1 / 12 : ℝ) • ((-12 : ℝ) • (x - y)) = 0 := by
    rw [smul_smul]; norm_num
  calc NormedSpace.normTangentPos (x - y) ((-12 : ℝ) • (x - y))
    _ ≤ (‖(x - y) + (1 / 12 : ℝ) • ((-12 : ℝ) • (x - y))‖ - ‖x - y‖) / (1 / 12 : ℝ) :=
        NormedSpace.normTangentPos_le_div (x - y) ((-12 : ℝ) • (x - y)) (by norm_num)
    _ = -12 * ‖x - y‖ := by
        rw [hstep, norm_zero, zero_sub]
        field_simp

private lemma exp_neg_two_le_one_fifth : Real.exp (-2) ≤ 1 / 5 := by
  have hsum : (5 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)

/-- Exact evaluation and upper bound `closenessGain (fun _ ↦ -12) 1 < 1 / 12` at `t = 1`. -/
theorem counterex_closenessGain_one :
    closenessGain (fun _ ↦ -12) 1 = (1 - Real.exp (-12)) / 12 ∧
      0 < closenessGain (fun _ ↦ -12) 1 ∧
      closenessGain (fun _ ↦ -12) 1 < 1 / 12 := by
  have heq : closenessGain (fun _ ↦ -12) 1 = (1 - Real.exp (-12)) / 12 := by
    rw [closenessGain_const_of_ne_zero (by norm_num : (-12 : ℝ) ≠ 0) 1, mul_one]
    ring
  have hexp_pos : 0 < Real.exp (-12) := Real.exp_pos (-12)
  have hexp_lt : Real.exp (-12) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; linarith
  · rw [heq]; linarith

/-- **Counterexample refuting the source closeness bound**: at `t = 1`, the true trajectory
distance exceeds the source paper's predicted radius
`r_1 = 1 * 1 * closenessGain (fun _ ↦ -12) 1`. -/
theorem counterex_not_closeness_bound :
    1 * 1 * closenessGain (fun _ ↦ -12) 1 <
      ‖LinearEquiv.refl ℝ (Fin 1 → ℝ) (counterexX 1 - counterexXNN 1)‖ := by
  have hgain := counterex_closenessGain_one.2.2
  have hexp2 := exp_neg_two_le_one_fifth
  have hexp12 : 0 < Real.exp (-12) := Real.exp_pos (-12)
  have hdiff : (7 / 24 : ℝ) < counterexX 1 0 - counterexXNN 1 0 := by
    rw [counterexX_apply, counterexXNN_apply, mul_one, mul_one]
    linarith
  have hpi : ‖(counterexX 1 - counterexXNN 1) 0‖ ≤ ‖counterexX 1 - counterexXNN 1‖ :=
    norm_le_pi_norm (counterexX 1 - counterexXNN 1) 0
  rw [Real.norm_eq_abs, Pi.sub_apply] at hpi
  have hnorm : counterexX 1 0 - counterexXNN 1 0 ≤
      ‖LinearEquiv.refl ℝ (Fin 1 → ℝ) (counterexX 1 - counterexXNN 1)‖ := by
    rw [LinearEquiv.refl_apply]
    exact (le_abs_self _).trans hpi
  linarith

/-- **Counterexample refuting the source Minkowski-sum bound (pointwise NN box)**: at `t = 1`,
`counterexX 1` does not belong to `[x_nn(1), x_nn(1)] ⊕ B(r_1, 0)`. -/
theorem counterex_not_minkowskiSum_point :
    counterexX 1 ∉
      minkowskiSum (Set.Icc (counterexXNN 1) (counterexXNN 1))
        (normBall (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (1 * 1 * closenessGain (fun _ ↦ -12) 1) 0) := by
  intro hmem
  obtain ⟨u, hu, v, hv, huv⟩ := mem_minkowskiSum_iff.mp hmem
  have hu_eq : u = counterexXNN 1 := le_antisymm hu.2 hu.1
  rw [mem_normBall_iff, sub_zero] at hv
  have hv_eq : v = counterexX 1 - counterexXNN 1 := by
    rw [hu_eq] at huv
    exact eq_sub_of_add_eq' huv
  rw [hv_eq] at hv
  exact not_le_of_gt counterex_not_closeness_bound hv

/-- **Counterexample refuting the source Minkowski-sum bound (enclosing NN interval)**: even
using the full `[0, 1/10]` enclosure of `x_nn` on `[0, ∞)`, `counterexX 1` lies outside
`[0, 1/10] ⊕ B(r_1, 0)`. -/
theorem counterex_not_minkowskiSum_box :
    counterexX 1 ∉
      minkowskiSum (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1 / 10))
        (normBall (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (1 * 1 * closenessGain (fun _ ↦ -12) 1) 0) := by
  have hr_nonneg : 0 ≤ 1 * 1 * closenessGain (fun _ ↦ -12) 1 := by
    linarith [counterex_closenessGain_one.2.1]
  have hord : (0 : Fin 1 → ℝ) ≤ fun _ ↦ 1 / 10 := by
    intro i; rw [Subsingleton.elim i 0]; norm_num
  rw [normBall_refl_eq_closedBall, Icc_minkowskiSum_closedBall_zero_eq hord hr_nonneg]
  intro hmem
  have hhi := hmem.2 0
  simp only [Pi.add_apply] at hhi
  have hexp2 := exp_neg_two_le_one_fifth
  have hgain := counterex_closenessGain_one.2.2
  have hx1 : (2 / 5 : ℝ) ≤ counterexX 1 0 := by
    rw [counterexX_apply, mul_one]
    linarith
  linarith

end CounterexampleTrajectories

end Papers.arxiv_2504_08249
