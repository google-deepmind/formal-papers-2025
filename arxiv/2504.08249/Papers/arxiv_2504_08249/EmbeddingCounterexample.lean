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

public import Papers.arxiv_2504_08249.FilterRegularity
public import Papers.arxiv_2504_08249.MixedMonotoneEmbedding

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counterexample to the Source Mixed-Monotone Embedding Equation

Formalization in Lean under standard Lean axioms of the 1D control-affine safety-filter
counterexample refuting the state-dependent input-matrix embedding formula in Section 3.1, Eq. (7)
of Ajeyemi, Jafarpour, and Dall'Anese, *Neural Network-assisted Interval Reachability for Systems
with Control Barrier Function-Based Safe Controllers* (`arXiv:2504.08249v1`), while satisfying all
standing regularity, stabilization, CBF, and constraint-qualification hypotheses (Assumptions 1 and
2) and admitting an explicit continuous closed-form safety filter.

## Main declarations

- **1D control-affine CBF system and standing assumptions**: `embCounterexSys`, `embCounterexKappa`,
  `embCounterexH`, `embCounterexAlpha`, `embCounterexEll`, `counterexFTilde`, `counterexG`,
  `embCounterexSys_isC1`, `embCounterex_isNominalStabilizing`, `embCounterex_isCBF`,
  `embCounterex_assumption1`, `embCounterex_assumption2`, `embCounterex_cbfFilter_eq`,
  `embCounterex_cbfFilter_continuous`.
- **FNN controller and localized interval/CROWN enclosures**: `counterexNN`, `counterexNN_eval`,
  `counterexNN_hasSlopeBoundedActivations`, `counterexFInc`, `counterexFInc_isGlobalInclusion`,
  `counterexGInc`, `counterexGInc_isMatrixInclusionOn`, `counterexAffine`,
  `counterexAffine_isAffineEnclosureOn`.
- **Source Eq. (7) vector fields, exact ODE trajectories, and enclosure refutation**:
  `paperEq7RhsLo`, `paperEq7RhsHi`, `counterexXLo`, `counterexXHi`, `counterexFlow`,
  `counterexX_init`, `counterexFlow_zero`, `counterex_mem_Y`, `embCounterexX_hasDerivAt`,
  `counterexFlow_hasDerivAt`, `counterexFlow_not_mem_paperEq7_Icc`,
  `nnReachSet_not_subset_paperEq7_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2504.08249v1`), Section 3.1 (Eqs. (7)–(8), lines 236–257).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2504_08249

/-! ### 1. 1D Control-Affine System, Standing Assumptions, and Closed-Form Safety Filter -/

section CounterexampleSystem

/-- 1D control-affine system $\dot{x} = -\frac{5}{2} x - (1 + x^2) u$ for the embedding
counterexample. -/
def embCounterexSys : ControlAffineSystem 1 1 where
  drift x := fun _ ↦ -(5 / 2 : ℝ) * x 0
  inputMatrix x := fun _ _ ↦ -(1 + (x 0) ^ 2)

/-- Definitional unfolding of `embCounterexSys`. -/
theorem embCounterexSys_def :
    embCounterexSys =
      { drift := fun x _ ↦ -(5 / 2 : ℝ) * x 0
        inputMatrix := fun x _ _ ↦ -(1 + (x 0) ^ 2) } := by rfl

@[simp, grind =]
theorem embCounterexSys_drift_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    embCounterexSys.drift x i = -(5 / 2 : ℝ) * x 0 := by rfl

@[simp, grind =]
theorem embCounterexSys_inputMatrix_apply (x : Fin 1 → ℝ) (i j : Fin 1) :
    embCounterexSys.inputMatrix x i j = -(1 + (x 0) ^ 2) := by rfl

/-- Zero nominal controller $\kappa(x) = 0$ for `embCounterexSys`. -/
def embCounterexKappa : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0

/-- Definitional unfolding of `embCounterexKappa`. -/
theorem embCounterexKappa_def :
    embCounterexKappa = fun _ ↦ 0 := by rfl

@[simp, grind =]
theorem embCounterexKappa_apply (x : Fin 1 → ℝ) :
    embCounterexKappa x = 0 := by rfl

/-- Control barrier function $h_1(x) = x_0 + 1$ defining safe set $[-1, \infty)$. -/
def embCounterexH : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ x 0 + 1

/-- Definitional unfolding of `embCounterexH`. -/
theorem embCounterexH_def :
    embCounterexH = fun _ x ↦ x 0 + 1 := by rfl

@[simp, grind =]
theorem embCounterexH_apply (i : Fin 1) (x : Fin 1 → ℝ) :
    embCounterexH i x = x 0 + 1 := by rfl

/-- Linear extended class-$\mathcal{K}_\infty$ function $\alpha_1(s) = s$. -/
def embCounterexAlpha : Fin 1 → ℝ → ℝ := fun _ s ↦ s

/-- Definitional unfolding of `embCounterexAlpha`. -/
theorem embCounterexAlpha_def :
    embCounterexAlpha = fun _ s ↦ s := by rfl

@[simp, grind =]
theorem embCounterexAlpha_apply (i : Fin 1) (s : ℝ) :
    embCounterexAlpha i s = s := by rfl

/-- Empty additional performance-constraint family ($L = 0$). -/
def embCounterexEll : Fin 0 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := Fin.elim0

/-- Definitional unfolding of `embCounterexEll`. -/
theorem embCounterexEll_def :
    embCounterexEll = Fin.elim0 := by rfl

/-- Nominal closed-loop drift $\tilde{f}(x) = -\frac{5}{2} x$ in the embedding counterexample. -/
def counterexFTilde (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  embCounterexSys.nominalField embCounterexKappa x

/-- Definitional unfolding of `counterexFTilde`. -/
theorem counterexFTilde_def (x : Fin 1 → ℝ) :
    counterexFTilde x = embCounterexSys.nominalField embCounterexKappa x := by rfl

/-- Coordinatewise evaluation of `counterexFTilde`. -/
@[simp, grind =]
theorem counterexFTilde_apply (x : Fin 1 → ℝ) (i : Fin 1) :
    counterexFTilde x i = -(5 / 2 : ℝ) * x 0 := by
  simp [counterexFTilde_def, ControlAffineSystem.nominalField_apply,
    ControlAffineSystem.field_apply]

/-- Input matrix $g(x) = -(1 + x^2)$ in the embedding counterexample. -/
def counterexG (x : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := embCounterexSys.inputMatrix x

/-- Definitional unfolding of `counterexG`. -/
theorem counterexG_def (x : Fin 1 → ℝ) :
    counterexG x = embCounterexSys.inputMatrix x := by rfl

@[simp, grind =]
theorem counterexG_apply (x : Fin 1 → ℝ) (i j : Fin 1) :
    counterexG x i j = -(1 + (x 0) ^ 2) := by rfl

/-- Continuous differentiability ($C^1$) of `embCounterexSys`. -/
theorem embCounterexSys_isC1 : embCounterexSys.IsC1 := by
  rw [ControlAffineSystem.isC1_iff_entries]
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  exact ⟨contDiff_pi.mpr fun _ ↦ (-(5 / 2 : ℝ) • p₀).contDiff,
    fun _ _ ↦ (contDiff_const.add (p₀.contDiff.pow 2)).neg⟩

/-- `embCounterexKappa = 0` renders `0` globally asymptotically stable for `embCounterexSys`. -/
theorem embCounterex_isNominalStabilizing :
    IsNominalStabilizing embCounterexSys embCounterexKappa := by
  let V : (Fin 1 → ℝ) → ℝ := fun z ↦ (z 0) ^ 2
  have hnorm_eq (z : Fin 1 → ℝ) : ‖z‖ ^ 2 = V z := by
    have hpi : ‖z‖ = |z 0| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        rw [Subsingleton.elim i 0, Real.norm_eq_abs])
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 0)
    rw [hpi, sq_abs]
  refine isNominalStabilizing_of_quadratic_lyapunov (LipschitzWith.const 0).locallyLipschitz
    (fun x ↦ ⟨fun h0 ↦ funext fun i ↦ by
      have h := congrFun h0 0
      rw [Pi.zero_apply, ← counterexFTilde_def, counterexFTilde_apply] at h
      rw [Subsingleton.elim i 0, Pi.zero_apply]; linarith,
      fun hx ↦ funext fun i ↦ by
      rw [hx, Subsingleton.elim i 0, ← counterexFTilde_def, counterexFTilde_apply]; simp⟩)
    V zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 5)
    (by change Continuous (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2); fun_prop)
    (fun z ↦ by rw [one_mul, hnorm_eq z]; exact ⟨le_rfl, le_rfl⟩) fun _ x hx t ht ↦ ?_
  have hd : HasDerivWithinAt x (fun _ ↦ -(5 / 2 : ℝ) * x t 0) (Set.Ici t) t := by
    have hnom : embCounterexSys.nominalField embCounterexKappa (x t) =
        fun _ ↦ -(5 / 2 : ℝ) * x t 0 :=
      funext fun i ↦ by rw [← counterexFTilde_def, counterexFTilde_apply]
    simpa only [hnom] using hx.hasDerivWithinAt_Ici ht
  have hd0 := (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivWithinAt t hd
  have hsq : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2) (-5 * V (x t)) (Set.Ici t) t := by
    have hpow : HasDerivWithinAt (fun s ↦ (x s 0) ^ 2)
        ((2 : ℕ) * (x t 0) ^ (2 - 1) * (-(5 / 2 : ℝ) * x t 0)) (Set.Ici t) t := hd0.pow 2
    exact hpow.congr_deriv (by dsimp only [V]; norm_num; ring)
  exact ⟨-5 * V (x t), hsq, by rw [hnorm_eq (x t)]⟩

private lemma fderiv_embCounterexH_zero (x : Fin 1 → ℝ) :
    fderiv ℝ (embCounterexH 0) x = ContinuousLinearMap.proj (0 : Fin 1) := by
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have heq : embCounterexH 0 = fun z : Fin 1 → ℝ ↦ p₀ z + 1 := by ext z; rfl
  rw [heq]
  exact (p₀.hasFDerivAt.add_const (1 : ℝ)).fderiv

private lemma embCounterex_cbf_eval (θ x : Fin 1 → ℝ) :
    fderiv ℝ (embCounterexH 0) x (embCounterexSys.field (embCounterexKappa x + θ) x) +
      embCounterexAlpha 0 (embCounterexH 0 x) =
      1 - (3 / 2 : ℝ) * x 0 - (1 + (x 0) ^ 2) * θ 0 := by
  rw [fderiv_embCounterexH_zero]
  simp only [ContinuousLinearMap.proj_apply, ControlAffineSystem.field_apply,
    embCounterexSys_drift_apply, embCounterexSys_inputMatrix_apply, embCounterexKappa_apply,
    embCounterexAlpha_apply, embCounterexH_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Pi.add_apply, zero_add]
  ring

/-- `embCounterexH 0` is a valid control barrier function for `embCounterexSys` globally. -/
theorem embCounterex_isCBF :
    IsControlBarrierFunction embCounterexSys {x | 0 ≤ embCounterexH 0 x} (embCounterexH 0) := by
  rw [isControlBarrierFunction_iff]
  have hcont : Continuous (embCounterexH 0) := by
    change Continuous (fun x : Fin 1 → ℝ ↦ x 0 + 1); fun_prop
  have hcl : closure {x : Fin 1 → ℝ | 0 ≤ embCounterexH 0 x} =
      {x : Fin 1 → ℝ | 0 ≤ embCounterexH 0 x} :=
    (isClosed_Ici.preimage hcont).closure_eq
  have hint : interior {x : Fin 1 → ℝ | 0 ≤ embCounterexH 0 x} =
      {x : Fin 1 → ℝ | 0 < embCounterexH 0 x} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal
      (fun _ (hx : 0 < embCounterexH 0 _) ↦ le_of_lt hx) (isOpen_Ioi.preimage hcont))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hmem : 0 ≤ embCounterexH 0 (fun _ ↦ x 0 - r / 2) := hball (by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; rw [Subsingleton.elim i 0]
      change |x 0 - r / 2 - x 0| < r
      rw [show x 0 - r / 2 - x 0 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    change 0 ≤ x 0 - r / 2 + 1 at hmem; change 0 < x 0 + 1; linarith
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  have hh_eq : embCounterexH 0 = fun x : Fin 1 → ℝ ↦ p₀ x + 1 := by ext x; rfl
  refine ⟨hh_eq ▸ (p₀.contDiff.add contDiff_const), rfl, ?_, embCounterexAlpha 0, ?_,
    fun x _ ↦ ⟨fun _ ↦ -1, ?_⟩⟩
  · ext x; simp only [frontier, hcl, hint, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h0 ↦ ⟨le_of_eq h0.symm, le_of_eq h0⟩⟩
  · change IsExtendedClassKInf id
    exact isExtendedClassKInf_id
  · have hev := embCounterex_cbf_eval (fun _ ↦ -1) x
    rw [embCounterexKappa_apply, zero_add] at hev
    rw [hev]
    nlinarith [sq_nonneg (x 0 - 3 / 4)]

/-- `embCounterexH` satisfies boundary regularity and interior origin containment
(`SatisfiesAssumption1`). -/
theorem embCounterex_assumption1 : SatisfiesAssumption1 embCounterexH := by
  rw [satisfiesAssumption1_iff]
  refine ⟨fun i x _ ↦ ?_, ⟨0, ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, fderiv_embCounterexH_zero]
    exact fun h0 ↦ by have hv := DFunLike.congr_fun h0 (fun _ ↦ 1); simp at hv
  · rw [mem_cbfSafeSet_iff]; intro i; rw [Subsingleton.elim i 0]
    change 0 ≤ (0 : Fin 1 → ℝ) 0 + 1; norm_num
  · have hcont : Continuous (embCounterexH 0) := by
      change Continuous (fun x : Fin 1 → ℝ ↦ x 0 + 1); fun_prop
    refine interior_mono (fun x hx ↦ mem_cbfSafeSet_iff.mpr fun i ↦ by
      rw [Subsingleton.elim i 0]; exact le_of_lt hx)
      (mem_interior_iff_mem_nhds.mpr ((isOpen_Ioi.preimage hcont).mem_nhds
        (by change (0 : ℝ) < (0 : Fin 1 → ℝ) 0 + 1; norm_num)))

private lemma embCounterex_grad_inr (θ d x : Fin 1 → ℝ) :
    constraintGradTheta embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha
      embCounterexEll (Sum.inr 0) θ x d = (1 + (x 0) ^ 2) * d 0 := by
  rw [constraintGradTheta_inr_apply, fderiv_embCounterexH_zero]
  simp [Matrix.mulVec, dotProduct]; ring

private lemma embCounterex_mem_feasible_iff (x : Fin 1 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    θ ∈ cbfFeasibleSet embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha
        embCounterexEll x ↔
      θ.ofLp 0 ≤ (1 - (3 / 2 : ℝ) * x 0) / (1 + (x 0) ^ 2) := by
  have hpos : (0 : ℝ) < 1 + (x 0) ^ 2 := by positivity
  rw [mem_cbfFeasibleSet_iff]
  constructor
  · intro ⟨_, h2⟩
    have h2' := h2 0
    rw [embCounterex_cbf_eval] at h2'
    rw [le_div_iff₀ hpos, mul_comm]
    linarith
  · intro hle
    rw [le_div_iff₀ hpos, mul_comm] at hle
    refine ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, embCounterex_cbf_eval]
    linarith

/-- `embCounterexSys` satisfies global feasibility, MFCQ, and CRCQ (`SatisfiesAssumption2`) on
`ℝ`. -/
theorem embCounterex_assumption2 :
    SatisfiesAssumption2 embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha
      embCounterexEll := by
  rw [satisfiesAssumption2_iff]
  intro x
  refine ⟨fun j ↦ Fin.elim0 j, ⟨WithLp.toLp 2 (fun _ ↦ -1), ?_⟩,
    fun θ _ ↦ ⟨satisfiesMFCQAt_iff.mpr ?_, satisfiesCRCQAt_iff.mpr ?_⟩⟩
  · rw [mem_cbfFeasibleSet_iff]
    refine ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, embCounterex_cbf_eval]
    change 1 - (3 / 2 : ℝ) * x 0 - (1 + (x 0) ^ 2) * (-1) ≥ 0
    nlinarith [sq_nonneg (x 0 - 3 / 4)]
  · refine ⟨fun _ ↦ -1, fun k _ ↦ ?_⟩
    rcases k with j | i
    · exact Fin.elim0 j
    · rw [Subsingleton.elim i 0, embCounterex_grad_inr]; nlinarith [sq_nonneg (x 0)]
  · refine ⟨Set.univ, Filter.univ_mem, fun J _ p _ ↦ ?_⟩
    by_cases hJ : Nonempty J
    · have hspan (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
          Submodule.span ℝ (Set.range fun k : J ↦ constraintGradTheta embCounterexSys
            embCounterexKappa embCounterexH embCounterexAlpha embCounterexEll k q.1 q.2) = ⊤ := by
        obtain ⟨k₀⟩ := hJ
        let v₀ := constraintGradTheta embCounterexSys embCounterexKappa embCounterexH
          embCounterexAlpha embCounterexEll k₀.1 q.1 q.2
        have hk₀ : k₀.1 = Sum.inr 0 := by
          rcases k₀.1 with j | i
          · exact Fin.elim0 j
          · exact congrArg Sum.inr (Subsingleton.elim i 0)
        have hpos : (1 + (q.2 0) ^ 2 : ℝ) ≠ 0 := by positivity
        rw [eq_top_iff]; intro L _
        have hL : L = (L (fun _ ↦ 1) / (1 + (q.2 0) ^ 2)) • v₀ := by
          ext d
          have hd : d = d 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
            ext i; rw [Subsingleton.elim i 0]; simp
          conv_lhs => rw [hd, map_smul, smul_eq_mul]
          rw [smul_apply, smul_eq_mul]
          change d 0 * L _ = _ * (constraintGradTheta _ _ _ _ _ k₀.1 q.1 q.2 d)
          rw [hk₀, embCounterex_grad_inr]; field_simp [hpos]
        rw [hL]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k₀, rfl⟩)
      rw [hspan p, hspan (θ, x)]
    · have hem (q : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : (Set.range fun k : J ↦ constraintGradTheta
          embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha embCounterexEll k
          q.1 q.2) = ∅ := by
        ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun k ↦ False.elim (hJ ⟨k⟩)
      rw [hem p, hem (θ, x)]

/-- Exact closed-form evaluation of the safety filter `cbfFilter` for `embCounterexSys`:
$v(x)_0 = \min\!\left(0, \frac{1 - \frac{3}{2} x_0}{1 + x_0^2}\right)$ for all $x \in \mathbb{R}$.
-/
theorem embCounterex_cbfFilter_eq (x : Fin 1 → ℝ) :
    cbfFilter embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha embCounterexEll x
      0 = min 0 ((1 - (3 / 2 : ℝ) * x 0) / (1 + (x 0) ^ 2)) := by
  let B : ℝ := (1 - (3 / 2 : ℝ) * x 0) / (1 + (x 0) ^ 2)
  let θStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ min 0 B)
  have hfeas : θStar ∈ cbfFeasibleSet embCounterexSys embCounterexKappa embCounterexH
      embCounterexAlpha embCounterexEll x :=
    (embCounterex_mem_feasible_iff x θStar).mpr (min_le_right 0 B)
  have heq := cbfFilter_eq_of_min_half_norm_sq embCounterexSys embCounterexKappa embCounterexH
    embCounterexAlpha embCounterexEll x (embCounterex_assumption2.convex_cbfFeasibleSet x) hfeas
    fun w hw ↦ ?_
  · exact congrFun heq 0
  · have hw0 : w.ofLp 0 ≤ B := (embCounterex_mem_feasible_iff x w).mp hw
    have hnormStar : ‖θStar‖ ^ 2 = (min 0 B) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [θStar]
    have hnormW : (min 0 B) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      rcases le_or_gt 0 B with hB | hB
      · rw [min_eq_left hB, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [min_eq_right hB.le]
        nlinarith
    linarith

/-- Global continuity of the safety filter `cbfFilter` for `embCounterexSys`. -/
theorem embCounterex_cbfFilter_continuous :
    Continuous
      (cbfFilter embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha
        embCounterexEll) := by
  have hfun : cbfFilter embCounterexSys embCounterexKappa embCounterexH embCounterexAlpha
      embCounterexEll =
      fun x _ ↦ min 0 ((1 - (3 / 2 : ℝ) * x 0) / (1 + (x 0) ^ 2)) := by
    ext x i
    rw [Subsingleton.elim i 0, embCounterex_cbfFilter_eq]
  rw [hfun]
  refine continuous_pi fun _ ↦ continuous_const.min ?_
  refine Continuous.div ?_ ?_ (fun x ↦ by positivity)
  · fun_prop
  · fun_prop

end CounterexampleSystem

/-! ### 2. FNN Controller, Inclusion Maps, and Refutation of Source Eq. (7) -/

section CounterexampleRefutation

/-- Zero-hidden-layer FNN representing $\mathcal{N}(x) = -1$ in the embedding counterexample. -/
def counterexNN : FeedforwardNN 1 1 0 where
  hiddenDim := Fin.elim0
  weights i := Fin.elim0 i
  biases i := Fin.elim0 i
  activations i := Fin.elim0 i
  outWeight := 0
  outBias _ := -1

/-- Definitional unfolding of `counterexNN`. -/
theorem counterexNN_def :
    counterexNN =
      { hiddenDim := Fin.elim0
        weights := fun i ↦ Fin.elim0 i
        biases := fun i ↦ Fin.elim0 i
        activations := fun i ↦ Fin.elim0 i
        outWeight := 0
        outBias := fun _ ↦ -1 } := by rfl

/-- Constant output `counterexNN.eval x = fun _ ↦ -1`. -/
@[grind =]
theorem counterexNN_eval (x : Fin 1 → ℝ) :
    counterexNN.eval x = fun _ ↦ -1 := by
  rw [FeedforwardNN.eval_zero]
  ext i
  change (0 *ᵥ x) i + (-1 : ℝ) = -1
  rw [Matrix.zero_mulVec, Pi.zero_apply, zero_add]

/-- `counterexNN` vacuously satisfies `HasSlopeBoundedActivations`. -/
theorem counterexNN_hasSlopeBoundedActivations : counterexNN.HasSlopeBoundedActivations :=
  FeedforwardNN.hasSlopeBoundedActivations_iff.mpr fun i ↦ Fin.elim0 i

/-- Exact inclusion map $\tilde{\underline{\mathsf{F}}}(u, v) = -\frac{5}{2} v$,
$\tilde{\overline{\mathsf{F}}}(u, v) = -\frac{5}{2} u$ for `counterexFTilde`. -/
def counterexFInc : InclusionMap 1 1 where
  lo _ v _ := -(5 / 2 : ℝ) * v 0
  hi u _ _ := -(5 / 2 : ℝ) * u 0

/-- Definitional unfolding of `counterexFInc`. -/
theorem counterexFInc_def :
    counterexFInc =
      { lo := fun _ v _ ↦ -(5 / 2 : ℝ) * v 0
        hi := fun u _ _ ↦ -(5 / 2 : ℝ) * u 0 } := by rfl

@[simp, grind =]
theorem counterexFInc_lo_apply (u v : Fin 1 → ℝ) (i : Fin 1) :
    counterexFInc.lo u v i = -(5 / 2 : ℝ) * v 0 := by rfl

@[simp, grind =]
theorem counterexFInc_hi_apply (u v : Fin 1 → ℝ) (i : Fin 1) :
    counterexFInc.hi u v i = -(5 / 2 : ℝ) * u 0 := by rfl

/-- `counterexFInc` is a global inclusion map for `counterexFTilde`. -/
theorem counterexFInc_isGlobalInclusion : IsGlobalInclusion counterexFInc counterexFTilde :=
  isGlobalInclusion_iff.mpr fun _ _ _ x hx ↦
    ⟨fun i ↦ by rw [counterexFInc_lo_apply, counterexFTilde_apply]; linarith [hx.2 0],
      fun i ↦ by rw [counterexFInc_hi_apply, counterexFTilde_apply]; linarith [hx.1 0]⟩

/-- Exact matrix inclusion map $\underline{\mathsf{G}}(u, v) = -(1 + v^2)$,
$\overline{\mathsf{G}}(u, v) = -(1 + u^2)$ on $[0, 3]$. -/
def counterexGInc : MatrixInclusionMap 1 1 where
  lo _ v _ _ := -(1 + (v 0) ^ 2)
  hi u _ _ _ := -(1 + (u 0) ^ 2)

/-- Definitional unfolding of `counterexGInc`. -/
theorem counterexGInc_def :
    counterexGInc =
      { lo := fun _ v _ _ ↦ -(1 + (v 0) ^ 2)
        hi := fun u _ _ _ ↦ -(1 + (u 0) ^ 2) } := by rfl

@[simp, grind =]
theorem counterexGInc_lo_apply (u v : Fin 1 → ℝ) (i j : Fin 1) :
    counterexGInc.lo u v i j = -(1 + (v 0) ^ 2) := by rfl

@[simp, grind =]
theorem counterexGInc_hi_apply (u v : Fin 1 → ℝ) (i j : Fin 1) :
    counterexGInc.hi u v i j = -(1 + (u 0) ^ 2) := by rfl

/-- `counterexGInc` is a valid matrix inclusion map on $[0, 3]$. -/
theorem counterexGInc_isMatrixInclusionOn :
    IsMatrixInclusionOn counterexGInc counterexG 0 (fun _ ↦ 3) :=
  isMatrixInclusionOn_iff.mpr fun u v hu _ _ x hx _ _ ↦ by
    have hux : u 0 ≤ x 0 := hx.1 0
    have hxv : x 0 ≤ v 0 := hx.2 0
    have hu0 : 0 ≤ u 0 := hu 0
    simp only [counterexGInc_lo_apply, counterexGInc_hi_apply, counterexG_apply]
    exact ⟨neg_le_neg (by nlinarith), neg_le_neg (by nlinarith)⟩

/-- Exact localized affine enclosure $(C = 0, \underline{d} = -1, \overline{d} = -1)$ for
`counterexNN.eval`. -/
def counterexAffine : AffineEnclosure 1 1 where
  slope _ _ := 0
  dLo _ _ _ := -1
  dHi _ _ _ := -1

/-- Definitional unfolding of `counterexAffine`. -/
theorem counterexAffine_def :
    counterexAffine =
      { slope := fun _ _ ↦ 0
        dLo := fun _ _ _ ↦ -1
        dHi := fun _ _ _ ↦ -1 } := by rfl

/-- `counterexAffine` is a localized affine enclosure for `counterexNN.eval` on $[0, 3]$. -/
theorem counterexAffine_isAffineEnclosureOn :
    IsAffineEnclosureOn counterexAffine counterexNN.eval 0 (fun _ ↦ 3) := by
  rw [isAffineEnclosureOn_iff]
  intro u v _ _ _ x _
  rw [counterexNN_eval]
  have hzero : counterexAffine.slope u v *ᵥ x = 0 := Matrix.zero_mulVec x
  exact ⟨fun _ ↦ by rw [Pi.add_apply, hzero, Pi.zero_apply, zero_add]; rfl,
    fun _ ↦ by rw [Pi.add_apply, hzero, Pi.zero_apply, zero_add]; rfl⟩

/-- Lower right-hand side of the upper-matrix-only embedding formula for zero-slope affine
bounds. -/
def paperEq7RhsLo {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  F_tilde.lo u (coordReplace v u i) i +
    (posPartMatrix (G.hi u v) *ᵥ A.dLo u v + negPartMatrix (G.hi u v) *ᵥ A.dHi u v) i

/-- Definitional unfolding of `paperEq7RhsLo`. -/
theorem paperEq7RhsLo_def {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    paperEq7RhsLo F_tilde G A u v = fun i ↦
      F_tilde.lo u (coordReplace v u i) i +
        (posPartMatrix (G.hi u v) *ᵥ A.dLo u v + negPartMatrix (G.hi u v) *ᵥ A.dHi u v) i :=
  by rfl

@[simp, grind =]
theorem paperEq7RhsLo_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    paperEq7RhsLo F_tilde G A u v i = F_tilde.lo u (coordReplace v u i) i +
      (posPartMatrix (G.hi u v) *ᵥ A.dLo u v + negPartMatrix (G.hi u v) *ᵥ A.dHi u v) i :=
  by rfl

/-- Upper right-hand side of the upper-matrix-only embedding formula for zero-slope affine
bounds. -/
def paperEq7RhsHi {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  F_tilde.hi (coordReplace u v i) v i +
    (negPartMatrix (G.hi u v) *ᵥ A.dLo u v + posPartMatrix (G.hi u v) *ᵥ A.dHi u v) i

/-- Definitional unfolding of `paperEq7RhsHi`. -/
theorem paperEq7RhsHi_def {n m : ℕ} (F_tilde : InclusionMap n n) (G : MatrixInclusionMap n m)
    (A : AffineEnclosure n m) (u v : Fin n → ℝ) :
    paperEq7RhsHi F_tilde G A u v = fun i ↦
      F_tilde.hi (coordReplace u v i) v i +
        (negPartMatrix (G.hi u v) *ᵥ A.dLo u v + posPartMatrix (G.hi u v) *ᵥ A.dHi u v) i :=
  by rfl

@[simp, grind =]
theorem paperEq7RhsHi_apply {n m : ℕ} (F_tilde : InclusionMap n n)
    (G : MatrixInclusionMap n m) (A : AffineEnclosure n m) (u v : Fin n → ℝ) (i : Fin n) :
    paperEq7RhsHi F_tilde G A u v i = F_tilde.hi (coordReplace u v i) v i +
      (negPartMatrix (G.hi u v) *ᵥ A.dLo u v + posPartMatrix (G.hi u v) *ᵥ A.dHi u v) i :=
  by rfl

/-- Lower trajectory solving `paperEq7RhsLo` from $\underline{x}(0) = 1$. -/
def counterexXLo (t : ℝ) (_ : Fin 1) : ℝ :=
  (2 + Real.exp ((3 / 2 : ℝ) * t)) / (1 + 2 * Real.exp ((3 / 2 : ℝ) * t))

/-- Definitional unfolding of `counterexXLo`. -/
theorem counterexXLo_def (t : ℝ) :
    counterexXLo t = fun _ ↦
      (2 + Real.exp ((3 / 2 : ℝ) * t)) / (1 + 2 * Real.exp ((3 / 2 : ℝ) * t)) := by rfl

@[simp, grind =]
theorem counterexXLo_apply (t : ℝ) (i : Fin 1) :
    counterexXLo t i =
      (2 + Real.exp ((3 / 2 : ℝ) * t)) / (1 + 2 * Real.exp ((3 / 2 : ℝ) * t)) := by rfl

/-- Upper trajectory solving `paperEq7RhsHi` from $\overline{x}(0) = 2$. -/
def counterexXHi (t : ℝ) (_ : Fin 1) : ℝ :=
  counterexXLo t 0 + Real.exp (-(5 / 2 : ℝ) * t)

/-- Definitional unfolding of `counterexXHi`. -/
theorem counterexXHi_def (t : ℝ) :
    counterexXHi t = fun _ ↦ counterexXLo t 0 + Real.exp (-(5 / 2 : ℝ) * t) := by rfl

@[simp, grind =]
theorem counterexXHi_apply (t : ℝ) (i : Fin 1) :
    counterexXHi t i = counterexXLo t 0 + Real.exp (-(5 / 2 : ℝ) * t) := by rfl

/-- Exact closed-loop FNN flow solving $\dot{x} = -\frac{5}{2} x + 1 + x^2$ on $[\frac{1}{2}, 2]$.
-/
def counterexFlow (t : ℝ) (x₀ : Fin 1 → ℝ) (_ : Fin 1) : ℝ :=
  (2 * (2 * x₀ 0 - 1) + (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t)) /
    ((2 * x₀ 0 - 1) + 2 * (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t))

/-- Definitional unfolding of `counterexFlow`. -/
theorem counterexFlow_def (t : ℝ) (x₀ : Fin 1 → ℝ) :
    counterexFlow t x₀ = fun _ ↦
      (2 * (2 * x₀ 0 - 1) + (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t)) /
        ((2 * x₀ 0 - 1) + 2 * (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t)) := by rfl

@[simp, grind =]
theorem counterexFlow_apply (t : ℝ) (x₀ : Fin 1 → ℝ) (i : Fin 1) :
    counterexFlow t x₀ i =
      (2 * (2 * x₀ 0 - 1) + (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t)) /
        ((2 * x₀ 0 - 1) + 2 * (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t)) := by rfl

/-- Initial conditions $\underline{x}(0) = 1$ and $\overline{x}(0) = 2$ for the source embedding
trajectories. -/
theorem counterexX_init :
    counterexXLo 0 = (fun _ ↦ 1) ∧ counterexXHi 0 = (fun _ ↦ 2) :=
  ⟨funext fun _ ↦ by simp; norm_num, funext fun _ ↦ by simp; norm_num⟩

/-- Initial condition $\phi_{\mathrm{nn}}(0, x_0) = x_0$ for the exact closed-loop FNN flow. -/
theorem counterexFlow_zero (x₀ : Fin 1 → ℝ) :
    counterexFlow 0 x₀ = x₀ := funext fun i ↦ by
  rw [Subsingleton.elim i 0, counterexFlow_apply, mul_zero, Real.exp_zero, mul_one, mul_one]
  rw [show (2 * x₀ 0 - 1) + 2 * (2 - x₀ 0) = 3 by ring]; linarith

/-- All counterexample trajectories remain inside $[0, 3]$ for all $t \ge 0$. -/
theorem counterex_mem_Y {t : ℝ} (ht : 0 ≤ t) :
    counterexXLo t ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 3) ∧
      counterexXHi t ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 3) ∧
      ∀ x₀ ∈ Set.Icc (counterexXLo 0) (counterexXHi 0),
        counterexFlow t x₀ ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 3) := by
  have he : 0 < Real.exp ((3 / 2 : ℝ) * t) := Real.exp_pos _
  have he2 : Real.exp (-(5 / 2 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxlo_pos : 0 ≤ counterexXLo t 0 := by rw [counterexXLo_apply]; positivity
  have hxlo_le2 : counterexXLo t 0 ≤ 2 := by
    rw [counterexXLo_apply, div_le_iff₀ (by positivity)]; linarith
  refine ⟨⟨fun i ↦ by rw [Subsingleton.elim i 0]; exact hxlo_pos,
      fun i ↦ by rw [Subsingleton.elim i 0]; change counterexXLo t 0 ≤ 3; linarith⟩,
    ⟨fun i ↦ by
        rw [Subsingleton.elim i 0]; change 0 ≤ counterexXHi t 0
        rw [counterexXHi_apply]; linarith [Real.exp_pos (-(5 / 2 : ℝ) * t)],
      fun i ↦ by
        rw [Subsingleton.elim i 0]; change counterexXHi t 0 ≤ 3
        rw [counterexXHi_apply]; linarith⟩,
    fun x₀ hx₀ ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ x₀ 0 := by
    have h := hx₀.1 0; rw [counterexX_init.1] at h; exact h
  have h2 : x₀ 0 ≤ 2 := by
    have h := hx₀.2 0; rw [counterexX_init.2] at h; exact h
  have hd : 0 < (2 * x₀ 0 - 1) + 2 * (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t) := by
    have : 0 ≤ (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t) := mul_nonneg (by linarith) he.le
    linarith
  exact ⟨fun i ↦ by
      rw [Subsingleton.elim i 0]; change 0 ≤ counterexFlow t x₀ 0; rw [counterexFlow_apply]
      exact div_nonneg (by
        have : 0 ≤ (2 - x₀ 0) * Real.exp ((3 / 2 : ℝ) * t) := mul_nonneg (by linarith) he.le
        linarith) hd.le,
    fun i ↦ by
      rw [Subsingleton.elim i 0]; change counterexFlow t x₀ 0 ≤ 3
      rw [counterexFlow_apply, div_le_iff₀ hd]; nlinarith⟩

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have hd := (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).exp
  simpa only [id_eq] using hd.congr_deriv (mul_comm _ c)

/-- `counterexXLo` and `counterexXHi` solve the system `(paperEq7RhsLo, paperEq7RhsHi)` for all
$t \in \mathbb{R}$. -/
theorem embCounterexX_hasDerivAt (t : ℝ) :
    HasDerivAt counterexXLo (paperEq7RhsLo counterexFInc counterexGInc counterexAffine
      (counterexXLo t) (counterexXHi t)) t ∧
    HasDerivAt counterexXHi (paperEq7RhsHi counterexFInc counterexGInc counterexAffine
      (counterexXLo t) (counterexXHi t)) t := by
  let E := Real.exp ((3 / 2 : ℝ) * t)
  have hdE := hasDerivAt_exp_mul (3 / 2 : ℝ) t
  have hden : 1 + 2 * E ≠ 0 := by positivity
  have hdLo : HasDerivAt (fun s ↦ counterexXLo s 0)
      (((3 / 2 : ℝ) * E * (1 + 2 * E) - (2 + E) * (2 * ((3 / 2 : ℝ) * E))) /
        (1 + 2 * E) ^ 2) t := by
    change HasDerivAt (fun s ↦ (2 + Real.exp ((3 / 2 : ℝ) * s)) /
        (1 + 2 * Real.exp ((3 / 2 : ℝ) * s))) _ t
    exact (((hasDerivAt_const t (2 : ℝ)).fun_add hdE).congr_deriv (zero_add _)).fun_div
      (((hasDerivAt_const t (1 : ℝ)).fun_add (hdE.const_mul 2)).congr_deriv (zero_add _)) hden
  have hloEq : ((3 / 2 : ℝ) * E * (1 + 2 * E) - (2 + E) * (2 * ((3 / 2 : ℝ) * E))) /
        (1 + 2 * E) ^ 2 =
      -(5 / 2 : ℝ) * counterexXLo t 0 + 1 + (counterexXLo t 0) ^ 2 := by
    rw [counterexXLo_apply]
    change _ = -(5 / 2 : ℝ) * ((2 + E) / (1 + 2 * E)) + 1 + ((2 + E) / (1 + 2 * E)) ^ 2
    field_simp [hden, pow_ne_zero 2 hden]; ring
  have hparts (r : ℝ) : max (-(1 + r ^ 2)) 0 = 0 ∧ min (-(1 + r ^ 2)) 0 = -(1 + r ^ 2) :=
    ⟨max_eq_right (by linarith [sq_nonneg r]), min_eq_left (by linarith [sq_nonneg r])⟩
  have hrLo : paperEq7RhsLo counterexFInc counterexGInc counterexAffine
      (counterexXLo t) (counterexXHi t) 0 =
      -(5 / 2 : ℝ) * counterexXLo t 0 + 1 + (counterexXLo t 0) ^ 2 := by
    simp only [paperEq7RhsLo_apply, counterexFInc_lo_apply, coordReplace_apply_self,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, posPartMatrix_apply,
      negPartMatrix_apply, counterexGInc_hi_apply]
    change _ + (max (-(1 + (counterexXLo t 0) ^ 2)) 0 * (-1) +
      min (-(1 + (counterexXLo t 0) ^ 2)) 0 * (-1)) = _
    rw [(hparts _).1, (hparts _).2]; ring
  have hderivLo : HasDerivAt counterexXLo (paperEq7RhsLo counterexFInc counterexGInc
      counterexAffine (counterexXLo t) (counterexXHi t)) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      rw [Subsingleton.elim i 0, hrLo, ← hloEq]; exact hdLo
  refine ⟨hderivLo, ?_⟩
  have hdExp := hasDerivAt_exp_mul (-(5 / 2 : ℝ)) t
  have hdHi0 : HasDerivAt (fun s ↦ counterexXHi s 0)
      ((-(5 / 2 : ℝ) * counterexXLo t 0 + 1 + (counterexXLo t 0) ^ 2) +
        (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t))) t := by
    change HasDerivAt (fun s ↦ counterexXLo s 0 + Real.exp (-(5 / 2 : ℝ) * s)) _ t
    exact (hdLo.congr_deriv hloEq).fun_add hdExp
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hrHi : paperEq7RhsHi counterexFInc counterexGInc counterexAffine
      (counterexXLo t) (counterexXHi t) 0 =
      (-(5 / 2 : ℝ) * counterexXLo t 0 + 1 + (counterexXLo t 0) ^ 2) +
        (-(5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * t)) := by
    simp only [paperEq7RhsHi_apply, counterexFInc_hi_apply, coordReplace_apply_self,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply, posPartMatrix_apply,
      negPartMatrix_apply, counterexGInc_hi_apply]
    change -(5 / 2 : ℝ) * counterexXHi t 0 + (min (-(1 + (counterexXLo t 0) ^ 2)) 0 * (-1) +
      max (-(1 + (counterexXLo t 0) ^ 2)) 0 * (-1)) = _
    rw [(hparts _).1, (hparts _).2, counterexXHi_apply]; ring
  rw [Subsingleton.elim i 0, hrHi]; exact hdHi0

/-- `counterexFlow · x₀` solves the closed-loop FNN ODE for $1 \le x_0 \le 2$ and all $t \in
\mathbb{R}$. -/
theorem counterexFlow_hasDerivAt {x₀ : Fin 1 → ℝ} (hx₀ : x₀ ∈ Set.Icc (fun _ ↦ 1) (fun _ ↦ 2))
    (t : ℝ) :
    HasDerivAt (fun s ↦ counterexFlow s x₀)
      (nnControlledField counterexFTilde counterexG counterexNN.eval (counterexFlow t x₀)) t := by
  let a := 2 * x₀ 0 - 1; let b := 2 - x₀ 0; let E := Real.exp ((3 / 2 : ℝ) * t)
  have ha : 1 ≤ a := by dsimp [a]; linarith [hx₀.1 0]
  have hb : 0 ≤ b := by dsimp [b]; linarith [hx₀.2 0]
  have hE : 0 < E := Real.exp_pos _
  have hden : a + 2 * b * E ≠ 0 := by nlinarith
  have hdE := hasDerivAt_exp_mul (3 / 2 : ℝ) t
  have hd : HasDerivAt (fun s ↦ counterexFlow s x₀ 0)
      ((b * ((3 / 2 : ℝ) * E) * (a + 2 * b * E) -
        (2 * a + b * E) * (2 * b * ((3 / 2 : ℝ) * E))) / (a + 2 * b * E) ^ 2) t := by
    change HasDerivAt (fun s ↦ (2 * a + b * Real.exp ((3 / 2 : ℝ) * s)) /
        (a + 2 * b * Real.exp ((3 / 2 : ℝ) * s))) _ t
    exact (((hasDerivAt_const t (2 * a)).fun_add (hdE.const_mul b)).congr_deriv
        (zero_add _)).fun_div
      (((hasDerivAt_const t a).fun_add (hdE.const_mul (2 * b))).congr_deriv (zero_add _)) hden
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hr : nnControlledField counterexFTilde counterexG counterexNN.eval
      (counterexFlow t x₀) 0 =
      (b * ((3 / 2 : ℝ) * E) * (a + 2 * b * E) -
        (2 * a + b * E) * (2 * b * ((3 / 2 : ℝ) * E))) / (a + 2 * b * E) ^ 2 := by
    rw [nnControlledField_apply, counterexFTilde_apply, counterexNN_eval,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, counterexG_apply, counterexFlow_apply]
    change -(5 / 2 : ℝ) * ((2 * a + b * E) / (a + 2 * b * E)) +
      -(1 + ((2 * a + b * E) / (a + 2 * b * E)) ^ 2) * (-1) = _
    field_simp [hden, pow_ne_zero 2 hden]; ring
  rw [Subsingleton.elim i 0, hr]; exact hd

/-- **Counterexample to the source embedding equation**: for `embCounterexSys` (satisfying `IsC1`,
`IsNominalStabilizing`, `IsControlBarrierFunction`, Assumptions 1–2, and box containment in
$[0, 3]$), at $t = 1$ the FNN trajectory from $x_0 = 2$ belongs to the reachable set
$\mathcal{R}_{\mathrm{nn}}(1, [\underline{x}(0), \overline{x}(0)])$ yet escapes
$[\underline{x}(1), \overline{x}(1)]$. -/
theorem counterexFlow_not_mem_paperEq7_Icc :
    counterexFlow 1 (fun _ ↦ 2) ∈
      nnReachSet counterexFlow 1 (Set.Icc (counterexXLo 0) (counterexXHi 0)) ∧
    counterexFlow 1 (fun _ ↦ 2) ∉ Set.Icc (counterexXLo 1) (counterexXHi 1) := by
  constructor
  · exact mem_nnReachSet_iff.mpr ⟨fun _ ↦ 2,
      ⟨fun i ↦ by rw [Subsingleton.elim i 0, counterexX_init.1]; change (1 : ℝ) ≤ 2; norm_num,
       fun i ↦ by rw [Subsingleton.elim i 0, counterexX_init.2]⟩, rfl⟩
  · intro hmem
    have hhi : counterexFlow 1 (fun _ ↦ 2) 0 ≤ counterexXHi 1 0 := hmem.2 0
    have hfl : counterexFlow 1 (fun _ ↦ 2) 0 = 2 := by
      rw [counterexFlow_apply]; norm_num
    rw [hfl, counterexXHi_apply, counterexXLo_apply] at hhi
    have h1 : (1 : ℝ) < Real.exp ((3 / 2 : ℝ) * 1) := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : Real.exp (-(5 / 2 : ℝ) * 1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlo1 : (2 + Real.exp ((3 / 2 : ℝ) * 1)) / (1 + 2 * Real.exp ((3 / 2 : ℝ) * 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith

/-- Reachable-set form of `counterexFlow_not_mem_paperEq7_Icc`: at $t = 1$,
$\mathcal{R}_{\mathrm{nn}}(1, [\underline{x}(0), \overline{x}(0)])$ is not a subset of
$[\underline{x}(1), \overline{x}(1)]$. -/
theorem nnReachSet_not_subset_paperEq7_Icc :
    ¬ (nnReachSet counterexFlow 1 (Set.Icc (counterexXLo 0) (counterexXHi 0)) ⊆
        Set.Icc (counterexXLo 1) (counterexXHi 1)) := by
  intro hsub
  exact counterexFlow_not_mem_paperEq7_Icc.2 (hsub counterexFlow_not_mem_paperEq7_Icc.1)

end CounterexampleRefutation

end Papers.arxiv_2504_08249
