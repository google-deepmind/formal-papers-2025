module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max H. Cohen, Eugene Lavretsky, Aaron D.
   Ames, "Compatibility of Multiple Control Barrier Functions for Constrained Nonlinear
   Systems", arXiv:2509.04220 (v1), https://arxiv.org/abs/2509.04220. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04220.SafetyAndClosedForm
public import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Stability Analysis and Input-to-State Stability of Tracking Error (Lemma 4 & Proposition 1)

Formalizes Section 4 (lines 453–527) of Cohen, Lavretsky, and Ames
(`arXiv:2509.04220v1`):

1. **Tracking error (Eq. (34)) and boundedness under safety (Lemma 4,
   `main.tex:459-464`)**: `trackingError` and `trackingError_bounded_of_safe`, showing that when
   the desired output trajectory $y_{\mathrm{d}}(t)$ is bounded on $[0, \infty)$, forward
   invariance of $\mathcal{S}$ (`multiECBF_output_box_invariant`) guarantees boundedness of
   $e(x(t), t) = y(x(t)) - y_{\mathrm{d}}(t)$ for all $t \ge 0$.
2. **Time-varying closed-form safety filter (`multiECBFClosedFormControllerTV`,
   `multiECBFFilterTermTV`) and comparison functions (`trackingClassKL`, `trackingGainBound`)**:
   explicit decomposition $k(x, t) = k_{\mathrm{d}}(x, t) + k_{\mathrm{cbf}}(x, t)$ together with
   proofs that $\beta(r, s) = \sqrt{r/\rho}\, e^{-\frac{\gamma}{2} s}$ is class $\mathcal{KL}$
   (`isClassKL_trackingClassKL`) and $\iota(\mu) = \frac{\mu}{2\sqrt{\gamma\rho\sigma}}$ is
   class $\mathcal{K}$ (`isClassK_trackingGainBound`).
3. **ISS tracking error bound (Proposition 1, Eq. (37),
   `main.tex:476-527`)**: `lyapunov_dissipation_closedFormTV`, `iss_tracking_bound_of_filter_bound`,
   `continuousOn_multiECBFFilterTermTV`, `mem_multiECBFSafeSet_of_isTimeVaryingClosedLoopSol`,
   `iss_tracking_bound_of_compact_safeSet` (for compact safe set $\mathcal{S}$),
   `iss_tracking_bound_of_bounded_traj` (for a priori bounded trajectories, `main.tex:527`),
   `iss_tracking_bound_global_sup`, and
   `iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd`.

## Source correspondence

- `main.tex` (Section 4, lines 453–527):
  - Eq. (34): `trackingError`.
  - Lemma 4 (`main.tex:459-464`): `trackingError_bounded_of_safe`.
  - Eqs. (35)–(36) and Proposition 1 (Eq. (37), `main.tex:465-527`):
    `multiECBFClosedFormControllerTV`, `multiECBFFilterTermTV`, `trackingClassKL`,
    `trackingGainBound`, `isClassK_trackingGainBound`, `isClassKL_trackingClassKL`,
    `IsTimeVaryingClosedLoopSol`, `trajectoryFilterSupNorm`, `globalFilterSupNorm`,
    `lyapunov_dissipation_closedFormTV`, `iss_tracking_bound_of_filter_bound`,
    `continuousOn_multiECBFFilterTermTV`, `mem_multiECBFSafeSet_of_isTimeVaryingClosedLoopSol`,
    `iss_tracking_bound_of_compact_safeSet`, `iss_tracking_bound_of_bounded_traj`,
    `iss_tracking_bound_global_sup`,
    `iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd`.

## Formalization Notes

- In `main.tex:454`, the desired output trajectory is typeset as
  `\mathbf{y}_{\mathrm{d}} : \mathbb{R}_{\geq 0} \rightarrow \mathbb{R}^n` instead of
  `\mathbb{R}^m`, whereas Eq. (34) subtracts `\mathbf{y}_{\mathrm{d}}(t)` from
  `\mathbf{y}(\mathbf{x}) \in \mathbb{R}^m`. All declarations here type `yd : ℝ → EuclideanSpace ℝ
  (Fin m)`.
- In Proposition 1 (`main.tex:476-525`), compactness of $\mathcal{S}$ alone does not imply
  $\sup_{t \ge 0} \|k_{\mathrm{cbf}}(x(t), t)\| < \infty$ for unbounded time-varying
  $k_{\mathrm{d}}$ (`errata_tracking_global_sup_unbounded` in `ErrataWitnesses.lean`).
  `iss_tracking_bound_of_compact_safeSet` uses the running finite-horizon supremum
  `trajectoryFilterSupNorm`, while `iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd`
  establishes the global $L^\infty([0, \infty))$ bound under uniform boundedness of
  $k_{\mathrm{d}}$ on $\mathcal{S} \times [0, \infty)$.
-/

public section

open Dynamics Filter Matrix ODE Optimization Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2509_04220

/-! ### 1. Tracking Error and Boundedness Under Safety (Lemma 4) -/

section TrackingBounded

variable {n m : ℕ}

/-- Output tracking error $e(x, t) := y(x) - y_{\mathrm{d}}(t)$ (Eq. (34)). -/
@[expose] noncomputable def trackingError (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  y x - yd t

theorem trackingError_def (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    trackingError y yd x t = y x - yd t := rfl

/-- **Lemma 4 (`main.tex:459-464`)**:
Under the conditions of Theorem 2 (`multiECBF_safeSet_isForwardInvariantOn`), if
$y_{\mathrm{d}}(t)$ is bounded on $[0, \infty)$, then along any forward trajectory of the
closed-loop system starting in $\mathcal{S}$, the tracking error $e(x(t), t)$ is bounded for all
$t \ge 0$. -/
theorem trackingError_bounded_of_safe (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ x ∈ E_set, (G x).PosDef)
    (kd : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    {yd : ℝ → EuclideanSpace ℝ (Fin m)} {Myd : ℝ} (hyd : ∀ t : ℝ, 0 ≤ t → ‖yd t‖ ≤ Myd)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsGlobalForwardODESol
      (sys.closedLoopField (multiECBFQPController sys y r hr E_set hrel α hα1 yMin yMax hy G hG kd))
      E_set x₀ x) :
    ∃ Me : ℝ, ∀ t : ℝ, 0 ≤ t → ‖trackingError y yd (x t) t‖ ≤ Me := by
  let By : ℝ := Real.sqrt (∑ i : Fin m, (max |yMin i| |yMax i|) ^ 2)
  refine ⟨By + Myd, fun t ht ↦ ?_⟩
  have hbox := multiECBF_output_box_invariant sys y r hr hE hrel α ν hpoly hα1
    yMin yMax hy hG kd hf hy_smooth hx₀ hx ht
  have hy_norm : ‖y (x t)‖ ≤ By := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hlow, hup⟩ := hbox i
    rw [Real.norm_eq_abs]
    have habs : |(y (x t)).ofLp i| ≤ max |yMin i| |yMax i| := by
      rcases le_total 0 ((y (x t)).ofLp i) with hnonneg | hnonpos
      · rw [abs_of_nonneg hnonneg]
        exact (hup.trans (le_abs_self _)).trans (le_max_right _ _)
      · rw [abs_of_nonpos hnonpos]
        have hneg : -(y (x t)).ofLp i ≤ -yMin i := neg_le_neg hlow
        exact (hneg.trans (neg_le_abs _)).trans (le_max_left _ _)
    have hbound_nn : 0 ≤ max |yMin i| |yMax i| := le_trans (abs_nonneg _) (le_max_left _ _)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hbound_nn])
  calc ‖trackingError y yd (x t) t‖
      = ‖y (x t) - yd t‖ := rfl
    _ ≤ ‖y (x t)‖ + ‖yd t‖ := norm_sub_le _ _
    _ ≤ By + Myd := add_le_add hy_norm (hyd t ht)

end TrackingBounded

/-! ### 2. Time-Varying Closed-Form Safety Filter and Comparison Functions -/

section ComparisonFunctions

variable {n m : ℕ}

/-- Time-varying closed-form safety filter $k(x, t) = u^*(x, t)$ (Proposition 1,
`main.tex:477`). -/
@[expose] noncomputable def multiECBFClosedFormControllerTV (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  multiECBFClosedFormController sys y r hr α yMin yMax (fun z ↦ kd z t) x

/-- Safety-filter intervention term
$k_{\mathrm{cbf}}(x, t) := \sum_{i=1}^m (\underline{\lambda}_i(x, t) - \overline{\lambda}_i(x, t))
G(x)^{-1} b_i(x)$ (`main.tex:482-485`). -/
@[expose] noncomputable def multiECBFFilterTermTV (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin m,
    (multiECBFDualLower sys y r hr α yMin (fun z ↦ kd z t) x i -
        multiECBFDualUpper sys y r hr α yMax (fun z ↦ kd z t) x i) •
      WithLp.toLp 2
        ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ (decouplingRow sys y r x i).ofLp)

theorem multiECBFFilterTermTV_def (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    multiECBFFilterTermTV sys y r hr α yMin yMax kd x t =
      ∑ i : Fin m,
        (multiECBFDualLower sys y r hr α yMin (fun z ↦ kd z t) x i -
            multiECBFDualUpper sys y r hr α yMax (fun z ↦ kd z t) x i) •
          WithLp.toLp 2
            ((gramDecouplingMatrix sys y r x)⁻¹ *ᵥ (decouplingRow sys y r x i).ofLp) := rfl

/-- Additive decomposition $k(x, t) = k_{\mathrm{d}}(x, t) + k_{\mathrm{cbf}}(x, t)$
(`main.tex:488`). -/
theorem multiECBFClosedFormControllerTV_eq_add (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd x t =
      kd x t + multiECBFFilterTermTV sys y r hr α yMin yMax kd x t := rfl

/-- Class $\mathcal{KL}$ decay function $\beta(r, s) := \sqrt{r / \rho}\, e^{-\frac{\gamma}{2} s}$
(Eq. (37), `main.tex:481`). -/
noncomputable def trackingClassKL (ρ γ r s : ℝ) : ℝ :=
  Real.sqrt (r / ρ) * Real.exp (-(γ / 2) * s)

theorem trackingClassKL_def (ρ γ r s : ℝ) :
    trackingClassKL ρ γ r s = Real.sqrt (r / ρ) * Real.exp (-(γ / 2) * s) := by rfl

/-- Class $\mathcal{K}$ ISS disturbance gain $\iota(\mu) := \frac{\mu}{2 \sqrt{\gamma \rho \sigma}}$
(Eq. (37), `main.tex:481`). -/
noncomputable def trackingGainBound (γ ρ σ μ : ℝ) : ℝ :=
  μ / (2 * Real.sqrt (γ * ρ * σ))

theorem trackingGainBound_def (γ ρ σ μ : ℝ) :
    trackingGainBound γ ρ σ μ = μ / (2 * Real.sqrt (γ * ρ * σ)) := by rfl

/-- $\iota(\mu) = \frac{\mu}{2\sqrt{\gamma\rho\sigma}}$ is class $\mathcal{K}$ whenever
$\gamma, \rho, \sigma > 0$. -/
theorem isClassK_trackingGainBound {γ ρ σ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    IsClassK (trackingGainBound γ ρ σ) := by
  have hden : 0 < 2 * Real.sqrt (γ * ρ * σ) := by positivity
  refine ⟨(continuous_id.div_const _).continuousOn, by simp [trackingGainBound], ?_⟩
  intro a _ b _ hab
  exact div_lt_div_of_pos_right hab hden

/-- $\beta(r, s) = \sqrt{r/\rho}\, e^{-\frac{\gamma}{2} s}$ is class $\mathcal{KL}$ whenever
$\rho, \gamma > 0$. -/
theorem isClassKL_trackingClassKL {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    IsClassKL (trackingClassKL ρ γ) := by
  refine ⟨fun s _ ↦ ⟨?_, ?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact ((Real.continuous_sqrt.comp (continuous_id.div_const ρ)).mul
      continuous_const).continuousOn
  · simp [trackingClassKL]
  · intro a ha b _ hab
    have hsqrt : Real.sqrt (a / ρ) < Real.sqrt (b / ρ) :=
      Real.sqrt_lt_sqrt (div_nonneg ha hρ.le) (div_lt_div_of_pos_right hab hρ)
    exact mul_lt_mul_of_pos_right hsqrt (Real.exp_pos _)
  · intro s₁ _ s₂ _ hs
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    nlinarith
  · have hneg : Tendsto (fun s : ℝ ↦ -(γ / 2) * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa [trackingClassKL, Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (Real.sqrt (r / ρ))

end ComparisonFunctions

/-! ### 3. Input-to-State Stability of Tracking Error (Proposition 1) -/

section ISSTracking

variable {n m : ℕ}

/-- Global forward trajectory of the nonautonomous closed-loop system
$\dot{x}(t) = f(x(t)) + g(x(t)) k(x(t), t)$ on $[0, \infty)$ inside `E_set`. -/
@[expose] def IsTimeVaryingClosedLoopSol (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (E_set : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x 0 = x₀ ∧ (∀ t : ℝ, 0 ≤ t → x t ∈ E_set) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt x
        (sys.vectorField (x t)
          (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x t) t))
        (Ici 0) t

/-- Running $L^\infty([0, t])$ supremum norm $\sup_{s \in [0, t]} \|k_{\mathrm{cbf}}(s)\|$
(`main.tex:479, 513`). -/
noncomputable def trajectoryFilterSupNorm (kcbf : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  sSup (Set.range fun s : Icc (0 : ℝ) t ↦ ‖kcbf s.1‖)

theorem trajectoryFilterSupNorm_def (kcbf : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    trajectoryFilterSupNorm kcbf t =
      sSup (Set.range fun s : Icc (0 : ℝ) t ↦ ‖kcbf s.1‖) := by rfl

/-- Global $L^\infty([0, \infty))$ supremum norm $\sup_{s \ge 0} \|k_{\mathrm{cbf}}(s)\|$. -/
noncomputable def globalFilterSupNorm (kcbf : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup (Set.range fun s : Ici (0 : ℝ) ↦ ‖kcbf s.1‖)

theorem globalFilterSupNorm_def (kcbf : ℝ → EuclideanSpace ℝ (Fin m)) :
    globalFilterSupNorm kcbf = sSup (Set.range fun s : Ici (0 : ℝ) ↦ ‖kcbf s.1‖) := by rfl

/-- Continuous linear map $v \mapsto \frac{\partial V}{\partial x}(z, s)\, g(z)\, v$ appearing in
Eq. (36) (`main.tex:471`), formed directly from `fderiv ℝ V (z, s)`. -/
@[expose] noncomputable def lyapunovControlGrad (sys : ControlAffineSystem n m)
    (V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (fderiv ℝ V (z, s)).comp
    ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (sys.g z *ᵥ v.ofLp)
          map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun c u ↦ by ext i; simp [Matrix.mulVec_smul] }))

theorem lyapunovControlGrad_apply (sys : ControlAffineSystem n m)
    (V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    lyapunovControlGrad sys V z s v =
      fderiv ℝ V (z, s) (WithLp.toLp 2 (sys.g z *ᵥ v.ofLp), 0) := rfl

/-- The operator norm of `lyapunovControlGrad sys V z s` equals the Euclidean norm of the row
vector $\frac{\partial V}{\partial x}(z, s)\, g(z) \in \mathbb{R}^m$ (Eq. (36)). -/
theorem norm_lyapunovControlGrad_eq (sys : ControlAffineSystem n m)
    (V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ‖lyapunovControlGrad sys V z s‖ =
      ‖WithLp.toLp 2 (fun l : Fin m ↦ fderiv ℝ V (z, s) (sys.controlCol l z, 0))‖ := by
  let w : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun l : Fin m ↦ fderiv ℝ V (z, s) (sys.controlCol l z, 0))
  have hEq : lyapunovControlGrad sys V z s = innerSL ℝ w := by
    ext v
    rw [lyapunovControlGrad_apply, innerSL_apply_apply]
    have hvec : (WithLp.toLp 2 (sys.g z *ᵥ v.ofLp), (0 : ℝ)) =
        ∑ l : Fin m, v.ofLp l • (sys.controlCol l z, (0 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        ext i
        simp [Matrix.mulVec, dotProduct, mul_comm, ControlAffineSystem.controlCol_apply]
      · simp [Prod.snd_sum]
    rw [hvec, map_sum]
    simp only [map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, w]
  rw [hEq, innerSL_apply_norm]

/-- **Lyapunov right-derivative dissipation inequality (`main.tex:489-512`)**:
Along any trajectory of the closed-loop system with time-varying closed-form safety filter
$k(x, t) = k_{\mathrm{d}}(x, t) + k_{\mathrm{cbf}}(x, t)$, an ISS tracking Lyapunov function $V$
satisfying Eq. (36) obeys
$\dot{V}(x(s), s) \le -\gamma V(x(s), s) + \frac{\|k_{\mathrm{cbf}}(x(s), s)\|^2}{4\sigma}$. -/
theorem lyapunov_dissipation_closedFormTV (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {γ σ : ℝ} (hσ : 0 < σ)
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ V (x t, t))
      (fderiv ℝ V (x s, s)
        (sys.vectorField (x s)
          (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1))
      (Ici s) s ∧
    fderiv ℝ V (x s, s)
        (sys.vectorField (x s)
          (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1) ≤
      -γ * V (x s, s) +
        ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s‖ ^ 2 / (4 * σ) := by
  have hxs : x s ∈ E_set := hx.2.1 s hs
  have hx_deriv : HasDerivWithinAt x
      (sys.vectorField (x s)
        (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s))
      (Ici s) s :=
    (hx.2.2 s hs).mono (Ici_subset_Ici.mpr hs)
  have hpair : HasDerivWithinAt (fun t ↦ (x t, t))
      (sys.vectorField (x s)
        (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1)
      (Ici s) s :=
    hx_deriv.prodMk (hasDerivWithinAt_id s (Ici s))
  refine ⟨(hV_diff (x s) hxs s hs).hasFDerivAt.comp_hasDerivWithinAt
    (f := fun t ↦ (x t, t)) s hpair, ?_⟩
  let kcbf := multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s
  have hvec_split :
      (sys.vectorField (x s)
        (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), (1 : ℝ)) =
      (sys.vectorField (x s) (kd (x s) s), (1 : ℝ)) +
        (WithLp.toLp 2 (sys.g (x s) *ᵥ kcbf.ofLp), (0 : ℝ)) := by
    ext i
    · simp only [Prod.fst_add, ControlAffineSystem.vectorField_def,
        multiECBFClosedFormControllerTV_eq_add, kcbf, WithLp.ofLp_add, Matrix.mulVec_add,
        WithLp.toLp_add, Pi.add_apply]
      ring
    · simp
  have hlin_split :
      fderiv ℝ V (x s, s)
        (sys.vectorField (x s)
          (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1) =
      fderiv ℝ V (x s, s) (sys.vectorField (x s) (kd (x s) s), 1) +
        lyapunovControlGrad sys V (x s) s kcbf := by
    rw [hvec_split, map_add]
    rfl
  rw [hlin_split]
  have hdiss := hV_diss (x s) hxs s hs
  have hop : lyapunovControlGrad sys V (x s) s kcbf ≤
      ‖lyapunovControlGrad sys V (x s) s‖ * ‖kcbf‖ :=
    (le_abs_self _).trans ((lyapunovControlGrad sys V (x s) s).le_opNorm kcbf)
  have hsq : 0 ≤ (2 * σ * ‖lyapunovControlGrad sys V (x s) s‖ - ‖kcbf‖) ^ 2 := sq_nonneg _
  have hcomp_sq : -σ * ‖lyapunovControlGrad sys V (x s) s‖ ^ 2 +
      ‖lyapunovControlGrad sys V (x s) s‖ * ‖kcbf‖ ≤ ‖kcbf‖ ^ 2 / (4 * σ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **ISS tracking bound from any filter bound on `[0, t]` (`main.tex:515-525`)**:
If $\sup_{s \in [0, t]} \|k_{\mathrm{cbf}}(x(s), s)\| \le M$ with $M \ge 0$, then
$\|e(x(t), t)\| \le \beta(V(x(0), 0), t) + \iota(M)$. -/
theorem iss_tracking_bound_of_filter_bound (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m))
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {ρ γ σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hV_lower : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → ρ * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s))
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    {t M : ℝ} (ht : 0 ≤ t) (hM_nn : 0 ≤ M)
    (hM_bound : ∀ s ∈ Icc (0 : ℝ) t,
      ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s‖ ≤ M) :
    ‖trackingError y yd (x t) t‖ ≤
      trackingClassKL ρ γ (V (x 0, 0)) t + trackingGainBound γ ρ σ M := by
  let W : ℝ → ℝ := fun s ↦ V (x s, s)
  let W' : ℝ → ℝ := fun s ↦
    fderiv ℝ V (x s, s)
      (sys.vectorField (x s)
        (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1)
  have hWd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    (lyapunov_dissipation_closedFormTV sys y r hr α yMin yMax kd hV_diff hσ hV_diss hx hs).1
  have hW_cont0 : ContinuousOn W (Ici (0 : ℝ)) := by
    intro s hs
    have hp : HasDerivWithinAt (fun u : ℝ ↦ (x u, u))
        (sys.vectorField (x s)
          (multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s), 1)
        (Ici (0 : ℝ)) s :=
      (hx.2.2 s hs).prodMk (hasDerivWithinAt_id s (Ici (0 : ℝ)))
    exact ((hV_diff (x s) (hx.2.1 s hs) s hs).hasFDerivAt.comp_hasDerivWithinAt
      (f := fun u ↦ (x u, u)) s hp).continuousWithinAt
  have hWle : ∀ s ∈ Ico (0 : ℝ) t, W' s ≤ -γ * W s + M ^ 2 / (4 * σ) := by
    intro s hs
    have hdiss :=
      (lyapunov_dissipation_closedFormTV sys y r hr α yMin yMax kd hV_diff hσ hV_diss hx hs.1).2
    have hnorm_le : ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s‖ ≤ M :=
      hM_bound s ⟨hs.1, hs.2.le⟩
    have hsq_le : ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s‖ ^ 2 / (4 * σ) ≤
        M ^ 2 / (4 * σ) :=
      div_le_div_of_nonneg_right
        (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nn]))
        (by positivity)
    linarith
  have hcomp : W t ≤ W 0 * Real.exp (-γ * t) +
      (M ^ 2 / (4 * σ) / γ) * (1 - Real.exp (-γ * t)) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [W]
    · have hIco : ∀ u ∈ Ico (0 : ℝ) t,
          W u ≤ W 0 * Real.exp (-γ * u) + (M ^ 2 / (4 * σ) / γ) * (1 - Real.exp (-γ * u)) :=
        fun u hu ↦ le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hγ
          (hW_cont0.mono Ico_subset_Ici_self)
          (fun s hs ↦ hWd s hs.1) hWle hu
      have hev_pos : ∀ᶠ u in 𝓝[<] t, 0 < u := nhdsWithin_le_nhds (Ioi_mem_nhds ht_pos)
      have hev_lt : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
      have hev : ∀ᶠ u in 𝓝[<] t, u ∈ Ico (0 : ℝ) t :=
        (hev_pos.and hev_lt).mono fun _ hu ↦ ⟨hu.1.le, hu.2⟩
      have hlim_lhs : Tendsto W (𝓝[<] t) (𝓝 (W t)) := by
        have hsub : 𝓝[<] t ≤ 𝓝[Ici (0 : ℝ)] t :=
          nhdsWithin_le_iff.mpr (hev.mono fun _ hu ↦ hu.1)
        exact (hW_cont0 t ht).tendsto.mono_left hsub
      have hlim_rhs : Tendsto
          (fun u ↦ W 0 * Real.exp (-γ * u) + (M ^ 2 / (4 * σ) / γ) * (1 - Real.exp (-γ * u)))
          (𝓝[<] t)
          (𝓝 (W 0 * Real.exp (-γ * t) + (M ^ 2 / (4 * σ) / γ) * (1 - Real.exp (-γ * t)))) :=
        ((tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul tendsto_id))).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp
            (tendsto_const_nhds.mul tendsto_id))))).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (hev.mono hIco)
  have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have hexp_le1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hc_nn : 0 ≤ M ^ 2 / (4 * σ) / γ := by positivity
  have hWt : W t ≤ W 0 * Real.exp (-γ * t) + M ^ 2 / (4 * γ * σ) := by
    have h1 : (M ^ 2 / (4 * σ) / γ) * (1 - Real.exp (-γ * t)) ≤ M ^ 2 / (4 * σ) / γ :=
      mul_le_of_le_one_right hc_nn (by linarith)
    have h2 : M ^ 2 / (4 * σ) / γ = M ^ 2 / (4 * γ * σ) := by ring
    linarith
  have hW0_nn : 0 ≤ W 0 :=
    (mul_nonneg hρ.le (sq_nonneg _)).trans (hV_lower (x 0) (hx.2.1 0 le_rfl) 0 le_rfl)
  have he_sq : ‖trackingError y yd (x t) t‖ ^ 2 ≤
      (V (x 0, 0) / ρ) * Real.exp (-γ * t) + M ^ 2 / (4 * γ * ρ * σ) := by
    have hlow := hV_lower (x t) (hx.2.1 t ht) t ht
    calc ‖trackingError y yd (x t) t‖ ^ 2
        = (ρ * ‖trackingError y yd (x t) t‖ ^ 2) / ρ := by field_simp [hρ.ne']
      _ ≤ W t / ρ := div_le_div_of_nonneg_right hlow hρ.le
      _ ≤ (W 0 * Real.exp (-γ * t) + M ^ 2 / (4 * γ * σ)) / ρ :=
          div_le_div_of_nonneg_right hWt hρ.le
      _ = (V (x 0, 0) / ρ) * Real.exp (-γ * t) + M ^ 2 / (4 * γ * ρ * σ) := by
          dsimp [W]
          field_simp [hρ.ne']
  have hsqrt1 : Real.sqrt ((V (x 0, 0) / ρ) * Real.exp (-γ * t)) =
      trackingClassKL ρ γ (V (x 0, 0)) t := by
    rw [Real.sqrt_mul (div_nonneg hW0_nn hρ.le), ← Real.exp_half, trackingClassKL]
    congr 2
    ring
  have hsqrt2 : Real.sqrt (M ^ 2 / (4 * γ * ρ * σ)) = trackingGainBound γ ρ σ M := by
    have hden : 4 * γ * ρ * σ = (2 * Real.sqrt (γ * ρ * σ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hden, ← div_pow, Real.sqrt_sq (by positivity), trackingGainBound]
  have hsqrt_add :
      Real.sqrt ((V (x 0, 0) / ρ) * Real.exp (-γ * t) + M ^ 2 / (4 * γ * ρ * σ)) ≤
        Real.sqrt ((V (x 0, 0) / ρ) * Real.exp (-γ * t)) +
          Real.sqrt (M ^ 2 / (4 * γ * ρ * σ)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have ha_nn : 0 ≤ (V (x 0, 0) / ρ) * Real.exp (-γ * t) := by positivity
    have hb_nn : 0 ≤ M ^ 2 / (4 * γ * ρ * σ) := by positivity
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    nlinarith [Real.sqrt_nonneg ((V (x 0, 0) / ρ) * Real.exp (-γ * t)),
      Real.sqrt_nonneg (M ^ 2 / (4 * γ * ρ * σ))]
  calc ‖trackingError y yd (x t) t‖
      = Real.sqrt (‖trackingError y yd (x t) t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((V (x 0, 0) / ρ) * Real.exp (-γ * t) + M ^ 2 / (4 * γ * ρ * σ)) :=
        Real.sqrt_le_sqrt he_sq
    _ ≤ Real.sqrt ((V (x 0, 0) / ρ) * Real.exp (-γ * t)) +
          Real.sqrt (M ^ 2 / (4 * γ * ρ * σ)) := hsqrt_add
    _ = trackingClassKL ρ γ (V (x 0, 0)) t + trackingGainBound γ ρ σ M := by
        rw [hsqrt1, hsqrt2]

private lemma continuousOn_finset_sum (E F : Type*) {ι : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F]
    {s : Set E} (t : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_multiECBFStateComponents (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set) :
    (∀ i : Fin m, ContinuousOn (fun z ↦ (y z).ofLp i) E_set) ∧
    (∀ i : Fin m, ContinuousOn (fun z ↦ multiECBFDriftCoeff sys y r α z i) E_set) ∧
    (∀ i : Fin m, ContinuousOn (fun z ↦ decouplingRow sys y r z i) E_set) ∧
    (ContinuousOn (fun z ↦ (gramDecouplingMatrix sys y r z)⁻¹) E_set) := by
  have hy_cont : ∀ i : Fin m, ContinuousOn (fun z ↦ (y z).ofLp i) E_set :=
    fun i ↦ (hy_smooth i).continuousOn
  have hlie_cont : ∀ (i : Fin m) (k : ℕ), k ≤ r i →
      ContinuousOn (iteratedLieDeriv sys.f k (fun z ↦ (y z).ofLp i)) E_set := by
    intro i k hk
    have hcd : ContDiffOn ℝ 1 (iteratedLieDeriv sys.f k (fun z ↦ (y z).ofLp i)) E_set := by
      refine contDiffOn_iteratedLieDeriv hE (hf i) (hy_smooth i) k ?_ ?_
      · intro _
        exact_mod_cast (show 1 + (k - 1) ≤ r i by omega)
      · exact_mod_cast (show 1 + k ≤ r i + 1 by omega)
    exact hcd.continuousOn
  have ha_cont : ∀ i : Fin m, ContinuousOn (fun z ↦ multiECBFDriftCoeff sys y r α z i) E_set := by
    intro i
    have heq : (fun z ↦ multiECBFDriftCoeff sys y r α z i) =
        fun z ↦ iteratedLieDeriv sys.f (r i) (fun w ↦ (y w).ofLp i) z +
          ∑ k : Fin (r i - 1),
            α i ⟨k.1 + 1, by omega⟩ *
              iteratedLieDeriv sys.f (k.1 + 1) (fun w ↦ (y w).ofLp i) z := by
      ext z
      exact multiECBFDriftCoeff_def sys y r α z i
    rw [heq]
    refine (hlie_cont i (r i) le_rfl).add ?_
    refine continuousOn_finset_sum (EuclideanSpace ℝ (Fin n)) ℝ
      (Finset.univ : Finset (Fin (r i - 1))) fun k _ ↦ ?_
    exact continuousOn_const.mul (hlie_cont i (k.1 + 1) (by omega))
  have hB_entry_cont : ∀ i l : Fin m,
      ContinuousOn (fun z ↦ decouplingMatrix sys y r z i l) E_set := by
    intro i l
    have hcd_prev :
        ContDiffOn ℝ 2 (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i)) E_set := by
      refine contDiffOn_iteratedLieDeriv hE (hf i) (hy_smooth i) (r i - 1) ?_ ?_
      · intro _
        exact_mod_cast (show 2 + (r i - 1 - 1) ≤ r i by have := hr i; omega)
      · exact_mod_cast (show 2 + (r i - 1) ≤ r i + 1 by have := hr i; omega)
    have hcd : ContDiffOn ℝ 1
        (lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f (r i - 1) (fun z ↦ (y z).ofLp i))) E_set :=
      contDiffOn_lieDeriv hE (hg l) hcd_prev (by norm_num)
    exact hcd.continuousOn
  have hB_cont : ContinuousOn (decouplingMatrix sys y r) E_set :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦ hB_entry_cont i l
  have hG_cont : ContinuousOn (gramDecouplingMatrix sys y r) E_set :=
    (continuous_id.matrix_transpose.comp_continuousOn hB_cont).mul hB_cont
  have hGinv_cont : ContinuousOn (fun z ↦ (gramDecouplingMatrix sys y r z)⁻¹) E_set := by
    have hdet_cont : ContinuousOn (fun z ↦ (gramDecouplingMatrix sys y r z).det) E_set :=
      continuous_id.matrix_det.comp_continuousOn hG_cont
    have hadj_cont : ContinuousOn (fun z ↦ (gramDecouplingMatrix sys y r z).adjugate) E_set :=
      continuous_id.matrix_adjugate.comp_continuousOn hG_cont
    have hsmul : ContinuousOn
        (fun z ↦ (gramDecouplingMatrix sys y r z).det⁻¹ •
          (gramDecouplingMatrix sys y r z).adjugate) E_set :=
      (hdet_cont.inv₀ fun z hz ↦
        (gramDecouplingMatrix_posDef sys y r
          (det_decouplingMatrix_isUnit hrel hz)).det_pos.ne').smul hadj_cont
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using hsmul
  have hb_cont : ∀ i : Fin m, ContinuousOn (fun z ↦ decouplingRow sys y r z i) E_set := by
    intro i
    have hrow : ContinuousOn (fun z ↦ decouplingMatrix sys y r z i) E_set :=
      continuousOn_pi.mpr fun l ↦ hB_entry_cont i l
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hrow
  exact ⟨hy_cont, ha_cont, hb_cont, hGinv_cont⟩

/-- **Continuity of the time-varying safety filter intervention (`main.tex:482-485, 513`)**:
When `E_set` is open, `y` has vector relative degree `r` on `E_set`, `f` and `y` have the required
smoothness, each control column `g_l` is $C^1$ on `E_set`, and `kd` is jointly continuous on
`E_set × [0, ∞)`, the filter term $k_{\mathrm{cbf}}(z, s)$ is jointly continuous on
`E_set × [0, ∞)`. -/
theorem continuousOn_multiECBFFilterTermTV (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    (hkd_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ kd p.1 p.2)
      (E_set ×ˢ Ici 0)) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        multiECBFFilterTermTV sys y r hr α yMin yMax kd p.1 p.2)
      (E_set ×ˢ Ici 0) := by
  obtain ⟨hy_cont, ha_cont, hb_cont, hGinv_cont⟩ :=
    continuousOn_multiECBFStateComponents sys y r hr α hE hrel hf hg hy_smooth
  have hfst_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1) (E_set ×ˢ Ici 0) :=
    continuous_fst.continuousOn
  have hfst_maps : MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1) (E_set ×ˢ Ici 0) E_set :=
    fun _ hp ↦ hp.1
  refine continuousOn_finset_sum (EuclideanSpace ℝ (Fin n) × ℝ) (EuclideanSpace ℝ (Fin m))
    (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_
  have hb_prod : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ decouplingRow sys y r p.1 i) (E_set ×ˢ Ici 0) :=
    (hb_cont i).comp hfst_cont hfst_maps
  have hinner_prod : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ⟪decouplingRow sys y r p.1 i, kd p.1 p.2⟫)
      (E_set ×ˢ Ici 0) :=
    hb_prod.inner hkd_cont
  have hslack_low : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        multiECBFSlackLower sys y r hr α yMin (fun w ↦ kd w p.2) p.1 i) (E_set ×ˢ Ici 0) := by
    have ha_prod := (ha_cont i).comp hfst_cont hfst_maps
    have hy_prod := (hy_cont i).comp hfst_cont hfst_maps
    exact (ha_prod.add (continuousOn_const.mul (hy_prod.sub continuousOn_const))).add hinner_prod
  have hslack_up : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        multiECBFSlackUpper sys y r hr α yMax (fun w ↦ kd w p.2) p.1 i) (E_set ×ˢ Ici 0) := by
    have ha_prod := (ha_cont i).comp hfst_cont hfst_maps
    have hy_prod := (hy_cont i).comp hfst_cont hfst_maps
    exact (ha_prod.neg.sub (continuousOn_const.mul (hy_prod.sub continuousOn_const))).sub
      hinner_prod
  have hdual_diff : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        multiECBFDualLower sys y r hr α yMin (fun w ↦ kd w p.2) p.1 i -
          multiECBFDualUpper sys y r hr α yMax (fun w ↦ kd w p.2) p.1 i) (E_set ×ˢ Ici 0) :=
    (((continuous_const (y := (0 : ℝ))).max continuous_id).comp_continuousOn hslack_low.neg).sub
      (((continuous_const (y := (0 : ℝ))).max continuous_id).comp_continuousOn hslack_up.neg)
  have hvec_prod : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        WithLp.toLp 2 ((gramDecouplingMatrix sys y r p.1)⁻¹ *ᵥ (decouplingRow sys y r p.1 i).ofLp))
      (E_set ×ˢ Ici 0) := by
    have hGinv_prod := hGinv_cont.comp hfst_cont hfst_maps
    have hmulvec : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (gramDecouplingMatrix sys y r p.1)⁻¹ *ᵥ (decouplingRow sys y r p.1 i).ofLp)
        (E_set ×ˢ Ici 0) :=
      continuousOn_pi.mpr fun l ↦
        continuousOn_finset_sum (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
          (Finset.univ : Finset (Fin m)) fun k _ ↦
          ((continuous_apply k).comp_continuousOn
            ((continuous_apply l).comp_continuousOn hGinv_prod)).mul
            ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hb_prod |>
              (continuous_apply k).comp_continuousOn)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hmulvec
  exact hdual_diff.smul hvec_prod

private lemma ecbfSafeSet_invariant_along_timeVaryingSol (sys : ControlAffineSystem n m)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {E_set : Set (EuclideanSpace ℝ (Fin n))}
    {r₀ : ℕ} (hr₀ : 0 < r₀) {α₀ ν₀ : Fin r₀ → ℝ}
    (hE : IsOpen E_set)
    (hpoly₀ : ecbfGainPoly r₀ α₀ = ∏ i : Fin r₀, (Polynomial.X - Polynomial.C (ν₀ i)))
    (hf₀ : ContDiffOn ℝ r₀ sys.f E_set) (hh₀ : ContDiffOn ℝ (r₀ + 1) h E_set)
    (hrel₀ : ∀ j < r₀ - 1, ∀ l : Fin m, ∀ x ∈ E_set,
      lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f j h) x = 0)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x₀) (hxE : ∀ t : ℝ, 0 ≤ t → x t ∈ E_set)
    (hxd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Ici 0) t)
    (hu : ∀ s : ℝ, 0 ≤ s →
      -(∑ i : Fin r₀, α₀ i * iteratedLieDeriv sys.f i.1 h (x s)) ≤
        iteratedLieDeriv sys.f r₀ h (x s) +
          ∑ l : Fin m, (u s).ofLp l *
            lieDeriv (sys.controlCol l) (iteratedLieDeriv sys.f (r₀ - 1) h) (x s))
    (hx₀_safe : x₀ ∈ ecbfSafeSet sys.f r₀ ν₀ h) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ ecbfSafeSet sys.f r₀ ν₀ h := by
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hxd s hs).continuousWithinAt
  have hdiff_psi : ∀ i : Fin r₀, ∀ z ∈ E_set,
      DifferentiableAt ℝ (ecbfPsi sys.f r₀ ν₀ h i.1) z := by
    intro i z hz
    let P : Polynomial ℝ :=
      ∏ j : Fin i.1,
        (Polynomial.X - Polynomial.C (ν₀ ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt i.2)⟩))
    have h_eqOn : EqOn (ecbfPsi sys.f r₀ ν₀ h i.1)
        (fun w ↦ ∑ j ∈ Finset.range (i.1 + 1), P.coeff j * iteratedLieDeriv sys.f j h w) E_set :=
      fun w hw ↦ ecbfPsi_eq_sum_coeff ν₀ hE hf₀ hh₀ i.1 (Nat.le_of_lt i.2) w hw
    have hdiff_rhs : DifferentiableAt ℝ
        (fun w ↦ ∑ j ∈ Finset.range (i.1 + 1), P.coeff j * iteratedLieDeriv sys.f j h w) z := by
      refine DifferentiableAt.fun_sum fun j hj ↦ ?_
      have hj_le : j ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine (differentiableAt_iteratedLieDeriv_of_contDiffOn hE hz hf₀ hh₀ j ?_ ?_).const_mul _
      · intro _
        exact_mod_cast (show j ≤ r₀ by omega)
      · exact_mod_cast (show j + 1 ≤ r₀ + 1 by omega)
    exact hdiff_rhs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hE.mem_nhds hz) h_eqOn)
  have h_downward : ∀ d : ℕ, ∀ i : Fin r₀, r₀ - 1 - i.1 = d →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ ecbfPsi sys.f r₀ ν₀ h i.1 (x t) := by
    intro d
    induction d with
    | zero =>
      intro i hid t ht
      have hir : i.1 = r₀ - 1 := by omega
      have hneg_psi : ∀ s, 0 ≤ s →
          HasDerivWithinAt (fun w ↦ -ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) (x w))
            (-lieDeriv (fun z ↦ sys.vectorField z (u s))
              (ecbfPsi sys.f r₀ ν₀ h (r₀ - 1)) (x s)) (Ici s) s := by
        intro s hs
        have hcomp := (hdiff_psi ⟨r₀ - 1, Nat.sub_lt hr₀ Nat.zero_lt_one⟩ (x s)
          (hxE s hs)).hasFDerivAt.comp_hasDerivWithinAt s
          ((hxd s hs).mono (Ici_subset_Ici.mpr hs))
        exact hcomp.neg
      have hle : ∀ s, 0 ≤ s →
          -lieDeriv (fun z ↦ sys.vectorField z (u s))
            (ecbfPsi sys.f r₀ ν₀ h (r₀ - 1)) (x s) ≤
            -(-ν₀ ⟨r₀ - 1, Nat.sub_lt hr₀ Nat.zero_lt_one⟩) *
              (-ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) (x s)) := by
        intro s hs
        have hxs : x s ∈ E_set := hxE s hs
        rw [sys.lieDeriv_vectorField (ecbfPsi sys.f r₀ ν₀ h (r₀ - 1)) (x s) (u s)]
        simp only [lieDeriv_controlCol_ecbfPsi ν₀ hE hf₀ hh₀ hrel₀
          (Nat.sub_lt hr₀ Nat.zero_lt_one) _ hxs, ↓reduceIte]
        have hsucc := ecbfPsi_succ_of_lt sys.f r₀ ν₀ h (Nat.sub_lt hr₀ Nat.zero_lt_one) (x s)
        have hr_eq : r₀ - 1 + 1 = r₀ := Nat.sub_add_cancel hr₀
        rw [hr_eq] at hsucc
        have hvieta := ecbfPsi_eq_iteratedLieDeriv_add_sum hpoly₀ hE hf₀ hh₀ hxs
        have hu_s := hu s hs
        linarith
      have hcont : ContinuousOn (fun w ↦ -ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) (x w)) (Ici 0) :=
        fun s hs ↦ ((hdiff_psi ⟨r₀ - 1, Nat.sub_lt hr₀ Nat.zero_lt_one⟩ (x s)
          (hxE s hs)).continuousAt.comp_continuousWithinAt (hx_cont s hs)).neg
      have hdecay := (barrier_le_mul_exp_of_hasDerivWithinAt hcont hneg_psi hle ht).1
      rw [hx0] at hdecay
      have hx₀_i : 0 ≤ ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) x₀ :=
        hir ▸ mem_ecbfSafeSet_iff.mp hx₀_safe i
      have hmul_nonpos : -ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) x₀ *
          Real.exp (-(-ν₀ ⟨r₀ - 1, Nat.sub_lt hr₀ Nat.zero_lt_one⟩) * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀_i) (Real.exp_pos _).le
      have hgoal : 0 ≤ ecbfPsi sys.f r₀ ν₀ h (r₀ - 1) (x t) := by linarith
      simpa [hir] using hgoal
    | succ d ih =>
      intro i hid t ht
      have hi_lt : i.1 < r₀ - 1 := by omega
      have hid' : r₀ - 1 - (i.1 + 1) = d := by omega
      have h_ih : ∀ s, 0 ≤ s → 0 ≤ ecbfPsi sys.f r₀ ν₀ h (i.1 + 1) (x s) :=
        fun s hs ↦ ih ⟨i.1 + 1, by omega⟩ hid' s hs
      have hneg_psi : ∀ s, 0 ≤ s →
          HasDerivWithinAt (fun w ↦ -ecbfPsi sys.f r₀ ν₀ h i.1 (x w))
            (-lieDeriv (fun z ↦ sys.vectorField z (u s))
              (ecbfPsi sys.f r₀ ν₀ h i.1) (x s)) (Ici s) s := by
        intro s hs
        have hcomp := (hdiff_psi i (x s) (hxE s hs)).hasFDerivAt.comp_hasDerivWithinAt s
          ((hxd s hs).mono (Ici_subset_Ici.mpr hs))
        exact hcomp.neg
      have hle : ∀ s, 0 ≤ s →
          -lieDeriv (fun z ↦ sys.vectorField z (u s))
            (ecbfPsi sys.f r₀ ν₀ h i.1) (x s) ≤
            -(-ν₀ i) * (-ecbfPsi sys.f r₀ ν₀ h i.1 (x s)) := by
        intro s hs
        have hxs : x s ∈ E_set := hxE s hs
        rw [sys.lieDeriv_vectorField (ecbfPsi sys.f r₀ ν₀ h i.1) (x s) (u s)]
        have hne : i.1 ≠ r₀ - 1 := Nat.ne_of_lt hi_lt
        simp only [lieDeriv_controlCol_ecbfPsi ν₀ hE hf₀ hh₀ hrel₀ i.2 _ hxs, hne, ↓reduceIte,
          mul_zero, Finset.sum_const_zero, add_zero]
        have hsucc := ecbfPsi_succ_of_lt sys.f r₀ ν₀ h i.2 (x s)
        have hs_pos := h_ih s hs
        linarith
      have hcont : ContinuousOn (fun w ↦ -ecbfPsi sys.f r₀ ν₀ h i.1 (x w)) (Ici 0) :=
        fun s hs ↦ ((hdiff_psi i (x s) (hxE s hs)).continuousAt.comp_continuousWithinAt
          (hx_cont s hs)).neg
      have hdecay := (barrier_le_mul_exp_of_hasDerivWithinAt hcont hneg_psi hle ht).1
      rw [hx0] at hdecay
      have hx₀_i : 0 ≤ ecbfPsi sys.f r₀ ν₀ h i.1 x₀ := mem_ecbfSafeSet_iff.mp hx₀_safe i
      have hmul_nonpos : -ecbfPsi sys.f r₀ ν₀ h i.1 x₀ * Real.exp (-(-ν₀ i) * t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx₀_i) (Real.exp_pos _).le
      linarith
  intro t ht
  rw [mem_ecbfSafeSet_iff]
  intro i
  exact h_downward (r₀ - 1 - i.1) i rfl t ht

/-- **Forward invariance of $\mathcal{S}$ along time-varying closed-loop trajectories
(`main.tex:513`)**:
Under the conditions of Theorem 3 (`multiECBFClosedForm_isQPKKT`), any forward closed-loop
trajectory starting in $\mathcal{S}$ remains inside $\mathcal{S}$ for all $t \ge 0$. -/
theorem mem_multiECBFSafeSet_of_isTimeVaryingClosedLoopSol (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ multiECBFSafeSet sys y r ν yMin yMax := by
  let u : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ multiECBFClosedFormControllerTV sys y r hr α yMin yMax kd (x s) s
  have hfeas : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin m,
      (-(∑ k : Fin (r i),
          α i k * ecbfRegressors sys.f (r i) (lowerOutputBarrier y yMin i) (x s) k) ≤
        iteratedLieDeriv sys.f (r i) (lowerOutputBarrier y yMin i) (x s) +
          ∑ l : Fin m, (u s).ofLp l *
            lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (lowerOutputBarrier y yMin i)) (x s)) ∧
      (-(∑ k : Fin (r i),
          α i k * ecbfRegressors sys.f (r i) (upperOutputBarrier y yMax i) (x s) k) ≤
        iteratedLieDeriv sys.f (r i) (upperOutputBarrier y yMax i) (x s) +
          ∑ l : Fin m, (u s).ofLp l *
            lieDeriv (sys.controlCol l)
              (iteratedLieDeriv sys.f (r i - 1) (upperOutputBarrier y yMax i)) (x s)) := by
    intro s hs
    have hBs := det_decouplingMatrix_isUnit hrel (hx.2.1 s hs)
    have hkkt := multiECBFClosedForm_isQPKKT sys y r hr α hα1 yMin yMax hy (fun z ↦ kd z s) hBs
    have hfeas_qp : ∀ j : Fin m ⊕ Fin m,
        0 ≤ multiECBFConstraintVec sys y r hr α yMin yMax (x s) j +
          (multiECBFConstraintMatrix sys y r (x s) *ᵥ (u s).ofLp) j :=
      (isQPFeasible_neg_iff _ _ _).mp hkkt.1
    refine (multiECBF_qp1_iff_qp2 sys y r hr α yMin yMax (x s) (u s)).mpr fun j ↦ ?_
    have hdot : (multiECBFConstraintMatrix sys y r (x s) *ᵥ (u s).ofLp) j =
        ⟪multiECBFConstraintDir sys y r (x s) j, u s⟫ := by
      simp [multiECBFConstraintMatrix_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        mul_comm]
    linarith [hfeas_qp j]
  rw [multiECBFSafeSet_def, mem_inter_iff, mem_iInter, mem_iInter] at hx₀ ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hh_low : ContDiffOn ℝ (r i + 1) (lowerOutputBarrier y yMin i) E_set :=
      (hy_smooth i).sub contDiffOn_const
    have hrel_low : ∀ j < r i - 1, ∀ l : Fin m, ∀ z ∈ E_set,
        lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f j (lowerOutputBarrier y yMin i)) z = 0 := by
      intro j hj l z hz
      cases j with
      | zero =>
        simp only [iteratedLieDeriv_zero, lieDeriv_def]
        have hfderiv : fderiv ℝ (lowerOutputBarrier y yMin i) z =
            fderiv ℝ (fun w ↦ (y w).ofLp i) z := by
          have hsub : lowerOutputBarrier y yMin i = (fun w ↦ (y w).ofLp i + (-yMin i)) := by
            ext w; simp [sub_eq_add_neg]
          rw [hsub, fderiv_add_const]
        rw [hfderiv]
        simpa [iteratedLieDeriv_zero, lieDeriv_def] using hrel.lieDeriv_g_eq_zero i l hj hz
      | succ j =>
        rw [lowerOutputBarrier_eq, iteratedLieDeriv_sub_const sys.f (fun w ↦ (y w).ofLp i) (yMin i)
          (j + 1) (Nat.succ_pos j)]
        exact hrel.lieDeriv_g_eq_zero i l hj hz
    exact ecbfSafeSet_invariant_along_timeVaryingSol sys (hr i) hE (hpoly i) (hf i) hh_low
      hrel_low hx.1 hx.2.1 hx.2.2 (fun s hs ↦ (hfeas s hs i).1) (hx₀.1 i) t ht
  · have hh_up : ContDiffOn ℝ (r i + 1) (upperOutputBarrier y yMax i) E_set :=
      contDiffOn_const.sub (hy_smooth i)
    have hrel_up : ∀ j < r i - 1, ∀ l : Fin m, ∀ z ∈ E_set,
        lieDeriv (sys.controlCol l)
          (iteratedLieDeriv sys.f j (upperOutputBarrier y yMax i)) z = 0 := by
      intro j hj l z hz
      cases j with
      | zero =>
        simp only [iteratedLieDeriv_zero, lieDeriv_def]
        have hfderiv : fderiv ℝ (upperOutputBarrier y yMax i) z =
            -fderiv ℝ (fun w ↦ (y w).ofLp i) z := by
          have hsub : upperOutputBarrier y yMax i = (fun w ↦ -(y w).ofLp i + yMax i) := by
            ext w; simp [sub_eq_add_neg, add_comm]
          rw [hsub, fderiv_add_const, fderiv_fun_neg]
        rw [hfderiv, neg_apply, neg_eq_zero]
        simpa [iteratedLieDeriv_zero, lieDeriv_def] using hrel.lieDeriv_g_eq_zero i l hj hz
      | succ j =>
        rw [upperOutputBarrier_eq, iteratedLieDeriv_const_sub sys.f (fun w ↦ (y w).ofLp i) (yMax i)
          (j + 1) (Nat.succ_pos j)]
        simp only [lieDeriv_def, fderiv_neg, neg_apply, neg_eq_zero]
        exact hrel.lieDeriv_g_eq_zero i l hj hz
    exact ecbfSafeSet_invariant_along_timeVaryingSol sys (hr i) hE (hpoly i) (hf i) hh_up
      hrel_up hx.1 hx.2.1 hx.2.2 (fun s hs ↦ (hfeas s hs i).2) (hx₀.2 i) t ht

/-- **Proposition 1 (Eq. (37), `main.tex:476-525`)**:
Under the conditions of Theorem 3 with $G(x) = B(x)^\top B(x)$, when the multi-ECBF safe set
$\mathcal{S} \subseteq E_{\mathrm{set}}$ is compact, $x_0 \in \mathcal{S}$, and the nominal
tracking controller $k_{\mathrm{d}}$ is jointly continuous on $E_{\mathrm{set}} \times [0, \infty)$,
every closed-loop trajectory remains in $\mathcal{S}$ and satisfies the ISS tracking bound
$\|e(x(t), t)\| \le \beta(V(x(0), 0), t) + \iota(\|k_{\mathrm{cbf}}\|_{L^\infty([0, t])})$
for all $t \ge 0$. -/
theorem iss_tracking_bound_of_compact_safeSet (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    (hkd_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ kd p.1 p.2)
      (E_set ×ˢ Ici 0))
    (hS_comp : IsCompact (multiECBFSafeSet sys y r ν yMin yMax))
    (hS_sub : multiECBFSafeSet sys y r ν yMin yMax ⊆ E_set)
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {ρ γ σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hV_lower : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → ρ * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s))
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖trackingError y yd (x t) t‖ ≤
      trackingClassKL ρ γ (V (x 0, 0)) t +
        trackingGainBound γ ρ σ
          (trajectoryFilterSupNorm
            (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s) t) := by
  let kcbf : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s
  have hcomp_prod : IsCompact (multiECBFSafeSet sys y r ν yMin yMax ×ˢ Icc (0 : ℝ) t) :=
    hS_comp.prod isCompact_Icc
  have hkcbf_cont := continuousOn_multiECBFFilterTermTV sys y r hr α yMin yMax kd
    hE hrel hf hg hy_smooth hkd_cont
  have hcont_sub : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd p.1 p.2‖)
      (multiECBFSafeSet sys y r ν yMin yMax ×ˢ Icc (0 : ℝ) t) :=
    (hkcbf_cont.mono (Set.prod_mono hS_sub Icc_subset_Ici_self)).norm
  obtain ⟨B, hB⟩ := hcomp_prod.exists_bound_of_continuousOn hcont_sub
  have hbdd : BddAbove (Set.range fun s : Icc (0 : ℝ) t ↦ ‖kcbf s.1‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs_safe := mem_multiECBFSafeSet_of_isTimeVaryingClosedLoopSol sys y r hr hE hrel
      α ν hpoly hα1 yMin yMax hy kd hf hy_smooth hx₀ hx s.2.1
    have hmem : (x s.1, s.1) ∈ multiECBFSafeSet sys y r ν yMin yMax ×ˢ Icc (0 : ℝ) t :=
      ⟨hs_safe, s.2⟩
    simpa [kcbf] using hB (x s.1, s.1) hmem
  have hM_nn : 0 ≤ trajectoryFilterSupNorm kcbf t :=
    (norm_nonneg (kcbf 0)).trans (le_csSup hbdd ⟨⟨0, ⟨le_rfl, ht⟩⟩, rfl⟩)
  refine iss_tracking_bound_of_filter_bound sys y r hr α yMin yMax kd yd hV_diff
    hρ hγ hσ hV_lower hV_diss hx ht hM_nn fun s hs ↦ ?_
  exact le_csSup hbdd ⟨⟨s, hs⟩, rfl⟩

/-- **ISS tracking bound for a priori bounded trajectories (`main.tex:527`)**:
When $\mathcal{S}$ is not assumed compact, if the trajectory $x(t)$ remains in a compact subset
$K \subseteq E_{\mathrm{set}}$, the exact same ISS tracking bound (Eq. (37))
holds. -/
theorem iss_tracking_bound_of_bounded_traj (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set K : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    (hkd_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ kd p.1 p.2)
      (E_set ×ˢ Ici 0))
    (hK_comp : IsCompact K) (hK_sub : K ⊆ E_set)
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {ρ γ σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hV_lower : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → ρ * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s))
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    (hx_K : ∀ s : ℝ, 0 ≤ s → x s ∈ K)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖trackingError y yd (x t) t‖ ≤
      trackingClassKL ρ γ (V (x 0, 0)) t +
        trackingGainBound γ ρ σ
          (trajectoryFilterSupNorm
            (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s) t) := by
  let kcbf : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s
  have hcomp_prod : IsCompact (K ×ˢ Icc (0 : ℝ) t) := hK_comp.prod isCompact_Icc
  have hkcbf_cont := continuousOn_multiECBFFilterTermTV sys y r hr α yMin yMax kd
    hE hrel hf hg hy_smooth hkd_cont
  have hcont_sub : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd p.1 p.2‖)
      (K ×ˢ Icc (0 : ℝ) t) :=
    (hkcbf_cont.mono (Set.prod_mono hK_sub Icc_subset_Ici_self)).norm
  obtain ⟨B, hB⟩ := hcomp_prod.exists_bound_of_continuousOn hcont_sub
  have hbdd : BddAbove (Set.range fun s : Icc (0 : ℝ) t ↦ ‖kcbf s.1‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hmem : (x s.1, s.1) ∈ K ×ˢ Icc (0 : ℝ) t := ⟨hx_K s.1 s.2.1, s.2⟩
    simpa [kcbf] using hB (x s.1, s.1) hmem
  have hM_nn : 0 ≤ trajectoryFilterSupNorm kcbf t :=
    (norm_nonneg (kcbf 0)).trans (le_csSup hbdd ⟨⟨0, ⟨le_rfl, ht⟩⟩, rfl⟩)
  refine iss_tracking_bound_of_filter_bound sys y r hr α yMin yMax kd yd hV_diff
    hρ hγ hσ hV_lower hV_diss hx ht hM_nn fun s hs ↦ ?_
  exact le_csSup hbdd ⟨⟨s, hs⟩, rfl⟩

/-- **Global $L^\infty([0, \infty))$ ISS tracking bound (Eq. (37))**:
When the filter intervention is globally bounded on $[0, \infty)$, the uniform bound with
`globalFilterSupNorm` holds for all $t \ge 0$. -/
theorem iss_tracking_bound_global_sup (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))}
    (α : ∀ i : Fin m, Fin (r i) → ℝ) (yMin yMax : Fin m → ℝ)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m))
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {ρ γ σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hV_lower : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → ρ * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s))
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    (hbdd : BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
      ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s.1) s.1‖))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖trackingError y yd (x t) t‖ ≤
      trackingClassKL ρ γ (V (x 0, 0)) t +
        trackingGainBound γ ρ σ
          (globalFilterSupNorm
            (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s)) := by
  let kcbf : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s
  have hM_nn : 0 ≤ globalFilterSupNorm kcbf :=
    (norm_nonneg (kcbf 0)).trans (le_csSup hbdd ⟨⟨0, le_rfl⟩, rfl⟩)
  refine iss_tracking_bound_of_filter_bound sys y r hr α yMin yMax kd yd hV_diff
    hρ hγ hσ hV_lower hV_diss hx ht hM_nn fun s hs ↦ ?_
  exact le_csSup hbdd ⟨⟨s, hs.1⟩, rfl⟩

/-- **Sharp global $L^\infty([0, \infty))$ repair of Proposition 1 (Eq. (37), Formalization Notes
§2)**: when $\mathcal{S} \subseteq E_{\mathrm{set}}$ is compact and the nominal tracking controller
$k_{\mathrm{d}}$ is uniformly bounded on $\mathcal{S} \times [0, \infty)$, the safety-filter
intervention $k_{\mathrm{cbf}}(x(s), s)$ is **provably** globally bounded on $[0, \infty)$ and the
literal global $L^\infty([0, \infty))$ ISS bound (Eq. (37)) holds for all $t \ge 0$. -/
theorem iss_tracking_bound_global_sup_of_compact_safeSet_of_bdd_kd (sys : ControlAffineSystem n m)
    (y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℕ) (hr : ∀ i : Fin m, 0 < r i)
    {E_set : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E_set)
    (hrel : HasVectorRelativeDegreeOn sys y r E_set)
    (α ν : ∀ i : Fin m, Fin (r i) → ℝ)
    (hpoly : ∀ i : Fin m,
      ecbfGainPoly (r i) (α i) = ∏ j : Fin (r i), (Polynomial.X - Polynomial.C (ν i j)))
    (hα1 : ∀ i : Fin m, 0 < α i ⟨0, hr i⟩)
    (yMin yMax : Fin m → ℝ) (hy : ∀ i : Fin m, yMin i < yMax i)
    (kd : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin m))
    (yd : ℝ → EuclideanSpace ℝ (Fin m))
    (hf : ∀ i : Fin m, ContDiffOn ℝ (r i) sys.f E_set)
    (hg : ∀ l : Fin m, ContDiffOn ℝ 1 (sys.controlCol l) E_set)
    (hy_smooth : ∀ i : Fin m, ContDiffOn ℝ (r i + 1) (fun z ↦ (y z).ofLp i) E_set)
    (hS_comp : IsCompact (multiECBFSafeSet sys y r ν yMin yMax))
    (hS_sub : multiECBFSafeSet sys y r ν yMin yMax ⊆ E_set)
    {Mkd : ℝ} (hMkd : ∀ z ∈ multiECBFSafeSet sys y r ν yMin yMax, ∀ s : ℝ, 0 ≤ s → ‖kd z s‖ ≤ Mkd)
    {V : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hV_diff : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ V (z, s))
    {ρ γ σ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hσ : 0 < σ)
    (hV_lower : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s → ρ * ‖trackingError y yd z s‖ ^ 2 ≤ V (z, s))
    (hV_diss : ∀ z ∈ E_set, ∀ s : ℝ, 0 ≤ s →
      fderiv ℝ V (z, s) (sys.vectorField z (kd z s), 1) ≤
        -γ * V (z, s) - σ * ‖lyapunovControlGrad sys V z s‖ ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ multiECBFSafeSet sys y r ν yMin yMax)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsTimeVaryingClosedLoopSol sys y r hr α yMin yMax kd E_set x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
      ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s.1) s.1‖) ∧
    ‖trackingError y yd (x t) t‖ ≤
      trackingClassKL ρ γ (V (x 0, 0)) t +
        trackingGainBound γ ρ σ
          (globalFilterSupNorm
            (fun s ↦ multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s) s)) := by
  obtain ⟨hy_cont, ha_cont, hb_cont, hGinv_cont⟩ :=
    continuousOn_multiECBFStateComponents sys y r hr α hE hrel hf hg hy_smooth
  let S := multiECBFSafeSet sys y r ν yMin yMax
  have hterm_bdd : ∀ i : Fin m, ∃ Ci : ℝ, ∀ z ∈ S, ∀ s : ℝ, 0 ≤ s →
      ‖(multiECBFDualLower sys y r hr α yMin (fun w ↦ kd w s) z i -
          multiECBFDualUpper sys y r hr α yMax (fun w ↦ kd w s) z i) •
        WithLp.toLp 2 ((gramDecouplingMatrix sys y r z)⁻¹ *ᵥ (decouplingRow sys y r z i).ofLp)‖ ≤
          Ci := by
    intro i
    have hlow0_cont : ContinuousOn
        (fun z ↦ multiECBFDriftCoeff sys y r α z i + α i ⟨0, hr i⟩ * ((y z).ofLp i - yMin i)) S :=
      ((ha_cont i).add (continuousOn_const.mul ((hy_cont i).sub continuousOn_const))).mono hS_sub
    have hup0_cont : ContinuousOn
        (fun z ↦ -multiECBFDriftCoeff sys y r α z i - α i ⟨0, hr i⟩ * ((y z).ofLp i - yMax i)) S :=
      ((ha_cont i).neg.sub
        (continuousOn_const.mul ((hy_cont i).sub continuousOn_const))).mono hS_sub
    have hb_norm_cont : ContinuousOn (fun z ↦ ‖decouplingRow sys y r z i‖) S :=
      ((hb_cont i).mono hS_sub).norm
    have hvec_cont : ContinuousOn
        (fun z ↦ WithLp.toLp 2
          ((gramDecouplingMatrix sys y r z)⁻¹ *ᵥ (decouplingRow sys y r z i).ofLp)) S := by
      have hmul : ContinuousOn
          (fun z ↦ (gramDecouplingMatrix sys y r z)⁻¹ *ᵥ (decouplingRow sys y r z i).ofLp) S :=
        continuousOn_pi.mpr fun l ↦
          continuousOn_finset_sum (EuclideanSpace ℝ (Fin n)) ℝ
            (Finset.univ : Finset (Fin m)) fun k _ ↦
            ((continuous_apply k).comp_continuousOn
              ((continuous_apply l).comp_continuousOn (hGinv_cont.mono hS_sub))).mul
              ((continuous_apply k).comp_continuousOn
                ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn
                  ((hb_cont i).mono hS_sub)))
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp_continuousOn hmul
    obtain ⟨B1, hB1⟩ := hS_comp.exists_bound_of_continuousOn hlow0_cont
    obtain ⟨B2, hB2⟩ := hS_comp.exists_bound_of_continuousOn hup0_cont
    obtain ⟨Bb, hBb⟩ := hS_comp.exists_bound_of_continuousOn hb_norm_cont
    obtain ⟨Bv, hBv⟩ := hS_comp.exists_bound_of_continuousOn hvec_cont
    let Mkd' := max Mkd 0
    have hMkd'_nn : 0 ≤ Mkd' := le_max_right _ _
    let B1' := max B1 0
    let B2' := max B2 0
    let Bb' := max Bb 0
    let Bv' := max Bv 0
    refine ⟨(B1' + B2' + 2 * (Bb' * Mkd')) * Bv', fun z hz s hs ↦ ?_⟩
    have hb_le : ‖decouplingRow sys y r z i‖ ≤ Bb' := by
      have h := hBb z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    have hkd_le : ‖kd z s‖ ≤ Mkd' := (hMkd z hz s hs).trans (le_max_left _ _)
    have hinner_abs : |⟪decouplingRow sys y r z i, kd z s⟫| ≤ Bb' * Mkd' :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hb_le hkd_le (norm_nonneg _) (le_max_right _ _))
    have hlow_abs : |multiECBFSlackLower sys y r hr α yMin (fun w ↦ kd w s) z i| ≤
        B1' + Bb' * Mkd' := by
      rw [multiECBFSlackLower_def]
      have h1 : |multiECBFDriftCoeff sys y r α z i + α i ⟨0, hr i⟩ * ((y z).ofLp i - yMin i)| ≤
          B1' := by
        dsimp only [B1']
        rw [← Real.norm_eq_abs]
        exact (hB1 z hz).trans (le_max_left B1 0)
      exact (abs_add_le _ _).trans (add_le_add h1 hinner_abs)
    have hup_abs : |multiECBFSlackUpper sys y r hr α yMax (fun w ↦ kd w s) z i| ≤
        B2' + Bb' * Mkd' := by
      rw [multiECBFSlackUpper_def]
      have h2 : |-multiECBFDriftCoeff sys y r α z i - α i ⟨0, hr i⟩ * ((y z).ofLp i - yMax i)| ≤
          B2' := by
        dsimp only [B2']
        rw [← Real.norm_eq_abs]
        exact (hB2 z hz).trans (le_max_left B2 0)
      exact (abs_sub _ _).trans (add_le_add h2 hinner_abs)
    have hdlow_le : multiECBFDualLower sys y r hr α yMin (fun w ↦ kd w s) z i ≤
        B1' + Bb' * Mkd' := by
      rw [multiECBFDualLower_def]
      exact max_le (by positivity) ((neg_le_abs _).trans hlow_abs)
    have hdup_le : multiECBFDualUpper sys y r hr α yMax (fun w ↦ kd w s) z i ≤
        B2' + Bb' * Mkd' := by
      rw [multiECBFDualUpper_def]
      exact max_le (by positivity) ((neg_le_abs _).trans hup_abs)
    have hdlow_nn : 0 ≤ multiECBFDualLower sys y r hr α yMin (fun w ↦ kd w s) z i :=
      le_max_left 0 _
    have hdup_nn : 0 ≤ multiECBFDualUpper sys y r hr α yMax (fun w ↦ kd w s) z i :=
      le_max_left 0 _
    have hdiff_abs : |multiECBFDualLower sys y r hr α yMin (fun w ↦ kd w s) z i -
        multiECBFDualUpper sys y r hr α yMax (fun w ↦ kd w s) z i| ≤
        B1' + B2' + 2 * (Bb' * Mkd') := by
      rw [abs_le]
      constructor <;> linarith
    have hv_le : ‖WithLp.toLp 2
        ((gramDecouplingMatrix sys y r z)⁻¹ *ᵥ (decouplingRow sys y r z i).ofLp)‖ ≤ Bv' :=
      (hBv z hz).trans (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hdiff_abs hv_le (norm_nonneg _) (by positivity)
  choose C hC using hterm_bdd
  have hbdd : BddAbove (Set.range fun s : Ici (0 : ℝ) ↦
      ‖multiECBFFilterTermTV sys y r hr α yMin yMax kd (x s.1) s.1‖) := by
    refine ⟨∑ i : Fin m, C i, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs_safe : x s.1 ∈ S := mem_multiECBFSafeSet_of_isTimeVaryingClosedLoopSol sys y r hr hE
      hrel α ν hpoly hα1 yMin yMax hy kd hf hy_smooth hx₀ hx s.2
    dsimp only
    rw [multiECBFFilterTermTV_def]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i (x s.1) hs_safe s.1 s.2)
  exact ⟨hbdd, iss_tracking_bound_global_sup sys y r hr α yMin yMax kd yd hV_diff
    hρ hγ hσ hV_lower hV_diss hx hbdd ht⟩

end ISSTracking

end Papers.arxiv_2509_04220
