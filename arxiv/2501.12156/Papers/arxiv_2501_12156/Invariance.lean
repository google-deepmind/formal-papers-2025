module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Stella, Dario Bauso, Franco
   Blanchini, and Patrizio Colaneri, "Characterization of Invariance, Periodic Solutions and
   Optimization of Dynamic Financial Networks", arXiv:2501.12156 (v1),
   https://arxiv.org/abs/2501.12156. Original paper copyright (c) 2025 Leonardo Stella, Dario
   Bauso, Franco Blanchini, and Patrizio Colaneri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_12156.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dynamic Financial Networks: Region of Attraction and Orthant Invariance

This module formalizes the first part of Section IV of the source paper on regions of attraction
and forward invariance of orthants for discrete-time dynamic financial networks, including the
mode-$k$ affine dynamics, the characterization of regions of attraction in generic orthants,
necessary and sufficient invariance conditions for the all-healthy orthant $\mathcal{X}^0$ and
the all-failing orthant $\mathcal{X}^{2^n - 1}$, the impossibility of forward invariance for
intermediate orthants $0 < k < 2^n - 1$ under positive off-diagonal cross-holdings, and
finite-horizon determination of the maximal invariant sets in $\mathcal{X}^0$ and
$\mathcal{X}^{2^n - 1}$.

## Main declarations

* `Papers.arxiv_2501_12156.modeStepV`, `Papers.arxiv_2501_12156.modeTrajV`,
  `Papers.arxiv_2501_12156.modeStepX`, `Papers.arxiv_2501_12156.modeTrajX`: mode-$k$ affine
  dynamics with fixed failure indicator $\phi^{[k]}$ and closed-form power representations
  `Papers.arxiv_2501_12156.modeTrajV_sub_ubarV` and `Papers.arxiv_2501_12156.modeTrajX_eq`.
* `Papers.arxiv_2501_12156.orthantRegionOfAttractionV`,
  `Papers.arxiv_2501_12156.orthantRegionOfAttractionX`: region-of-attraction sets defined by
  $J^{[k]}(C^t(V_0 - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}) \ge 0$ for all
  $t \in \mathbb{N}$.
* `Papers.arxiv_2501_12156.theorem1_region_of_attraction_closedOrthant`,
  `Papers.arxiv_2501_12156.theorem1_region_of_attraction_switchOrthant`,
  `Papers.arxiv_2501_12156.theorem1_region_of_attraction_zero_iff`: region-of-attraction and
  asymptotic convergence characterization in orthant $k$.
* `Papers.arxiv_2501_12156.IsForwardInvariantX`, `Papers.arxiv_2501_12156.IsForwardInvariantV`:
  forward-invariance predicates for the shifted and equity dynamics.
* `Papers.arxiv_2501_12156.theorem2_orthant_zero_invariant_iff`,
  `Papers.arxiv_2501_12156.theorem2_orthant_zero_traj_invariant_iff`: necessary and sufficient
  condition $(C - I_n)\underline{V} + D p \ge 0$ for forward invariance of $\mathcal{X}^0$.
* `Papers.arxiv_2501_12156.theorem3_orthant_neg_invariant_of_lt_beta`,
  `Papers.arxiv_2501_12156.theorem3_orthant_neg_strict_entry_iff`,
  `Papers.arxiv_2501_12156.theorem3_orthant_neg_switchOrthant_invariant_iff`: invariance of the
  negative orthant under $(C - I_n)\underline{V} + D p < \beta$.
* `Papers.arxiv_2501_12156.theorem4_intermediate_orthant_not_invariant`: non-invariance of every
  intermediate orthant $k \notin \{0, 2^n - 1\}$ when $C_{ij} > 0$ for all $i \ne j$.
* `Papers.arxiv_2501_12156.finiteHorizonSetZero`, `Papers.arxiv_2501_12156.finiteHorizonSetNeg`,
  `Papers.arxiv_2501_12156.theorem5_finite_determination_zero`,
  `Papers.arxiv_2501_12156.theorem5_finite_determination_neg`,
  `Papers.arxiv_2501_12156.exists_horizon_finite_determination_zero`,
  `Papers.arxiv_2501_12156.exists_horizon_finite_determination_neg`: finite-horizon determination
  of the invariant sets in $\mathcal{X}^0$ and $\mathcal{X}^{2^n - 1}$.

## Source correspondence

* Section IV (Theorem 1, Eq. (6), lines 636–657):
  `Papers.arxiv_2501_12156.modeStepV`, `Papers.arxiv_2501_12156.modeTrajV`,
  `Papers.arxiv_2501_12156.modeStepX`, `Papers.arxiv_2501_12156.modeTrajX`,
  `Papers.arxiv_2501_12156.modeTrajV_sub_ubarV`, `Papers.arxiv_2501_12156.modeTrajX_eq`,
  `Papers.arxiv_2501_12156.orthantRegionOfAttractionV`,
  `Papers.arxiv_2501_12156.orthantRegionOfAttractionX`,
  `Papers.arxiv_2501_12156.theorem1_region_of_attraction_closedOrthant`,
  `Papers.arxiv_2501_12156.theorem1_region_of_attraction_switchOrthant`,
  `Papers.arxiv_2501_12156.theorem1_region_of_attraction_zero_iff`.
* Section IV (Theorem 2, Eq. (7), lines 676–691):
  `Papers.arxiv_2501_12156.IsForwardInvariantX`,
  `Papers.arxiv_2501_12156.IsForwardInvariantV`,
  `Papers.arxiv_2501_12156.theorem2_orthant_zero_invariant_iff`,
  `Papers.arxiv_2501_12156.theorem2_orthant_zero_traj_invariant_iff`,
  `Papers.arxiv_2501_12156.theorem2_orthant_zero_equityTraj_invariant_iff`.
* Section IV (Theorem 3, Eq. (8), lines 696–710):
  `Papers.arxiv_2501_12156.theorem3_orthant_neg_invariant_of_lt_beta`,
  `Papers.arxiv_2501_12156.theorem3_orthant_neg_strict_entry_iff`,
  `Papers.arxiv_2501_12156.theorem3_orthant_neg_switchOrthant_invariant_iff`,
  `Papers.arxiv_2501_12156.erratum_theorem3_boundary_counterexample`.
* Section IV (Theorem 4, lines 733–746):
  `Papers.arxiv_2501_12156.theorem4_intermediate_orthant_not_invariant`.
* Section IV (Theorem 5, Eqs. (9) and (10), lines 752–766):
  `Papers.arxiv_2501_12156.finiteHorizonSetZero`,
  `Papers.arxiv_2501_12156.finiteHorizonSetNeg`,
  `Papers.arxiv_2501_12156.theorem5_finite_determination_zero`,
  `Papers.arxiv_2501_12156.theorem5_finite_determination_neg`,
  `Papers.arxiv_2501_12156.exists_horizon_finite_determination_zero`,
  `Papers.arxiv_2501_12156.exists_horizon_finite_determination_neg`,
  `Papers.arxiv_2501_12156.mem_orthantRegionOfAttractionV_zero_iff_sub_mem_finiteHorizonSetZero`.

## Formalization Notes

* In Section IV (region of attraction in orthant $k$, lines 640–657), the inequality
  $J^{[k]}(C^t(V(0) - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}) \ge 0$ defines
  membership of the affine mode-$k$ trajectory in the closed orthant $\mathcal{X}^k$, whereas the
  piecewise-affine switching indicator $\phi(V - \underline{V})$ takes value $0$ on the boundary
  $V_i = \underline{V}_i$. For $k = 0$ the closed orthant $\mathcal{X}^0$ coincides with the
  switching regime $\{x \mid \phi(x) = \phi^{[0]}\}$, while for general $k$ a trajectory of the
  full switched system remains in the $k$-th switching regime if and only if
  $C^t(V(0) - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}$ lies in
  $\mathrm{switchOrthant}(n, k)$ for all $t \in \mathbb{N}$.
* In Section IV (invariance of the negative orthant $\mathcal{X}^{2^n - 1}$, lines 696–710), because
  $\phi(x)_i = 1$ requires strict negativity $x_i < 0$, under the full switched system the strict
  inequality $(C - I_n)\underline{V} + D p < \beta$ implies forward invariance of the open
  negative orthant $\mathrm{switchOrthant}(n, 2^n - 1) = \{x \mid x < 0\}$ (whose exact iff
  criterion is $((C - I_n)\underline{V} + D p)_i \le \beta_i$ with strict inequality on zero rows
  of $C$, formalized in `theorem3_orthant_neg_switchOrthant_invariant_iff`), while under the
  mode-$(2^n - 1)$ update $x \mapsto C x + ((C - I_n)\underline{V} + D p) - \beta$ the strict
  inequality $(C - I_n)\underline{V} + D p < \beta$ is necessary and sufficient for every
  $x \le 0$ to map strictly into $\{x \mid x < 0\}$.
-/

public section

namespace Papers.arxiv_2501_12156

open Matrix BigOperators

/-! ### Section IV: Mode-$k$ Affine Dynamics and Region of Attraction -/

/-- One-step update map of the mode-$k$ affine equity dynamics
$V^{[k]}(t + 1) = C V^{[k]}(t) + D p - B \phi^{[k]}$ with fixed failure indicator $\phi^{[k]}$. -/
def modeStepV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ V + D *ᵥ p - failureMatrix β *ᵥ phiVec n k

theorem modeStepV_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V : Fin n → ℝ) :
    modeStepV C D p β k V = C *ᵥ V + D *ᵥ p - failureMatrix β *ᵥ phiVec n k := by rfl

@[simp, grind =]
theorem modeStepV_apply {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V : Fin n → ℝ) (i : Fin n) :
    modeStepV C D p β k V i = (C *ᵥ V) i + (D *ᵥ p) i - β i * phiVec n k i := by
  simp [modeStepV]

/-- Trajectory $V^{[k]}(t)$ of the mode-$k$ affine equity dynamics starting from
$V^{[k]}(0) = V_0$. -/
def modeTrajV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => V₀
  | t + 1 => modeStepV C D p β k (modeTrajV C D p β k V₀ t)

@[simp, grind =]
theorem modeTrajV_zero {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V₀ : Fin n → ℝ) :
    modeTrajV C D p β k V₀ 0 = V₀ := by rfl

@[simp, grind =]
theorem modeTrajV_succ {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β : Fin n → ℝ) (k : ℕ)
    (V₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajV C D p β k V₀ (t + 1) = modeStepV C D p β k (modeTrajV C D p β k V₀ t) := by rfl

/-- One-step update map of the mode-$k$ affine shifted state dynamics
$x^{[k]}(t + 1) = C x^{[k]}(t) + r - B \phi^{[k]}$ with fixed failure indicator $\phi^{[k]}$. -/
def modeStepX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  C *ᵥ x + r - failureMatrix β *ᵥ phiVec n k

theorem modeStepX_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    modeStepX C r β k x = C *ᵥ x + r - failureMatrix β *ᵥ phiVec n k := by rfl

@[simp, grind =]
theorem modeStepX_apply {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    modeStepX C r β k x i = (C *ᵥ x) i + r i - β i * phiVec n k i := by
  simp [modeStepX]

/-- Trajectory $x^{[k]}(t)$ of the mode-$k$ affine shifted state dynamics starting from
$x^{[k]}(0) = x_0$. -/
def modeTrajX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => modeStepX C r β k (modeTrajX C r β k x₀ t)

@[simp, grind =]
theorem modeTrajX_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) :
    modeTrajX C r β k x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem modeTrajX_succ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajX C r β k x₀ (t + 1) = modeStepX C r β k (modeTrajX C r β k x₀ t) := by rfl

/-- When $x \in \mathrm{switchOrthant}(n, k)$, the full switched update `shiftedStep` coincides with
the mode-$k$ affine update `modeStepX`. -/
theorem shiftedStep_eq_modeStepX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) {k : ℕ} {x : Fin n → ℝ} (hx : x ∈ switchOrthant n k) :
    shiftedStep C r β x = modeStepX C r β k x := by
  rw [mem_switchOrthant_iff] at hx
  rw [shiftedStep_def, modeStepX_def, hx]

/-- When $V - \underline{V} \in \mathrm{switchOrthant}(n, k)$, the full equity update `equityStep`
coincides with the mode-$k$ affine update `modeStepV`. -/
theorem equityStep_eq_modeStepV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) {k : ℕ}
    {V : Fin n → ℝ} (hV : V - ubarV ∈ switchOrthant n k) :
    equityStep C D p β ubarV V = modeStepV C D p β k V := by
  rw [mem_switchOrthant_iff] at hV
  rw [equityStep_def, modeStepV_def, hV]

/-- Shifting the mode-$k$ equity update by $\underline{V}$ yields the mode-$k$ shifted update with
drift $r = (C - I_n)\underline{V} + D p$. -/
theorem modeStepV_sub_ubarV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) (k : ℕ)
    (V : Fin n → ℝ) :
    modeStepV C D p β k V - ubarV =
      modeStepX C (driftVec C D p ubarV) β k (V - ubarV) := by
  ext i
  simp only [Pi.sub_apply, modeStepV_apply, modeStepX_apply, driftVec_apply, mulVec_sub]
  ring

/-- Shifting the mode-$k$ equity trajectory by $\underline{V}$ yields the mode-$k$ shifted
trajectory starting from $V_0 - \underline{V}$. -/
theorem modeTrajV_sub_ubarV_eq_modeTrajX {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) (k : ℕ)
    (V₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajV C D p β k V₀ t - ubarV =
      modeTrajX C (driftVec C D p ubarV) β k (V₀ - ubarV) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [modeTrajV_succ, modeTrajX_succ, modeStepV_sub_ubarV, ih]

/-- Under the mode-$k$ affine shifted dynamics, the error $x - \overline{x}^{[k]}$ evolves by
multiplication by $C$. -/
theorem modeStepX_sub_orthantEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ) (x : Fin n → ℝ) :
    modeStepX C r β k x - orthantEquilibriumX C r β k =
      C *ᵥ (x - orthantEquilibriumX C r β k) := by
  have hbar := one_sub_mulVec_orthantEquilibriumX hC r β k
  rw [sub_mulVec, one_mulVec] at hbar
  rw [modeStepX_def, mulVec_sub]
  ext i
  have hi := congr_fun hbar i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- Under the mode-$k$ affine shifted dynamics, the error trajectory satisfies
$x^{[k]}(t) - \overline{x}^{[k]} = C^t (x_0 - \overline{x}^{[k]})$. -/
theorem modeTrajX_sub_orthantEquilibriumX {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajX C r β k x₀ t - orthantEquilibriumX C r β k =
      (C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [modeTrajX_succ, modeStepX_sub_orthantEquilibriumX hC, ih, pow_succ', ← mulVec_mulVec]

/-- Closed-form solution $x^{[k]}(t) = C^t (x_0 - \overline{x}^{[k]}) + \overline{x}^{[k]}$ for the
mode-$k$ affine shifted trajectory. -/
theorem modeTrajX_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajX C r β k x₀ t =
      (C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) + orthantEquilibriumX C r β k := by
  rw [← modeTrajX_sub_orthantEquilibriumX hC, sub_add_cancel]

/-- Under the mode-$k$ affine equity dynamics, the error $V - \overline{V}^{[k]}$ evolves by
multiplication by $C$. -/
theorem modeStepV_sub_orthantEquilibriumV {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β : Fin n → ℝ) (k : ℕ) (V : Fin n → ℝ) :
    modeStepV C D p β k V - orthantEquilibriumV C D p β k =
      C *ᵥ (V - orthantEquilibriumV C D p β k) := by
  have hbar := one_sub_mulVec_orthantEquilibriumV hC D p β k
  rw [sub_mulVec, one_mulVec] at hbar
  rw [modeStepV_def, mulVec_sub]
  ext i
  have hi := congr_fun hbar i
  simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
  linarith

/-- Under the mode-$k$ affine equity dynamics, the error trajectory satisfies
$V^{[k]}(t) - \overline{V}^{[k]} = C^t (V_0 - \overline{V}^{[k]})$. -/
theorem modeTrajV_sub_orthantEquilibriumV {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajV C D p β k V₀ t - orthantEquilibriumV C D p β k =
      (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [modeTrajV_succ, modeStepV_sub_orthantEquilibriumV hC, ih, pow_succ', ← mulVec_mulVec]

/-- Closed-form solution $V^{[k]}(t) = C^t (V_0 - \overline{V}^{[k]}) + \overline{V}^{[k]}$ for the
mode-$k$ affine equity trajectory. -/
theorem modeTrajV_eq {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajV C D p β k V₀ t =
      (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) + orthantEquilibriumV C D p β k := by
  rw [← modeTrajV_sub_orthantEquilibriumV hC, sub_add_cancel]

/-- Closed-form representation
$V^{[k]}(t) - \underline{V} = C^t(V_0 - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}$
of the shifted mode-$k$ equity trajectory. -/
theorem modeTrajV_sub_ubarV {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) (t : ℕ) :
    modeTrajV C D p β k V₀ t - ubarV =
      (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
        orthantEquilibriumV C D p β k - ubarV := by
  rw [modeTrajV_eq hC]

/-- For a cross-holding matrix $C$ and any vector $v \in \mathbb{R}^n$, $C^t v \to 0$ as
$t \to \infty$. -/
theorem tendsto_pow_mulVec_atTop_nhds_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (v : Fin n → ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ (C ^ t) *ᵥ v) Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hzero : Filter.Tendsto (fun t : ℕ ↦ contractionRate C ^ t * l1Norm v)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (contractionRate_nonneg hC.nonneg)
      (contractionRate_lt_one hC)).mul_const (l1Norm v)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hzero.neg) hzero
    (fun t ↦ neg_le_of_abs_le
      (le_trans (abs_apply_le_l1Norm ((C ^ t) *ᵥ v) i) (l1Norm_pow_mulVec_le hC.nonneg v t)))
    (fun t ↦ le_of_abs_le
      (le_trans (abs_apply_le_l1Norm ((C ^ t) *ᵥ v) i) (l1Norm_pow_mulVec_le hC.nonneg v t)))

/-- Every trajectory of the mode-$k$ affine shifted dynamics converges to the mode-$k$ candidate
equilibrium $\overline{x}^{[k]}$ as $t \to \infty$. -/
theorem tendsto_modeTrajX_atTop {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r β : Fin n → ℝ) (k : ℕ) (x₀ : Fin n → ℝ) :
    Filter.Tendsto (fun t ↦ modeTrajX C r β k x₀ t) Filter.atTop
      (nhds (orthantEquilibriumX C r β k)) := by
  have hEq : (fun t ↦ modeTrajX C r β k x₀ t) =
      fun t ↦ (C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) + orthantEquilibriumX C r β k :=
    funext (modeTrajX_eq hC r β k x₀)
  rw [hEq]
  simpa using (tendsto_pow_mulVec_atTop_nhds_zero hC
    (x₀ - orthantEquilibriumX C r β k)).add_const (orthantEquilibriumX C r β k)

/-- Every trajectory of the mode-$k$ affine equity dynamics converges to the mode-$k$ candidate
equilibrium $\overline{V}^{[k]}$ as $t \to \infty$. -/
theorem tendsto_modeTrajV_atTop {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) :
    Filter.Tendsto (fun t ↦ modeTrajV C D p β k V₀ t) Filter.atTop
      (nhds (orthantEquilibriumV C D p β k)) := by
  have hEq : (fun t ↦ modeTrajV C D p β k V₀ t) =
      fun t ↦ (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) + orthantEquilibriumV C D p β k :=
    funext (modeTrajV_eq hC D p β k V₀)
  rw [hEq]
  simpa using (tendsto_pow_mulVec_atTop_nhds_zero hC
    (V₀ - orthantEquilibriumV C D p β k)).add_const (orthantEquilibriumV C D p β k)

/-- The region-of-attraction candidate set in orthant $k$ for the equity equilibrium
$\overline{V}^{[k]}$, consisting of all initial states $V_0$ satisfying
$J^{[k]}(C^t(V_0 - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}) \ge 0$ for all
$t \in \mathbb{N}$. -/
def orthantRegionOfAttractionV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) (k : ℕ) :
    Set (Fin n → ℝ) :=
  {V₀ | ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
    ((C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) + orthantEquilibriumV C D p β k - ubarV)}

theorem orthantRegionOfAttractionV_def {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) (k : ℕ) :
    orthantRegionOfAttractionV C D p β ubarV k =
      {V₀ | ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
        ((C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
          orthantEquilibriumV C D p β k - ubarV)} := by rfl

@[simp, grind =]
theorem mem_orthantRegionOfAttractionV_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} {p : Fin m → ℝ} {β ubarV : Fin n → ℝ} {k : ℕ}
    {V₀ : Fin n → ℝ} :
    V₀ ∈ orthantRegionOfAttractionV C D p β ubarV k ↔
      ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
        ((C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
          orthantEquilibriumV C D p β k - ubarV) := by rfl

/-- The region-of-attraction candidate set in orthant $k$ for the shifted equilibrium
$\overline{x}^{[k]}$, consisting of all initial shifted states $x_0$ satisfying
$J^{[k]}(C^t(x_0 - \overline{x}^{[k]}) + \overline{x}^{[k]}) \ge 0$ for all
$t \in \mathbb{N}$. -/
def orthantRegionOfAttractionX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) : Set (Fin n → ℝ) :=
  {x₀ | ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
    ((C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) + orthantEquilibriumX C r β k)}

theorem orthantRegionOfAttractionX_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) :
    orthantRegionOfAttractionX C r β k =
      {x₀ | ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
        ((C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) + orthantEquilibriumX C r β k)} := by rfl

@[simp, grind =]
theorem mem_orthantRegionOfAttractionX_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r β : Fin n → ℝ} {k : ℕ} {x₀ : Fin n → ℝ} :
    x₀ ∈ orthantRegionOfAttractionX C r β k ↔
      ∀ t : ℕ, 0 ≤ signDiag n k *ᵥ
        ((C ^ t) *ᵥ (x₀ - orthantEquilibriumX C r β k) + orthantEquilibriumX C r β k) := by rfl

/-- An initial equity state $V_0$ lies in `orthantRegionOfAttractionV` if and only if the shifted
initial state $V_0 - \underline{V}$ lies in `orthantRegionOfAttractionX` with drift
$r = (C - I_n)\underline{V} + D p$. -/
theorem mem_orthantRegionOfAttractionV_iff_sub_ubarV {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) :
    V₀ ∈ orthantRegionOfAttractionV C D p β ubarV k ↔
      V₀ - ubarV ∈ orthantRegionOfAttractionX C (driftVec C D p ubarV) β k := by
  rw [mem_orthantRegionOfAttractionV_iff, mem_orthantRegionOfAttractionX_iff,
    ← orthantEquilibriumV_sub_ubarV_eq_orthantEquilibriumX hC]
  have hsub : V₀ - ubarV - (orthantEquilibriumV C D p β k - ubarV) =
      V₀ - orthantEquilibriumV C D p β k := sub_sub_sub_cancel_right V₀ _ ubarV
  rw [hsub]
  simp only [add_sub_assoc]

/-- An initial state $V_0$ belongs to `orthantRegionOfAttractionV` if and only if the mode-$k$
affine trajectory $V^{[k]}(t) - \underline{V}$ remains in the closed orthant $\mathcal{X}^k$ for all
$t \in \mathbb{N}$, and every such mode-$k$ trajectory converges to $\overline{V}^{[k]}$ as
$t \to \infty$. -/
theorem theorem1_region_of_attraction_closedOrthant {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) :
    (V₀ ∈ orthantRegionOfAttractionV C D p β ubarV k ↔
      ∀ t, modeTrajV C D p β k V₀ t - ubarV ∈ closedOrthant n k) ∧
    (V₀ ∈ orthantRegionOfAttractionV C D p β ubarV k →
      Filter.Tendsto (fun t ↦ modeTrajV C D p β k V₀ t) Filter.atTop
        (nhds (orthantEquilibriumV C D p β k))) := by
  refine ⟨?_, fun _ ↦ tendsto_modeTrajV_atTop hC D p β k V₀⟩
  rw [mem_orthantRegionOfAttractionV_iff]
  refine forall_congr' fun t ↦ ?_
  rw [mem_closedOrthant_iff, modeTrajV_sub_ubarV hC]

/-- If the mode-$k$ affine trajectory stays in the $k$-th switching regime for all $s < t$, then the
full switched equity trajectory `equityTraj` coincides with `modeTrajV` at time $t$. -/
theorem equityTraj_eq_modeTrajV_of_forall_mem_switchOrthant {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV V₀ : Fin n → ℝ) {k t : ℕ}
    (hmem : ∀ s < t, modeTrajV C D p β k V₀ s - ubarV ∈ switchOrthant n k) :
    equityTraj C D p β ubarV V₀ t = modeTrajV C D p β k V₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : equityTraj C D p β ubarV V₀ t = modeTrajV C D p β k V₀ t :=
      ih (fun s hs ↦ hmem s (Nat.lt_succ_of_lt hs))
    rw [equityTraj_succ, modeTrajV_succ, ht,
      equityStep_eq_modeStepV C D p β ubarV (hmem t (Nat.lt_succ_self t))]

/-- A trajectory of the full switched equity system remains in the $k$-th switching regime for all
$t \in \mathbb{N}$ if and only if
$C^t(V_0 - \overline{V}^{[k]}) + \overline{V}^{[k]} - \underline{V}$ lies in
$\mathrm{switchOrthant}(n, k)$ for all $t \in \mathbb{N}$, in which case
$V_0 \in \mathrm{orthantRegionOfAttractionV}$ and the switched trajectory converges to
$\overline{V}^{[k]}$ as $t \to \infty$. -/
theorem theorem1_region_of_attraction_switchOrthant {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) (k : ℕ) (V₀ : Fin n → ℝ) :
    ((∀ t, equityTraj C D p β ubarV V₀ t - ubarV ∈ switchOrthant n k) ↔
      ∀ t, (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
        orthantEquilibriumV C D p β k - ubarV ∈ switchOrthant n k) ∧
    ((∀ t, equityTraj C D p β ubarV V₀ t - ubarV ∈ switchOrthant n k) →
      V₀ ∈ orthantRegionOfAttractionV C D p β ubarV k ∧
      Filter.Tendsto (fun t ↦ equityTraj C D p β ubarV V₀ t) Filter.atTop
        (nhds (orthantEquilibriumV C D p β k))) := by
  have hiff : (∀ t, equityTraj C D p β ubarV V₀ t - ubarV ∈ switchOrthant n k) ↔
      ∀ t, (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
        orthantEquilibriumV C D p β k - ubarV ∈ switchOrthant n k := by
    constructor
    · intro h t
      have hshift : ∀ s < t,
          shiftedTraj C (driftVec C D p ubarV) β (V₀ - ubarV) s ∈ switchOrthant n k := by
        intro s _
        rw [← equityTraj_sub_ubarV]
        exact h s
      have htraj := shiftedTraj_sub_orthantEquilibriumX_of_forall_mem hC
        (driftVec C D p ubarV) β (V₀ - ubarV) hshift
      rw [← equityTraj_sub_ubarV,
        ← orthantEquilibriumV_sub_ubarV_eq_orthantEquilibriumX hC] at htraj
      have hsub : V₀ - ubarV - (orthantEquilibriumV C D p β k - ubarV) =
          V₀ - orthantEquilibriumV C D p β k := sub_sub_sub_cancel_right V₀ _ ubarV
      rw [hsub] at htraj
      have heq : equityTraj C D p β ubarV V₀ t - ubarV =
          (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
            orthantEquilibriumV C D p β k - ubarV := by
        calc
          equityTraj C D p β ubarV V₀ t - ubarV =
              (equityTraj C D p β ubarV V₀ t - ubarV -
                (orthantEquilibriumV C D p β k - ubarV)) +
                (orthantEquilibriumV C D p β k - ubarV) := by abel
          _ = (C ^ t) *ᵥ (V₀ - orthantEquilibriumV C D p β k) +
                orthantEquilibriumV C D p β k - ubarV := by rw [htraj, add_sub_assoc]
      rw [← heq]
      exact h t
    · intro h t
      have hmode : ∀ s, modeTrajV C D p β k V₀ s - ubarV ∈ switchOrthant n k := by
        intro s; rw [modeTrajV_sub_ubarV hC]; exact h s
      rw [equityTraj_eq_modeTrajV_of_forall_mem_switchOrthant C D p β ubarV V₀
        (fun s _ ↦ hmode s)]
      exact hmode t
  refine ⟨hiff, fun h ↦ ?_⟩
  have hmode : ∀ t, modeTrajV C D p β k V₀ t - ubarV ∈ switchOrthant n k := by
    intro t; rw [modeTrajV_sub_ubarV hC]; exact hiff.mp h t
  have hEq : (fun t ↦ equityTraj C D p β ubarV V₀ t) = fun t ↦ modeTrajV C D p β k V₀ t :=
    funext fun t ↦ equityTraj_eq_modeTrajV_of_forall_mem_switchOrthant C D p β ubarV V₀
      (fun s _ ↦ hmode s)
  refine ⟨(theorem1_region_of_attraction_closedOrthant hC D p β ubarV k V₀).1.mpr
    (fun t ↦ switchOrthant_subset_closedOrthant n k (hmode t)), ?_⟩
  rw [hEq]
  exact tendsto_modeTrajV_atTop hC D p β k V₀

/-- For the all-healthy orthant $k = 0$, a trajectory of the full switched equity system remains in
$\mathcal{X}^0$ for all $t \in \mathbb{N}$ if and only if
$V_0 \in \mathrm{orthantRegionOfAttractionV}(C, D, p, \beta, \underline{V}, 0)$. -/
theorem theorem1_region_of_attraction_zero_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV V₀ : Fin n → ℝ) :
    (∀ t, equityTraj C D p β ubarV V₀ t - ubarV ∈ closedOrthant n 0) ↔
      V₀ ∈ orthantRegionOfAttractionV C D p β ubarV 0 := by
  simp only [← switchOrthant_zero_eq_closedOrthant_zero]
  rw [(theorem1_region_of_attraction_switchOrthant hC D p β ubarV 0 V₀).1,
    mem_orthantRegionOfAttractionV_iff]
  refine forall_congr' fun t ↦ ?_
  rw [switchOrthant_zero_eq_closedOrthant_zero, mem_closedOrthant_iff]

/-! ### Forward Invariance and Invariance of Orthants $\mathcal{X}^0$ and $\mathcal{X}^{2^n - 1}$ -/

/-- A subset $S \subseteq \mathbb{R}^n$ is forward-invariant under the shifted state dynamics
$x(t + 1) = C x(t) + r - B \phi(x(t))$ if `shiftedStep C r β x ∈ S` for every $x \in S$. -/
def IsForwardInvariantX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, shiftedStep C r β x ∈ S

@[grind =]
theorem isForwardInvariantX_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    IsForwardInvariantX C r β S ↔ ∀ x ∈ S, shiftedStep C r β x ∈ S := by rfl

theorem IsForwardInvariantX.shiftedTraj_mem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r β : Fin n → ℝ} {S : Set (Fin n → ℝ)} (hS : IsForwardInvariantX C r β S)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ S) (t : ℕ) :
    shiftedTraj C r β x₀ t ∈ S := by
  induction t with
  | zero => rwa [shiftedTraj_zero]
  | succ t ih => rw [shiftedTraj_succ]; exact hS (shiftedTraj C r β x₀ t) ih

theorem isForwardInvariantX_iff_forall_shiftedTraj_mem {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    IsForwardInvariantX C r β S ↔ ∀ x₀ ∈ S, ∀ t, shiftedTraj C r β x₀ t ∈ S := by
  refine ⟨fun hS x₀ hx₀ t ↦ hS.shiftedTraj_mem hx₀ t, fun h x hx ↦ ?_⟩
  simpa using h x hx 1

/-- A subset $S \subseteq \mathbb{R}^n$ is forward-invariant under the equity dynamics
$V(t + 1) = C V(t) + D p - B \phi(V(t) - \underline{V})$ if `equityStep C D p β ubarV V ∈ S` for
every $V \in S$. -/
def IsForwardInvariantV {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ)
    (S : Set (Fin n → ℝ)) : Prop :=
  ∀ V ∈ S, equityStep C D p β ubarV V ∈ S

@[grind =]
theorem isForwardInvariantV_iff {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ)
    (S : Set (Fin n → ℝ)) :
    IsForwardInvariantV C D p β ubarV S ↔ ∀ V ∈ S, equityStep C D p β ubarV V ∈ S := by rfl

theorem IsForwardInvariantV.equityTraj_mem {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin m) ℝ} {p : Fin m → ℝ} {β ubarV : Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (hS : IsForwardInvariantV C D p β ubarV S)
    {V₀ : Fin n → ℝ} (hV₀ : V₀ ∈ S) (t : ℕ) :
    equityTraj C D p β ubarV V₀ t ∈ S := by
  induction t with
  | zero => rwa [equityTraj_zero]
  | succ t ih => rw [equityTraj_succ]; exact hS (equityTraj C D p β ubarV V₀ t) ih

theorem isForwardInvariantV_iff_forall_equityTraj_mem {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ)
    (S : Set (Fin n → ℝ)) :
    IsForwardInvariantV C D p β ubarV S ↔
      ∀ V₀ ∈ S, ∀ t, equityTraj C D p β ubarV V₀ t ∈ S := by
  refine ⟨fun hS V₀ hV₀ t ↦ hS.equityTraj_mem hV₀ t, fun h V hV ↦ ?_⟩
  simpa using h V hV 1

/-- A subset $S \subseteq \mathbb{R}^n$ is forward-invariant under the mode-$k$ affine shifted
dynamics $x(t + 1) = C x(t) + r - B \phi^{[k]}$ if `modeStepX C r β k x ∈ S` for every
$x \in S$. -/
def IsForwardInvariantModeX {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ S, modeStepX C r β k x ∈ S

@[grind =]
theorem isForwardInvariantModeX_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β : Fin n → ℝ) (k : ℕ) (S : Set (Fin n → ℝ)) :
    IsForwardInvariantModeX C r β k S ↔ ∀ x ∈ S, modeStepX C r β k x ∈ S := by rfl

/-- For any nonnegative matrix $C$, the all-healthy orthant $\mathcal{X}^0 = \{x \mid x \ge 0\}$ is
forward-invariant under the shifted state dynamics if and only if
$(C - I_n)\underline{V} + D p \ge 0$. -/
theorem theorem2_orthant_zero_invariant_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) :
    IsForwardInvariantX C (driftVec C D p ubarV) β (closedOrthant n 0) ↔
      0 ≤ (C - 1) *ᵥ ubarV + D *ᵥ p := by
  rw [isForwardInvariantX_iff, ← driftVec_def]
  constructor
  · intro h
    have h0 : (0 : Fin n → ℝ) ∈ closedOrthant n 0 := by simp [closedOrthant_zero_eq]
    have hstep := h 0 h0
    rw [closedOrthant_zero_eq] at hstep
    have hphi0 : phi (0 : Fin n → ℝ) = 0 := (phi_eq_zero_iff 0).mpr le_rfl
    simpa [shiftedStep_def, hphi0] using hstep
  · intro hr x hx
    rw [closedOrthant_zero_eq] at hx ⊢
    have hphi : phi x = 0 := (phi_eq_zero_iff x).mpr hx
    rw [shiftedStep_def, hphi, mulVec_zero, sub_zero]
    intro i
    have hCx : 0 ≤ (C *ᵥ x) i := by simpa using mulVec_mono_of_nonneg hC hx i
    exact add_nonneg hCx (hr i)

/-- For any nonnegative matrix $C$, every shifted trajectory starting in $\mathcal{X}^0$ remains in
$\mathcal{X}^0$ for all $t \in \mathbb{N}$ if and only if
$(C - I_n)\underline{V} + D p \ge 0$. -/
theorem theorem2_orthant_zero_traj_invariant_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) :
    (∀ x₀ ∈ closedOrthant n 0, ∀ t,
      shiftedTraj C (driftVec C D p ubarV) β x₀ t ∈ closedOrthant n 0) ↔
      0 ≤ (C - 1) *ᵥ ubarV + D *ᵥ p := by
  rw [← isForwardInvariantX_iff_forall_shiftedTraj_mem,
    theorem2_orthant_zero_invariant_iff hC D p β ubarV]

/-- For any nonnegative matrix $C$, every equity trajectory starting with
$V_0 - \underline{V} \ge 0$ satisfies $V(t) - \underline{V} \ge 0$ for all $t \in \mathbb{N}$ if
and only if $(C - I_n)\underline{V} + D p \ge 0$. -/
theorem theorem2_orthant_zero_equityTraj_invariant_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) :
    (∀ V₀, V₀ - ubarV ∈ closedOrthant n 0 → ∀ t,
      equityTraj C D p β ubarV V₀ t - ubarV ∈ closedOrthant n 0) ↔
      0 ≤ (C - 1) *ᵥ ubarV + D *ᵥ p := by
  rw [← theorem2_orthant_zero_traj_invariant_iff hC D p β ubarV]
  constructor
  · intro h x₀ hx₀ t
    have hV := h (x₀ + ubarV) (by simpa using hx₀) t
    rwa [equityTraj_sub_ubarV, add_sub_cancel_right] at hV
  · intro h V₀ hV₀ t
    rw [equityTraj_sub_ubarV]
    exact h (V₀ - ubarV) hV₀ t

/-- If $C \ge 0$ and $(C - I_n)\underline{V} + D p < \beta$, then the negative switching orthant
$\mathrm{switchOrthant}(n, 2^n - 1) = \mathrm{openOrthant}(n, 2^n - 1) = \{x \mid x < 0\}$ is
forward-invariant under `shiftedStep`, and every state $x \in \mathcal{X}^{2^n - 1}$ ($x \le 0$)
maps strictly into $\mathrm{openOrthant}(n, 2^n - 1)$ under the mode-$(2^n - 1)$ update. -/
theorem theorem3_orthant_neg_invariant_of_lt_beta {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ)
    (hlt : ∀ i, (((C - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ubarV + D *ᵥ p) i) < β i) :
    IsForwardInvariantX C (driftVec C D p ubarV) β (switchOrthant n (2 ^ n - 1)) ∧
    ∀ x ≤ 0, modeStepX C (driftVec C D p ubarV) β (2 ^ n - 1) x ∈
      openOrthant n (2 ^ n - 1) := by
  have hmode : ∀ x ≤ 0, modeStepX C (driftVec C D p ubarV) β (2 ^ n - 1) x ∈
      openOrthant n (2 ^ n - 1) := by
    intro x hx
    rw [openOrthant_two_pow_sub_one_eq]
    intro i
    rw [modeStepX_apply, phiVec_two_pow_sub_one, oneVec_apply, mul_one, driftVec_def]
    have hCx : (C *ᵥ x) i ≤ 0 := by simpa using mulVec_mono_of_nonneg hC hx i
    have hri := hlt i
    linarith
  refine ⟨?_, hmode⟩
  rw [isForwardInvariantX_iff]
  intro x hx
  rw [shiftedStep_eq_modeStepX C (driftVec C D p ubarV) β hx,
    switchOrthant_two_pow_sub_one_eq_openOrthant]
  apply hmode
  rw [switchOrthant_two_pow_sub_one_eq_openOrthant, openOrthant_two_pow_sub_one_eq] at hx
  exact fun i ↦ le_of_lt (hx i)

/-- For any nonnegative matrix $C$, the mode-$(2^n - 1)$ update
$x \mapsto C x + ((C - I_n)\underline{V} + D p) - \beta$ maps every $x \le 0$ strictly into the
open negative orthant $\{x \mid x < 0\}$ if and only if
$(C - I_n)\underline{V} + D p < \beta$. -/
theorem theorem3_orthant_neg_strict_entry_iff {n m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ)
    (β ubarV : Fin n → ℝ) :
    (∀ x : Fin n → ℝ, (∀ i, x i ≤ 0) →
      ∀ i, (C *ᵥ x + ((C - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ubarV + D *ᵥ p) - β) i < 0) ↔
      ∀ i, ((C - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ubarV + D *ᵥ p) i < β i := by
  constructor
  · intro h i
    have h0 := h 0 (fun _ ↦ le_rfl) i
    simpa using h0
  · intro hlt x hx i
    have hCx : (C *ᵥ x) i ≤ 0 := by simpa using mulVec_mono_of_nonneg hC (y := 0) hx i
    have hri := hlt i
    simp only [Pi.sub_apply, Pi.add_apply] at hri ⊢
    linarith

/-- For any nonnegative matrix $C$, the negative switching orthant
$\mathrm{switchOrthant}(n, 2^n - 1) = \{x \mid x < 0\}$ is forward-invariant under `shiftedStep`
if and only if $((C - I_n)\underline{V} + D p)_i \le \beta_i$ for every $i$, with strict
inequality whenever row $i$ of $C$ vanishes identically. -/
theorem theorem3_orthant_neg_switchOrthant_invariant_iff {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV : Fin n → ℝ) :
    IsForwardInvariantX C (driftVec C D p ubarV) β (switchOrthant n (2 ^ n - 1)) ↔
      ∀ i, (((∀ j, C i j = 0) →
          (((C - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ubarV + D *ᵥ p) i) < β i) ∧
        (((C - (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ubarV + D *ᵥ p) i) ≤ β i) := by
  rw [isForwardInvariantX_iff, switchOrthant_two_pow_sub_one_eq_openOrthant,
    openOrthant_two_pow_sub_one_eq]
  constructor
  · intro h i
    refine ⟨?_, ?_⟩
    · intro hrow
      have hx : ∀ j : Fin n, (-1 : ℝ) < 0 := fun _ ↦ by norm_num
      have hstep := h (fun _ ↦ -1) hx i
      have hphi : phi (fun _ : Fin n ↦ (-1 : ℝ)) = oneVec n :=
        (phi_eq_oneVec_iff _).mpr hx
      have hCx : (C *ᵥ (fun _ : Fin n ↦ (-1 : ℝ))) i = 0 := by
        simp [mulVec, dotProduct, hrow]
      rw [shiftedStep_apply, hphi, oneVec_apply, mul_one, hCx, zero_add, driftVec_def] at hstep
      linarith
    · by_contra! hgt
      set S : ℝ := ∑ j : Fin n, C i j
      have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hC i j
      set r := driftVec C D p ubarV
      have hgt' : β i < r i := by simpa [r, driftVec_def] using hgt
      set ε : ℝ := (r i - β i) / (S + 1)
      have hε : 0 < ε := div_pos (sub_pos.mpr hgt') (by linarith)
      have hx : ∀ j : Fin n, (-ε) < 0 := fun _ ↦ neg_lt_zero.mpr hε
      have hstep := h (fun _ ↦ -ε) hx i
      have hphi : phi (fun _ : Fin n ↦ -ε) = oneVec n := (phi_eq_oneVec_iff _).mpr hx
      have hCx : (C *ᵥ (fun _ : Fin n ↦ -ε)) i = -(ε * S) := by
        simp only [mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, S]
        ring
      have hεS : ε * (S + 1) = r i - β i := by
        dsimp [ε]
        have hS1 : S + 1 ≠ 0 := by linarith
        field_simp
      rw [shiftedStep_apply, hphi, oneVec_apply, mul_one, hCx] at hstep
      change -(ε * S) + r i - β i < 0 at hstep
      linarith
  · intro h x hx
    have hphi : phi x = oneVec n := (phi_eq_oneVec_iff x).mpr hx
    intro i
    rw [shiftedStep_apply, hphi, oneVec_apply, mul_one, driftVec_def]
    by_cases hrow : ∀ j, C i j = 0
    · have hCx : (C *ᵥ x) i = 0 := by simp [mulVec, dotProduct, hrow]
      have hlt := (h i).1 hrow
      rw [hCx, zero_add]
      linarith
    · push Not at hrow
      obtain ⟨j₀, hj₀⟩ := hrow
      have hCj₀ : 0 < C i j₀ := lt_of_le_of_ne (hC i j₀) (Ne.symm hj₀)
      have hterm_le : ∀ j, 0 ≤ -(C i j * x j) := fun j ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hC i j) (le_of_lt (hx j)))
      have hsum : -(C i j₀ * x j₀) ≤ ∑ j, -(C i j * x j) :=
        Finset.single_le_sum (fun j _ ↦ hterm_le j) (Finset.mem_univ j₀)
      have hCx_neg : (C *ᵥ x) i < 0 := by
        have hlt0 : C i j₀ * x j₀ < 0 := mul_neg_of_pos_of_neg hCj₀ (hx j₀)
        have hle : (C *ᵥ x) i ≤ C i j₀ * x j₀ := by
          simp only [mulVec, dotProduct]
          rw [Finset.sum_neg_distrib] at hsum
          linarith
        exact lt_of_le_of_lt hle hlt0
      have hle := (h i).2
      linarith

/-- Boundary counterexample for Section IV Theorem 3 on the closed negative orthant
$\mathcal{X}^{2^n - 1} = \{x \mid x \le 0\}$: for $n = m = 2$,
$C = \frac{1}{2}\begin{bmatrix}0 & 1 \\ 1 & 0\end{bmatrix}$ ($\det C = -\frac{1}{4} \ne 0$),
$D = \frac{1}{4}\begin{bmatrix}1 & 1 \\ 1 & 1\end{bmatrix} > 0$, $p = \mathbb{1}_2$,
$\underline{V} = \mathbb{1}_2$, and $\beta = \mathbb{1}_2$, the condition
$(C - I_2)\underline{V} + Dp = 0 < \beta$ holds, yet $0 \in \mathcal{X}^3$
maps under `shiftedStep` to $0$ (and with $\underline{V} = 2\mathbb{1}_2$,
$(C - I_2)\underline{V} + Dp = -\frac{1}{2}\mathbb{1}_2$; with $\underline{V} =
\frac{1}{2}\mathbb{1}_2$,
$(C - I_2)\underline{V} + Dp = \frac{1}{4}\mathbb{1}_2 \in (0, \beta)$, so $0 \in \mathcal{X}^3$
maps
to $\frac{1}{4}\mathbb{1}_2 \notin \mathcal{X}^3$). -/
theorem erratum_theorem3_boundary_counterexample :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ)
      (p β ubarV : Fin 2 → ℝ),
      IsCrossHoldingMatrix C ∧ C.det ≠ 0 ∧
      (∀ i j, 0 < D i j) ∧ (∀ i, 0 < p i) ∧ (∀ i, 0 < β i) ∧
      (∀ i, (((C - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ubarV + D *ᵥ p) i) < β i) ∧
      ¬ IsForwardInvariantX C (driftVec C D p ubarV) β (closedOrthant 2 3) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 4 : ℝ), (1 / 4 : ℝ)], ![(1 / 4 : ℝ), (1 / 4 : ℝ)]]
  let p : Fin 2 → ℝ := oneVec 2
  let β : Fin 2 → ℝ := oneVec 2
  let ubarV : Fin 2 → ℝ := (1 / 2 : ℝ) • oneVec 2
  have hC : IsCrossHoldingMatrix C := by
    rw [isCrossHoldingMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [C]
    · fin_cases i <;> norm_num [C]
    · fin_cases j <;> norm_num [C, Fin.sum_univ_two]
  have hdet : C.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [C]
  have hD : ∀ i j, 0 < D i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [D]
  have hr : ∀ i, (((C - (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ubarV + D *ᵥ p) i) = 1 / 4 := by
    intro i
    rw [← driftVec_def, driftVec_apply]
    fin_cases i <;>
      simp [C, D, p, ubarV, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨C, D, p, β, ubarV, hC, hdet, hD, fun _ ↦ by simp [p], fun _ ↦ by simp [β],
    fun i ↦ by rw [hr i]; simp [β]; norm_num, ?_⟩
  rw [isForwardInvariantX_iff]
  intro hinv
  have h0_mem : (0 : Fin 2 → ℝ) ∈ closedOrthant 2 3 := by
    rw [mem_closedOrthant_iff]
    intro i
    simp
  have hstep := hinv 0 h0_mem
  rw [mem_closedOrthant_iff] at hstep
  have hstep0 := hstep 0
  have hsign : (signDiag 2 3 *ᵥ shiftedStep C (driftVec C D p ubarV) β 0) 0 = -1 / 4 := by
    have hphi0 : phi (0 : Fin 2 → ℝ) = 0 := (phi_eq_zero_iff 0).mpr le_rfl
    rw [signDiag_mulVec_apply, shiftedStep_apply, hphi0, mulVec_zero, Pi.zero_apply, zero_add,
      mul_zero, sub_zero, driftVec_def, hr 0]
    norm_num [phiVec_two_three]
  rw [hsign] at hstep0
  norm_num at hstep0

/-! ### Non-Invariance of Intermediate Orthants ($0 < k < 2^n - 1$) -/

private lemma eq_zero_of_forall_div_two_pow_mod_two_eq_zero :
    ∀ {n k : ℕ}, k < 2 ^ n → (∀ m < n, (k / 2 ^ m) % 2 = 0) → k = 0
  | 0, k, hk, _ => by omega
  | n + 1, k, hk, hmod => by
    have h0 : k % 2 = 0 := by simpa using hmod 0 (Nat.zero_lt_succ n)
    have hdiv : k / 2 = 0 := by
      apply eq_zero_of_forall_div_two_pow_mod_two_eq_zero (n := n)
      · rw [pow_succ'] at hk; omega
      · intro m hm
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hmod (m + 1) (Nat.add_lt_add_right hm 1)
    omega

private lemma eq_two_pow_sub_one_of_forall_div_two_pow_mod_two_eq_one :
    ∀ {n k : ℕ}, k < 2 ^ n → (∀ m < n, (k / 2 ^ m) % 2 = 1) → k = 2 ^ n - 1
  | 0, k, hk, _ => by omega
  | n + 1, k, hk, hmod => by
    have h0 : k % 2 = 1 := by simpa using hmod 0 (Nat.zero_lt_succ n)
    have hdiv : k / 2 = 2 ^ n - 1 := by
      apply eq_two_pow_sub_one_of_forall_div_two_pow_mod_two_eq_one (n := n)
      · rw [pow_succ'] at hk; omega
      · intro m hm
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hmod (m + 1) (Nat.add_lt_add_right hm 1)
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- For any intermediate orthant index $k < 2^n$ with $k \ne 0$ and $k \ne 2^n - 1$, there exist
indices $i, j \in \{0, \dots, n - 1\}$ such that $\phi^{[k]}_i = 1$ and $\phi^{[k]}_j = 0$. -/
theorem exists_phiVec_eq_one_and_eq_zero {n k : ℕ} (hk : k < 2 ^ n)
    (hne0 : k ≠ 0) (hneMax : k ≠ 2 ^ n - 1) :
    ∃ i j : Fin n, phiVec n k i = 1 ∧ phiVec n k j = 0 := by
  have hex1 : ∃ i : Fin n, phiVec n k i = 1 := by
    by_contra! hnot1
    apply hne0
    apply eq_zero_of_forall_div_two_pow_mod_two_eq_zero hk
    intro m hm
    let i : Fin n := ⟨n - 1 - m, by omega⟩
    have hi : phiVec n k i ≠ 1 := hnot1 i
    rw [phiVec_apply] at hi
    have hsub : n - 1 - i.val = m := by dsimp [i]; omega
    rw [hsub] at hi
    split_ifs at hi with hmod
    · exact absurd rfl hi
    · omega
  have hex0 : ∃ j : Fin n, phiVec n k j = 0 := by
    by_contra! hnot0
    apply hneMax
    apply eq_two_pow_sub_one_of_forall_div_two_pow_mod_two_eq_one hk
    intro m hm
    let j : Fin n := ⟨n - 1 - m, by omega⟩
    have hj : phiVec n k j ≠ 0 := hnot0 j
    rw [phiVec_apply] at hj
    have hsub : n - 1 - j.val = m := by dsimp [j]; omega
    rw [hsub] at hj
    split_ifs at hj with hmod
    · exact hmod
    · exact absurd rfl hj
  obtain ⟨i, hi⟩ := hex1
  obtain ⟨j, hj⟩ := hex0
  exact ⟨i, j, hi, hj⟩

/-- If $C_{ij} > 0$ for all $i \ne j$, then for every intermediate orthant index $k < 2^n$ with
$k \ne 0$ and $k \ne 2^n - 1$, there exists a state $x \in \mathrm{openOrthant}(n, k)$ whose image
under both `shiftedStep` and `modeStepX` lies outside $\mathrm{closedOrthant}(n, k)$. -/
theorem exists_mem_openOrthant_step_not_mem_closedOrthant {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, i ≠ j → 0 < C i j)
    (r β : Fin n → ℝ) {k : ℕ} (hk : k < 2 ^ n) (hne0 : k ≠ 0) (hneMax : k ≠ 2 ^ n - 1) :
    ∃ x ∈ openOrthant n k,
      shiftedStep C r β x ∉ closedOrthant n k ∧
      modeStepX C r β k x ∉ closedOrthant n k := by
  obtain ⟨i, j, hi, hj⟩ := exists_phiVec_eq_one_and_eq_zero hk hne0 hneMax
  have hij : i ≠ j := fun hEq ↦ by subst hEq; linarith
  have hCij : 0 < C i j := hC i j hij
  let base : Fin n → ℝ := fun h ↦ if phiVec n k h = 0 then 1 else -1
  let K : ℝ := (∑ h ∈ Finset.univ.erase j, C i h * base h) + r i - β i * phiVec n k i
  let M : ℝ := max 1 ((1 - K) / C i j)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_bound : (1 - K) / C i j ≤ M := le_max_right 1 _
  let x : Fin n → ℝ := fun h ↦ if h = j then M else base h
  have hx_open : x ∈ openOrthant n k := by
    rw [mem_openOrthant_iff]
    intro h
    rw [signDiag_mulVec_apply]
    dsimp [x, base]
    split_ifs with hEq h0
    · subst hEq; rw [hj]; linarith
    · rw [h0]; norm_num
    · rcases phiVec_apply_eq_zero_or_one n k h with hzero | hone
      · exact absurd hzero h0
      · rw [hone]; norm_num
  have hx_switch : x ∈ switchOrthant n k := openOrthant_subset_switchOrthant n k hx_open
  have hstep_pos : 0 < modeStepX C r β k x i := by
    rw [modeStepX_apply]
    have hsum : (C *ᵥ x) i = C i j * M + ∑ h ∈ Finset.univ.erase j, C i h * base h := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · dsimp [x]; split_ifs with hEq <;> [rfl; exact absurd rfl hEq]
      · refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hne : h ≠ j := Finset.ne_of_mem_erase hh
        dsimp [x]; split_ifs with hEq <;> [exact absurd hEq hne; rfl]
    rw [hsum]
    have hmul : 1 - K ≤ C i j * M := by
      have h1 := (div_le_iff₀' hCij).mp hM_bound
      linarith
    dsimp [K] at hmul
    linarith
  have hnot_closed : modeStepX C r β k x ∉ closedOrthant n k := by
    rw [mem_closedOrthant_iff]
    intro hle
    have hi_le := hle i
    rw [Pi.zero_apply, signDiag_mulVec_apply, hi] at hi_le
    linarith
  refine ⟨x, hx_open, ?_, hnot_closed⟩
  rw [shiftedStep_eq_modeStepX C r β hx_switch]
  exact hnot_closed

/-- If $C_{ij} > 0$ for all $i \ne j$, then no intermediate orthant $k$ with $k < 2^n$,
$k \ne 0$, and $k \ne 2^n - 1$ is forward-invariant (whether taken as `switchOrthant`,
`closedOrthant`, or `openOrthant`, under either `shiftedStep` or `modeStepX`). -/
theorem theorem4_intermediate_orthant_not_invariant {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, i ≠ j → 0 < C i j)
    (r β : Fin n → ℝ) {k : ℕ} (hk : k < 2 ^ n) (hne0 : k ≠ 0) (hneMax : k ≠ 2 ^ n - 1) :
    ¬ IsForwardInvariantX C r β (switchOrthant n k) ∧
    ¬ IsForwardInvariantX C r β (closedOrthant n k) ∧
    ¬ IsForwardInvariantX C r β (openOrthant n k) ∧
    ¬ IsForwardInvariantModeX C r β k (switchOrthant n k) ∧
    ¬ IsForwardInvariantModeX C r β k (closedOrthant n k) ∧
    ¬ IsForwardInvariantModeX C r β k (openOrthant n k) := by
  obtain ⟨x, hx_open, hshift_not, hmode_not⟩ :=
    exists_mem_openOrthant_step_not_mem_closedOrthant hC r β hk hne0 hneMax
  have hx_switch : x ∈ switchOrthant n k := openOrthant_subset_switchOrthant n k hx_open
  have hx_closed : x ∈ closedOrthant n k := switchOrthant_subset_closedOrthant n k hx_switch
  refine ⟨fun hinv ↦ hshift_not (switchOrthant_subset_closedOrthant n k (hinv x hx_switch)),
    fun hinv ↦ hshift_not (hinv x hx_closed),
    fun hinv ↦ hshift_not (switchOrthant_subset_closedOrthant n k
      (openOrthant_subset_switchOrthant n k (hinv x hx_open))),
    fun hinv ↦ hmode_not (switchOrthant_subset_closedOrthant n k (hinv x hx_switch)),
    fun hinv ↦ hmode_not (hinv x hx_closed),
    fun hinv ↦ hmode_not (switchOrthant_subset_closedOrthant n k
      (openOrthant_subset_switchOrthant n k (hinv x hx_open)))⟩

/-! ### Finite Determination of Invariant Sets in Orthants $\mathcal{X}^0$ and
$\mathcal{X}^{2^n - 1}$ -/

/-- Any power $C^t$ of a nonnegative matrix $C$ has nonnegative entries. -/
theorem pow_nonneg_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (t : ℕ) (i j : Fin n) : 0 ≤ (C ^ t) i j := by
  induction t generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hC i l) (ih l j)

/-- Multiplication by $C^t$ is monotone when $C$ has nonnegative entries. -/
theorem pow_mulVec_mono_of_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (t : ℕ) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    (C ^ t) *ᵥ x ≤ (C ^ t) *ᵥ y :=
  mulVec_mono_of_nonneg (pow_nonneg_of_nonneg hC t) hxy

/-- The finite-horizon candidate invariant set
$\mathcal{P}_\tau = \{y \in \mathbb{R}^n \mid \forall t \le \tau,\; C^t y + \overline{x} \ge 0\}$
for the positive orthant $\mathcal{X}^0$. -/
def finiteHorizonSetZero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) (τ : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ t ≤ τ, 0 ≤ (C ^ t) *ᵥ y + xBar}

theorem finiteHorizonSetZero_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) (τ : ℕ) :
    finiteHorizonSetZero C xBar τ = {y | ∀ t ≤ τ, 0 ≤ (C ^ t) *ᵥ y + xBar} := by rfl

@[simp, grind =]
theorem mem_finiteHorizonSetZero_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xBar : Fin n → ℝ} {τ : ℕ} {y : Fin n → ℝ} :
    y ∈ finiteHorizonSetZero C xBar τ ↔ ∀ t ≤ τ, 0 ≤ (C ^ t) *ᵥ y + xBar := by rfl

theorem finiteHorizonSetZero_subset_of_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    finiteHorizonSetZero C xBar τ₂ ⊆ finiteHorizonSetZero C xBar τ₁ :=
  fun _ hy t ht ↦ hy t (le_trans ht hτ)

/-- The finite-horizon candidate invariant set
$\{y \in \mathbb{R}^n \mid \forall t \le \tau,\; C^t y + \overline{x} \le 0\}$
for the negative orthant $\mathcal{X}^{2^n - 1}$. -/
def finiteHorizonSetNeg {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) (τ : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ t ≤ τ, (C ^ t) *ᵥ y + xBar ≤ 0}

theorem finiteHorizonSetNeg_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) (τ : ℕ) :
    finiteHorizonSetNeg C xBar τ = {y | ∀ t ≤ τ, (C ^ t) *ᵥ y + xBar ≤ 0} := by rfl

@[simp, grind =]
theorem mem_finiteHorizonSetNeg_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {xBar : Fin n → ℝ} {τ : ℕ} {y : Fin n → ℝ} :
    y ∈ finiteHorizonSetNeg C xBar τ ↔ ∀ t ≤ τ, (C ^ t) *ᵥ y + xBar ≤ 0 := by rfl

theorem finiteHorizonSetNeg_subset_of_le {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (xBar : Fin n → ℝ) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    finiteHorizonSetNeg C xBar τ₂ ⊆ finiteHorizonSetNeg C xBar τ₁ :=
  fun _ hy t ht ↦ hy t (le_trans ht hτ)

/-- If $C \ge 0$, $\tau \ge 1$, and $C^\tau(-\overline{x}) + \overline{x} \ge 0$ (where
$\overline{x} = \overline{V}^{[0]} - \underline{V}$), then the finite-horizon set
$\mathcal{P}_\tau$ satisfies $\mathcal{P}_{\tau + 1} = \mathcal{P}_\tau$ and coincides with the
infinite-horizon invariant set
$\{y \mid \forall t \in \mathbb{N},\; C^t y + \overline{x} \ge 0\}$. -/
theorem theorem5_finite_determination_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (xBar : Fin n → ℝ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcond : 0 ≤ (C ^ τ) *ᵥ (-xBar) + xBar) :
    finiteHorizonSetZero C xBar (τ + 1) = finiteHorizonSetZero C xBar τ ∧
    finiteHorizonSetZero C xBar τ = {y | ∀ t : ℕ, 0 ≤ (C ^ t) *ᵥ y + xBar} := by
  have hstep : ∀ y ∈ finiteHorizonSetZero C xBar τ, C *ᵥ y ∈ finiteHorizonSetZero C xBar τ := by
    intro y hy s hs
    rcases lt_or_eq_of_le hs with hlt | hEq
    · have hs1 : s + 1 ≤ τ := hlt
      have h := hy (s + 1) hs1
      rwa [pow_succ, ← mulVec_mulVec] at h
    · subst s
      have h1 := hy 1 hτ
      rw [pow_one] at h1
      have hle : -xBar ≤ C *ᵥ y := fun i ↦ by
        have hi := h1 i
        simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
        linarith
      have hmono := pow_mulVec_mono_of_nonneg hC τ hle
      intro i
      have hci := hcond i
      have hmi := hmono i
      simp only [Pi.zero_apply, Pi.add_apply] at hci hmi ⊢
      linarith
  have hpow : ∀ t, ∀ y ∈ finiteHorizonSetZero C xBar τ,
      (C ^ t) *ᵥ y ∈ finiteHorizonSetZero C xBar τ := by
    intro t
    induction t with
    | zero => intro y hy; simpa using hy
    | succ t ih =>
      intro y hy
      rw [pow_succ, ← mulVec_mulVec]
      exact ih (C *ᵥ y) (hstep y hy)
  have hinf : finiteHorizonSetZero C xBar τ = {y | ∀ t : ℕ, 0 ≤ (C ^ t) *ᵥ y + xBar} := by
    ext y
    rw [mem_finiteHorizonSetZero_iff, Set.mem_ofPred_eq]
    refine ⟨fun hy t ↦ ?_, fun hy t _ ↦ hy t⟩
    have h0 := hpow t y hy 0 (Nat.zero_le τ)
    simpa using h0
  refine ⟨?_, hinf⟩
  ext y
  rw [hinf, mem_finiteHorizonSetZero_iff, Set.mem_ofPred_eq]
  exact ⟨fun hy t ↦ by
    have h0 := hpow t y (fun s hs ↦ hy s (Nat.le_succ_of_le hs)) 0 (Nat.zero_le τ)
    simpa using h0, fun hy t _ ↦ hy t⟩

/-- If $C \ge 0$, $\tau \ge 1$, and $C^\tau(-\overline{x}) + \overline{x} \le 0$ (where
$\overline{x} = \overline{V}^{[2^n - 1]} - \underline{V}$), then the finite-horizon set for the
negative orthant stabilizes at horizon $\tau$ and coincides with the infinite-horizon set
$\{y \mid \forall t \in \mathbb{N},\; C^t y + \overline{x} \le 0\}$. -/
theorem theorem5_finite_determination_neg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (xBar : Fin n → ℝ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcond : (C ^ τ) *ᵥ (-xBar) + xBar ≤ 0) :
    finiteHorizonSetNeg C xBar (τ + 1) = finiteHorizonSetNeg C xBar τ ∧
    finiteHorizonSetNeg C xBar τ = {y | ∀ t : ℕ, (C ^ t) *ᵥ y + xBar ≤ 0} := by
  have hcond_zero : 0 ≤ (C ^ τ) *ᵥ (-(-xBar)) + -xBar := fun i ↦ by
    have hi := hcond i
    have hmul : ((C ^ τ) *ᵥ (-(-xBar))) i = -((C ^ τ) *ᵥ (-xBar)) i := by
      rw [neg_neg, mulVec_neg, Pi.neg_apply, neg_neg]
    rw [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, hmul]
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    linarith
  have hzero := theorem5_finite_determination_zero hC (-xBar) hτ hcond_zero
  have hmem_iff : ∀ (σ : ℕ) (y : Fin n → ℝ),
      y ∈ finiteHorizonSetNeg C xBar σ ↔ -y ∈ finiteHorizonSetZero C (-xBar) σ := by
    intro σ y
    rw [mem_finiteHorizonSetNeg_iff, mem_finiteHorizonSetZero_iff]
    refine forall₂_congr fun t _ ↦ ?_
    rw [mulVec_neg]
    constructor <;> intro h i <;>
      { have hi := h i
        simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
        linarith }
  refine ⟨?_, ?_⟩
  · ext y
    rw [hmem_iff (τ + 1) y, hmem_iff τ y, hzero.1]
  · ext y
    rw [hmem_iff τ y, hzero.2, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    refine forall_congr' fun t ↦ ?_
    rw [mulVec_neg]
    constructor <;> intro h i <;>
      { have hi := h i
        simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
        linarith }

/-- For a cross-holding matrix $C$ and any strictly positive shifted equilibrium
$\overline{x} > 0$, there exists a finite horizon $\tau \ge 1$ such that
$C^\tau(-\overline{x}) + \overline{x} \ge 0$. -/
theorem exists_horizon_finite_determination_zero {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {xBar : Fin n → ℝ} (hxBar : ∀ i, 0 < xBar i) :
    ∃ τ ≥ 1, 0 ≤ (C ^ τ) *ᵥ (-xBar) + xBar := by
  have hlim : Filter.Tendsto (fun τ : ℕ ↦ (C ^ τ) *ᵥ (-xBar) + xBar)
      Filter.atTop (nhds xBar) := by
    simpa using (tendsto_pow_mulVec_atTop_nhds_zero hC (-xBar)).add_const xBar
  rw [tendsto_pi_nhds] at hlim
  have hev : ∀ᶠ τ : ℕ in Filter.atTop, ∀ i : Fin n, 0 ≤ ((C ^ τ) *ᵥ (-xBar) + xBar) i := by
    rw [Filter.eventually_all]
    exact fun i ↦ (hlim i).eventually (eventually_ge_nhds (hxBar i))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨max N 1, le_max_right N 1, fun i ↦ hN (max N 1) (le_max_left N 1) i⟩

/-- For a cross-holding matrix $C$ and any strictly negative shifted equilibrium
$\overline{x} < 0$, there exists a finite horizon $\tau \ge 1$ such that
$C^\tau(-\overline{x}) + \overline{x} \le 0$. -/
theorem exists_horizon_finite_determination_neg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) {xBar : Fin n → ℝ} (hxBar : ∀ i, xBar i < 0) :
    ∃ τ ≥ 1, (C ^ τ) *ᵥ (-xBar) + xBar ≤ 0 := by
  have hlim : Filter.Tendsto (fun τ : ℕ ↦ (C ^ τ) *ᵥ (-xBar) + xBar)
      Filter.atTop (nhds xBar) := by
    simpa using (tendsto_pow_mulVec_atTop_nhds_zero hC (-xBar)).add_const xBar
  rw [tendsto_pi_nhds] at hlim
  have hev : ∀ᶠ τ : ℕ in Filter.atTop, ∀ i : Fin n, ((C ^ τ) *ᵥ (-xBar) + xBar) i ≤ 0 := by
    rw [Filter.eventually_all]
    exact fun i ↦ (hlim i).eventually (eventually_le_nhds (hxBar i))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨max N 1, le_max_right N 1, fun i ↦ hN (max N 1) (le_max_left N 1) i⟩


/-- Under the finite-determination condition $C^\tau(-\overline{x}) + \overline{x} \ge 0$ with
$\overline{x} = \overline{V}^{[0]} - \underline{V}$ and $\tau \ge 1$, an initial equity state
$V_0$ belongs to `orthantRegionOfAttractionV C D p β ubarV 0` if and only if
$V_0 - \overline{V}^{[0]}$ belongs to the finite-horizon set
`finiteHorizonSetZero C (orthantEquilibriumV C D p β 0 - ubarV) τ`. -/
theorem mem_orthantRegionOfAttractionV_zero_iff_sub_mem_finiteHorizonSetZero {n m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (D : Matrix (Fin n) (Fin m) ℝ) (p : Fin m → ℝ) (β ubarV V₀ : Fin n → ℝ)
    {τ : ℕ} (hτ : 1 ≤ τ)
    (hcond : 0 ≤ (C ^ τ) *ᵥ (-(orthantEquilibriumV C D p β 0 - ubarV)) +
      (orthantEquilibriumV C D p β 0 - ubarV)) :
    V₀ ∈ orthantRegionOfAttractionV C D p β ubarV 0 ↔
      V₀ - orthantEquilibriumV C D p β 0 ∈
        finiteHorizonSetZero C (orthantEquilibriumV C D p β 0 - ubarV) τ := by
  have hfin := (theorem5_finite_determination_zero hC
    (orthantEquilibriumV C D p β 0 - ubarV) hτ hcond).2
  rw [hfin, mem_orthantRegionOfAttractionV_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun t ↦ ?_
  rw [signDiag_zero, one_mulVec, add_sub_assoc]

attribute [nolint defsWithUnderscore]
  modeStepV modeTrajV modeStepX modeTrajX orthantRegionOfAttractionV orthantRegionOfAttractionX
  IsForwardInvariantX IsForwardInvariantV IsForwardInvariantModeX finiteHorizonSetZero
  finiteHorizonSetNeg

end Papers.arxiv_2501_12156
