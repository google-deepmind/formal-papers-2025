module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangyang Cao, Qian Huang, Julian
   Koellermeier, Alexander Kurganov, Yongle Liu, "Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Shallow Water Linearized Moment Equations",
   arXiv:2505.23144, https://arxiv.org/abs/2505.23144. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_23144.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# Well-Balanced Reconstruction, Friction Quadratures, and Depth Recovery

This module formalizes Section 3.1, the $\widehat{h}_{k+1/2}^\pm$ depth-recovery equation of
Section 3.3, and Appendix A of Cao, Huang, Koellermeier, Kurganov, and Liu (`arXiv:2505.23144`)
directly on canonical `ℝ`, `ℤ`, `ℕ`, and `Fin (N + 2) → ℝ` carriers, reusing the generalized
$\theta$-minmod MUSCL machinery from `PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind`
and the HSWLME model from `Papers.arxiv_2505_23144.Model`.

## Main declarations

- `Papers.arxiv_2505_23144.desingDiv`: desingularized division
  $\frac{2 A B}{A^2 + \max(|A|, \varepsilon)^2}$ with exactness for $|A| \ge \varepsilon > 0$
  and uniform upper bound $|B| / \varepsilon$.
- `Papers.arxiv_2505_23144.ifaceMinus`, `ifacePlus`, `piIfaceMinus`, `piIfacePlus`:
  generalized $\theta$-minmod interface reconstructions $\varphi_{k+1/2}^\pm$ (scalar and on
  `Fin m → ℝ`) with constant preservation, affine exactness for $1 \le \theta$, invariant bounds,
  and nonnegativity preservation for $0 \le \theta \le 2$.
- `Papers.arxiv_2505_23144.cellVelDesing`, `cellAlphaDesing`, `cellFriction`,
  `cellFrictionPot0`, `cellFrictionPotMoment`, `ifaceFrictionPot0`, `ifaceFrictionPotMoment`,
  `cellEqVars`: desingularized primitive recovery, recursive trapezoidal cell-center friction
  potentials $\mathcal{P}_k, (\mathcal{P}_i)_k$, recursive midpoint interface friction potentials
  $\mathcal{P}_{k+1/2}, (\mathcal{P}_i)_{k+1/2}$, vanishing theorems at lake-at-rest states, and
  cell-center equilibrium variables $(q_k, E_k, (E_1)_k, \dots, (E_N)_k)$.
- `Papers.arxiv_2505_23144.depthEnergyFn`, `depthEnergyDeriv`, `depthEnergyDeriv2`,
  `IsDepthRoot`, `alphaRecon`, `piAlphaRecon`: nonlinear depth-recovery function, derivatives,
  unique critical depth $h_{\mathrm{crit}} > 0$ for $g > 0, q \neq 0$, supercritical strict
  antitonicity on $(0, h_{\mathrm{crit}}]$, subcritical strict monotonicity on
  $[h_{\mathrm{crit}}, \infty)$, branch existence and uniqueness, zero-velocity closed form, and
  steady-state same-branch consistency.

## Source correspondence

- Appendix A (`\label{appxA}`, `arXiv:2505.23144`, lines 797–821): `ifaceMinus`, `ifacePlus`,
  `piIfaceMinus`, `piIfacePlus`, `genMinmodSlope_eq_paper`, `ifaceMinus_eq_genMinmodInterp`,
  `ifacePlus_eq_genMinmodInterp`, `ifaceMinus_affine`, `ifacePlus_affine`.
- Section 3.1 (`arXiv:2505.23144`, lines 347–445):
  - Cell equilibrium variables (lines 354–358): `cellVelDesing`, `cellAlphaDesing`, `cellEqVars`.
  - Eq. `(3.4)`–`(3.6)`: `cellFriction`, `cellFrictionPot0`, `cellFrictionPotMoment`,
    `cellFrictionPot0_zero_vel`, `cellFrictionPotMoment_zero_vel`.
  - Eq. `(3.7)` & `(3.8f)` (lines 414–424): `depthEnergyFn`, `IsDepthRoot`, `alphaRecon`,
    `piAlphaRecon`, and branch analysis theorems.
  - Eq. `(3.8)` (lines 426–438): `ifaceFrictionPot0`, `ifaceFrictionPotMoment`,
    `ifaceFrictionPot0_zero_vel`, `ifaceFrictionPotMoment_zero_vel`.
  - Remark 3.1 (lines 439–444): `desingDiv` and its exactness/boundedness lemmas.
- Section 3.3 (lines 554–568): `depthEnergyFn` and `IsDepthRoot` with shared interface elevation
  $Z_{k+1/2} = (Z_{k+1/2}^+ + Z_{k+1/2}^-) / 2$, `alphaRecon`, `isDepthRoot_eq_of_same_branch`,
  and `piAlphaRecon_eq_of_steady_branch`.

## Formalization Notes

- Notation clarifications (without mathematical falsity): in the display following Eq. `(3.6)`
  (lines 403–404), the boundary friction terms printed as $({\cal P}_0)_{1/2}$ and
  $({\cal P}_i)_{1/2}$ refer to $(P_0)_{1/2}$ and $(P_i)_{1/2}$ from Eq. `(3.5)` and `(3.6)`;
  in Eq. `(3.8)` (line 433), the integral limits $x_{k-1}$ to $x_k$ in the $({\cal P}_i)_{k+1/2}$
  line correspond to $x_{k-1/2}$ to $x_{k+1/2}$ as in ${\cal P}_{k+1/2}$ and the midpoint rule.
-/

@[expose] public section

open Filter Set Topology NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2505_23144

/-! ### 1. Desingularized Division -/

section Desingularization

/-- Desingularized quotient $\frac{2 A B}{A^2 + \max(|A|, \varepsilon)^2}$ guarding small
depths and discharges while matching $B / A$ whenever $|A| \ge \varepsilon > 0$. -/
noncomputable def desingDiv (ε A B : ℝ) : ℝ :=
  (2 * A * B) / (A ^ 2 + (max |A| ε) ^ 2)

theorem desingDiv_def (ε A B : ℝ) :
    desingDiv ε A B = (2 * A * B) / (A ^ 2 + (max |A| ε) ^ 2) := rfl

@[simp, grind =] theorem desingDiv_zero_left (ε B : ℝ) : desingDiv ε 0 B = 0 := by
  simp [desingDiv]

@[simp, grind =] theorem desingDiv_zero_right (ε A : ℝ) : desingDiv ε A 0 = 0 := by
  simp [desingDiv]

/-- Sign antisymmetry in the denominator argument `A`. -/
theorem desingDiv_neg_left (ε A B : ℝ) : desingDiv ε (-A) B = -desingDiv ε A B := by
  rw [desingDiv_def, desingDiv_def, abs_neg, neg_sq]
  ring

/-- Sign antisymmetry in the numerator argument `B`. -/
theorem desingDiv_neg_right (ε A B : ℝ) : desingDiv ε A (-B) = -desingDiv ε A B := by
  rw [desingDiv_def, desingDiv_def]
  ring

/-- Right-linearity in the numerator argument `B`. -/
theorem desingDiv_mul_right (ε A c B : ℝ) : desingDiv ε A (c * B) = c * desingDiv ε A B := by
  rw [desingDiv_def, desingDiv_def]
  ring

/-- Compatibility with right division by a scalar `c`. -/
theorem desingDiv_div_right (ε A B c : ℝ) : desingDiv ε A (B / c) = desingDiv ε A B / c := by
  rw [desingDiv_def, desingDiv_def]
  ring

/-- Factorization through the unit-numerator desingularized reciprocal. -/
theorem desingDiv_eq_mul_one (ε A B : ℝ) : desingDiv ε A B = B * desingDiv ε A 1 := by
  simpa using desingDiv_mul_right ε A B 1

/-- Strict positivity of the desingularized denominator for any `0 < ε`. -/
theorem desingDiv_denom_pos {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    0 < A ^ 2 + (max |A| ε) ^ 2 := by
  have hmax : 0 < max |A| ε := lt_of_lt_of_le hε (le_max_right |A| ε)
  positivity

/-- Exact agreement with ordinary division `B / A` whenever `0 < ε` and `ε ≤ |A|`. -/
theorem desingDiv_eq_div {ε A : ℝ} (hε : 0 < ε) (hA : ε ≤ |A|) (B : ℝ) :
    desingDiv ε A B = B / A := by
  have hAne : A ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε hA)
  have hmax : max |A| ε = |A| := max_eq_left hA
  rw [desingDiv_def, hmax, sq_abs]
  field_simp [hAne]
  ring

/-- Unit-numerator exactness when `0 < ε` and `ε ≤ |A|`. -/
theorem desingDiv_self_one {ε A : ℝ} (hε : 0 < ε) (hA : ε ≤ |A|) :
    desingDiv ε A A = 1 := by
  rw [desingDiv_eq_div hε hA, div_self (abs_pos.mp (lt_of_lt_of_le hε hA))]

/-- Uniform upper bound $|desingDiv\;\varepsilon\;A\;B| \le |B| / \varepsilon$ for `0 < ε`. -/
theorem abs_desingDiv_le {ε : ℝ} (hε : 0 < ε) (A B : ℝ) :
    |desingDiv ε A B| ≤ |B| / ε := by
  let D : ℝ := A ^ 2 + (max |A| ε) ^ 2
  have hD : 0 < D := desingDiv_denom_pos hε A
  have hmax : ε ≤ max |A| ε := le_max_right |A| ε
  have hAMGM : 2 * |A| * ε ≤ D := by
    have h1 : 2 * |A| * ε ≤ 2 * |A| * max |A| ε := by
      gcongr
    have h2 : 2 * |A| * max |A| ε ≤ |A| ^ 2 + (max |A| ε) ^ 2 := by
      nlinarith [sq_nonneg (|A| - max |A| ε)]
    simpa [D, sq_abs] using h1.trans h2
  rw [desingDiv_def, abs_div, abs_of_pos hD, div_le_div_iff₀ hD hε]
  calc |2 * A * B| * ε
      = (2 * |A| * ε) * |B| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    _ ≤ D * |B| := mul_le_mul_of_nonneg_right hAMGM (abs_nonneg B)
    _ = |B| * D := mul_comm D |B|

end Desingularization

/-! ### 2. Generalized Minmod Interface Reconstruction -/

section InterfaceReconstruction

/-- Equivalence of `genMinmodSlope` with the argument ordering
$\mathrm{minmod}(\theta (\varphi_{k+1} - \varphi_k) / \Delta x,\,
(\varphi_{k+1} - \varphi_{k-1}) / (2 \Delta x),\,
\theta (\varphi_k - \varphi_{k-1}) / \Delta x)$. -/
theorem genMinmodSlope_eq_paper (θ dx uL uC uR : ℝ) :
    genMinmodSlope θ dx uL uC uR =
      minmod3 (θ * ((uR - uC) / dx)) ((uR - uL) / (2 * dx)) (θ * ((uC - uL) / dx)) := by
  rw [genMinmodSlope_def, minmod3_comm_left, minmod3_comm_right, minmod3_comm_left]

/-- Left-sided generalized $\theta$-minmod interface reconstruction $\varphi_{k+1/2}^-$ at
interface $x_{k+1/2}$ from cell values `φ (k - 1)`, `φ k`, `φ (k + 1)`. -/
noncomputable def ifaceMinus (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  genMusclRightMinus θ (φ (k - 1)) (φ k) (φ (k + 1))

/-- Right-sided generalized $\theta$-minmod interface reconstruction $\varphi_{k+1/2}^+$ at
interface $x_{k+1/2}$ from cell values `φ k`, `φ (k + 1)`, `φ (k + 2)`. -/
noncomputable def ifacePlus (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  genMusclLeftPlus θ (φ k) (φ (k + 1)) (φ (k + 2))

/-- Componentwise left-sided generalized $\theta$-minmod interface reconstruction on
`ℤ → Fin m → ℝ`. -/
noncomputable def piIfaceMinus {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ) : Fin m → ℝ :=
  piGenMusclRightMinus θ (Φ (k - 1)) (Φ k) (Φ (k + 1))

/-- Componentwise right-sided generalized $\theta$-minmod interface reconstruction on
`ℤ → Fin m → ℝ`. -/
noncomputable def piIfacePlus {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ) : Fin m → ℝ :=
  piGenMusclLeftPlus θ (Φ k) (Φ (k + 1)) (Φ (k + 2))

theorem ifaceMinus_def (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) :
    ifaceMinus θ φ k = genMusclRightMinus θ (φ (k - 1)) (φ k) (φ (k + 1)) := rfl

theorem ifacePlus_def (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) :
    ifacePlus θ φ k = genMusclLeftPlus θ (φ k) (φ (k + 1)) (φ (k + 2)) := rfl

theorem piIfaceMinus_def {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ) :
    piIfaceMinus θ Φ k = piGenMusclRightMinus θ (Φ (k - 1)) (Φ k) (Φ (k + 1)) := rfl

theorem piIfacePlus_def {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ) :
    piIfacePlus θ Φ k = piGenMusclLeftPlus θ (Φ k) (Φ (k + 1)) (Φ (k + 2)) := rfl

@[simp, grind =] theorem piIfaceMinus_apply {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ)
    (i : Fin m) : piIfaceMinus θ Φ k i = ifaceMinus θ (fun j ↦ Φ j i) k := rfl

@[simp, grind =] theorem piIfacePlus_apply {m : ℕ} (θ : ℝ) (Φ : ℤ → Fin m → ℝ) (k : ℤ)
    (i : Fin m) : piIfacePlus θ Φ k i = ifacePlus θ (fun j ↦ Φ j i) k := rfl

/-- Evaluating the cell-$k$ piecewise-linear generalized minmod interpolant at its right edge
$x_{k+1/2}$ gives `ifaceMinus θ φ k` for `0 < dx`. -/
theorem ifaceMinus_eq_genMinmodInterp {dx : ℝ} (hdx : 0 < dx) (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) :
    ifaceMinus θ φ k =
      genMinmodInterp θ dx (φ (k - 1)) (φ k) (φ (k + 1)) (cellCenter dx k) (cellRightEdge dx k) :=
  (genMinmodInterp_cellRightEdge hdx θ (φ (k - 1)) (φ k) (φ (k + 1)) k).symm

/-- Evaluating the cell-$(k+1)$ piecewise-linear generalized minmod interpolant at its left edge
$x_{k+1/2}$ gives `ifacePlus θ φ k` for `0 < dx`. -/
theorem ifacePlus_eq_genMinmodInterp {dx : ℝ} (hdx : 0 < dx) (θ : ℝ) (φ : ℤ → ℝ) (k : ℤ) :
    ifacePlus θ φ k =
      genMinmodInterp θ dx (φ k) (φ (k + 1)) (φ (k + 2))
        (cellCenter dx (k + 1)) (cellLeftEdge dx (k + 1)) :=
  (genMinmodInterp_cellLeftEdge hdx θ (φ k) (φ (k + 1)) (φ (k + 2)) (k + 1)).symm

@[simp] theorem ifaceMinus_const (θ c : ℝ) (k : ℤ) :
    ifaceMinus θ (fun _ ↦ c) k = c := by
  rw [ifaceMinus_def, genMusclRightMinus_const]

@[simp] theorem ifacePlus_const (θ c : ℝ) (k : ℤ) :
    ifacePlus θ (fun _ ↦ c) k = c := by
  rw [ifacePlus_def, genMusclLeftPlus_const]

@[simp] theorem piIfaceMinus_const {m : ℕ} (θ : ℝ) (c : Fin m → ℝ) (k : ℤ) :
    piIfaceMinus θ (fun _ ↦ c) k = c := by
  ext i; simp

@[simp] theorem piIfacePlus_const {m : ℕ} (θ : ℝ) (c : Fin m → ℝ) (k : ℤ) :
    piIfacePlus θ (fun _ ↦ c) k = c := by
  ext i; simp

/-- Local constancy on the three-point stencil `{k - 1, k, k + 1}` preserves `c` under
`ifaceMinus`. -/
theorem ifaceMinus_eq_of_local_const {θ c : ℝ} {φ : ℤ → ℝ} {k : ℤ}
    (hL : φ (k - 1) = c) (hC : φ k = c) (hR : φ (k + 1) = c) :
    ifaceMinus θ φ k = c := by
  rw [ifaceMinus_def, hL, hC, hR, genMusclRightMinus_const]

/-- Local constancy on the three-point stencil `{k, k + 1, k + 2}` preserves `c` under
`ifacePlus`. -/
theorem ifacePlus_eq_of_local_const {θ c : ℝ} {φ : ℤ → ℝ} {k : ℤ}
    (hL : φ k = c) (hC : φ (k + 1) = c) (hR : φ (k + 2) = c) :
    ifacePlus θ φ k = c := by
  rw [ifacePlus_def, hL, hC, hR, genMusclLeftPlus_const]

/-- Affine exactness of `ifaceMinus` for `1 ≤ θ`: sampling `x ↦ a + s * x` at cell centers
`cellCenter dx j` reproduces the exact interface value `a + s * cellRightEdge dx k`. -/
theorem ifaceMinus_affine {θ : ℝ} (hθ : 1 ≤ θ) (dx a s : ℝ) (k : ℤ) :
    ifaceMinus θ (fun j ↦ a + s * cellCenter dx j) k = a + s * cellRightEdge dx k := by
  let aC : ℝ := a + s * cellCenter dx k
  have hL : a + s * cellCenter dx (k - 1) = aC - s * dx := by
    simp only [aC, cellCenter_def, Int.cast_sub, Int.cast_one]
    ring
  have hR : a + s * cellCenter dx (k + 1) = aC + s * dx := by
    simp only [aC, cellCenter_def, Int.cast_add, Int.cast_one]
    ring
  rw [ifaceMinus_def, hL, hR, genMusclRightMinus_affine hθ aC (s * dx)]
  simp only [aC, cellCenter_def, cellRightEdge_def]
  ring

/-- Affine exactness of `ifacePlus` for `1 ≤ θ`: sampling `x ↦ a + s * x` at cell centers
`cellCenter dx j` reproduces the exact interface value `a + s * cellRightEdge dx k`. -/
theorem ifacePlus_affine {θ : ℝ} (hθ : 1 ≤ θ) (dx a s : ℝ) (k : ℤ) :
    ifacePlus θ (fun j ↦ a + s * cellCenter dx j) k = a + s * cellRightEdge dx k := by
  let aR : ℝ := a + s * cellCenter dx (k + 1)
  have hL : a + s * cellCenter dx k = aR - s * dx := by
    simp only [aR, cellCenter_def, Int.cast_add, Int.cast_one]
    ring
  have hRR : a + s * cellCenter dx (k + 2) = aR + s * dx := by
    simp only [aR, cellCenter_def, Int.cast_add, Int.cast_one]
    norm_num
    ring
  rw [ifacePlus_def, hL, hRR, genMusclLeftPlus_affine hθ aR (s * dx)]
  simp only [aR, cellCenter_def, cellRightEdge_def, Int.cast_add, Int.cast_one]
  ring

/-- Vector affine exactness of `piIfaceMinus` for `1 ≤ θ`. -/
theorem piIfaceMinus_affine {m : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (dx : ℝ) (a s : Fin m → ℝ) (k : ℤ) :
    piIfaceMinus θ (fun j ↦ a + cellCenter dx j • s) k = a + cellRightEdge dx k • s := by
  ext i
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    ifaceMinus_affine hθ dx (a i) (s i) k

/-- Vector affine exactness of `piIfacePlus` for `1 ≤ θ`. -/
theorem piIfacePlus_affine {m : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (dx : ℝ) (a s : Fin m → ℝ) (k : ℤ) :
    piIfacePlus θ (fun j ↦ a + cellCenter dx j • s) k = a + cellRightEdge dx k • s := by
  ext i
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    ifacePlus_affine hθ dx (a i) (s i) k

/-- Invariant-interval bound for `ifaceMinus` when `0 ≤ θ ≤ 2`. -/
theorem ifaceMinus_mem_Icc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (φ : ℤ → ℝ) (k : ℤ) :
    ifaceMinus θ φ k ∈ Set.Icc (min (φ k) (φ (k + 1))) (max (φ k) (φ (k + 1))) :=
  genMusclRightMinus_mem_Icc hθ0 hθ2 (φ (k - 1)) (φ k) (φ (k + 1))

/-- Invariant-interval bound for `ifacePlus` when `0 ≤ θ ≤ 2`. -/
theorem ifacePlus_mem_Icc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (φ : ℤ → ℝ) (k : ℤ) :
    ifacePlus θ φ k ∈ Set.Icc (min (φ k) (φ (k + 1))) (max (φ k) (φ (k + 1))) :=
  genMusclLeftPlus_mem_Icc hθ0 hθ2 (φ k) (φ (k + 1)) (φ (k + 2))

/-- Nonnegativity preservation for `ifaceMinus` when `0 ≤ θ ≤ 2`. -/
theorem ifaceMinus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {φ : ℤ → ℝ} {k : ℤ}
    (hk : 0 ≤ φ k) (hk1 : 0 ≤ φ (k + 1)) : 0 ≤ ifaceMinus θ φ k :=
  genMusclRightMinus_nonneg hθ0 hθ2 (φ (k - 1)) hk hk1

/-- Nonnegativity preservation for `ifacePlus` when `0 ≤ θ ≤ 2`. -/
theorem ifacePlus_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) {φ : ℤ → ℝ} {k : ℤ}
    (hk : 0 ≤ φ k) (hk1 : 0 ≤ φ (k + 1)) : 0 ≤ ifacePlus θ φ k :=
  genMusclLeftPlus_nonneg hθ0 hθ2 hk hk1 (φ (k + 2))

end InterfaceReconstruction

/-! ### 3. Discrete Friction Quadratures and Equilibrium Variables -/

section FrictionQuadratures

/-- Desingularized cell-center velocity $u_k = \bar q_k / \bar h_k$ recovered from conserved cell
state `U`. -/
noncomputable def cellVelDesing {N : ℕ} (ε : ℝ) (U : Fin (N + 2) → ℝ) : ℝ :=
  desingDiv ε (U 0) (U 1)

/-- Desingularized cell-center moment coefficient $(\alpha_i)_k = (\overline{h \alpha_i})_k /
\bar h_k$ recovered from conserved cell state `U`. -/
noncomputable def cellAlphaDesing {N : ℕ} (ε : ℝ) (U : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  desingDiv ε (U 0) (U i.succ.succ)

/-- Viscous slip friction vector evaluated on conserved cell state `U` via desingularized
primitive recovery `cellVelDesing` and `cellAlphaDesing`. -/
noncomputable def cellFriction {N : ℕ} (ν lam ε : ℝ) (U : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  frictionSourcePrim ν lam (U 0) (cellVelDesing ε U) (cellAlphaDesing ε U)

theorem cellVelDesing_def {N : ℕ} (ε : ℝ) (U : Fin (N + 2) → ℝ) :
    cellVelDesing ε U = desingDiv ε (U 0) (U 1) := rfl

theorem cellAlphaDesing_def {N : ℕ} (ε : ℝ) (U : Fin (N + 2) → ℝ) (i : Fin N) :
    cellAlphaDesing ε U i = desingDiv ε (U 0) (U i.succ.succ) := rfl

theorem cellFriction_def {N : ℕ} (ν lam ε : ℝ) (U : Fin (N + 2) → ℝ) :
    cellFriction ν lam ε U =
      frictionSourcePrim ν lam (U 0) (cellVelDesing ε U) (cellAlphaDesing ε U) := rfl

/-- When `0 < ε` and `ε ≤ |U 0|`, `cellVelDesing` agrees with `velocityOfConserved`. -/
theorem cellVelDesing_eq_velocityOfConserved {N : ℕ} {ε : ℝ} {U : Fin (N + 2) → ℝ}
    (hε : 0 < ε) (hU0 : ε ≤ |U 0|) : cellVelDesing ε U = velocityOfConserved U := by
  rw [cellVelDesing_def, velocityOfConserved_def, desingDiv_eq_div hε hU0]

/-- When `0 < ε` and `ε ≤ |U 0|`, `cellAlphaDesing` agrees with `momentCoeffOfConserved`. -/
theorem cellAlphaDesing_eq_momentCoeffOfConserved {N : ℕ} {ε : ℝ} {U : Fin (N + 2) → ℝ}
    (hε : 0 < ε) (hU0 : ε ≤ |U 0|) (i : Fin N) :
    cellAlphaDesing ε U i = momentCoeffOfConserved U i := by
  rw [cellAlphaDesing_def, momentCoeffOfConserved_def, desingDiv_eq_div hε hU0]

/-- When `0 < ε` and `ε ≤ |U 0|`, `cellFriction` coincides with `frictionSource`. -/
theorem cellFriction_eq_frictionSource {N : ℕ} (ν lam : ℝ) {ε : ℝ} {U : Fin (N + 2) → ℝ}
    (hε : 0 < ε) (hU0 : ε ≤ |U 0|) : cellFriction ν lam ε U = frictionSource ν lam U := by
  rw [cellFriction_def, frictionSource_def, cellVelDesing_eq_velocityOfConserved hε hU0]
  have hα : cellAlphaDesing ε U = momentCoeffOfConserved U :=
    funext (cellAlphaDesing_eq_momentCoeffOfConserved hε hU0)
  rw [hα]

/-- On `conservedOfPrim h u α` with `0 < ε` and `ε ≤ |h|`, `cellVelDesing` recovers `u`. -/
theorem cellVelDesing_conservedOfPrim {N : ℕ} {ε h : ℝ} (hε : 0 < ε) (hh : ε ≤ |h|) (u : ℝ)
    (α : Fin N → ℝ) : cellVelDesing ε (conservedOfPrim h u α) = u := by
  have hne : h ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε hh)
  rw [cellVelDesing_eq_velocityOfConserved hε (by simpa using hh),
    velocityOfConserved_conservedOfPrim hne]

/-- On `conservedOfPrim h u α` with `0 < ε` and `ε ≤ |h|`, `cellAlphaDesing` recovers `α`. -/
theorem cellAlphaDesing_conservedOfPrim {N : ℕ} {ε h : ℝ} (hε : 0 < ε) (hh : ε ≤ |h|) (u : ℝ)
    (α : Fin N → ℝ) (i : Fin N) : cellAlphaDesing ε (conservedOfPrim h u α) i = α i := by
  have hne : h ≠ 0 := abs_pos.mp (lt_of_lt_of_le hε hh)
  rw [cellAlphaDesing_eq_momentCoeffOfConserved hε (by simpa using hh),
    momentCoeffOfConserved_conservedOfPrim hne]

/-- At rest (`U 1 = 0` and `∀ i, U i.succ.succ = 0`), `cellFriction` vanishes identically. -/
theorem cellFriction_zero_vel {N : ℕ} (ν lam ε : ℝ) {U : Fin (N + 2) → ℝ}
    (hq : U 1 = 0) (hα : ∀ i : Fin N, U i.succ.succ = 0) :
    cellFriction ν lam ε U = 0 := by
  have hu : cellVelDesing ε U = 0 := by rw [cellVelDesing_def, hq, desingDiv_zero_right]
  have hα' : cellAlphaDesing ε U = 0 := by
    ext i; rw [Pi.zero_apply, cellAlphaDesing_def, hα i, desingDiv_zero_right]
  rw [cellFriction_def, hu, hα', frictionSourcePrim_zero_vel]

/-- At zero water depth (`U 0 = 0`), desingularized recovery vanishes and `cellFriction = 0`. -/
theorem cellFriction_zero_depth {N : ℕ} (ν lam ε : ℝ) {U : Fin (N + 2) → ℝ} (hh : U 0 = 0) :
    cellFriction ν lam ε U = 0 := by
  have hu : cellVelDesing ε U = 0 := by rw [cellVelDesing_def, hh, desingDiv_zero_left]
  have hα' : cellAlphaDesing ε U = 0 := by
    ext i; rw [Pi.zero_apply, cellAlphaDesing_def, hh, desingDiv_zero_left]
  rw [cellFriction_def, hu, hα', frictionSourcePrim_zero_vel]

/-- Desingularized cell integrand for the momentum friction potential $\mathcal{P}$ at conserved
state `U`. -/
noncomputable def cellFrictionPot0Integrand {N : ℕ} (ν lam ε : ℝ)
    (U : Fin (N + 2) → ℝ) : ℝ :=
  desingDiv ε (U 0) (cellFriction ν lam ε U 1) +
    ∑ i : Fin N,
      desingDiv ε (U 1) (cellFriction ν lam ε U i.succ.succ * cellAlphaDesing ε U i) /
        (2 * (i : ℝ) + 3)

/-- Desingularized left-boundary integrand at $x_{1/2}$ for the momentum friction potential
$\mathcal{P}$ given boundary depth `hB`, discharge `qB`, and moment coefficients `αB`. -/
noncomputable def bdryFrictionPot0Integrand {N : ℕ} (ν lam ε hB qB : ℝ)
    (αB : Fin N → ℝ) : ℝ :=
  let PB := frictionSourcePrim ν lam hB (desingDiv ε hB qB) αB
  desingDiv ε hB (PB 1) +
    ∑ i : Fin N, desingDiv ε qB (PB i.succ.succ * αB i) / (2 * (i : ℝ) + 3)

/-- Desingularized cell integrand for the $i$-th moment friction potential $\mathcal{P}_i$ at
conserved state `U`. -/
noncomputable def cellFrictionPotMomentIntegrand {N : ℕ} (ν lam ε : ℝ)
    (U : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  desingDiv ε (U 0) (desingDiv ε (U 1) (cellFriction ν lam ε U i.succ.succ))

/-- Desingularized left-boundary integrand at $x_{1/2}$ for the $i$-th moment friction potential
$\mathcal{P}_i$ given boundary depth `hB`, discharge `qB`, and moment coefficients `αB`. -/
noncomputable def bdryFrictionPotMomentIntegrand {N : ℕ} (ν lam ε hB qB : ℝ)
    (αB : Fin N → ℝ) (i : Fin N) : ℝ :=
  let PB := frictionSourcePrim ν lam hB (desingDiv ε hB qB) αB
  desingDiv ε hB (desingDiv ε qB (PB i.succ.succ))

theorem cellFrictionPot0Integrand_zero_vel {N : ℕ} (ν lam ε : ℝ) {U : Fin (N + 2) → ℝ}
    (hq : U 1 = 0) (hα : ∀ i : Fin N, U i.succ.succ = 0) :
    cellFrictionPot0Integrand ν lam ε U = 0 := by
  simp [cellFrictionPot0Integrand, cellFriction_zero_vel ν lam ε hq hα, hq]

theorem bdryFrictionPot0Integrand_zero_vel {N : ℕ} (ν lam ε hB : ℝ) :
    bdryFrictionPot0Integrand ν lam ε hB 0 (0 : Fin N → ℝ) = 0 := by
  simp [bdryFrictionPot0Integrand]

theorem cellFrictionPotMomentIntegrand_zero_vel {N : ℕ} (ν lam ε : ℝ) {U : Fin (N + 2) → ℝ}
    (hq : U 1 = 0) (hα : ∀ i : Fin N, U i.succ.succ = 0) (i : Fin N) :
    cellFrictionPotMomentIntegrand ν lam ε U i = 0 := by
  simp [cellFrictionPotMomentIntegrand, cellFriction_zero_vel ν lam ε hq hα]

theorem bdryFrictionPotMomentIntegrand_zero_vel {N : ℕ} (ν lam ε hB : ℝ) (i : Fin N) :
    bdryFrictionPotMomentIntegrand ν lam ε hB 0 (0 : Fin N → ℝ) i = 0 := by
  simp [bdryFrictionPotMomentIntegrand]

/-- Exactness of `cellFrictionPot0Integrand` when `0 < ε`, `ε ≤ |U 0|`, and `ε ≤ |U 1|`. -/
theorem cellFrictionPot0Integrand_eq_exact {N : ℕ} (ν lam : ℝ) {ε : ℝ} {U : Fin (N + 2) → ℝ}
    (hε : 0 < ε) (hU0 : ε ≤ |U 0|) (hU1 : ε ≤ |U 1|) :
    cellFrictionPot0Integrand ν lam ε U =
      frictionSource ν lam U 1 / U 0 +
        ∑ i : Fin N,
          frictionSource ν lam U i.succ.succ * momentCoeffOfConserved U i /
            ((2 * (i : ℝ) + 3) * U 1) := by
  rw [cellFrictionPot0Integrand, cellFriction_eq_frictionSource ν lam hε hU0,
    desingDiv_eq_div hε hU0]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cellAlphaDesing_eq_momentCoeffOfConserved hε hU0, desingDiv_eq_div hε hU1, div_div]
  ring

/-- Exactness of `cellFrictionPotMomentIntegrand` when `0 < ε`, `ε ≤ |U 0|`, and `ε ≤ |U 1|`. -/
theorem cellFrictionPotMomentIntegrand_eq_exact {N : ℕ} (ν lam : ℝ) {ε : ℝ}
    {U : Fin (N + 2) → ℝ} (hε : 0 < ε) (hU0 : ε ≤ |U 0|) (hU1 : ε ≤ |U 1|) (i : Fin N) :
    cellFrictionPotMomentIntegrand ν lam ε U i =
      frictionSource ν lam U i.succ.succ / (U 0 * U 1) := by
  rw [cellFrictionPotMomentIntegrand, cellFriction_eq_frictionSource ν lam hε hU0,
    desingDiv_eq_div hε hU1, desingDiv_eq_div hε hU0, div_div, mul_comm (U 1) (U 0)]

/-- Exactness of `bdryFrictionPot0Integrand` when `0 < ε`, `ε ≤ |hB|`, and `ε ≤ |qB|`. -/
theorem bdryFrictionPot0Integrand_eq_exact {N : ℕ} (ν lam : ℝ) {ε hB qB : ℝ}
    (hε : 0 < ε) (hhB : ε ≤ |hB|) (hqB : ε ≤ |qB|) (αB : Fin N → ℝ) :
    bdryFrictionPot0Integrand ν lam ε hB qB αB =
      let PB := frictionSourcePrim ν lam hB (qB / hB) αB
      PB 1 / hB + ∑ i : Fin N, PB i.succ.succ * αB i / ((2 * (i : ℝ) + 3) * qB) := by
  dsimp only [bdryFrictionPot0Integrand]
  rw [desingDiv_eq_div hε hhB, desingDiv_eq_div hε hhB]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [desingDiv_eq_div hε hqB, div_div, mul_comm qB]

/-- Exactness of `bdryFrictionPotMomentIntegrand` when `0 < ε`, `ε ≤ |hB|`, and `ε ≤ |qB|`. -/
theorem bdryFrictionPotMomentIntegrand_eq_exact {N : ℕ} (ν lam : ℝ) {ε hB qB : ℝ}
    (hε : 0 < ε) (hhB : ε ≤ |hB|) (hqB : ε ≤ |qB|) (αB : Fin N → ℝ) (i : Fin N) :
    bdryFrictionPotMomentIntegrand ν lam ε hB qB αB i =
      frictionSourcePrim ν lam hB (qB / hB) αB i.succ.succ / (hB * qB) := by
  dsimp only [bdryFrictionPotMomentIntegrand]
  rw [desingDiv_eq_div hε hhB, desingDiv_eq_div hε hqB, desingDiv_eq_div hε hhB, div_div,
    mul_comm qB hB]

/-- Recursive trapezoidal approximation `cellFrictionPot0 ... k` of the cell-center momentum
friction potential $\mathcal{P}_k$ for $k \ge 1$ (`0` at $k = 0$). -/
noncomputable def cellFrictionPot0 {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (dx / 4) *
      (cellFrictionPot0Integrand ν lam ε (Ubar 1) + bdryFrictionPot0Integrand ν lam ε hB qB αB)
  | k + 2 => cellFrictionPot0 ν lam ε dx hB qB αB Ubar (k + 1) +
      (dx / 2) * (cellFrictionPot0Integrand ν lam ε (Ubar ((k + 2 : ℕ) : ℤ)) +
        cellFrictionPot0Integrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)))

/-- Recursive trapezoidal approximation `cellFrictionPotMoment ... k i` of the cell-center
moment friction potential $(\mathcal{P}_i)_k$ for $k \ge 1$ (`0` at $k = 0$). -/
noncomputable def cellFrictionPotMoment {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ (dx / 4) *
      (cellFrictionPotMomentIntegrand ν lam ε (Ubar 1) i +
        bdryFrictionPotMomentIntegrand ν lam ε hB qB αB i)
  | k + 2 => fun i ↦ cellFrictionPotMoment ν lam ε dx hB qB αB Ubar (k + 1) i +
      (dx / 2) * (cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 2 : ℕ) : ℤ)) i +
        cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)) i)

/-- Recursive midpoint approximation `ifaceFrictionPot0 ... k` of the interface momentum friction
potential $\mathcal{P}_{k+1/2}$ at $x_{k+1/2}$ (with `k = 0` representing $x_{1/2}$). -/
noncomputable def ifaceFrictionPot0 {N : ℕ} (ν lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ifaceFrictionPot0 ν lam ε dx Ubar k +
      dx * cellFrictionPot0Integrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ))

/-- Recursive midpoint approximation `ifaceFrictionPotMoment ... k i` of the interface moment
friction potential $(\mathcal{P}_i)_{k+1/2}$ at $x_{k+1/2}$ (with `k = 0` representing
$x_{1/2}$). -/
noncomputable def ifaceFrictionPotMoment {N : ℕ} (ν lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun i ↦ ifaceFrictionPotMoment ν lam ε dx Ubar k i +
      dx * cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)) i

@[simp, grind =] theorem cellFrictionPot0_zero {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) :
    cellFrictionPot0 ν lam ε dx hB qB αB Ubar 0 = 0 := rfl

theorem cellFrictionPot0_one {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) :
    cellFrictionPot0 ν lam ε dx hB qB αB Ubar 1 =
      (dx / 4) * (cellFrictionPot0Integrand ν lam ε (Ubar 1) +
        bdryFrictionPot0Integrand ν lam ε hB qB αB) := rfl

theorem cellFrictionPot0_succ_succ {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) :
    cellFrictionPot0 ν lam ε dx hB qB αB Ubar (k + 2) =
      cellFrictionPot0 ν lam ε dx hB qB αB Ubar (k + 1) +
        (dx / 2) * (cellFrictionPot0Integrand ν lam ε (Ubar ((k + 2 : ℕ) : ℤ)) +
          cellFrictionPot0Integrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ))) := rfl

@[simp, grind =] theorem cellFrictionPotMoment_zero {N : ℕ} (ν lam ε dx hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) :
    cellFrictionPotMoment ν lam ε dx hB qB αB Ubar 0 = 0 := rfl

theorem cellFrictionPotMoment_one {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (i : Fin N) :
    cellFrictionPotMoment ν lam ε dx hB qB αB Ubar 1 i =
      (dx / 4) * (cellFrictionPotMomentIntegrand ν lam ε (Ubar 1) i +
        bdryFrictionPotMomentIntegrand ν lam ε hB qB αB i) := rfl

theorem cellFrictionPotMoment_succ_succ {N : ℕ} (ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) (i : Fin N) :
    cellFrictionPotMoment ν lam ε dx hB qB αB Ubar (k + 2) i =
      cellFrictionPotMoment ν lam ε dx hB qB αB Ubar (k + 1) i +
        (dx / 2) * (cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 2 : ℕ) : ℤ)) i +
          cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)) i) := rfl

@[simp, grind =] theorem ifaceFrictionPot0_zero {N : ℕ} (ν lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) :
    ifaceFrictionPot0 ν lam ε dx Ubar 0 = 0 := rfl

theorem ifaceFrictionPot0_succ {N : ℕ} (ν lam ε dx : ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) :
    ifaceFrictionPot0 ν lam ε dx Ubar (k + 1) =
      ifaceFrictionPot0 ν lam ε dx Ubar k +
        dx * cellFrictionPot0Integrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)) := rfl

@[simp, grind =] theorem ifaceFrictionPotMoment_zero {N : ℕ} (ν lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) :
    ifaceFrictionPotMoment ν lam ε dx Ubar 0 = 0 := rfl

theorem ifaceFrictionPotMoment_succ {N : ℕ} (ν lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) (i : Fin N) :
    ifaceFrictionPotMoment ν lam ε dx Ubar (k + 1) i =
      ifaceFrictionPotMoment ν lam ε dx Ubar k i +
        dx * cellFrictionPotMomentIntegrand ν lam ε (Ubar ((k + 1 : ℕ) : ℤ)) i := rfl

/-- Closed-form sum representation of `ifaceFrictionPot0` over cells `1..k`. -/
theorem ifaceFrictionPot0_eq_sum {N : ℕ} (ν lam ε dx : ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) :
    ifaceFrictionPot0 ν lam ε dx Ubar k =
      dx * ∑ j ∈ Finset.range k, cellFrictionPot0Integrand ν lam ε (Ubar ((j + 1 : ℕ) : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ifaceFrictionPot0_succ, ih, Finset.sum_range_succ, mul_add]

/-- Closed-form sum representation of `ifaceFrictionPotMoment` over cells `1..k`. -/
theorem ifaceFrictionPotMoment_eq_sum {N : ℕ} (ν lam ε dx : ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ)
    (k : ℕ) (i : Fin N) :
    ifaceFrictionPotMoment ν lam ε dx Ubar k i =
      dx * ∑ j ∈ Finset.range k,
        cellFrictionPotMomentIntegrand ν lam ε (Ubar ((j + 1 : ℕ) : ℤ)) i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ifaceFrictionPotMoment_succ, ih, Finset.sum_range_succ, mul_add]

/-- At rest (including zero boundary discharge/moments), `cellFrictionPot0` vanishes at cell `k`
whenever cells `1..k` have zero discharge and zero moments. -/
theorem cellFrictionPot0_zero_vel {N : ℕ} (ν lam ε dx hB : ℝ)
    {Ubar : ℤ → Fin (N + 2) → ℝ} {k : ℕ}
    (hrest : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Ubar (j : ℤ) 1 = 0 ∧ ∀ i : Fin N, Ubar (j : ℤ) i.succ.succ = 0) :
    cellFrictionPot0 ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · obtain ⟨hq1, hα1⟩ := hrest 1 le_rfl le_rfl
      rw [cellFrictionPot0_one, bdryFrictionPot0Integrand_zero_vel,
        cellFrictionPot0Integrand_zero_vel ν lam ε (by simpa using hq1) (by simpa using hα1),
        add_zero, mul_zero]
    · have hk1 : cellFrictionPot0 ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar (k + 1) = 0 :=
        ih (k + 1) (by omega) fun j hj1 hjk ↦ hrest j hj1 (by omega)
      obtain ⟨hq1, hα1⟩ := hrest (k + 1) (by omega) (by omega)
      obtain ⟨hq2, hα2⟩ := hrest (k + 2) (by omega) le_rfl
      rw [cellFrictionPot0_succ_succ, hk1,
        cellFrictionPot0Integrand_zero_vel ν lam ε hq2 hα2,
        cellFrictionPot0Integrand_zero_vel ν lam ε hq1 hα1]
      ring

/-- At rest (including zero boundary discharge/moments), `cellFrictionPotMoment` vanishes at
cell `k` whenever cells `1..k` have zero discharge and zero moments. -/
theorem cellFrictionPotMoment_zero_vel {N : ℕ} (ν lam ε dx hB : ℝ)
    {Ubar : ℤ → Fin (N + 2) → ℝ} {k : ℕ}
    (hrest : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Ubar (j : ℤ) 1 = 0 ∧ ∀ i : Fin N, Ubar (j : ℤ) i.succ.succ = 0) :
    cellFrictionPotMoment ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar k = 0 := by
  ext i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · obtain ⟨hq1, hα1⟩ := hrest 1 le_rfl le_rfl
      rw [cellFrictionPotMoment_one, bdryFrictionPotMomentIntegrand_zero_vel,
        cellFrictionPotMomentIntegrand_zero_vel ν lam ε (by simpa using hq1) (by simpa using hα1),
        add_zero, mul_zero, Pi.zero_apply]
    · have hk1 : cellFrictionPotMoment ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar (k + 1) i = 0 :=
        ih (k + 1) (by omega) fun j hj1 hjk ↦ hrest j hj1 (by omega)
      obtain ⟨hq1, hα1⟩ := hrest (k + 1) (by omega) (by omega)
      obtain ⟨hq2, hα2⟩ := hrest (k + 2) (by omega) le_rfl
      rw [cellFrictionPotMoment_succ_succ, hk1,
        cellFrictionPotMomentIntegrand_zero_vel ν lam ε hq2 hα2,
        cellFrictionPotMomentIntegrand_zero_vel ν lam ε hq1 hα1, Pi.zero_apply]
      ring

/-- At rest, `ifaceFrictionPot0` vanishes at interface `k` whenever cells `1..k` have zero
discharge and zero moments. -/
theorem ifaceFrictionPot0_zero_vel {N : ℕ} (ν lam ε dx : ℝ)
    {Ubar : ℤ → Fin (N + 2) → ℝ} {k : ℕ}
    (hrest : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Ubar (j : ℤ) 1 = 0 ∧ ∀ i : Fin N, Ubar (j : ℤ) i.succ.succ = 0) :
    ifaceFrictionPot0 ν lam ε dx Ubar k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      obtain ⟨hq, hα⟩ := hrest (k + 1) (by omega) le_rfl
      rw [ifaceFrictionPot0_succ, ih fun j hj1 hjk ↦ hrest j hj1 (by omega),
        cellFrictionPot0Integrand_zero_vel ν lam ε hq hα, mul_zero, add_zero]

/-- At rest, `ifaceFrictionPotMoment` vanishes at interface `k` whenever cells `1..k` have zero
discharge and zero moments. -/
theorem ifaceFrictionPotMoment_zero_vel {N : ℕ} (ν lam ε dx : ℝ)
    {Ubar : ℤ → Fin (N + 2) → ℝ} {k : ℕ}
    (hrest : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Ubar (j : ℤ) 1 = 0 ∧ ∀ i : Fin N, Ubar (j : ℤ) i.succ.succ = 0) :
    ifaceFrictionPotMoment ν lam ε dx Ubar k = 0 := by
  ext i
  induction k with
  | zero => rfl
  | succ k ih =>
      obtain ⟨hq, hα⟩ := hrest (k + 1) (by omega) le_rfl
      rw [ifaceFrictionPotMoment_succ, ih fun j hj1 hjk ↦ hrest j hj1 (by omega),
        cellFrictionPotMomentIntegrand_zero_vel ν lam ε hq hα, Pi.zero_apply, mul_zero, add_zero]

/-- Cell-center equilibrium variable vector $(q_k, E_k, (E_1)_k, \dots, (E_N)_k)$ at cell
`k : ℕ`, evaluated using desingularized primitives `cellVelDesing`, `cellAlphaDesing`, bed
elevation `Zbar (k : ℤ)`, and trapezoidal friction potentials `cellFrictionPot0` and
`cellFrictionPotMoment`. -/
noncomputable def cellEqVars {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  let U := Ubar (k : ℤ)
  let u := cellVelDesing ε U
  let α := cellAlphaDesing ε U
  Fin.cons (U 1)
    (Fin.cons
      (u ^ 2 / 2 + g * (U 0 + Zbar (k : ℤ)) +
        (3 / 2 : ℝ) * ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3) -
        cellFrictionPot0 ν lam ε dx hB qB αB Ubar k)
      (fun i : Fin N ↦
        desingDiv ε (U 0) (α i) - cellFrictionPotMoment ν lam ε dx hB qB αB Ubar k i))

theorem cellEqVars_def {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) :
    cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k =
      let U := Ubar (k : ℤ)
      let u := cellVelDesing ε U
      let α := cellAlphaDesing ε U
      Fin.cons (U 1)
        (Fin.cons
          (u ^ 2 / 2 + g * (U 0 + Zbar (k : ℤ)) +
            (3 / 2 : ℝ) * ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3) -
            cellFrictionPot0 ν lam ε dx hB qB αB Ubar k)
          (fun i : Fin N ↦
            desingDiv ε (U 0) (α i) - cellFrictionPotMoment ν lam ε dx hB qB αB Ubar k i)) := rfl

@[simp, grind =] theorem cellEqVars_zero {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) :
    cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k 0 = Ubar (k : ℤ) 1 := rfl

@[simp, grind =] theorem cellEqVars_one {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) :
    cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k 1 =
      (cellVelDesing ε (Ubar (k : ℤ))) ^ 2 / 2 + g * (Ubar (k : ℤ) 0 + Zbar (k : ℤ)) +
        (3 / 2 : ℝ) * ∑ i : Fin N, (cellAlphaDesing ε (Ubar (k : ℤ)) i) ^ 2 / (2 * (i : ℝ) + 3) -
        cellFrictionPot0 ν lam ε dx hB qB αB Ubar k := by
  rw [cellEqVars_def, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

@[simp, grind =] theorem cellEqVars_succ_succ {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) (i : Fin N) :
    cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k i.succ.succ =
      desingDiv ε (Ubar (k : ℤ) 0) (cellAlphaDesing ε (Ubar (k : ℤ)) i) -
        cellFrictionPotMoment ν lam ε dx hB qB αB Ubar k i := by
  simp [cellEqVars_def]

/-- When `0 < ε` and `ε ≤ |Ubar (k : ℤ) 0|`, `cellEqVars` reproduces the exact non-desingularized
cell-center equilibrium variables in terms of `velocityOfConserved` and
`momentCoeffOfConserved`. -/
theorem cellEqVars_eq_exact {N : ℕ} (g ν lam : ℝ) {ε : ℝ} (hε : 0 < ε) (dx hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) {k : ℕ}
    (hk : ε ≤ |Ubar (k : ℤ) 0|) :
    cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k =
      let U := Ubar (k : ℤ)
      let u := velocityOfConserved U
      let α := momentCoeffOfConserved U
      Fin.cons (U 1)
        (Fin.cons
          (u ^ 2 / 2 + g * (U 0 + Zbar (k : ℤ)) +
            (3 / 2 : ℝ) * ∑ i : Fin N, (α i) ^ 2 / (2 * (i : ℝ) + 3) -
            cellFrictionPot0 ν lam ε dx hB qB αB Ubar k)
          (fun i : Fin N ↦
            α i / U 0 - cellFrictionPotMoment ν lam ε dx hB qB αB Ubar k i)) := by
  ext j
  refine Fin.cases (by simp) (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · simp only [Fin.cons_succ, Fin.cons_zero]
    rw [Fin.succ_zero_eq_one, cellEqVars_one, cellVelDesing_eq_velocityOfConserved hε hk]
    simp_rw [cellAlphaDesing_eq_momentCoeffOfConserved hε hk]
  · simp only [cellEqVars_succ_succ, Fin.cons_succ]
    rw [cellAlphaDesing_eq_momentCoeffOfConserved hε hk, desingDiv_eq_div hε hk]

/-- At a discrete lake-at-rest state ($q = 0$, $\alpha = 0$, $h + Z = C$ on cells `1..k` and at
cell `k` itself, with zero boundary discharge and moments), `cellEqVars` at cell `k` collapses
to the constant equilibrium vector `(0, g * C, 0, ..., 0)`. -/
theorem cellEqVars_lakeAtRest {N : ℕ} (g ν lam ε dx hB C : ℝ)
    {Ubar : ℤ → Fin (N + 2) → ℝ} {Zbar : ℤ → ℝ} {k : ℕ}
    (hrest : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Ubar (j : ℤ) 1 = 0 ∧ ∀ i : Fin N, Ubar (j : ℤ) i.succ.succ = 0)
    (hqk : Ubar (k : ℤ) 1 = 0) (hαk : ∀ i : Fin N, Ubar (k : ℤ) i.succ.succ = 0)
    (hsurf : Ubar (k : ℤ) 0 + Zbar (k : ℤ) = C) :
    cellEqVars g ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar Zbar k =
      Fin.cons 0 (Fin.cons (g * C) (0 : Fin N → ℝ)) := by
  have hP0 : cellFrictionPot0 ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar k = 0 :=
    cellFrictionPot0_zero_vel ν lam ε dx hB hrest
  have hPi : cellFrictionPotMoment ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar k = 0 :=
    cellFrictionPotMoment_zero_vel ν lam ε dx hB hrest
  ext j
  refine Fin.cases (by simp [hqk]) (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
  · rw [Fin.succ_zero_eq_one, cellEqVars_one, cellVelDesing_def, hqk, desingDiv_zero_right, hsurf,
      hP0]
    simp [cellAlphaDesing_def, hαk]
  · simp [cellEqVars_succ_succ, cellAlphaDesing_def, hαk, hPi]

end FrictionQuadratures

/-! ### 4. Nonlinear Depth-Recovery Equation and Branch Analysis -/

section DepthRecovery

private noncomputable def momentEnergyCoeff {N : ℕ} (c : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (c i) ^ 2 / (2 * (i : ℝ) + 3)

private theorem momentEnergyCoeff_nonneg {N : ℕ} (c : Fin N → ℝ) :
    0 ≤ momentEnergyCoeff c :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private theorem momentEnergyCoeff_pos {N : ℕ} {c : Fin N → ℝ} (hc : c ≠ 0) :
    0 < momentEnergyCoeff c := by
  refine lt_of_le_of_ne (momentEnergyCoeff_nonneg c) (Ne.symm ?_)
  intro hzero
  apply hc
  ext i
  have hterm : (c i) ^ 2 / (2 * (i : ℝ) + 3) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).mp hzero i (Finset.mem_univ i)
  have hden : (2 * (i : ℝ) + 3) ≠ 0 := by positivity
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm).resolve_right hden)

/-- Nonlinear energy function whose level set `= E` determines the reconstructed interface water
depth $h^\pm$ (or $\widehat{h}^\pm$ with $Z_{\mathrm{val}} = Z_{k+1/2}$):
$q^2 / (2 h^2) + g (h + Z_{\mathrm{val}}) + \frac{3}{2} \sum_i (c_i h)^2 / (2i + 3) -
\mathcal{P}$, where $c_i = (E_i)^\pm + (\mathcal{P}_i)_{k+1/2}$. -/
noncomputable def depthEnergyFn {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval h : ℝ) : ℝ :=
  q ^ 2 / (2 * h ^ 2) + g * (h + Zval) +
    (3 / 2 : ℝ) * ∑ i : Fin N, (c i * h) ^ 2 / (2 * (i : ℝ) + 3) - calP

/-- First derivative of `depthEnergyFn` with respect to depth `h ≠ 0`:
$-q^2 / h^3 + g + 3 h \sum_i c_i^2 / (2i + 3)$. -/
noncomputable def depthEnergyDeriv {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) (h : ℝ) : ℝ :=
  -(q ^ 2) / h ^ 3 + g + 3 * h * ∑ i : Fin N, (c i) ^ 2 / (2 * (i : ℝ) + 3)

/-- Second derivative of `depthEnergyFn` with respect to depth `h ≠ 0`:
$3 q^2 / h^4 + 3 \sum_i c_i^2 / (2i + 3)$. -/
noncomputable def depthEnergyDeriv2 {N : ℕ} (q : ℝ) (c : Fin N → ℝ) (h : ℝ) : ℝ :=
  3 * q ^ 2 / h ^ 4 + 3 * ∑ i : Fin N, (c i) ^ 2 / (2 * (i : ℝ) + 3)

/-- Predicate asserting that `h > 0` solves the nonlinear depth-recovery equation
`depthEnergyFn g q calP c Zval h = E`. -/
def IsDepthRoot {N : ℕ} (g E q calP : ℝ) (c : Fin N → ℝ) (Zval h : ℝ) : Prop :=
  0 < h ∧ depthEnergyFn g q calP c Zval h = E

/-- Recovered interface moment coefficient $(\alpha_i)^\pm = c_i h^\pm$ (with $c_i = (E_i)^\pm +
(\mathcal{P}_i)_{k+1/2}$). -/
def alphaRecon (c h : ℝ) : ℝ := c * h

/-- Vector form of interface moment-coefficient recovery
$i \mapsto ((E_{\mathrm{mom}})_i + (\mathcal{P}_{\mathrm{mom}})_i)\,h$. -/
def piAlphaRecon {N : ℕ} (E_mom calP_mom : Fin N → ℝ) (h : ℝ) : Fin N → ℝ :=
  fun i ↦ alphaRecon (E_mom i + calP_mom i) h

theorem depthEnergyFn_def {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval h : ℝ) :
    depthEnergyFn g q calP c Zval h =
      q ^ 2 / (2 * h ^ 2) + g * (h + Zval) +
        (3 / 2 : ℝ) * ∑ i : Fin N, (c i * h) ^ 2 / (2 * (i : ℝ) + 3) - calP := rfl

theorem depthEnergyDeriv_def {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) (h : ℝ) :
    depthEnergyDeriv g q c h =
      -(q ^ 2) / h ^ 3 + g + 3 * h * ∑ i : Fin N, (c i) ^ 2 / (2 * (i : ℝ) + 3) := rfl

theorem depthEnergyDeriv2_def {N : ℕ} (q : ℝ) (c : Fin N → ℝ) (h : ℝ) :
    depthEnergyDeriv2 q c h =
      3 * q ^ 2 / h ^ 4 + 3 * ∑ i : Fin N, (c i) ^ 2 / (2 * (i : ℝ) + 3) := rfl

theorem isDepthRoot_iff {N : ℕ} (g E q calP : ℝ) (c : Fin N → ℝ) (Zval h : ℝ) :
    IsDepthRoot g E q calP c Zval h ↔ 0 < h ∧ depthEnergyFn g q calP c Zval h = E := Iff.rfl

theorem alphaRecon_def (c h : ℝ) : alphaRecon c h = c * h := rfl

theorem piAlphaRecon_def {N : ℕ} (E_mom calP_mom : Fin N → ℝ) (h : ℝ) :
    piAlphaRecon E_mom calP_mom h = fun i ↦ alphaRecon (E_mom i + calP_mom i) h := rfl

@[simp, grind =] theorem piAlphaRecon_apply {N : ℕ} (E_mom calP_mom : Fin N → ℝ) (h : ℝ)
    (i : Fin N) : piAlphaRecon E_mom calP_mom h i = alphaRecon (E_mom i + calP_mom i) h := rfl

private theorem depthEnergyFn_eq_expanded {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval h : ℝ) :
    depthEnergyFn g q calP c Zval h =
      (q ^ 2 / 2) * (h ^ 2)⁻¹ + g * (h + Zval) +
        ((3 / 2 : ℝ) * momentEnergyCoeff c) * h ^ 2 - calP := by
  rw [depthEnergyFn_def]
  have hsum : (∑ i : Fin N, (c i * h) ^ 2 / (2 * (i : ℝ) + 3)) = momentEnergyCoeff c * h ^ 2 := by
    rw [momentEnergyCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- First derivative of `depthEnergyFn` at any `h ≠ 0`. -/
theorem hasDerivAt_depthEnergyFn {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (depthEnergyFn g q calP c Zval) (depthEnergyDeriv g q c h) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (q ^ 2 / 2) * (x ^ 2)⁻¹)
      ((q ^ 2 / 2) * (-(2 * h ^ (2 - 1)) / (h ^ 2) ^ 2)) h :=
    ((hasDerivAt_pow 2 h).inv (pow_ne_zero 2 hh)).const_mul (q ^ 2 / 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ g * (x + Zval)) (g * 1) h :=
    ((hasDerivAt_id h).add_const Zval).const_mul g
  have h3 : HasDerivAt (fun x : ℝ ↦ ((3 / 2 : ℝ) * momentEnergyCoeff c) * x ^ 2)
      (((3 / 2 : ℝ) * momentEnergyCoeff c) * (2 * h ^ (2 - 1))) h :=
    (hasDerivAt_pow 2 h).const_mul ((3 / 2 : ℝ) * momentEnergyCoeff c)
  have hsum := ((h1.fun_add h2).fun_add h3).sub_const calP
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    depthEnergyFn_eq_expanded g q calP c Zval x)).congr_deriv ?_
  rw [depthEnergyDeriv_def]
  change (q ^ 2 / 2) * (-(2 * h ^ (2 - 1)) / (h ^ 2) ^ 2) + g * 1 +
      (3 / 2 : ℝ) * momentEnergyCoeff c * (2 * h ^ (2 - 1)) =
    -(q ^ 2) / h ^ 3 + g + 3 * h * momentEnergyCoeff c
  field_simp [hh]
  ring

/-- `deriv` form of `hasDerivAt_depthEnergyFn` at any `h ≠ 0`. -/
theorem deriv_depthEnergyFn {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    deriv (depthEnergyFn g q calP c Zval) h = depthEnergyDeriv g q c h :=
  (hasDerivAt_depthEnergyFn g q calP c Zval hh).deriv

/-- Continuity of `depthEnergyFn` on `(0, ∞)`. -/
theorem continuousOn_depthEnergyFn {N : ℕ} (g q calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ) :
    ContinuousOn (depthEnergyFn g q calP c Zval) (Set.Ioi 0) := fun _ hh ↦
  (hasDerivAt_depthEnergyFn g q calP c Zval (ne_of_gt hh)).continuousAt.continuousWithinAt

/-- Second derivative of `depthEnergyFn` (i.e., derivative of `depthEnergyDeriv`) at any
`h ≠ 0`. -/
theorem hasDerivAt_depthEnergyDeriv {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (depthEnergyDeriv g q c) (depthEnergyDeriv2 q c h) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (-(q ^ 2)) * (x ^ 3)⁻¹)
      (-(q ^ 2) * (-(3 * h ^ (3 - 1)) / (h ^ 3) ^ 2)) h :=
    ((hasDerivAt_pow 3 h).inv (pow_ne_zero 3 hh)).const_mul (-(q ^ 2))
  have h2 : HasDerivAt (fun x : ℝ ↦ (3 * momentEnergyCoeff c) * x)
      ((3 * momentEnergyCoeff c) * 1) h :=
    (hasDerivAt_id h).const_mul (3 * momentEnergyCoeff c)
  have hsum := (h1.add_const g).fun_add h2
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    rw [depthEnergyDeriv_def, momentEnergyCoeff]; ring)).congr_deriv ?_
  rw [depthEnergyDeriv2_def]
  change -(q ^ 2) * (-(3 * h ^ (3 - 1)) / (h ^ 3) ^ 2) + 3 * momentEnergyCoeff c * 1 =
    3 * q ^ 2 / h ^ 4 + 3 * momentEnergyCoeff c
  field_simp [hh]
  ring

/-- `deriv` form of `hasDerivAt_depthEnergyDeriv` at any `h ≠ 0`. -/
theorem deriv_depthEnergyDeriv {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) {h : ℝ} (hh : h ≠ 0) :
    deriv (depthEnergyDeriv g q c) h = depthEnergyDeriv2 q c h :=
  (hasDerivAt_depthEnergyDeriv g q c hh).deriv

/-- Continuity of `depthEnergyDeriv` on `(0, ∞)`. -/
theorem continuousOn_depthEnergyDeriv {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) :
    ContinuousOn (depthEnergyDeriv g q c) (Set.Ioi 0) := fun _ hh ↦
  (hasDerivAt_depthEnergyDeriv g q c (ne_of_gt hh)).continuousAt.continuousWithinAt

/-- Nonnegativity of `depthEnergyDeriv2` everywhere. -/
theorem depthEnergyDeriv2_nonneg {N : ℕ} (q : ℝ) (c : Fin N → ℝ) (h : ℝ) :
    0 ≤ depthEnergyDeriv2 q c h := by
  rw [depthEnergyDeriv2_def]
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (momentEnergyCoeff_nonneg c))

/-- Strict positivity of `depthEnergyDeriv2` whenever `q ≠ 0` and `h ≠ 0`. -/
theorem depthEnergyDeriv2_pos {N : ℕ} {q : ℝ} (hq : q ≠ 0) (c : Fin N → ℝ) {h : ℝ}
    (hh : h ≠ 0) : 0 < depthEnergyDeriv2 q c h := by
  rw [depthEnergyDeriv2_def]
  have h4 : 0 < h ^ 4 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]
    exact sq_pos_iff.mpr (pow_ne_zero 2 hh)
  have hqpos : 0 < 3 * q ^ 2 / h ^ 4 := div_pos (by positivity) h4
  exact add_pos_of_pos_of_nonneg hqpos (mul_nonneg (by norm_num) (momentEnergyCoeff_nonneg c))

/-- Strict monotonicity of `depthEnergyDeriv` on `(0, ∞)` whenever `q ≠ 0`. -/
theorem depthEnergyDeriv_strictMono {N : ℕ} (g : ℝ) {q : ℝ} (hq : q ≠ 0) (c : Fin N → ℝ) :
    StrictMonoOn (depthEnergyDeriv g q c) (Set.Ioi 0) := by
  intro h₁ hh₁ h₂ _ hlt
  have hq2 : 0 < q ^ 2 := sq_pos_iff.mpr hq
  have hpow : h₁ ^ 3 < h₂ ^ 3 := pow_lt_pow_left₀ hlt hh₁.le (by norm_num)
  have hinv : (h₂ ^ 3)⁻¹ < (h₁ ^ 3)⁻¹ := inv_strictAnti₀ (pow_pos hh₁ 3) hpow
  have hfirst : -(q ^ 2) / h₁ ^ 3 < -(q ^ 2) / h₂ ^ 3 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith
  have hcoeff : 0 ≤ 3 * momentEnergyCoeff c :=
    mul_nonneg (by norm_num) (momentEnergyCoeff_nonneg c)
  have hlast : 3 * h₁ * momentEnergyCoeff c ≤ 3 * h₂ * momentEnergyCoeff c := by
    nlinarith
  rw [depthEnergyDeriv_def, depthEnergyDeriv_def]
  change -(q ^ 2) / h₁ ^ 3 + g + 3 * h₁ * momentEnergyCoeff c <
    -(q ^ 2) / h₂ ^ 3 + g + 3 * h₂ * momentEnergyCoeff c
  linarith

/-- As `h → 0+`, `depthEnergyDeriv` tends to `-∞` whenever `q ≠ 0`. -/
theorem tendsto_depthEnergyDeriv_nhdsGT_zero {N : ℕ} (g : ℝ) {q : ℝ} (hq : q ≠ 0)
    (c : Fin N → ℝ) :
    Tendsto (depthEnergyDeriv g q c) (𝓝[>] 0) atBot := by
  have hpow_nhds : Tendsto (fun h : ℝ ↦ h ^ 3) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact pow_pos hh 3
  have hinv : Tendsto (fun h : ℝ ↦ (h ^ 3)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_nhds
  have hfirst : Tendsto (fun h : ℝ ↦ -(q ^ 2) / h ^ 3) (𝓝[>] 0) atBot := by
    have hmul := hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_iff.mpr hq))
    simpa [div_eq_mul_inv] using hmul
  have hrest : Tendsto (fun h : ℝ ↦ g + 3 * h * momentEnergyCoeff c) (𝓝[>] 0) (𝓝 g) := by
    have hcont : Continuous (fun h : ℝ ↦ g + 3 * h * momentEnergyCoeff c) := by fun_prop
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  refine (hfirst.atBot_add hrest).congr fun x ↦ ?_
  rw [depthEnergyDeriv_def, momentEnergyCoeff]
  ring

/-- As `h → +∞`, `depthEnergyDeriv` tends to `+∞` whenever `c ≠ 0`. -/
theorem tendsto_depthEnergyDeriv_atTop_of_ne_zero {N : ℕ} (g q : ℝ) {c : Fin N → ℝ}
    (hc : c ≠ 0) :
    Tendsto (depthEnergyDeriv g q c) atTop atTop := by
  have hS : 0 < 3 * momentEnergyCoeff c := mul_pos (by norm_num) (momentEnergyCoeff_pos hc)
  have hlin : Tendsto (fun h : ℝ ↦ (3 * momentEnergyCoeff c) * h + (-(q ^ 2) + g)) atTop atTop :=
    (tendsto_id.const_mul_atTop hS).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  have hh3 : (1 : ℝ) ≤ h ^ 3 := one_le_pow₀ hh
  have hinv : (h ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh3
  have hfirst : -(q ^ 2) ≤ -(q ^ 2) / h ^ 3 := by
    rw [div_eq_mul_inv]
    nlinarith [sq_nonneg q]
  rw [depthEnergyDeriv_def]
  change 3 * momentEnergyCoeff c * h + (-(q ^ 2) + g) ≤
    -(q ^ 2) / h ^ 3 + g + 3 * h * momentEnergyCoeff c
  linarith

/-- As `h → +∞`, `depthEnergyDeriv` with `c = 0` tends to `g`. -/
theorem tendsto_depthEnergyDeriv_atTop_zero {N : ℕ} (g q : ℝ) :
    Tendsto (depthEnergyDeriv g q (0 : Fin N → ℝ)) atTop (𝓝 g) := by
  have hpow : Tendsto (fun h : ℝ ↦ h ^ 3) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 3 ≠ 0)
  have hinv : Tendsto (fun h : ℝ ↦ (h ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hmul : Tendsto (fun h : ℝ ↦ -(q ^ 2) / h ^ 3 + g) atTop (𝓝 (-(q ^ 2) * 0 + g)) := by
    simpa [div_eq_mul_inv] using (hinv.const_mul (-(q ^ 2))).add_const g
  rw [mul_zero, zero_add] at hmul
  refine hmul.congr fun h ↦ ?_
  simp [depthEnergyDeriv_def]

/-- Whenever `0 < g`, `depthEnergyDeriv` is eventually strictly positive as `h → +∞`. -/
theorem eventually_pos_depthEnergyDeriv_atTop {N : ℕ} {g : ℝ} (hg : 0 < g) (q : ℝ)
    (c : Fin N → ℝ) :
    ∀ᶠ h in atTop, 0 < depthEnergyDeriv g q c h := by
  filter_upwards [eventually_gt_atTop (max 1 (q ^ 2 / g))] with h hh
  have h1 : 1 < h := lt_of_le_of_lt (le_max_left _ _) hh
  have hqg : q ^ 2 / g < h := lt_of_le_of_lt (le_max_right _ _) hh
  have hh3 : h ≤ h ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hq3 : q ^ 2 / h ^ 3 < g := by
    have hpos3 : 0 < h ^ 3 := pow_pos (by linarith) 3
    rw [div_lt_iff₀ hpos3]
    calc q ^ 2 = g * (q ^ 2 / g) := by field_simp [hg.ne']
      _ < g * h := mul_lt_mul_of_pos_left hqg hg
      _ ≤ g * h ^ 3 := mul_le_mul_of_nonneg_left hh3 hg.le
  have hlast : 0 ≤ 3 * h * momentEnergyCoeff c :=
    mul_nonneg (by linarith) (momentEnergyCoeff_nonneg c)
  rw [depthEnergyDeriv_def]
  change 0 < -(q ^ 2) / h ^ 3 + g + 3 * h * momentEnergyCoeff c
  linarith [show -(q ^ 2) / h ^ 3 = -(q ^ 2 / h ^ 3) by ring]

/-- As `h → 0+`, `depthEnergyFn` tends to `+∞` whenever `q ≠ 0`. -/
theorem tendsto_depthEnergyFn_nhdsGT_zero {N : ℕ} (g : ℝ) {q : ℝ} (hq : q ≠ 0) (calP : ℝ)
    (c : Fin N → ℝ) (Zval : ℝ) :
    Tendsto (depthEnergyFn g q calP c Zval) (𝓝[>] 0) atTop := by
  have hpow_nhds : Tendsto (fun h : ℝ ↦ 2 * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun h : ℝ ↦ 2 * h ^ 2) := by fun_prop
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos two_pos (sq_pos_of_pos hh)
  have hinv : Tendsto (fun h : ℝ ↦ (2 * h ^ 2)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_nhds
  have hfirst : Tendsto (fun h : ℝ ↦ q ^ 2 / (2 * h ^ 2)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop (sq_pos_iff.mpr hq)
  have hrest :
      Tendsto (fun h : ℝ ↦ g * (h + Zval) + (3 / 2 : ℝ) * momentEnergyCoeff c * h ^ 2 - calP)
        (𝓝[>] 0) (𝓝 (g * Zval - calP)) := by
    have hcont : Continuous
        (fun h : ℝ ↦ g * (h + Zval) + (3 / 2 : ℝ) * momentEnergyCoeff c * h ^ 2 - calP) := by
      fun_prop
    convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  have hcomb := hfirst.atTop_add hrest
  refine hcomb.congr fun h ↦ ?_
  rw [depthEnergyFn_eq_expanded]
  ring

/-- As `h → +∞`, `depthEnergyFn` tends to `+∞` whenever `0 < g`. -/
theorem tendsto_depthEnergyFn_atTop {N : ℕ} {g : ℝ} (hg : 0 < g) (q calP : ℝ) (c : Fin N → ℝ)
    (Zval : ℝ) :
    Tendsto (depthEnergyFn g q calP c Zval) atTop atTop := by
  have hlin : Tendsto (fun h : ℝ ↦ g * h + (g * Zval - calP)) atTop atTop :=
    (tendsto_id.const_mul_atTop hg).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun h ↦ ?_) hlin
  rw [depthEnergyFn_eq_expanded]
  have h1 : 0 ≤ (q ^ 2 / 2) * (h ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ (3 / 2 : ℝ) * momentEnergyCoeff c * h ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (momentEnergyCoeff_nonneg c)) (sq_nonneg h)
  linarith

/-- Existence and uniqueness of the critical depth `hCrit > 0` where `depthEnergyDeriv` vanishes
when `0 < g` and `q ≠ 0`. -/
theorem existsUnique_criticalDepth_deriv {N : ℕ} {g : ℝ} (hg : 0 < g) {q : ℝ} (hq : q ≠ 0)
    (c : Fin N → ℝ) :
    ∃! hCrit : ℝ, 0 < hCrit ∧ depthEnergyDeriv g q c hCrit = 0 := by
  have hneg : ∀ᶠ h in 𝓝[>] 0, depthEnergyDeriv g q c h < 0 ∧ 0 < h :=
    ((tendsto_depthEnergyDeriv_nhdsGT_zero g hq c).eventually (eventually_lt_atBot 0)).and
      self_mem_nhdsWithin
  obtain ⟨h₁, hh₁_neg, hh₁_pos⟩ := hneg.exists
  have hpos : ∀ᶠ h in atTop, 0 < depthEnergyDeriv g q c h ∧ h₁ < h :=
    (eventually_pos_depthEnergyDeriv_atTop hg q c).and (eventually_gt_atTop h₁)
  obtain ⟨h₂, hh₂_pos, hh₁₂⟩ := hpos.exists
  have hcont : ContinuousOn (depthEnergyDeriv g q c) (Set.Icc h₁ h₂) :=
    (continuousOn_depthEnergyDeriv g q c).mono fun x hx ↦ lt_of_lt_of_le hh₁_pos hx.1
  obtain ⟨hCrit, hhCrit_mem, hhCrit_eq⟩ :=
    intermediate_value_Icc hh₁₂.le hcont ⟨hh₁_neg.le, hh₂_pos.le⟩
  refine ⟨hCrit, ⟨lt_of_lt_of_le hh₁_pos hhCrit_mem.1, hhCrit_eq⟩, fun h ⟨hh_pos, hh_eq⟩ ↦ ?_⟩
  exact (depthEnergyDeriv_strictMono g hq c).injOn hh_pos (lt_of_lt_of_le hh₁_pos hhCrit_mem.1)
    (hh_eq.trans hhCrit_eq.symm)

/-- Existence and uniqueness of the critical depth `hCrit > 0` where
`deriv (depthEnergyFn g q calP c Zval) hCrit = 0` when `0 < g` and `q ≠ 0`. -/
theorem existsUnique_criticalDepth {N : ℕ} {g : ℝ} (hg : 0 < g) {q : ℝ} (hq : q ≠ 0)
    (calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ) :
    ∃! hCrit : ℝ, 0 < hCrit ∧ deriv (depthEnergyFn g q calP c Zval) hCrit = 0 := by
  obtain ⟨hCrit, ⟨hhCrit_pos, hhCrit_eq⟩, huniq⟩ := existsUnique_criticalDepth_deriv hg hq c
  refine ⟨hCrit, ⟨hhCrit_pos, ?_⟩, fun h ⟨hh_pos, hh_eq⟩ ↦ ?_⟩
  · rwa [deriv_depthEnergyFn g q calP c Zval hhCrit_pos.ne']
  · exact huniq h ⟨hh_pos, by rwa [← deriv_depthEnergyFn g q calP c Zval hh_pos.ne']⟩

/-- Supercritical strict antitonicity: on `(0, hCrit]`, `depthEnergyFn` is strictly decreasing
whenever `q ≠ 0` and `hCrit > 0` satisfies `depthEnergyDeriv g q c hCrit = 0`. -/
theorem depthEnergyFn_strictAntiOn_supercritical {N : ℕ} {g q : ℝ} (hq : q ≠ 0) (calP : ℝ)
    (c : Fin N → ℝ) (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0) :
    StrictAntiOn (depthEnergyFn g q calP c Zval) (Set.Ioc 0 hCrit) := by
  intro a ha b hb hab
  have hcont : ContinuousOn (depthEnergyFn g q calP c Zval) (Set.Icc a b) :=
    (continuousOn_depthEnergyFn g q calP c Zval).mono fun x hx ↦ lt_of_lt_of_le ha.1 hx.1
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (depthEnergyFn g q calP c Zval) (depthEnergyDeriv g q c x) x := fun x hx ↦
    hasDerivAt_depthEnergyFn g q calP c Zval (ne_of_gt (lt_trans ha.1 hx.1))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (depthEnergyFn g q calP c Zval)
    (depthEnergyDeriv g q c) hab hcont hderiv
  have hξ_neg : depthEnergyDeriv g q c ξ < 0 := by
    rw [← hderiv0]
    exact depthEnergyDeriv_strictMono g hq c (lt_trans ha.1 hξ_mem.1) hhCrit
      (lt_of_lt_of_le hξ_mem.2 hb.2)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : depthEnergyFn g q calP c Zval b - depthEnergyFn g q calP c Zval a < 0 := by
    have hmul := mul_neg_of_neg_of_pos hξ_neg hba
    rw [hξ_eq, div_mul_cancel₀ _ hba.ne'] at hmul
    exact hmul
  linarith

/-- Subcritical strict monotonicity: on `[hCrit, ∞)`, `depthEnergyFn` is strictly increasing
whenever `q ≠ 0` and `hCrit > 0` satisfies `depthEnergyDeriv g q c hCrit = 0`. -/
theorem depthEnergyFn_strictMonoOn_subcritical {N : ℕ} {g q : ℝ} (hq : q ≠ 0) (calP : ℝ)
    (c : Fin N → ℝ) (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0) :
    StrictMonoOn (depthEnergyFn g q calP c Zval) (Set.Ici hCrit) := by
  intro a ha b _ hab
  have hcont : ContinuousOn (depthEnergyFn g q calP c Zval) (Set.Icc a b) :=
    (continuousOn_depthEnergyFn g q calP c Zval).mono fun x hx ↦
      lt_of_lt_of_le (lt_of_lt_of_le hhCrit ha) hx.1
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (depthEnergyFn g q calP c Zval) (depthEnergyDeriv g q c x) x := fun x hx ↦
    hasDerivAt_depthEnergyFn g q calP c Zval
      (ne_of_gt (lt_of_lt_of_le hhCrit (le_trans ha hx.1.le)))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (depthEnergyFn g q calP c Zval)
    (depthEnergyDeriv g q c) hab hcont hderiv
  have hξ_pos : 0 < depthEnergyDeriv g q c ξ := by
    rw [← hderiv0]
    exact depthEnergyDeriv_strictMono g hq c hhCrit
      (lt_of_lt_of_le hhCrit (le_trans ha hξ_mem.1.le)) (lt_of_le_of_lt ha hξ_mem.1)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : 0 < depthEnergyFn g q calP c Zval b - depthEnergyFn g q calP c Zval a := by
    have hmul := mul_pos hξ_pos hba
    rw [hξ_eq, div_mul_cancel₀ _ hba.ne'] at hmul
    exact hmul
  linarith

/-- Strict global minimum on `(0, ∞)` at the critical depth `hCrit`. -/
theorem depthEnergyFn_lt_of_ne {N : ℕ} {g q : ℝ} (hq : q ≠ 0) (calP : ℝ) (c : Fin N → ℝ)
    (Zval : ℝ) {hCrit h : ℝ} (hhCrit : 0 < hCrit) (hderiv0 : depthEnergyDeriv g q c hCrit = 0)
    (hh : 0 < h) (hne : h ≠ hCrit) :
    depthEnergyFn g q calP c Zval hCrit < depthEnergyFn g q calP c Zval h := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact depthEnergyFn_strictAntiOn_supercritical hq calP c Zval hhCrit hderiv0
      ⟨hh, hlt.le⟩ ⟨hhCrit, le_rfl⟩ hlt
  · exact depthEnergyFn_strictMonoOn_subcritical hq calP c Zval hhCrit hderiv0
      le_rfl hgt.le hgt

/-- Uniqueness of the supercritical depth root in `(0, hCrit]`. -/
theorem eq_of_isDepthRoot_supercritical {N : ℕ} {g E q calP : ℝ} (hq : q ≠ 0) (c : Fin N → ℝ)
    (Zval : ℝ) {hCrit h₁ h₂ : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0)
    (hr₁ : IsDepthRoot g E q calP c Zval h₁) (hr₂ : IsDepthRoot g E q calP c Zval h₂)
    (hle₁ : h₁ ≤ hCrit) (hle₂ : h₂ ≤ hCrit) : h₁ = h₂ :=
  (depthEnergyFn_strictAntiOn_supercritical hq calP c Zval hhCrit hderiv0).injOn
    ⟨hr₁.1, hle₁⟩ ⟨hr₂.1, hle₂⟩ (hr₁.2.trans hr₂.2.symm)

/-- Uniqueness of the subcritical depth root in `[hCrit, ∞)`. -/
theorem eq_of_isDepthRoot_subcritical {N : ℕ} {g E q calP : ℝ} (hq : q ≠ 0) (c : Fin N → ℝ)
    (Zval : ℝ) {hCrit h₁ h₂ : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0)
    (hr₁ : IsDepthRoot g E q calP c Zval h₁) (hr₂ : IsDepthRoot g E q calP c Zval h₂)
    (hle₁ : hCrit ≤ h₁) (hle₂ : hCrit ≤ h₂) : h₁ = h₂ :=
  (depthEnergyFn_strictMonoOn_subcritical hq calP c Zval hhCrit hderiv0).injOn
    hle₁ hle₂ (hr₁.2.trans hr₂.2.symm)

/-- Existence of a supercritical depth root `h ∈ (0, hCrit)` whenever `E` strictly exceeds the
minimum critical energy `depthEnergyFn g q calP c Zval hCrit`. -/
theorem exists_isDepthRoot_supercritical {N : ℕ} {g E q calP : ℝ} (hq : q ≠ 0) (c : Fin N → ℝ)
    (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hE : depthEnergyFn g q calP c Zval hCrit < E) :
    ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ h < hCrit := by
  have hltCrit : ∀ᶠ h in 𝓝[>] 0, h < hCrit :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hhCrit)
  have hlarge : ∀ᶠ h in 𝓝[>] 0,
      E < depthEnergyFn g q calP c Zval h ∧ h < hCrit ∧ 0 < h :=
    ((tendsto_depthEnergyFn_nhdsGT_zero g hq calP c Zval).eventually (eventually_gt_atTop E)).and
      (hltCrit.and self_mem_nhdsWithin)
  obtain ⟨h₁, hh₁_gt, hh₁_lt, hh₁_pos⟩ := hlarge.exists
  have hcont : ContinuousOn (fun h ↦ -depthEnergyFn g q calP c Zval h) (Set.Icc h₁ hCrit) :=
    ((continuousOn_depthEnergyFn g q calP c Zval).mono fun x (hx : x ∈ Set.Icc h₁ hCrit) ↦
      lt_of_lt_of_le hh₁_pos hx.1).neg
  obtain ⟨h, hh_mem, hh_eq⟩ := intermediate_value_Icc hh₁_lt.le hcont
    (by constructor <;> linarith : (-E : ℝ) ∈ Set.Icc _ _)
  have heq : depthEnergyFn g q calP c Zval h = E := by linarith
  have hne : h ≠ hCrit := fun hEq ↦ by rw [hEq] at heq; linarith
  exact ⟨h, ⟨lt_of_lt_of_le hh₁_pos hh_mem.1, heq⟩, lt_of_le_of_ne hh_mem.2 hne⟩

/-- Existence and uniqueness of the supercritical depth root in `(0, hCrit)`. -/
theorem existsUnique_isDepthRoot_supercritical {N : ℕ} {g E q calP : ℝ} (hq : q ≠ 0)
    (c : Fin N → ℝ) (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0)
    (hE : depthEnergyFn g q calP c Zval hCrit < E) :
    ∃! h : ℝ, IsDepthRoot g E q calP c Zval h ∧ h < hCrit := by
  obtain ⟨h, hr, hlt⟩ := exists_isDepthRoot_supercritical hq c Zval hhCrit hE
  refine ⟨h, ⟨hr, hlt⟩, fun h' ⟨hr', hlt'⟩ ↦ ?_⟩
  exact eq_of_isDepthRoot_supercritical hq c Zval hhCrit hderiv0 hr' hr hlt'.le hlt.le

/-- Existence of a subcritical depth root `h > hCrit` whenever `0 < g` and `E` strictly exceeds
the minimum critical energy `depthEnergyFn g q calP c Zval hCrit`. -/
theorem exists_isDepthRoot_subcritical {N : ℕ} {g E : ℝ} (hg : 0 < g) (q calP : ℝ)
    (c : Fin N → ℝ) (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hE : depthEnergyFn g q calP c Zval hCrit < E) :
    ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ hCrit < h := by
  have hlarge : ∀ᶠ h in atTop, E < depthEnergyFn g q calP c Zval h ∧ hCrit < h :=
    ((tendsto_depthEnergyFn_atTop hg q calP c Zval).eventually (eventually_gt_atTop E)).and
      (eventually_gt_atTop hCrit)
  obtain ⟨h₂, hh₂_gt, hh₂_lt⟩ := hlarge.exists
  have hcont : ContinuousOn (depthEnergyFn g q calP c Zval) (Set.Icc hCrit h₂) :=
    (continuousOn_depthEnergyFn g q calP c Zval).mono fun x hx ↦ lt_of_lt_of_le hhCrit hx.1
  obtain ⟨h, hh_mem, hh_eq⟩ := intermediate_value_Icc hh₂_lt.le hcont ⟨hE.le, hh₂_gt.le⟩
  have hne : h ≠ hCrit := fun hEq ↦ by rw [hEq] at hh_eq; linarith
  exact ⟨h, ⟨lt_of_lt_of_le hhCrit hh_mem.1, hh_eq⟩, lt_of_le_of_ne hh_mem.1 hne.symm⟩

/-- Existence and uniqueness of the subcritical depth root in `(hCrit, ∞)`. -/
theorem existsUnique_isDepthRoot_subcritical {N : ℕ} {g E q calP : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (c : Fin N → ℝ) (Zval : ℝ) {hCrit : ℝ} (hhCrit : 0 < hCrit)
    (hderiv0 : depthEnergyDeriv g q c hCrit = 0)
    (hE : depthEnergyFn g q calP c Zval hCrit < E) :
    ∃! h : ℝ, IsDepthRoot g E q calP c Zval h ∧ hCrit < h := by
  obtain ⟨h, hr, hgt⟩ := exists_isDepthRoot_subcritical hg q calP c Zval hhCrit hE
  refine ⟨h, ⟨hr, hgt⟩, fun h' ⟨hr', hgt'⟩ ↦ ?_⟩
  exact eq_of_isDepthRoot_subcritical hq c Zval hhCrit hderiv0 hr' hr hgt'.le hgt.le

/-- Exact closed-form depth recovery at lake-at-rest (`q = 0`, `c = 0`) when `0 < g`. -/
theorem isDepthRoot_zero_vel_iff {N : ℕ} {g : ℝ} (hg : 0 < g) (E calP Zval h : ℝ) :
    IsDepthRoot g E 0 calP (0 : Fin N → ℝ) Zval h ↔ 0 < h ∧ h = (E + calP) / g - Zval := by
  rw [isDepthRoot_iff, depthEnergyFn_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨hh, heq⟩
    refine ⟨hh, ?_⟩
    field_simp [hg.ne']
    linarith
  · rintro ⟨hh, rfl⟩
    refine ⟨hh, ?_⟩
    field_simp [hg.ne']
    ring

/-- Existence and uniqueness of the lake-at-rest depth root when `0 < g` and
`g * Zval - calP < E`. -/
theorem existsUnique_isDepthRoot_zero_vel {N : ℕ} {g E calP Zval : ℝ} (hg : 0 < g)
    (hE : g * Zval - calP < E) :
    ∃! h : ℝ, IsDepthRoot g E 0 calP (0 : Fin N → ℝ) Zval h := by
  have hroot : IsDepthRoot g E 0 calP (0 : Fin N → ℝ) Zval ((E + calP) / g - Zval) := by
    rw [isDepthRoot_zero_vel_iff hg]
    refine ⟨?_, rfl⟩
    rw [sub_pos, lt_div_iff₀ hg]
    linarith
  exact ⟨(E + calP) / g - Zval, hroot, fun h hr ↦
    ((isDepthRoot_zero_vel_iff hg E calP Zval h).mp hr).2⟩

/-- Any positive primitive state `(h₀, u₀, α₀)` satisfies `IsDepthRoot` with its exact energy `E`,
discharge `q = h₀ * u₀`, and slope coefficients `c i = α₀ i / h₀`, and `piAlphaRecon` recovers
`α₀`. -/
theorem isDepthRoot_self {N : ℕ} (g calP Zval : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) (u₀ : ℝ)
    (α₀ calP_mom : Fin N → ℝ) :
    let q := h₀ * u₀
    let c : Fin N → ℝ := fun i ↦ α₀ i / h₀
    let E := u₀ ^ 2 / 2 + g * (h₀ + Zval) +
      (3 / 2 : ℝ) * ∑ i : Fin N, (α₀ i) ^ 2 / (2 * (i : ℝ) + 3) - calP
    IsDepthRoot g E q calP c Zval h₀ ∧
      piAlphaRecon (fun i ↦ α₀ i / h₀ - calP_mom i) calP_mom h₀ = α₀ := by
  refine ⟨⟨hh₀, ?_⟩, ?_⟩
  · rw [depthEnergyFn_def]
    have hq : (h₀ * u₀) ^ 2 / (2 * h₀ ^ 2) = u₀ ^ 2 / 2 := by
      field_simp [hh₀.ne']
    have hsum : (∑ i : Fin N, (α₀ i / h₀ * h₀) ^ 2 / (2 * (i : ℝ) + 3)) =
        ∑ i : Fin N, (α₀ i) ^ 2 / (2 * (i : ℝ) + 3) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [div_mul_cancel₀ _ hh₀.ne']
    rw [hq, hsum]
  · ext i
    simp [piAlphaRecon_apply, alphaRecon_def, div_mul_cancel₀ _ hh₀.ne']

/-- Steady-state consistency of reconstructed depths $\widehat{h}_{k+1/2}^\pm$: when the left and
right interface equilibrium variables coincide ($E^+ = E^-$, $q^+ = q^-$, $c^+ = c^-$) and both
$\widehat{h}^+, \widehat{h}^-$ solve the shared-$Z_{k+1/2}$ depth equation on the same flow branch
(both supercritical $\le h_{\mathrm{crit}}$, both subcritical $\ge h_{\mathrm{crit}}$, or both at
lake-at-rest $q = 0, c = 0$ with $0 < g$), they are equal. -/
theorem isDepthRoot_eq_of_same_branch {N : ℕ} {g E q calP : ℝ} {c : Fin N → ℝ} {Zval h₁ h₂ : ℝ}
    (hr₁ : IsDepthRoot g E q calP c Zval h₁) (hr₂ : IsDepthRoot g E q calP c Zval h₂)
    (hbranch :
      (q = 0 ∧ c = 0 ∧ 0 < g) ∨
      (∃ hCrit : ℝ, q ≠ 0 ∧ 0 < hCrit ∧ depthEnergyDeriv g q c hCrit = 0 ∧
        ((h₁ ≤ hCrit ∧ h₂ ≤ hCrit) ∨ (hCrit ≤ h₁ ∧ hCrit ≤ h₂)))) :
    h₁ = h₂ := by
  rcases hbranch with ⟨rfl, rfl, hg⟩ | ⟨hCrit, hq, hhCrit, hderiv0, hle | hge⟩
  · exact ((isDepthRoot_zero_vel_iff hg E calP Zval h₁).mp hr₁).2.trans
      ((isDepthRoot_zero_vel_iff hg E calP Zval h₂).mp hr₂).2.symm
  · exact eq_of_isDepthRoot_supercritical hq c Zval hhCrit hderiv0 hr₁ hr₂ hle.1 hle.2
  · exact eq_of_isDepthRoot_subcritical hq c Zval hhCrit hderiv0 hr₁ hr₂ hge.1 hge.2

/-- Steady-state consistency of $\widehat{\alpha}_{k+1/2}^\pm$ under the same conditions as
`isDepthRoot_eq_of_same_branch`. -/
theorem piAlphaRecon_eq_of_steady_branch {N : ℕ} {g E q calP : ℝ} {E_mom calP_mom : Fin N → ℝ}
    {Zval h₁ h₂ : ℝ}
    (hr₁ : IsDepthRoot g E q calP (fun i ↦ E_mom i + calP_mom i) Zval h₁)
    (hr₂ : IsDepthRoot g E q calP (fun i ↦ E_mom i + calP_mom i) Zval h₂)
    (hbranch :
      (q = 0 ∧ (fun i ↦ E_mom i + calP_mom i) = 0 ∧ 0 < g) ∨
      (∃ hCrit : ℝ, q ≠ 0 ∧ 0 < hCrit ∧
        depthEnergyDeriv g q (fun i ↦ E_mom i + calP_mom i) hCrit = 0 ∧
        ((h₁ ≤ hCrit ∧ h₂ ≤ hCrit) ∨ (hCrit ≤ h₁ ∧ hCrit ≤ h₂)))) :
    piAlphaRecon E_mom calP_mom h₁ = piAlphaRecon E_mom calP_mom h₂ := by
  rw [isDepthRoot_eq_of_same_branch hr₁ hr₂ hbranch]

end DepthRecovery

end Papers.arxiv_2505_23144
