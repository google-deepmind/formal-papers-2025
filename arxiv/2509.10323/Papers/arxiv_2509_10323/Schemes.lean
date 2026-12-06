module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hélène Hivert and Tino Laidin,
   "Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal
   Hamilton-Jacobi limit", arXiv:2509.10323 (v1), https://arxiv.org/abs/2509.10323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic-Preserving and Limit Schemes for the Large-Deviation BGK Equation

This module formalizes the continuous Hopf–Cole framework, uniform space-time-velocity meshes,
discrete velocity quadrature and Gaussian normalization constant estimates, conservative position
linear interpolation with its Lipschitz error bound, all semi-discrete and fully discrete
asymptotic-preserving (AP) and limit schemes, the explicit upwind reference scheme, and the
initial-data regularity assumptions from `arXiv:2509.10323v1`.

## Main declarations

- **Continuous kinetic & Hopf–Cole definitions**: `scaledMaxwellian`, `hopfColeTransform`,
  `invHopfCole`, `contGaussianConst`, `contGaussianConst_eq_sqrt`, `contGaussianConst_pos`.
- **Meshes, discrete velocity quadrature, and Gaussian error**: `posNode`, `velNode`, `timeNode`,
  `velQuad`, `discGaussianConst`, `summable_discGaussianConst`, `dv_le_discGaussianConst`,
  `abs_discGaussianConst_sub_sqrt_le`, `max_le_discGaussianConst`,
  `half_sqrt_le_discGaussianConst`, `abs_mul_log_discGaussianConst_le`,
  `tendsto_mul_log_discGaussianConst`.
- **Position linear interpolation**: `shiftIndex`, `footIndex`, `interpWeight`,
  `transportInterp`, `interpWeight_nonneg`, `interpWeight_lt_one`, `min_le_transportInterp`,
  `transportInterp_le_max`, `transportInterp_mono`, `transportInterp_add_const`,
  `transportInterp_shift`, `transportInterp_const_pos`, `abs_sub_transportInterp_le`,
  `abs_sub_transportInterp_le_two_mul`.
- **Discrete infimum helpers**: `bddBelow_of_quadratic_lower_bound`,
  `exists_ciInf_eq_of_quadratic_lower_bound`.
- **Numerical schemes**: `semiTimeMin`, `semiTimeStepMu`, `semiTimeCapM`, `semiTimeStepPhi`,
  `invHopfCole_semiTimeStepMu`, `invHopfCole_semiTimeStepPhi`,
  `integral_invHopfCole_semiTimeStepPhi_eq`, `semiTimeStepMu_equilibrium`,
  `semiTimeStepPhi_equilibrium`, `semiTVMin`, `semiTVStepMu`, `semiTVCapM`, `semiTVStepPhi`,
  `semiTVInitMu`, `semiTVInitPhi`, `semiTVPhi`, `semiTVMu`, `invHopfCole_semiTVStepMu`,
  `invHopfCole_semiTVStepPhi`, `fullMin`, `fullStepMu`, `fullCapM`, `fullStepPhi`, `fullInitMu`,
  `fullInitPhi`, `fullAPPhi`, `fullAPMu`, `invHopfCole_fullStepMu`, `invHopfCole_fullStepPhi`,
  `limitSemiTVStepMu`, `limitSemiTVStepPhi`, `limitSemiTVPhi`, `limitSemiTVMu`, `limitFullStepMu`,
  `limitFullStepPhi`, `limitFullPhi`, `limitFullMu`, `upwindTransportDiff`, `naiveKineticStep`,
  `naiveHopfCole`, `benchmarkInitData`.
- **Initial-data predicates**: `IsKineticInitData`, `SatisfiesInitBounds`,
  `SatisfiesDiscInitBounds`, `satisfiesInitBounds_semiTVInitMu`,
  `satisfiesDiscInitBounds_fullInitMu`.

## Source correspondence

- `article_APNLHJ.tex`:
  - Section 1:
    `scaledMaxwellian`, `hopfColeTransform`.
  - Section 2.1:
    `contGaussianConst`, `invHopfCole`, `posNode`, `velNode`, `timeNode`, `velQuad`,
    `discGaussianConst`, `abs_discGaussianConst_sub_sqrt_le`, `shiftIndex`, `footIndex`,
    `interpWeight`, `transportInterp`, `semiTime*`, `invHopfCole_semiTimeStep*`,
    `semiTimeStep*_equilibrium`, `semiTV*`, `full*`.
  - Section 2.2: `IsKineticInitData`,
    `SatisfiesInitBounds`, `SatisfiesDiscInitBounds`, `limitFull*`.
  - Section 3: `limitSemiTV*`.
  - Section 5.2: `abs_sub_transportInterp_le_two_mul`.
  - Section 6: `benchmarkInitData`,
    `upwindTransportDiff`, `naiveKineticStep`, `naiveHopfCole`.

## Formalization Notes

- In `\label{eq:initFull}`, the source prints `\varphi_{ij}^{\ep,0}(x) = \varphi_\tin(x_i, v_j)`
  with a redundant `(x)` argument on the left-hand side; `fullInitPhi` omits `(x)`.
- In `\label{eq:boundInitMu}`, the source writes `|\mu_{\tin} + \ep \ln(c^\ep_\Dv)| \le M`
  suppressing the spatial argument `x` (or grid index `i`); `SatisfiesInitBounds` and
  `SatisfiesDiscInitBounds` enforce the bound uniformly over all `x : ℝ` and `i : ℤ`.
- In `\label{eq:InitDataNum}`, the source prints `\varphi_{\tin}(t, x, v)` with a stray `t`
  argument; `benchmarkInitData` depends only on `(x_star, v_star, x, v)`.
- In `\label{eq:interpolation}`, the weights `\alpha_j` and `1 - \alpha_j` in
  `\alpha_j \varphi_{i_j, j} + (1 - \alpha_j) \varphi_{i_j - 1, j}` correspond to evaluating linear
  interpolation at `(i_j - (1 - \alpha_j))\Delta x` rather than `x_i - \Delta t\, v_j =
  (i_j - \alpha_j)\Delta x`; we match `\label{eq:interpolation}` verbatim in `transportInterp`,
  and since both points lie in `[x_{i_j - 1}, x_{i_j}]`, the Lipschitz error bound `≤ L Δx ≤ 2 L Δx`
  still holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_10323

open NumericalAnalysis

section ContinuousBGK


/-- One-dimensional rescaled Maxwellian $\mathcal{M}^\varepsilon(v) =
(2\varepsilon\pi)^{-1/2} \exp(-v^2 / (2\varepsilon))$. -/
def scaledMaxwellian (ε v : ℝ) : ℝ :=
  (2 * ε * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / (2 * ε))

lemma scaledMaxwellian_def :
    scaledMaxwellian =
      fun ε v ↦ (2 * ε * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / (2 * ε)) := by
  funext ε v; rw [scaledMaxwellian]

@[simp, grind =] lemma scaledMaxwellian_apply (ε v : ℝ) :
    scaledMaxwellian ε v = (2 * ε * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-v ^ 2 / (2 * ε)) := by
  rw [scaledMaxwellian]

lemma scaledMaxwellian_pos {ε : ℝ} (hε : 0 < ε) (v : ℝ) : 0 < scaledMaxwellian ε v := by
  rw [scaledMaxwellian_apply]
  have hbase : 0 < 2 * ε * Real.pi := mul_pos (mul_pos two_pos hε) Real.pi_pos
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Hopf–Cole transform $\varphi = -\varepsilon \ln f$. -/
def hopfColeTransform (ε f : ℝ) : ℝ := -ε * Real.log f

lemma hopfColeTransform_def : hopfColeTransform = fun ε f ↦ -ε * Real.log f := by
  funext ε f; rw [hopfColeTransform]

@[simp, grind =] lemma hopfColeTransform_apply (ε f : ℝ) :
    hopfColeTransform ε f = -ε * Real.log f := by rw [hopfColeTransform]

/-- Inverse Hopf–Cole transform $f = \exp(-\varphi / \varepsilon)$. -/
def invHopfCole (ε φ : ℝ) : ℝ := Real.exp (-φ / ε)

lemma invHopfCole_def : invHopfCole = fun ε φ ↦ Real.exp (-φ / ε) := by
  funext ε φ; rw [invHopfCole]

@[simp, grind =] lemma invHopfCole_apply (ε φ : ℝ) :
    invHopfCole ε φ = Real.exp (-φ / ε) := by rw [invHopfCole]

lemma invHopfCole_pos (ε φ : ℝ) : 0 < invHopfCole ε φ := Real.exp_pos _

lemma hopfColeTransform_invHopfCole {ε : ℝ} (hε : ε ≠ 0) (φ : ℝ) :
    hopfColeTransform ε (invHopfCole ε φ) = φ := by
  simp only [hopfColeTransform_apply, invHopfCole_apply, Real.log_exp]
  field_simp

lemma invHopfCole_hopfColeTransform {ε f : ℝ} (hε : ε ≠ 0) (hf : 0 < f) :
    invHopfCole ε (hopfColeTransform ε f) = f := by
  simp only [invHopfCole_apply, hopfColeTransform_apply]
  have harg : -(-ε * Real.log f) / ε = Real.log f := by field_simp
  rw [harg, Real.exp_log hf]

/-- Continuous 1D Gaussian normalization integral
$c^\varepsilon = \int_{\mathbb{R}} \exp(-v^2 / (2\varepsilon))\,dv$. -/
def contGaussianConst (ε : ℝ) : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * ε))

lemma contGaussianConst_def :
    contGaussianConst = fun ε ↦ ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * ε)) := by
  funext ε; rw [contGaussianConst]

@[simp, grind =] lemma contGaussianConst_apply (ε : ℝ) :
    contGaussianConst ε = ∫ v : ℝ, Real.exp (-v ^ 2 / (2 * ε)) := by rw [contGaussianConst]

/-- For `0 < ε`, the continuous Gaussian integral equals `√(2 * π * ε)`. -/
theorem contGaussianConst_eq_sqrt {ε : ℝ} (hε : 0 < ε) :
    contGaussianConst ε = Real.sqrt (2 * Real.pi * ε) := by
  have hfun : (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * ε))) =
      fun v : ℝ ↦ Real.exp (-(1 / (2 * ε)) * v ^ 2) := by
    ext v; congr 1; ring
  rw [contGaussianConst_apply, hfun, integral_gaussian]
  congr 1
  field_simp

/-- Positivity of `contGaussianConst ε` for `0 < ε`. -/
theorem contGaussianConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < contGaussianConst ε := by
  rw [contGaussianConst_eq_sqrt hε]
  exact Real.sqrt_pos.mpr (by positivity)

end ContinuousBGK

section MeshesAndQuadrature

/-- Spatial grid node $x_i = i\,\Delta x$. -/
def posNode (dx : ℝ) (i : ℤ) : ℝ := uniformGridNode dx i
lemma posNode_def : posNode = fun dx i ↦ uniformGridNode dx i := by funext dx i; rw [posNode]
@[simp, grind =] lemma posNode_apply (dx : ℝ) (i : ℤ) :
    posNode dx i = uniformGridNode dx i := by rw [posNode]

/-- Velocity grid node $v_j = j\,\Delta v$. -/
def velNode (dv : ℝ) (j : ℤ) : ℝ := uniformGridNode dv j
lemma velNode_def : velNode = fun dv j ↦ uniformGridNode dv j := by funext dv j; rw [velNode]
@[simp, grind =] lemma velNode_apply (dv : ℝ) (j : ℤ) :
    velNode dv j = uniformGridNode dv j := by rw [velNode]
lemma velNode_zero (dv : ℝ) : velNode dv 0 = 0 := by simp
lemma velNode_neg (dv : ℝ) (j : ℤ) : velNode dv (-j) = -velNode dv j := by
  simp [uniformGridNode_apply]

/-- Temporal grid node $t^n = n\,\Delta t$. -/
def timeNode (dt : ℝ) (n : ℕ) : ℝ := uniformTimeNode dt n
lemma timeNode_def : timeNode = fun dt n ↦ uniformTimeNode dt n := by funext dt n; rw [timeNode]
@[simp, grind =] lemma timeNode_apply (dt : ℝ) (n : ℕ) :
    timeNode dt n = uniformTimeNode dt n := by rw [timeNode]

/-- Discrete velocity quadrature $\langle u \rangle_{\Delta v} =
\sum_{j \in \mathbb{Z}} u_j \Delta v$. -/
def velQuad (dv : ℝ) (u : ℤ → ℝ) : ℝ := ∑' j : ℤ, u j * dv
lemma velQuad_def : velQuad = fun dv u ↦ ∑' j : ℤ, u j * dv := by funext dv u; rw [velQuad]
@[simp, grind =] lemma velQuad_apply (dv : ℝ) (u : ℤ → ℝ) :
    velQuad dv u = ∑' j : ℤ, u j * dv := by rw [velQuad]

lemma velQuad_nonneg {dv : ℝ} (hdv : 0 ≤ dv) {u : ℤ → ℝ} (hu : ∀ j, 0 ≤ u j) :
    0 ≤ velQuad dv u := by
  rw [velQuad_apply]
  exact tsum_nonneg fun j ↦ mul_nonneg (hu j) hdv

lemma velQuad_mono {dv : ℝ} (hdv : 0 ≤ dv) {u w : ℤ → ℝ}
    (hu : Summable fun j ↦ u j * dv) (hw : Summable fun j ↦ w j * dv)
    (h : ∀ j, u j ≤ w j) : velQuad dv u ≤ velQuad dv w := by
  rw [velQuad_apply, velQuad_apply]
  exact hu.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_right (h j) hdv) hw

lemma velQuad_const_mul (dv c : ℝ) (u : ℤ → ℝ) :
    velQuad dv (fun j ↦ c * u j) = c * velQuad dv u := by
  simp only [velQuad_apply, mul_assoc, tsum_mul_left]

lemma velQuad_add {dv : ℝ} {u w : ℤ → ℝ}
    (hu : Summable fun j ↦ u j * dv) (hw : Summable fun j ↦ w j * dv) :
    velQuad dv (fun j ↦ u j + w j) = velQuad dv u + velQuad dv w := by
  simp only [velQuad_apply, add_mul]
  exact hu.tsum_add hw

lemma le_velQuad_of_nonneg {dv : ℝ} (hdv : 0 ≤ dv) {u : ℤ → ℝ}
    (hu_sum : Summable fun j ↦ u j * dv) (hu_nonneg : ∀ j, 0 ≤ u j) (j₀ : ℤ) :
    u j₀ * dv ≤ velQuad dv u := by
  rw [velQuad_apply]
  exact hu_sum.le_tsum j₀ fun j _ ↦ mul_nonneg (hu_nonneg j) hdv

/-- Discrete Gaussian normalization constant
$c^\varepsilon_{\Delta v} = \sum_{j \in \mathbb{Z}} \exp(-v_j^2 / (2\varepsilon))\,\Delta v$. -/
def discGaussianConst (ε dv : ℝ) : ℝ :=
  velQuad dv (fun j ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε)))

lemma discGaussianConst_def :
    discGaussianConst =
      fun ε dv ↦ velQuad dv (fun j ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε))) := by
  funext ε dv; rw [discGaussianConst]

@[simp, grind =] lemma discGaussianConst_apply (ε dv : ℝ) :
    discGaussianConst ε dv =
      velQuad dv (fun j ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε))) := by
  rw [discGaussianConst]

private lemma antitoneOn_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]) hxy) hb.le

private lemma summable_nat_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ ↦ Real.exp (-b * (n : ℝ) ^ 2)) :=
  (antitoneOn_exp_neg_mul_sq hb).summable_of_integrableOn_Ioi_zero
    ((integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb) fun _ _ ↦ (Real.exp_pos _).le

private lemma summable_int_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Summable (fun j : ℤ ↦ Real.exp (-b * (j : ℝ) ^ 2)) := by
  refine Summable.of_nat_of_neg_add_one (summable_nat_exp_neg_mul_sq hb) ?_
  have hshift : (fun n : ℕ ↦ Real.exp (-b * ((-(n + 1 : ℤ) : ℤ) : ℝ) ^ 2)) =
      fun n : ℕ ↦ Real.exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    ext n; congr 1; push_cast; ring
  rw [hshift]
  exact (summable_nat_add_iff 1).2 (summable_nat_exp_neg_mul_sq hb)

/-- Summability of the series defining `discGaussianConst ε dv` for `0 < ε` and `dv ≠ 0`. -/
theorem summable_discGaussianConst {ε dv : ℝ} (hε : 0 < ε) (hdv : dv ≠ 0) :
    Summable (fun j : ℤ ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * dv) := by
  have hb : 0 < dv ^ 2 / (2 * ε) := div_pos (sq_pos_of_ne_zero hdv) (mul_pos two_pos hε)
  have hfun : (fun j : ℤ ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * dv) =
      fun j : ℤ ↦ Real.exp (-(dv ^ 2 / (2 * ε)) * (j : ℝ) ^ 2) * dv := by
    ext j; simp only [velNode_apply, uniformGridNode_apply]; congr 2; ring
  rw [hfun]
  exact (summable_int_exp_neg_mul_sq hb).mul_right dv

/-- Lower bound `dv ≤ discGaussianConst ε dv` from the `j = 0` term. -/
theorem dv_le_discGaussianConst {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    dv ≤ discGaussianConst ε dv := by
  have hle := le_velQuad_of_nonneg hdv.le (summable_discGaussianConst hε hdv.ne')
    (fun j ↦ (Real.exp_pos _).le) 0
  simpa only [discGaussianConst_apply, velNode_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, one_mul] using hle

theorem discGaussianConst_pos {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    0 < discGaussianConst ε dv :=
  lt_of_lt_of_le hdv (dv_le_discGaussianConst hε hdv)

private lemma integral_Ioi_le_tsum_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) ≤
      ∑' n : ℕ, Real.exp (-b * (n : ℝ) ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2)
  have hanti : AntitoneOn g (Set.Ici 0) := antitoneOn_exp_neg_mul_sq hb
  have hsum : Summable (fun n : ℕ ↦ g n) := summable_nat_exp_neg_mul_sq hb
  have hint : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb
  refine le_of_tendsto ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint
    Filter.tendsto_id).comp tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun n : ℕ ↦ ?_)
  have hcmp : ∫ x in (0 : ℝ)..(n : ℝ), g x ≤ ∑ i ∈ Finset.range n, g i := by
    have h0 : AntitoneOn g (Set.Icc (0 : ℝ) (0 + (n : ℕ))) :=
      hanti.mono Set.Icc_subset_Ici_self
    simpa only [zero_add] using AntitoneOn.integral_le_sum (x₀ := (0 : ℝ)) (a := n) h0
  exact hcmp.trans (hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ (Real.exp_pos _).le)

/-- Gaussian quadrature error bound: for `0 < ε` and `0 < dv`,
`|discGaussianConst ε dv - Real.sqrt (2 * Real.pi * ε)| ≤ dv`. -/
theorem abs_discGaussianConst_sub_sqrt_le {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    |discGaussianConst ε dv - Real.sqrt (2 * Real.pi * ε)| ≤ dv := by
  let b : ℝ := dv ^ 2 / (2 * ε)
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero hdv.ne') (mul_pos two_pos hε)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2)
  have hsum_nat : Summable (fun n : ℕ ↦ g n) := summable_nat_exp_neg_mul_sq hb
  have hsum_nat_succ : Summable (fun n : ℕ ↦ g (n + 1 : ℕ)) :=
    (summable_nat_add_iff 1).2 hsum_nat
  have hdisc : discGaussianConst ε dv = dv * ((∑' n : ℕ, g n) + ∑' n : ℕ, g (n + 1 : ℕ)) := by
    have hfun : (fun j : ℤ ↦ Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * dv) =
        fun j : ℤ ↦ dv * g j := by
      ext j
      simp only [velNode_apply, uniformGridNode_apply, g, b]
      rw [mul_comm _ dv]
      congr 2; ring
    have hneg : ∀ n : ℕ, g ((-(n + 1 : ℤ) : ℤ) : ℝ) = g (n + 1 : ℕ) := by
      intro n; simp only [g]; congr 2; push_cast; ring
    have hsum_neg' : Summable (fun n : ℕ ↦ g ((-(n + 1 : ℤ) : ℤ) : ℝ)) := by
      simpa only [hneg] using hsum_nat_succ
    have hsplit_int : ∑' j : ℤ, g (j : ℝ) =
        (∑' n : ℕ, g (n : ℝ)) + ∑' n : ℕ, g ((-(n + 1 : ℤ) : ℤ) : ℝ) :=
      tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ g (j : ℝ)) hsum_nat hsum_neg'
    have hneg_tsum : ∑' n : ℕ, g ((-(n + 1 : ℤ) : ℤ) : ℝ) = ∑' n : ℕ, g (n + 1 : ℕ) :=
      tsum_congr hneg
    rw [discGaussianConst_apply, velQuad_apply, hfun, tsum_mul_left, hsplit_int, hneg_tsum]
  let I : ℝ := ∫ x in Set.Ioi (0 : ℝ), g x
  have hI_eq : dv * I = Real.sqrt (2 * Real.pi * ε) / 2 := by
    have hI_val : I = Real.sqrt (Real.pi / b) / 2 := by
      simpa [I, g] using integral_gaussian_Ioi b
    rw [hI_val]
    have hsq_pos : 0 ≤ 2 * Real.pi * ε := by positivity
    have hmul : dv ^ 2 * (Real.pi / b) = 2 * Real.pi * ε := by
      dsimp only [b]; field_simp [hdv.ne', hε.ne']
    calc
      dv * (Real.sqrt (Real.pi / b) / 2) = (Real.sqrt (dv ^ 2) * Real.sqrt (Real.pi / b)) / 2 := by
          rw [Real.sqrt_sq hdv.le]; ring
      _ = Real.sqrt (dv ^ 2 * (Real.pi / b)) / 2 := by
          rw [← Real.sqrt_mul (sq_nonneg dv)]
      _ = Real.sqrt (2 * Real.pi * ε) / 2 := by rw [hmul]
  have hanti : AntitoneOn g (Set.Ici 0) := antitoneOn_exp_neg_mul_sq hb
  have hint : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb
  have h_upper : ∑' n : ℕ, g (n + 1 : ℕ) ≤ I :=
    hanti.tsum_add_one_le_integral hint fun _ _ ↦ (Real.exp_pos _).le
  have h_lower : I ≤ ∑' n : ℕ, g n := integral_Ioi_le_tsum_exp_neg_mul_sq hb
  have h_split : ∑' n : ℕ, g (n : ℝ) = g ((0 : ℕ) : ℝ) + ∑' n : ℕ, g ((n + 1 : ℕ) : ℝ) :=
    Summable.tsum_eq_zero_add hsum_nat
  have hg0 : g ((0 : ℕ) : ℝ) = 1 := by simp [g]
  rw [hg0] at h_split
  rw [hdisc]
  have hsub : dv * ((∑' n : ℕ, g n) + ∑' n : ℕ, g (n + 1 : ℕ)) - Real.sqrt (2 * Real.pi * ε) =
      dv * ((∑' n : ℕ, g n - I) + (∑' n : ℕ, g (n + 1 : ℕ) - I)) := by
    linarith [hI_eq]
  rw [hsub, abs_le]
  constructor <;> nlinarith [hdv.le, h_upper, h_lower, h_split]

/-- Lower bound `max dv (√(2π ε) - dv) ≤ discGaussianConst ε dv`. -/
theorem max_le_discGaussianConst {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    max dv (Real.sqrt (2 * Real.pi * ε) - dv) ≤ discGaussianConst ε dv := by
  refine max_le (dv_le_discGaussianConst hε hdv) ?_
  linarith [(abs_le.mp (abs_discGaussianConst_sub_sqrt_le hε hdv)).1]

/-- Uniform lower bound `(1 / 2) * √(2π ε) ≤ discGaussianConst ε dv`. -/
theorem half_sqrt_le_discGaussianConst {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * ε) ≤ discGaussianConst ε dv := by
  have hmax := max_le_discGaussianConst hε hdv
  linarith [le_max_left dv (Real.sqrt (2 * Real.pi * ε) - dv),
    le_max_right dv (Real.sqrt (2 * Real.pi * ε) - dv)]

/-- Upper bound `discGaussianConst ε dv ≤ √(2π ε) + dv` for `0 < ε` and `0 < dv`. -/
theorem discGaussianConst_le_sqrt_add {ε dv : ℝ} (hε : 0 < ε) (hdv : 0 < dv) :
    discGaussianConst ε dv ≤ Real.sqrt (2 * Real.pi * ε) + dv := by
  linarith [(abs_le.mp (abs_discGaussianConst_sub_sqrt_le hε hdv)).2]

/-- Uniform bound on `|ε * log (discGaussianConst ε dv)|` for `ε ∈ (0, 1]`. -/
theorem abs_mul_log_discGaussianConst_le {dv : ℝ} (hdv : 0 < dv) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    |ε * Real.log (discGaussianConst ε dv)| ≤
      ε * max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)| := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2
  have hc_pos : 0 < discGaussianConst ε dv := discGaussianConst_pos hε0 hdv
  have hc_lo : dv ≤ discGaussianConst ε dv := dv_le_discGaussianConst hε0 hdv
  have hc_hi : discGaussianConst ε dv ≤ Real.sqrt (2 * Real.pi) + dv := by
    refine (discGaussianConst_le_sqrt_add hε0 hdv).trans ?_
    have hmul : 2 * Real.pi * ε ≤ 2 * Real.pi := by
      nlinarith [Real.pi_pos]
    gcongr
  have hlog_lo : Real.log dv ≤ Real.log (discGaussianConst ε dv) :=
    Real.log_le_log hdv hc_lo
  have hlog_hi : Real.log (discGaussianConst ε dv) ≤ Real.log (Real.sqrt (2 * Real.pi) + dv) :=
    Real.log_le_log hc_pos hc_hi
  have hlog_abs : |Real.log (discGaussianConst ε dv)| ≤
      max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)| := by
    rw [abs_le]
    constructor
    · have hneg1 : -max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)| ≤ -|Real.log dv| :=
        neg_le_neg (le_max_left _ _)
      have hneg2 : -|Real.log dv| ≤ Real.log dv := neg_abs_le _
      linarith
    · exact hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))
  rw [abs_mul, abs_of_pos hε0]
  exact mul_le_mul_of_nonneg_left hlog_abs hε0.le

/-- Asymptotic vanishing `ε * log (discGaussianConst ε dv) → 0` as `ε → 0⁺`. -/
theorem tendsto_mul_log_discGaussianConst {dv : ℝ} (hdv : 0 < dv) :
    Filter.Tendsto (fun ε ↦ ε * Real.log (discGaussianConst ε dv))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
  have h_bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖ε * Real.log (discGaussianConst ε dv)‖ ≤ ε * C := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT one_pos
    filter_upwards [hmem] with ε hε
    rw [Real.norm_eq_abs]
    exact abs_mul_log_discGaussianConst_le hdv ⟨hε.1, hε.2.le⟩
  have h_tend : Filter.Tendsto (fun ε : ℝ ↦ ε * C) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have ht : Filter.Tendsto (fun ε : ℝ ↦ ε * C) (nhds (0 : ℝ)) (nhds (0 * C)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend
  simpa only [sub_zero, norm_norm] using h_bound

end MeshesAndQuadrature

section Interpolation

/-- Integer shift index $\beta_j = \lfloor v_j \Delta t / \Delta x \rfloor$. -/
def shiftIndex (dt dx dv : ℝ) (j : ℤ) : ℤ := ⌊velNode dv j * (dt / dx)⌋

lemma shiftIndex_def : shiftIndex = fun dt dx dv j ↦ ⌊velNode dv j * (dt / dx)⌋ := by
  funext dt dx dv j; rw [shiftIndex]

@[simp, grind =] lemma shiftIndex_apply (dt dx dv : ℝ) (j : ℤ) :
    shiftIndex dt dx dv j = ⌊velNode dv j * (dt / dx)⌋ := by rw [shiftIndex]

/-- Foot index $i_j = i - \beta_j$. -/
def footIndex (dt dx dv : ℝ) (i j : ℤ) : ℤ := i - shiftIndex dt dx dv j

lemma footIndex_def : footIndex = fun dt dx dv i j ↦ i - shiftIndex dt dx dv j := by
  funext dt dx dv i j; rw [footIndex]

@[simp, grind =] lemma footIndex_apply (dt dx dv : ℝ) (i j : ℤ) :
    footIndex dt dx dv i j = i - shiftIndex dt dx dv j := by rw [footIndex]

/-- Fractional interpolation weight $\alpha_j = v_j \Delta t / \Delta x - \beta_j \in [0, 1)$. -/
def interpWeight (dt dx dv : ℝ) (j : ℤ) : ℝ :=
  velNode dv j * (dt / dx) - (shiftIndex dt dx dv j : ℝ)

lemma interpWeight_def :
    interpWeight = fun dt dx dv j ↦ velNode dv j * (dt / dx) - (shiftIndex dt dx dv j : ℝ) := by
  funext dt dx dv j; rw [interpWeight]

@[simp, grind =] lemma interpWeight_apply (dt dx dv : ℝ) (j : ℤ) :
    interpWeight dt dx dv j = velNode dv j * (dt / dx) - (shiftIndex dt dx dv j : ℝ) := by
  rw [interpWeight]

/-- Conservative linear interpolation operator along characteristics:
$\overline{\varphi}_{i_j, j} = \alpha_j \varphi_{i_j, j} + (1 - \alpha_j)\varphi_{i_j - 1, j}$. -/
def transportInterp (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  interpWeight dt dx dv j * φ (footIndex dt dx dv i j) j +
    (1 - interpWeight dt dx dv j) * φ (footIndex dt dx dv i j - 1) j

lemma transportInterp_def :
    transportInterp = fun dt dx dv φ i j ↦
      interpWeight dt dx dv j * φ (footIndex dt dx dv i j) j +
        (1 - interpWeight dt dx dv j) * φ (footIndex dt dx dv i j - 1) j := by
  funext dt dx dv φ i j; rw [transportInterp]

@[simp, grind =] lemma transportInterp_apply (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    transportInterp dt dx dv φ i j =
      interpWeight dt dx dv j * φ (footIndex dt dx dv i j) j +
        (1 - interpWeight dt dx dv j) * φ (footIndex dt dx dv i j - 1) j := by
  rw [transportInterp]

lemma interpWeight_nonneg (dt dx dv : ℝ) (j : ℤ) : 0 ≤ interpWeight dt dx dv j := by
  simp only [interpWeight_apply, shiftIndex_apply, sub_nonneg]
  exact Int.floor_le _

lemma interpWeight_lt_one (dt dx dv : ℝ) (j : ℤ) : interpWeight dt dx dv j < 1 := by
  simp only [interpWeight_apply, shiftIndex_apply, sub_lt_iff_lt_add']
  exact Int.lt_floor_add_one _

lemma interpWeight_le_one (dt dx dv : ℝ) (j : ℤ) : interpWeight dt dx dv j ≤ 1 :=
  (interpWeight_lt_one dt dx dv j).le

lemma one_sub_interpWeight_pos (dt dx dv : ℝ) (j : ℤ) : 0 < 1 - interpWeight dt dx dv j :=
  sub_pos.mpr (interpWeight_lt_one dt dx dv j)

lemma one_sub_interpWeight_nonneg (dt dx dv : ℝ) (j : ℤ) : 0 ≤ 1 - interpWeight dt dx dv j :=
  (one_sub_interpWeight_pos dt dx dv j).le

theorem min_le_transportInterp (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    min (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j) ≤
      transportInterp dt dx dv φ i j := by
  have hα0 := interpWeight_nonneg dt dx dv j
  have hα1 := one_sub_interpWeight_nonneg dt dx dv j
  rw [transportInterp_apply]
  nlinarith [min_le_left (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j),
    min_le_right (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j)]

theorem transportInterp_le_max (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i j : ℤ) :
    transportInterp dt dx dv φ i j ≤
      max (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j) := by
  have hα0 := interpWeight_nonneg dt dx dv j
  have hα1 := one_sub_interpWeight_nonneg dt dx dv j
  rw [transportInterp_apply]
  nlinarith [le_max_left (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j),
    le_max_right (φ (footIndex dt dx dv i j) j) (φ (footIndex dt dx dv i j - 1) j)]

theorem transportInterp_mono (dt dx dv : ℝ) {φ ψ : ℤ → ℤ → ℝ} (h : ∀ i j, φ i j ≤ ψ i j)
    (i j : ℤ) : transportInterp dt dx dv φ i j ≤ transportInterp dt dx dv ψ i j := by
  have hα0 := interpWeight_nonneg dt dx dv j
  have hα1 := one_sub_interpWeight_nonneg dt dx dv j
  rw [transportInterp_apply, transportInterp_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ _) hα0)
    (mul_le_mul_of_nonneg_left (h _ _) hα1)

theorem transportInterp_add_const (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (K : ℝ) (i j : ℤ) :
    transportInterp dt dx dv (fun i' j' ↦ φ i' j' + K) i j =
      transportInterp dt dx dv φ i j + K := by
  simp only [transportInterp_apply]; ring

theorem transportInterp_shift (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (k i j : ℤ) :
    transportInterp dt dx dv (fun i' j' ↦ φ (i' + k) j') i j =
      transportInterp dt dx dv φ (i + k) j := by
  simp only [transportInterp_apply, footIndex_apply]; congr 3 <;> ring

theorem transportInterp_const_pos (dt dx dv : ℝ) (g : ℤ → ℝ) (i j : ℤ) :
    transportInterp dt dx dv (fun _ j' ↦ g j') i j = g j := by
  simp only [transportInterp_apply]; ring

/-- Exact representation of the shifted point $x_i - \Delta t\,v_j$ as a convex combination of
the two bracketing spatial grid nodes $x_{i_j}$ and $x_{i_j - 1}$. -/
theorem posNode_sub_dt_mul_velNode_eq {dx : ℝ} (hdx : dx ≠ 0) (dt dv : ℝ) (i j : ℤ) :
    posNode dx i - dt * velNode dv j =
      (1 - interpWeight dt dx dv j) * posNode dx (footIndex dt dx dv i j) +
        interpWeight dt dx dv j * posNode dx (footIndex dt dx dv i j - 1) := by
  simp only [posNode_apply, uniformGridNode_apply, interpWeight_apply, footIndex_apply,
    velNode_apply, Int.cast_sub, Int.cast_one]
  field_simp [hdx]
  ring

/-- Lipschitz interpolation error bound with constant `L * dx`. -/
theorem abs_sub_transportInterp_le {dx : ℝ} (hdx : 0 < dx) (dt dv : ℝ) {L : NNReal}
    {h : ℝ → ℝ} (hh : LipschitzWith L h) (i j : ℤ) :
    |h (posNode dx i - dt * velNode dv j) -
        transportInterp dt dx dv (fun i' _ ↦ h (posNode dx i')) i j| ≤ (L : ℝ) * dx := by
  let α := interpWeight dt dx dv j
  let x₀ := posNode dx i - dt * velNode dv j
  let x₁ := posNode dx (footIndex dt dx dv i j)
  let x₂ := posNode dx (footIndex dt dx dv i j - 1)
  have hα0 : 0 ≤ α := interpWeight_nonneg dt dx dv j
  have hα1 : 0 ≤ 1 - α := one_sub_interpWeight_nonneg dt dx dv j
  have hconv : x₀ = (1 - α) * x₁ + α * x₂ := posNode_sub_dt_mul_velNode_eq hdx.ne' dt dv i j
  have hstep : x₁ - x₂ = dx := by
    simp only [x₁, x₂, posNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
    ring
  have hd1 : |x₀ - x₁| ≤ dx := by
    have h1 : x₀ - x₁ = -α * (x₁ - x₂) := by rw [hconv]; ring
    rw [h1, hstep, abs_mul, abs_neg, abs_of_nonneg hα0, abs_of_pos hdx]
    exact mul_le_of_le_one_left hdx.le (interpWeight_le_one dt dx dv j)
  have hd2 : |x₀ - x₂| ≤ dx := by
    have h2 : x₀ - x₂ = (1 - α) * (x₁ - x₂) := by rw [hconv]; ring
    rw [h2, hstep, abs_mul, abs_of_nonneg hα1, abs_of_pos hdx]
    exact mul_le_of_le_one_left hdx.le (by linarith)
  have hl1 : |h x₀ - h x₁| ≤ (L : ℝ) * dx := by
    have hdist : |h x₀ - h x₁| ≤ (L : ℝ) * |x₀ - x₁| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x₀ x₁
    exact hdist.trans (mul_le_mul_of_nonneg_left hd1 L.coe_nonneg)
  have hl2 : |h x₀ - h x₂| ≤ (L : ℝ) * dx := by
    have hdist : |h x₀ - h x₂| ≤ (L : ℝ) * |x₀ - x₂| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x₀ x₂
    exact hdist.trans (mul_le_mul_of_nonneg_left hd2 L.coe_nonneg)
  have hdiff : h x₀ - transportInterp dt dx dv (fun i' _ ↦ h (posNode dx i')) i j =
      α * (h x₀ - h x₁) + (1 - α) * (h x₀ - h x₂) := by
    simp only [transportInterp_apply, α, x₁, x₂]; ring
  calc
    |h x₀ - transportInterp dt dx dv (fun i' _ ↦ h (posNode dx i')) i j|
        = |α * (h x₀ - h x₁) + (1 - α) * (h x₀ - h x₂)| := by rw [hdiff]
    _ ≤ |α * (h x₀ - h x₁)| + |(1 - α) * (h x₀ - h x₂)| := abs_add_le _ _
    _ = α * |h x₀ - h x₁| + (1 - α) * |h x₀ - h x₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hα1]
    _ ≤ α * ((L : ℝ) * dx) + (1 - α) * ((L : ℝ) * dx) := by gcongr
    _ = (L : ℝ) * dx := by ring

/-- Lipschitz interpolation error bound in the paper's `2 * L * dx` form. -/
theorem abs_sub_transportInterp_le_two_mul {dx : ℝ} (hdx : 0 < dx) (dt dv : ℝ) {L : NNReal}
    {h : ℝ → ℝ} (hh : LipschitzWith L h) (i j : ℤ) :
    |h (posNode dx i - dt * velNode dv j) -
        transportInterp dt dx dv (fun i' _ ↦ h (posNode dx i')) i j| ≤ 2 * (L : ℝ) * dx := by
  have h1 := abs_sub_transportInterp_le hdx dt dv hh i j
  have hLdx : 0 ≤ (L : ℝ) * dx := mul_nonneg L.coe_nonneg hdx.le
  linarith

end Interpolation

section DiscreteInfimum

/-- Any sequence `u : ℤ → ℝ` bounded below by `C + v_j^2 / 2` (`dv ≠ 0`) is bounded below. -/
theorem bddBelow_of_quadratic_lower_bound {dv C : ℝ} {u : ℤ → ℝ}
    (h : ∀ j : ℤ, C + (velNode dv j) ^ 2 / 2 ≤ u j) : BddBelow (Set.range u) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) zero_le_two)) (h j)

/-- For `dv ≠ 0`, any sequence `u : ℤ → ℝ` bounded below by `C + v_j^2 / 2` attains its infimum. -/
theorem exists_ciInf_eq_of_quadratic_lower_bound {dv C : ℝ} (hdv : dv ≠ 0) {u : ℤ → ℝ}
    (h : ∀ j : ℤ, C + (velNode dv j) ^ 2 / 2 ≤ u j) :
    ∃ j₀ : ℤ, (⨅ j : ℤ, u j) = u j₀ := by
  have hdv2 : 0 < dv ^ 2 := sq_pos_of_ne_zero hdv
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (u 0 - C)) / dv ^ 2)
  let J : ℤ := N
  let S : Finset ℤ := Finset.Icc (-J) J
  have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨j₀, hj₀S, hj₀_min⟩ := S.exists_min_image u hS
  refine ⟨j₀, le_antisymm (ciInf_le (bddBelow_of_quadratic_lower_bound h) j₀) ?_⟩
  refine le_ciInf fun j ↦ ?_
  by_cases hj : j ∈ S
  · exact hj₀_min j hj
  · have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj_abs : (J : ℝ) < |(j : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hj | hj
      · have : (J : ℝ) < -(j : ℝ) := by exact_mod_cast (by omega : J < -j)
        exact lt_of_lt_of_le this (neg_le_abs (j : ℝ))
      · have : (J : ℝ) < (j : ℝ) := by exact_mod_cast hj
        exact lt_of_lt_of_le this (le_abs_self (j : ℝ))
    have hN_lt : (2 * (u 0 - C)) / dv ^ 2 < (j : ℝ) ^ 2 := by
      have hJ_nonneg : (0 : ℝ) ≤ (J : ℝ) := by
        have : (0 : ℤ) ≤ J := Int.natCast_nonneg N
        exact_mod_cast this
      have hJ_sq : (J : ℝ) ≤ (J : ℝ) ^ 2 := by
        rcases eq_or_lt_of_le hJ_nonneg with h0 | hpos
        · rw [← h0]; norm_num
        · have h1 : (1 : ℝ) ≤ (J : ℝ) := by
            have h0z : (0 : ℤ) < J := Int.cast_pos.mp hpos
            exact_mod_cast (Int.add_one_le_iff.mpr h0z)
          nlinarith
      have hsq : (J : ℝ) ^ 2 < |(j : ℝ)| ^ 2 := by nlinarith [abs_nonneg (j : ℝ)]
      rw [sq_abs] at hsq
      have hJN : (N : ℝ) = (J : ℝ) := by simp [J]
      linarith
    have hu0_lt : u 0 < u j := by
      have hmul : 2 * (u 0 - C) < (j : ℝ) ^ 2 * dv ^ 2 := (div_lt_iff₀ hdv2).mp hN_lt
      have hvj : (velNode dv j) ^ 2 = (j : ℝ) ^ 2 * dv ^ 2 := by
        simp only [velNode_apply, uniformGridNode_apply]; ring
      linarith [h j]
    exact (hj₀_min 0 h0S).trans hu0_lt.le

end DiscreteInfimum

section NumericalSchemes

/-- Semi-discrete in time auxiliary minimum $m^{\varepsilon, n}_\varphi(x) =
\inf_{v \in \mathbb{R}} \varphi^{\varepsilon, n}(x - \Delta t\, v, v)$. -/
def semiTimeMin (dt : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := ⨅ v : ℝ, φ (x - dt * v) v
lemma semiTimeMin_def : semiTimeMin = fun dt φ x ↦ ⨅ v : ℝ, φ (x - dt * v) v := by
  funext dt φ x; rw [semiTimeMin]
@[simp, grind =] lemma semiTimeMin_apply (dt : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    semiTimeMin dt φ x = ⨅ v : ℝ, φ (x - dt * v) v := by rw [semiTimeMin]

/-- Semi-discrete in time $\mu$-update in $\mathcal{S}^\varepsilon_{\Delta t}$. -/
def semiTimeStepMu (ε dt : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  semiTimeMin dt φ x -
    ε * Real.log (∫ v : ℝ, Real.exp (-(φ (x - dt * v) v - semiTimeMin dt φ x) / ε))
lemma semiTimeStepMu_def :
    semiTimeStepMu = fun ε dt φ x ↦ semiTimeMin dt φ x -
      ε * Real.log (∫ v : ℝ, Real.exp (-(φ (x - dt * v) v - semiTimeMin dt φ x) / ε)) := by
  funext ε dt φ x; rw [semiTimeStepMu]
@[simp, grind =] lemma semiTimeStepMu_apply (ε dt : ℝ) (φ : ℝ → ℝ → ℝ) (x : ℝ) :
    semiTimeStepMu ε dt φ x = semiTimeMin dt φ x -
      ε * Real.log (∫ v : ℝ, Real.exp (-(φ (x - dt * v) v - semiTimeMin dt φ x) / ε)) := by
  rw [semiTimeStepMu]

/-- Semi-discrete in time auxiliary quantity $M^{\varepsilon, n}(x, v)$. -/
def semiTimeCapM (dt : ℝ) (φ : ℝ → ℝ → ℝ) (μNext : ℝ → ℝ) (x v : ℝ) : ℝ :=
  min (φ (x - dt * v) v + dt) (v ^ 2 / 2 + μNext x)
lemma semiTimeCapM_def :
    semiTimeCapM = fun dt φ μNext x v ↦ min (φ (x - dt * v) v + dt) (v ^ 2 / 2 + μNext x) := by
  funext dt φ μNext x v; rw [semiTimeCapM]
@[simp, grind =] lemma semiTimeCapM_apply (dt : ℝ) (φ : ℝ → ℝ → ℝ) (μNext : ℝ → ℝ)
    (x v : ℝ) :
    semiTimeCapM dt φ μNext x v = min (φ (x - dt * v) v + dt) (v ^ 2 / 2 + μNext x) := by
  rw [semiTimeCapM]

/-- Semi-discrete in time $\varphi$-update in $\mathcal{S}^\varepsilon_{\Delta t}$. -/
def semiTimeStepPhi (ε dt : ℝ) (φ : ℝ → ℝ → ℝ) (μNext : ℝ → ℝ) (x v : ℝ) : ℝ :=
  let M := semiTimeCapM dt φ μNext x v
  let c := contGaussianConst ε
  M - ε * Real.log (c * Real.exp (-(φ (x - dt * v) v + dt - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-(v ^ 2 / 2 + μNext x - M) / ε)) + ε * Real.log c
lemma semiTimeStepPhi_def :
    semiTimeStepPhi = fun ε dt φ μNext x v ↦ semiTimeCapM dt φ μNext x v - ε * Real.log
      (contGaussianConst ε * Real.exp (-(φ (x - dt * v) v + dt - semiTimeCapM dt φ μNext x v) / ε)
        + (1 - Real.exp (-dt / ε)) *
          Real.exp (-(v ^ 2 / 2 + μNext x - semiTimeCapM dt φ μNext x v) / ε)) +
      ε * Real.log (contGaussianConst ε) := by
  funext ε dt φ μNext x v; rw [semiTimeStepPhi]
@[simp, grind =] lemma semiTimeStepPhi_apply (ε dt : ℝ) (φ : ℝ → ℝ → ℝ) (μNext : ℝ → ℝ)
    (x v : ℝ) :
    semiTimeStepPhi ε dt φ μNext x v = semiTimeCapM dt φ μNext x v - ε * Real.log
      (contGaussianConst ε * Real.exp (-(φ (x - dt * v) v + dt - semiTimeCapM dt φ μNext x v) / ε)
        + (1 - Real.exp (-dt / ε)) *
          Real.exp (-(v ^ 2 / 2 + μNext x - semiTimeCapM dt φ μNext x v) / ε)) +
      ε * Real.log (contGaussianConst ε) := by rw [semiTimeStepPhi]

private lemma integrable_exp_neg_div_of_quad_lower {ε M : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hmeas : Measurable u) (hlo : ∀ v : ℝ, -M + v ^ 2 / 2 ≤ u v) :
    MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-u v / ε)) := by
  have hb : 0 < 1 / (2 * ε) := by positivity
  refine ((integrable_exp_neg_mul_sq hb).const_mul (Real.exp (M / ε))).mono'
    (hmeas.neg.div_const ε).exp.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr <|
    (div_le_div_of_nonneg_right (by linarith [hlo v] : -u v ≤ M - v ^ 2 / 2) hε.le).trans_eq
      (by field_simp [hε.ne']; ring)

/-- Continuous-velocity exponential reformulation of $\mu^{\varepsilon, n+1}$ (`eq:updateMu`). -/
theorem invHopfCole_semiTimeStepMu {ε dt M : ℝ} (hε : 0 < ε) {φ : ℝ → ℝ → ℝ} {x : ℝ}
    (hmeas : Measurable (fun v : ℝ ↦ φ (x - dt * v) v))
    (hlo : ∀ v : ℝ, -M + v ^ 2 / 2 ≤ φ (x - dt * v) v) :
    invHopfCole ε (semiTimeStepMu ε dt φ x) = ∫ v : ℝ, invHopfCole ε (φ (x - dt * v) v) := by
  let u : ℝ → ℝ := fun v ↦ φ (x - dt * v) v
  let m := semiTimeMin dt φ x
  let Q := ∫ v : ℝ, invHopfCole ε (u v)
  have hint : MeasureTheory.Integrable (fun v : ℝ ↦ invHopfCole ε (u v)) := by
    simpa only [invHopfCole_apply] using integrable_exp_neg_div_of_quad_lower hε hmeas hlo
  have hQ_pos : 0 < Q := by
    have hsupp : Function.support (fun v ↦ invHopfCole ε (u v)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun v ↦ Function.mem_support.mpr (invHopfCole_pos ε (u v)).ne'
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun v ↦ (invHopfCole_pos ε (u v)).le) hint, hsupp]
    simp
  have hconst_int : ∫ v : ℝ, Real.exp (-(u v - m) / ε) = Real.exp (m / ε) * Q := by
    have hfun : (fun v : ℝ ↦ Real.exp (-(u v - m) / ε)) =
        fun v : ℝ ↦ Real.exp (m / ε) * invHopfCole ε (u v) := by
      ext v; simp only [invHopfCole_apply, ← Real.exp_add]; congr 1; ring
    rw [hfun, MeasureTheory.integral_const_mul]
  change Real.exp (-(m - ε * Real.log (∫ v : ℝ, Real.exp (-(u v - m) / ε))) / ε) = Q
  rw [hconst_int, show -(m - ε * Real.log (Real.exp (m / ε) * Q)) / ε =
      -(m / ε) + Real.log (Real.exp (m / ε) * Q) by field_simp [hε.ne']; ring,
    Real.exp_add, Real.exp_log (mul_pos (Real.exp_pos _) hQ_pos), Real.exp_neg,
    inv_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- Continuous-velocity Duhamel exponential reformulation (`eq:KineticDuhamelPhi`). -/
theorem invHopfCole_semiTimeStepPhi {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt)
    (φ : ℝ → ℝ → ℝ) (μNext : ℝ → ℝ) (x v : ℝ) :
    invHopfCole ε (semiTimeStepPhi ε dt φ μNext x v) =
      invHopfCole ε (φ (x - dt * v) v) * Real.exp (-dt / ε) +
        (1 - Real.exp (-dt / ε)) * (contGaussianConst ε)⁻¹ *
          Real.exp (-v ^ 2 / (2 * ε)) * invHopfCole ε (μNext x) := by
  let A := φ (x - dt * v) v + dt; let B := v ^ 2 / 2 + μNext x
  let M := semiTimeCapM dt φ μNext x v; let c := contGaussianConst ε
  have hc_pos : 0 < c := contGaussianConst_pos hε
  have hα_nn : 0 ≤ 1 - Real.exp (-dt / ε) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdt) hε.le))
  have hlog_pos : 0 < c * Real.exp (-(A - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε) :=
    add_pos_of_pos_of_nonneg (mul_pos hc_pos (Real.exp_pos _))
      (mul_nonneg hα_nn (Real.exp_pos _).le)
  have hce : Real.exp (-Real.log c) = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc_pos]
  rw [invHopfCole_apply, semiTimeStepPhi_apply]
  change Real.exp (-(M - ε * Real.log (c * Real.exp (-(A - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) + ε * Real.log c) / ε) = _
  rw [show -(M - ε * Real.log (c * Real.exp (-(A - M) / ε) + (1 - Real.exp (-dt / ε)) *
      Real.exp (-(B - M) / ε)) + ε * Real.log c) / ε = -(M / ε) + Real.log (c *
      Real.exp (-(A - M) / ε) + (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) +
      -Real.log c by field_simp [hε.ne']; ring,
    Real.exp_add, Real.exp_add, Real.exp_log hlog_pos, hce]
  have hA : Real.exp (-(M / ε)) * Real.exp (-(A - M) / ε) =
      invHopfCole ε (φ (x - dt * v) v) * Real.exp (-dt / ε) := by
    rw [← Real.exp_add, invHopfCole_apply, ← Real.exp_add]; congr 1; simp only [A]; ring
  have hB : Real.exp (-(M / ε)) * Real.exp (-(B - M) / ε) =
      Real.exp (-v ^ 2 / (2 * ε)) * invHopfCole ε (μNext x) := by
    rw [← Real.exp_add, invHopfCole_apply, ← Real.exp_add]; congr 1; simp only [B]; ring
  calc Real.exp (-(M / ε)) * (c * Real.exp (-(A - M) / ε) +
        (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) * c⁻¹
      = c * c⁻¹ * (Real.exp (-(M / ε)) * Real.exp (-(A - M) / ε)) +
          (1 - Real.exp (-dt / ε)) * c⁻¹ * (Real.exp (-(M / ε)) * Real.exp (-(B - M) / ε)) :=
        by ring
    _ = invHopfCole ε (φ (x - dt * v) v) * Real.exp (-dt / ε) +
          (1 - Real.exp (-dt / ε)) * c⁻¹ *
            Real.exp (-v ^ 2 / (2 * ε)) * invHopfCole ε (μNext x) := by
        rw [mul_inv_cancel₀ hc_pos.ne', one_mul, hA, hB]; ring

/-- Continuous-velocity mass conservation along one step of $\mathcal{S}^\varepsilon_{\Delta t}$. -/
theorem integral_invHopfCole_semiTimeStepPhi_eq {ε dt M : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt)
    {φ : ℝ → ℝ → ℝ} {x : ℝ} (hmeas : Measurable (fun v : ℝ ↦ φ (x - dt * v) v))
    (hlo : ∀ v : ℝ, -M + v ^ 2 / 2 ≤ φ (x - dt * v) v) :
    ∫ v : ℝ, invHopfCole ε (semiTimeStepPhi ε dt φ (semiTimeStepMu ε dt φ) x v) =
      invHopfCole ε (semiTimeStepMu ε dt φ x) := by
  let α := Real.exp (-dt / ε); let μ := invHopfCole ε (semiTimeStepMu ε dt φ x)
  let c := contGaussianConst ε
  have hint1 : MeasureTheory.Integrable (fun v : ℝ ↦ invHopfCole ε (φ (x - dt * v) v) * α) := by
    simpa only [invHopfCole_apply] using
      (integrable_exp_neg_div_of_quad_lower hε hmeas hlo).mul_const α
  have hint2 : MeasureTheory.Integrable
      (fun v : ℝ ↦ (1 - α) * c⁻¹ * Real.exp (-v ^ 2 / (2 * ε)) * μ) := by
    have hb : 0 < 1 / (2 * ε) := by positivity
    have hg : MeasureTheory.Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * ε))) := by
      simpa only [show ∀ v : ℝ, -(1 / (2 * ε)) * v ^ 2 = -v ^ 2 / (2 * ε) by
        intro v; ring] using integrable_exp_neg_mul_sq hb
    simpa only [mul_assoc] using (hg.const_mul ((1 - α) * c⁻¹)).mul_const μ
  have hfun : (fun v ↦ invHopfCole ε (semiTimeStepPhi ε dt φ (semiTimeStepMu ε dt φ) x v)) =
      fun v ↦ invHopfCole ε (φ (x - dt * v) v) * α +
        (1 - α) * c⁻¹ * Real.exp (-v ^ 2 / (2 * ε)) * μ :=
    funext fun v ↦ invHopfCole_semiTimeStepPhi hε hdt φ (semiTimeStepMu ε dt φ) x v
  rw [hfun, MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_mul_const,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
    ← invHopfCole_semiTimeStepMu hε hmeas hlo, ← contGaussianConst_apply]
  change μ * α + (1 - α) * c⁻¹ * c * μ = μ
  rw [mul_assoc (1 - α) c⁻¹ c, inv_mul_cancel₀ (contGaussianConst_pos hε).ne']; ring

/-- Equilibrium preservation for `semiTimeMin` (`v^2 / 2`). -/
theorem semiTimeMin_equilibrium (dt x : ℝ) :
    semiTimeMin dt (fun _ v ↦ v ^ 2 / 2) x = 0 := by
  rw [semiTimeMin_apply]
  refine le_antisymm ?_ (le_ciInf fun v ↦ by positivity)
  have hbdd : BddBelow (Set.range fun v : ℝ ↦ v ^ 2 / 2) := ⟨0, by rintro _ ⟨v, rfl⟩; positivity⟩
  exact (ciInf_le hbdd 0).trans_eq (by norm_num)

/-- Equilibrium value of `semiTimeStepMu` (`-ε * log c^ε`). -/
theorem semiTimeStepMu_equilibrium (ε dt x : ℝ) :
    semiTimeStepMu ε dt (fun _ v ↦ v ^ 2 / 2) x = -ε * Real.log (contGaussianConst ε) := by
  rw [semiTimeStepMu_apply, semiTimeMin_equilibrium]
  have hfun : (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2 - 0) / ε)) =
      fun v : ℝ ↦ Real.exp (-v ^ 2 / (2 * ε)) := by ext v; congr 1; ring
  rw [hfun, ← contGaussianConst_apply]; ring

/-- Exact equilibrium preservation for `semiTimeStepPhi` (`v^2 / 2`). -/
theorem semiTimeStepPhi_equilibrium {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (x v : ℝ) :
    semiTimeStepPhi ε dt (fun _ w ↦ w ^ 2 / 2)
      (semiTimeStepMu ε dt (fun _ w ↦ w ^ 2 / 2)) x v = v ^ 2 / 2 := by
  have h_inj : Function.Injective (invHopfCole ε) := fun a b hab ↦ by
    have := congrArg (hopfColeTransform ε) hab
    rwa [hopfColeTransform_invHopfCole hε.ne', hopfColeTransform_invHopfCole hε.ne'] at this
  refine h_inj ?_
  rw [invHopfCole_semiTimeStepPhi hε hdt, semiTimeStepMu_equilibrium]
  simp only [invHopfCole_apply, show -(-ε * Real.log (contGaussianConst ε)) / ε =
      Real.log (contGaussianConst ε) by field_simp [hε.ne'],
    Real.exp_log (contGaussianConst_pos hε)]
  rw [show -v ^ 2 / (2 * ε) = -(v ^ 2 / 2) / ε by ring,
    show (1 - Real.exp (-dt / ε)) * (contGaussianConst ε)⁻¹ * Real.exp (-(v ^ 2 / 2) / ε) *
        contGaussianConst ε = (1 - Real.exp (-dt / ε)) * Real.exp (-(v ^ 2 / 2) / ε) *
        ((contGaussianConst ε)⁻¹ * contGaussianConst ε) by ring,
    inv_mul_cancel₀ (contGaussianConst_pos hε).ne', mul_one]; ring

/-- Semi-discrete in time and velocity minimum $m^{\varepsilon, n}(x)$. -/
def semiTVMin (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) : ℝ := ⨅ j : ℤ, φ j (x - dt * velNode dv j)
lemma semiTVMin_def : semiTVMin = fun dt dv φ x ↦ ⨅ j : ℤ, φ j (x - dt * velNode dv j) := by
  funext dt dv φ x; rw [semiTVMin]
@[simp, grind =] lemma semiTVMin_apply (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) :
    semiTVMin dt dv φ x = ⨅ j : ℤ, φ j (x - dt * velNode dv j) := by rw [semiTVMin]

/-- Semi-discrete in time and velocity $\mu$-update. -/
def semiTVStepMu (ε dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) : ℝ :=
  let m := semiTVMin dt dv φ x
  m - ε * Real.log (velQuad dv (fun j ↦ Real.exp (-(φ j (x - dt * velNode dv j) - m) / ε)))
lemma semiTVStepMu_def : semiTVStepMu = fun ε dt dv φ x ↦ semiTVMin dt dv φ x - ε * Real.log
    (velQuad dv (fun j ↦ Real.exp (-(φ j (x - dt * velNode dv j) - semiTVMin dt dv φ x) / ε))) :=
  by funext ε dt dv φ x; rw [semiTVStepMu]
@[simp, grind =] lemma semiTVStepMu_apply (ε dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) :
    semiTVStepMu ε dt dv φ x = semiTVMin dt dv φ x - ε * Real.log (velQuad dv (fun j ↦
      Real.exp (-(φ j (x - dt * velNode dv j) - semiTVMin dt dv φ x) / ε))) := by rw [semiTVStepMu]

/-- Semi-discrete in time and velocity auxiliary quantity $M^{\varepsilon, n}_j(x)$. -/
def semiTVCapM (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  min (φ j (x - dt * velNode dv j) + dt) ((velNode dv j) ^ 2 / 2 + μNext x)
lemma semiTVCapM_def : semiTVCapM = fun dt dv φ μNext j x ↦
    min (φ j (x - dt * velNode dv j) + dt) ((velNode dv j) ^ 2 / 2 + μNext x) := by
  funext dt dv φ μNext j x; rw [semiTVCapM]
@[simp, grind =] lemma semiTVCapM_apply (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (j : ℤ)
    (x : ℝ) : semiTVCapM dt dv φ μNext j x =
      min (φ j (x - dt * velNode dv j) + dt) ((velNode dv j) ^ 2 / 2 + μNext x) := by
  rw [semiTVCapM]

/-- Semi-discrete in time and velocity $\varphi$-update. -/
def semiTVStepPhi (ε dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  let M := semiTVCapM dt dv φ μNext j x; let c := discGaussianConst ε dv
  M - ε * Real.log (c * Real.exp (-(φ j (x - dt * velNode dv j) + dt - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-((velNode dv j) ^ 2 / 2 + μNext x - M) / ε)) +
    ε * Real.log c
lemma semiTVStepPhi_def :
    semiTVStepPhi = fun ε dt dv φ μNext j x ↦
      semiTVCapM dt dv φ μNext j x - ε * Real.log (discGaussianConst ε dv *
          Real.exp (-(φ j (x - dt * velNode dv j) + dt - semiTVCapM dt dv φ μNext j x) / ε) +
        (1 - Real.exp (-dt / ε)) * Real.exp
          (-((velNode dv j) ^ 2 / 2 + μNext x - semiTVCapM dt dv φ μNext j x) / ε)) +
      ε * Real.log (discGaussianConst ε dv) := by funext ε dt dv φ μNext j x; rw [semiTVStepPhi]
@[simp, grind =] lemma semiTVStepPhi_apply (ε dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ)
    (j : ℤ) (x : ℝ) :
    semiTVStepPhi ε dt dv φ μNext j x = semiTVCapM dt dv φ μNext j x - ε * Real.log
      (discGaussianConst ε dv *
          Real.exp (-(φ j (x - dt * velNode dv j) + dt - semiTVCapM dt dv φ μNext j x) / ε) +
        (1 - Real.exp (-dt / ε)) * Real.exp
          (-((velNode dv j) ^ 2 / 2 + μNext x - semiTVCapM dt dv φ μNext j x) / ε)) +
      ε * Real.log (discGaussianConst ε dv) := by rw [semiTVStepPhi]

/-- Initial macroscopic variable $\mu_{\mathrm{in}}(x)$ for the semi-discrete scheme. -/
def semiTVInitMu (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨅ j : ℤ, φ_in (x - dt * velNode dv j) (velNode dv j)
lemma semiTVInitMu_def :
    semiTVInitMu = fun dt dv φ_in x ↦ ⨅ j : ℤ, φ_in (x - dt * velNode dv j) (velNode dv j) := by
  funext dt dv φ_in x; rw [semiTVInitMu]
@[simp, grind =] lemma semiTVInitMu_apply (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (x : ℝ) :
    semiTVInitMu dt dv φ_in x = ⨅ j : ℤ, φ_in (x - dt * velNode dv j) (velNode dv j) := by
  rw [semiTVInitMu]

/-- Initial kinetic variable $\varphi_j^{\varepsilon, 0}(x) = \varphi_{\mathrm{in}}(x, v_j)$. -/
def semiTVInitPhi (dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ := φ_in x (velNode dv j)
lemma semiTVInitPhi_def : semiTVInitPhi = fun dv φ_in j x ↦ φ_in x (velNode dv j) := by
  funext dv φ_in j x; rw [semiTVInitPhi]
@[simp, grind =] lemma semiTVInitPhi_apply (dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (j : ℤ) (x : ℝ) :
    semiTVInitPhi dv φ_in j x = φ_in x (velNode dv j) := by rw [semiTVInitPhi]

/-- Recursive $\varphi$-trajectory of the semi-discrete AP scheme. -/
def semiTVPhi (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0 => semiTVInitPhi dv φ_in
  | n + 1 => fun j x ↦
      let φn := semiTVPhi ε dt dv φ_in n
      semiTVStepPhi ε dt dv φn (semiTVStepMu ε dt dv φn) j x

/-- Recursive $\mu$-trajectory of the semi-discrete AP scheme. -/
def semiTVMu (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => semiTVInitMu dt dv φ_in
  | n + 1 => semiTVStepMu ε dt dv (semiTVPhi ε dt dv φ_in n)

@[simp, grind =] lemma semiTVPhi_zero (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    semiTVPhi ε dt dv φ_in 0 = semiTVInitPhi dv φ_in := by rw [semiTVPhi.eq_1]
@[simp, grind =] lemma semiTVMu_zero (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    semiTVMu ε dt dv φ_in 0 = semiTVInitMu dt dv φ_in := by rw [semiTVMu.eq_1]
@[simp, grind =] lemma semiTVMu_succ (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) :
    semiTVMu ε dt dv φ_in (n + 1) = semiTVStepMu ε dt dv (semiTVPhi ε dt dv φ_in n) := by
  rw [semiTVMu.eq_2]
@[simp, grind =] lemma semiTVPhi_succ (ε dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) (j : ℤ)
    (x : ℝ) :
    semiTVPhi ε dt dv φ_in (n + 1) j x =
      semiTVStepPhi ε dt dv (semiTVPhi ε dt dv φ_in n) (semiTVMu ε dt dv φ_in (n + 1)) j x := by
  rw [semiTVPhi.eq_2, semiTVMu_succ]

private lemma summable_exp_quad_vel {ε dv M : ℝ} (hε : 0 < ε) (hdv : dv ≠ 0)
    (hquad : ℤ → ℝ) (hbnd : ∀ j : ℤ, -M + (velNode dv j) ^ 2 / 2 ≤ hquad j) :
    Summable (fun j : ℤ ↦ Real.exp (-hquad j / ε) * dv) := by
  have hs : Summable (fun j : ℤ ↦ |Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * dv|) :=
    (summable_discGaussianConst hε hdv).abs
  have hdom : Summable
      (fun j : ℤ ↦ Real.exp (M / ε) * |Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * dv|) :=
    hs.mul_left _
  refine Summable.of_norm_bounded hdom fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_pos (Real.exp_pos _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg dv)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hj := hbnd j
  have : -hquad j / ε ≤ (M - (velNode dv j) ^ 2 / 2) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  refine this.trans_eq ?_
  ring

private lemma invHopfCole_stepMu_eq {ε dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv)
    (u : ℤ → ℝ) (hu : ∀ j : ℤ, -M + (velNode dv j) ^ 2 / 2 ≤ u j) :
    invHopfCole ε ((⨅ j : ℤ, u j) - ε * Real.log (velQuad dv
      (fun j ↦ Real.exp (-(u j - ⨅ k : ℤ, u k) / ε)))) =
      velQuad dv (fun j ↦ invHopfCole ε (u j)) := by
  let m := ⨅ j : ℤ, u j
  let Q := velQuad dv (fun j ↦ invHopfCole ε (u j))
  have hsum : Summable (fun j : ℤ ↦ invHopfCole ε (u j) * dv) :=
    summable_exp_quad_vel hε hdv.ne' u hu
  have hQ_pos : 0 < Q := by
    have h0 := le_velQuad_of_nonneg hdv.le hsum (fun j ↦ (invHopfCole_pos _ _).le) 0
    exact lt_of_lt_of_le (mul_pos (invHopfCole_pos _ _) hdv) h0
  have hquad_eq : velQuad dv (fun j ↦ Real.exp (-(u j - m) / ε)) = Real.exp (m / ε) * Q := by
    have hfun : (fun j : ℤ ↦ Real.exp (-(u j - m) / ε)) =
        fun j : ℤ ↦ Real.exp (m / ε) * invHopfCole ε (u j) := by
      ext j; simp only [invHopfCole_apply, ← Real.exp_add]; congr 1; ring
    rw [hfun, velQuad_const_mul]
  have harg_pos : 0 < Real.exp (m / ε) * Q := mul_pos (Real.exp_pos _) hQ_pos
  change Real.exp (-(m - ε * Real.log (velQuad dv (fun j ↦ Real.exp (-(u j - m) / ε)))) / ε) = Q
  rw [hquad_eq]
  have hdiv : -(m - ε * Real.log (Real.exp (m / ε) * Q)) / ε =
      -(m / ε) + Real.log (Real.exp (m / ε) * Q) := by
    rw [neg_sub, sub_div, mul_div_cancel_left₀ _ hε.ne', neg_add_eq_sub]
  rw [hdiv, Real.exp_add, Real.exp_log harg_pos, Real.exp_neg, ← mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

private lemma invHopfCole_stepPhi_eq {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (a μVal : ℝ) (j : ℤ) :
    invHopfCole ε (min (a + dt) ((velNode dv j) ^ 2 / 2 + μVal) - ε * Real.log
        (discGaussianConst ε dv *
            Real.exp (-(a + dt - min (a + dt) ((velNode dv j) ^ 2 / 2 + μVal)) / ε) +
          (1 - Real.exp (-dt / ε)) *
            Real.exp (-((velNode dv j) ^ 2 / 2 + μVal -
              min (a + dt) ((velNode dv j) ^ 2 / 2 + μVal)) / ε)) +
        ε * Real.log (discGaussianConst ε dv)) =
      invHopfCole ε a * Real.exp (-dt / ε) +
        (1 - Real.exp (-dt / ε)) * (discGaussianConst ε dv)⁻¹ *
          Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * invHopfCole ε μVal := by
  let A := a + dt
  let B := (velNode dv j) ^ 2 / 2 + μVal
  let M := min A B
  let c := discGaussianConst ε dv
  have hc_pos : 0 < c := discGaussianConst_pos hε hdv
  have hα_nonneg : 0 ≤ 1 - Real.exp (-dt / ε) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdt) hε.le))
  have hlog_pos : 0 < c * Real.exp (-(A - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε) :=
    add_pos_of_pos_of_nonneg (mul_pos hc_pos (Real.exp_pos _))
      (mul_nonneg hα_nonneg (Real.exp_pos _).le)
  have hsplit : -(M - ε * Real.log (c * Real.exp (-(A - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) + ε * Real.log c) / ε =
      -(M / ε) + Real.log (c * Real.exp (-(A - M) / ε) +
        (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) - Real.log c := by
    field_simp [hε.ne']; ring
  have hce : Real.exp (-Real.log c) = c⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hc_pos]
  rw [invHopfCole_apply, hsplit, sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log hlog_pos, hce]
  have hA : Real.exp (-(M / ε)) * Real.exp (-(A - M) / ε) =
      invHopfCole ε a * Real.exp (-dt / ε) := by
    rw [← Real.exp_add, invHopfCole_apply, ← Real.exp_add]; congr 1; simp only [A]; ring
  have hB : Real.exp (-(M / ε)) * Real.exp (-(B - M) / ε) =
      Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * invHopfCole ε μVal := by
    rw [← Real.exp_add, invHopfCole_apply, ← Real.exp_add]; congr 1; simp only [B]; ring
  calc
    Real.exp (-(M / ε)) *
        (c * Real.exp (-(A - M) / ε) + (1 - Real.exp (-dt / ε)) * Real.exp (-(B - M) / ε)) *
        c⁻¹
        = c * c⁻¹ * (Real.exp (-(M / ε)) * Real.exp (-(A - M) / ε)) +
            (1 - Real.exp (-dt / ε)) * c⁻¹ * (Real.exp (-(M / ε)) * Real.exp (-(B - M) / ε)) := by
          ring
    _ = invHopfCole ε a * Real.exp (-dt / ε) +
          (1 - Real.exp (-dt / ε)) * c⁻¹ *
            Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * invHopfCole ε μVal := by
          rw [mul_inv_cancel₀ hc_pos.ne', one_mul, hA, hB]; ring

/-- Exponential reformulation of the semi-discrete $\mu$-update. -/
theorem invHopfCole_semiTVStepMu {ε dt dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv)
    {φ : ℤ → ℝ → ℝ} (hφ : ∀ j x, |φ j x - (velNode dv j) ^ 2 / 2| ≤ M) (x : ℝ) :
    invHopfCole ε (semiTVStepMu ε dt dv φ x) =
      velQuad dv (fun j ↦ invHopfCole ε (φ j (x - dt * velNode dv j))) :=
  invHopfCole_stepMu_eq (M := M) hε hdv (fun j ↦ φ j (x - dt * velNode dv j)) fun j ↦ by
    have h1 := (abs_le.mp (hφ j (x - dt * velNode dv j))).1
    linarith

/-- Exponential reformulation of the semi-discrete $\varphi$-update. -/
theorem invHopfCole_semiTVStepPhi {ε dt dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (j : ℤ) (x : ℝ) :
    invHopfCole ε (semiTVStepPhi ε dt dv φ μNext j x) =
      invHopfCole ε (φ j (x - dt * velNode dv j)) * Real.exp (-dt / ε) +
        (1 - Real.exp (-dt / ε)) * (discGaussianConst ε dv)⁻¹ *
          Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * invHopfCole ε (μNext x) :=
  invHopfCole_stepPhi_eq hε hdt hdv (φ j (x - dt * velNode dv j)) (μNext x) j

/-- Fully discrete auxiliary minimum $m^{\varepsilon, n}_i$. -/
def fullMin (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) : ℝ := ⨅ j : ℤ, transportInterp dt dx dv φ i j
lemma fullMin_def : fullMin = fun dt dx dv φ i ↦ ⨅ j : ℤ, transportInterp dt dx dv φ i j := by
  funext dt dx dv φ i; rw [fullMin]
@[simp, grind =] lemma fullMin_apply (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) :
    fullMin dt dx dv φ i = ⨅ j : ℤ, transportInterp dt dx dv φ i j := by rw [fullMin]

/-- Fully discrete $\mu$-update in $\mathcal{S}^\varepsilon$. -/
def fullStepMu (ε dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) : ℝ :=
  let m := fullMin dt dx dv φ i
  m - ε * Real.log (velQuad dv (fun j ↦ Real.exp (-(transportInterp dt dx dv φ i j - m) / ε)))
lemma fullStepMu_def : fullStepMu = fun ε dt dx dv φ i ↦ fullMin dt dx dv φ i - ε * Real.log
    (velQuad dv (fun j ↦ Real.exp (-(transportInterp dt dx dv φ i j -
      fullMin dt dx dv φ i) / ε))) := by funext ε dt dx dv φ i; rw [fullStepMu]
@[simp, grind =] lemma fullStepMu_apply (ε dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) :
    fullStepMu ε dt dx dv φ i = fullMin dt dx dv φ i - ε * Real.log (velQuad dv (fun j ↦
      Real.exp (-(transportInterp dt dx dv φ i j - fullMin dt dx dv φ i) / ε))) := by
  rw [fullStepMu]

/-- Fully discrete auxiliary quantity $M^{\varepsilon, n}_{ij}$. -/
def fullCapM (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ) (i j : ℤ) : ℝ :=
  min (transportInterp dt dx dv φ i j + dt) ((velNode dv j) ^ 2 / 2 + μNext i)
lemma fullCapM_def : fullCapM = fun dt dx dv φ μNext i j ↦
    min (transportInterp dt dx dv φ i j + dt) ((velNode dv j) ^ 2 / 2 + μNext i) := by
  funext dt dx dv φ μNext i j; rw [fullCapM]
@[simp, grind =] lemma fullCapM_apply (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ)
    (i j : ℤ) : fullCapM dt dx dv φ μNext i j =
      min (transportInterp dt dx dv φ i j + dt) ((velNode dv j) ^ 2 / 2 + μNext i) := by
  rw [fullCapM]

/-- Fully discrete $\varphi$-update in $\mathcal{S}^\varepsilon$. -/
def fullStepPhi (ε dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ) (i j : ℤ) : ℝ :=
  let M := fullCapM dt dx dv φ μNext i j; let c := discGaussianConst ε dv
  M - ε * Real.log (c * Real.exp (-(transportInterp dt dx dv φ i j + dt - M) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp (-((velNode dv j) ^ 2 / 2 + μNext i - M) / ε)) +
    ε * Real.log c
lemma fullStepPhi_def : fullStepPhi = fun ε dt dx dv φ μNext i j ↦ fullCapM dt dx dv φ μNext i j -
    ε * Real.log (discGaussianConst ε dv *
        Real.exp (-(transportInterp dt dx dv φ i j + dt - fullCapM dt dx dv φ μNext i j) / ε) +
      (1 - Real.exp (-dt / ε)) * Real.exp
        (-((velNode dv j) ^ 2 / 2 + μNext i - fullCapM dt dx dv φ μNext i j) / ε)) +
    ε * Real.log (discGaussianConst ε dv) := by funext ε dt dx dv φ μNext i j; rw [fullStepPhi]
@[simp, grind =] lemma fullStepPhi_apply (ε dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ)
    (i j : ℤ) : fullStepPhi ε dt dx dv φ μNext i j = fullCapM dt dx dv φ μNext i j - ε * Real.log
      (discGaussianConst ε dv * Real.exp
          (-(transportInterp dt dx dv φ i j + dt - fullCapM dt dx dv φ μNext i j) / ε) +
        (1 - Real.exp (-dt / ε)) * Real.exp
          (-((velNode dv j) ^ 2 / 2 + μNext i - fullCapM dt dx dv φ μNext i j) / ε)) +
      ε * Real.log (discGaussianConst ε dv) := by rw [fullStepPhi]

/-- Initial kinetic variable $\varphi_{ij}^{\varepsilon, 0} = \varphi_{\mathrm{in}}(x_i, v_j)$. -/
def fullInitPhi (dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (i j : ℤ) : ℝ :=
  φ_in (posNode dx i) (velNode dv j)
lemma fullInitPhi_def :
    fullInitPhi = fun dx dv φ_in i j ↦ φ_in (posNode dx i) (velNode dv j) := by
  funext dx dv φ_in i j; rw [fullInitPhi]
@[simp, grind =] lemma fullInitPhi_apply (dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (i j : ℤ) :
    fullInitPhi dx dv φ_in i j = φ_in (posNode dx i) (velNode dv j) := by rw [fullInitPhi]

/-- Initial macroscopic variable $\mu_i^{\varepsilon, 0}$ for the fully discrete scheme. -/
def fullInitMu (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (i : ℤ) : ℝ :=
  fullMin dt dx dv (fullInitPhi dx dv φ_in) i
lemma fullInitMu_def :
    fullInitMu = fun dt dx dv φ_in i ↦ fullMin dt dx dv (fullInitPhi dx dv φ_in) i := by
  funext dt dx dv φ_in i; rw [fullInitMu]
@[simp, grind =] lemma fullInitMu_apply (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (i : ℤ) :
    fullInitMu dt dx dv φ_in i = fullMin dt dx dv (fullInitPhi dx dv φ_in) i := by rw [fullInitMu]

/-- Recursive $\varphi$-trajectory of the fully discrete AP scheme $\mathcal{S}^\varepsilon$. -/
def fullAPPhi (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => fullInitPhi dx dv φ_in
  | n + 1 => fun i j ↦
      let φn := fullAPPhi ε dt dx dv φ_in n
      fullStepPhi ε dt dx dv φn (fullStepMu ε dt dx dv φn) i j

/-- Recursive $\mu$-trajectory of the fully discrete AP scheme $\mathcal{S}^\varepsilon$. -/
def fullAPMu (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fullInitMu dt dx dv φ_in
  | n + 1 => fullStepMu ε dt dx dv (fullAPPhi ε dt dx dv φ_in n)

@[simp, grind =] lemma fullAPPhi_zero (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    fullAPPhi ε dt dx dv φ_in 0 = fullInitPhi dx dv φ_in := by rw [fullAPPhi.eq_1]
@[simp, grind =] lemma fullAPMu_zero (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    fullAPMu ε dt dx dv φ_in 0 = fullInitMu dt dx dv φ_in := by rw [fullAPMu.eq_1]
@[simp, grind =] lemma fullAPMu_succ (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) :
    fullAPMu ε dt dx dv φ_in (n + 1) = fullStepMu ε dt dx dv (fullAPPhi ε dt dx dv φ_in n) := by
  rw [fullAPMu.eq_2]
@[simp, grind =] lemma fullAPPhi_succ (ε dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) (i j : ℤ) :
    fullAPPhi ε dt dx dv φ_in (n + 1) i j =
      fullStepPhi ε dt dx dv (fullAPPhi ε dt dx dv φ_in n) (fullAPMu ε dt dx dv φ_in (n + 1)) i j :=
  by rw [fullAPPhi.eq_2, fullAPMu_succ]

/-- Exponential reformulation of the fully discrete $\mu$-update. -/
theorem invHopfCole_fullStepMu {ε dt dx dv M : ℝ} (hε : 0 < ε) (hdv : 0 < dv)
    {φ : ℤ → ℤ → ℝ} (hφ : ∀ i j, |φ i j - (velNode dv j) ^ 2 / 2| ≤ M) (i : ℤ) :
    invHopfCole ε (fullStepMu ε dt dx dv φ i) =
      velQuad dv (fun j ↦ invHopfCole ε (transportInterp dt dx dv φ i j)) :=
  invHopfCole_stepMu_eq (M := M) hε hdv (fun j ↦ transportInterp dt dx dv φ i j) fun j ↦ by
    have h1 := (abs_le.mp (hφ (footIndex dt dx dv i j) j)).1
    have h2 := (abs_le.mp (hφ (footIndex dt dx dv i j - 1) j)).1
    have hmin := min_le_transportInterp dt dx dv φ i j
    linarith [le_min (by linarith : -M + (velNode dv j) ^ 2 / 2 ≤ φ (footIndex dt dx dv i j) j)
      (by linarith : -M + (velNode dv j) ^ 2 / 2 ≤ φ (footIndex dt dx dv i j - 1) j)]

/-- Exponential reformulation of the fully discrete $\varphi$-update. -/
theorem invHopfCole_fullStepPhi {ε dt dx dv : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (hdv : 0 < dv)
    (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ) (i j : ℤ) :
    invHopfCole ε (fullStepPhi ε dt dx dv φ μNext i j) =
      invHopfCole ε (transportInterp dt dx dv φ i j) * Real.exp (-dt / ε) +
        (1 - Real.exp (-dt / ε)) * (discGaussianConst ε dv)⁻¹ *
          Real.exp (-(velNode dv j) ^ 2 / (2 * ε)) * invHopfCole ε (μNext i) :=
  invHopfCole_stepPhi_eq hε hdt hdv (transportInterp dt dx dv φ i j) (μNext i) j

/-- Macroscopic update of the semi-discrete limit scheme $\mathcal{S}^0_{\Delta t, \Delta v}$. -/
def limitSemiTVStepMu (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) : ℝ := semiTVMin dt dv φ x
lemma limitSemiTVStepMu_def : limitSemiTVStepMu = fun dt dv φ x ↦ semiTVMin dt dv φ x := by
  funext dt dv φ x; rw [limitSemiTVStepMu]
@[simp, grind =] lemma limitSemiTVStepMu_apply (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (x : ℝ) :
    limitSemiTVStepMu dt dv φ x = semiTVMin dt dv φ x := by rw [limitSemiTVStepMu]

/-- Kinetic update of the semi-discrete limit scheme $\mathcal{S}^0_{\Delta t, \Delta v}$. -/
def limitSemiTVStepPhi (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  semiTVCapM dt dv φ μNext j x
lemma limitSemiTVStepPhi_def :
    limitSemiTVStepPhi = fun dt dv φ μNext j x ↦ semiTVCapM dt dv φ μNext j x := by
  funext dt dv φ μNext j x; rw [limitSemiTVStepPhi]
@[simp, grind =] lemma limitSemiTVStepPhi_apply (dt dv : ℝ) (φ : ℤ → ℝ → ℝ) (μNext : ℝ → ℝ)
    (j : ℤ) (x : ℝ) :
    limitSemiTVStepPhi dt dv φ μNext j x = semiTVCapM dt dv φ μNext j x := by
  rw [limitSemiTVStepPhi]

/-- Recursive $\varphi$-trajectory of the semi-discrete limit scheme. -/
def limitSemiTVPhi (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℝ → ℝ
  | 0 => semiTVInitPhi dv φ_in
  | n + 1 => fun j x ↦
      let φn := limitSemiTVPhi dt dv φ_in n
      limitSemiTVStepPhi dt dv φn (limitSemiTVStepMu dt dv φn) j x

/-- Recursive $\mu$-trajectory of the semi-discrete limit scheme. -/
def limitSemiTVMu (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => semiTVInitMu dt dv φ_in
  | n + 1 => limitSemiTVStepMu dt dv (limitSemiTVPhi dt dv φ_in n)

@[simp, grind =] lemma limitSemiTVPhi_zero (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    limitSemiTVPhi dt dv φ_in 0 = semiTVInitPhi dv φ_in := by rw [limitSemiTVPhi.eq_1]
@[simp, grind =] lemma limitSemiTVMu_zero (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    limitSemiTVMu dt dv φ_in 0 = semiTVInitMu dt dv φ_in := by rw [limitSemiTVMu.eq_1]
@[simp, grind =] lemma limitSemiTVMu_succ (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) :
    limitSemiTVMu dt dv φ_in (n + 1) = limitSemiTVStepMu dt dv (limitSemiTVPhi dt dv φ_in n) := by
  rw [limitSemiTVMu.eq_2]
@[simp, grind =] lemma limitSemiTVPhi_succ (dt dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) (j : ℤ)
    (x : ℝ) : limitSemiTVPhi dt dv φ_in (n + 1) j x = limitSemiTVStepPhi dt dv
      (limitSemiTVPhi dt dv φ_in n) (limitSemiTVMu dt dv φ_in (n + 1)) j x := by
  rw [limitSemiTVPhi.eq_2, limitSemiTVMu_succ]

/-- Macroscopic update of the fully discrete limit scheme $\mathcal{S}^0$. -/
def limitFullStepMu (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) : ℝ := fullMin dt dx dv φ i
lemma limitFullStepMu_def : limitFullStepMu = fun dt dx dv φ i ↦ fullMin dt dx dv φ i := by
  funext dt dx dv φ i; rw [limitFullStepMu]
@[simp, grind =] lemma limitFullStepMu_apply (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (i : ℤ) :
    limitFullStepMu dt dx dv φ i = fullMin dt dx dv φ i := by rw [limitFullStepMu]

/-- Kinetic update of the fully discrete limit scheme $\mathcal{S}^0$. -/
def limitFullStepPhi (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ) (i j : ℤ) : ℝ :=
  fullCapM dt dx dv φ μNext i j
lemma limitFullStepPhi_def :
    limitFullStepPhi = fun dt dx dv φ μNext i j ↦ fullCapM dt dx dv φ μNext i j := by
  funext dt dx dv φ μNext i j; rw [limitFullStepPhi]
@[simp, grind =] lemma limitFullStepPhi_apply (dt dx dv : ℝ) (φ : ℤ → ℤ → ℝ) (μNext : ℤ → ℝ)
    (i j : ℤ) : limitFullStepPhi dt dx dv φ μNext i j = fullCapM dt dx dv φ μNext i j := by
  rw [limitFullStepPhi]

/-- Recursive $\varphi$-trajectory of the fully discrete limit scheme $\mathcal{S}^0$. -/
def limitFullPhi (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => fullInitPhi dx dv φ_in
  | n + 1 => fun i j ↦
      let φn := limitFullPhi dt dx dv φ_in n
      limitFullStepPhi dt dx dv φn (limitFullStepMu dt dx dv φn) i j

/-- Recursive $\mu$-trajectory of the fully discrete limit scheme $\mathcal{S}^0$. -/
def limitFullMu (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fullInitMu dt dx dv φ_in
  | n + 1 => limitFullStepMu dt dx dv (limitFullPhi dt dx dv φ_in n)

@[simp, grind =] lemma limitFullPhi_zero (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    limitFullPhi dt dx dv φ_in 0 = fullInitPhi dx dv φ_in := by rw [limitFullPhi.eq_1]
@[simp, grind =] lemma limitFullMu_zero (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) :
    limitFullMu dt dx dv φ_in 0 = fullInitMu dt dx dv φ_in := by rw [limitFullMu.eq_1]
@[simp, grind =] lemma limitFullMu_succ (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) :
    limitFullMu dt dx dv φ_in (n + 1) = limitFullStepMu dt dx dv (limitFullPhi dt dx dv φ_in n) :=
  by rw [limitFullMu.eq_2]
@[simp, grind =] lemma limitFullPhi_succ (dt dx dv : ℝ) (φ_in : ℝ → ℝ → ℝ) (n : ℕ) (i j : ℤ) :
    limitFullPhi dt dx dv φ_in (n + 1) i j =
      limitFullStepPhi dt dx dv (limitFullPhi dt dx dv φ_in n)
        (limitFullMu dt dx dv φ_in (n + 1)) i j := by
  rw [limitFullPhi.eq_2, limitFullMu_succ]

/-- First-order upwind transport difference $(v \partial_x f^n)_{ij}$. -/
def upwindTransportDiff (dx dv : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  upwindDeriv1D (velNode dv j) (f (i - 1) j) (f i j) (f (i + 1) j) dx
lemma upwindTransportDiff_def : upwindTransportDiff = fun dx dv f i j ↦
    upwindDeriv1D (velNode dv j) (f (i - 1) j) (f i j) (f (i + 1) j) dx := by
  funext dx dv f i j; rw [upwindTransportDiff]
@[simp, grind =] lemma upwindTransportDiff_apply (dx dv : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) :
    upwindTransportDiff dx dv f i j =
      upwindDeriv1D (velNode dv j) (f (i - 1) j) (f i j) (f (i + 1) j) dx := by
  rw [upwindTransportDiff]

/-- Explicit upwind forward-Euler step on the kinetic distribution $f_{ij}^n$. -/
def naiveKineticStep (ε dt dx dv : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let rhoi := velQuad dv (f i)
  let Mj := scaledMaxwellian ε (velNode dv j) /
    velQuad dv (fun k ↦ scaledMaxwellian ε (velNode dv k))
  f i j - dt * upwindTransportDiff dx dv f i j + (dt / ε) * (rhoi * Mj - f i j)
lemma naiveKineticStep_def : naiveKineticStep = fun ε dt dx dv f i j ↦
    f i j - dt * upwindTransportDiff dx dv f i j + (dt / ε) * (velQuad dv (f i) *
      (scaledMaxwellian ε (velNode dv j) /
        velQuad dv (fun k ↦ scaledMaxwellian ε (velNode dv k))) - f i j) := by
  funext ε dt dx dv f i j; rw [naiveKineticStep]
@[simp, grind =] lemma naiveKineticStep_apply (ε dt dx dv : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) :
    naiveKineticStep ε dt dx dv f i j =
      f i j - dt * upwindTransportDiff dx dv f i j + (dt / ε) * (velQuad dv (f i) *
        (scaledMaxwellian ε (velNode dv j) /
          velQuad dv (fun k ↦ scaledMaxwellian ε (velNode dv k))) - f i j) := by
  rw [naiveKineticStep]

/-- Hopf–Cole transform $\psi_{ij}^n = -\varepsilon \log(f_{ij}^n)$ of the explicit scheme. -/
def naiveHopfCole (ε : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := hopfColeTransform ε (f i j)
lemma naiveHopfCole_def : naiveHopfCole = fun ε f i j ↦ hopfColeTransform ε (f i j) := by
  funext ε f i j; rw [naiveHopfCole]
@[simp, grind =] lemma naiveHopfCole_apply (ε : ℝ) (f : ℤ → ℤ → ℝ) (i j : ℤ) :
    naiveHopfCole ε f i j = hopfColeTransform ε (f i j) := by rw [naiveHopfCole]

/-- Benchmark initial datum from Section 6:
$\varphi_{\mathrm{in}}(x, v) = \min(3(v-3)^2+5,\, 5(v+7)^2+2) +
0.9 \cos(4\pi x v / (x_\star v_\star))$. -/
def benchmarkInitData (x_star v_star x v : ℝ) : ℝ :=
  min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) +
    (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v / (x_star * v_star))
lemma benchmarkInitData_def : benchmarkInitData = fun x_star v_star x v ↦
    min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) +
      (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v / (x_star * v_star)) := by
  funext x_star v_star x v; rw [benchmarkInitData]
@[simp, grind =] lemma benchmarkInitData_apply (x_star v_star x v : ℝ) :
    benchmarkInitData x_star v_star x v =
      min (3 * (v - 3) ^ 2 + 5) (5 * (v + 7) ^ 2 + 2) +
        (9 / 10 : ℝ) * Real.cos (4 * Real.pi * x * v / (x_star * v_star)) := by
  rw [benchmarkInitData]

end NumericalSchemes

section InitialDataPredicates

/-- Regularity predicate on kinetic initial data $\varphi_{\mathrm{in}}(x, v)$:
uniform quadratic perturbation bound $|\varphi_{\mathrm{in}}(x, v) - v^2 / 2| \le M$ and
spatial $L$-Lipschitz regularity of $x \mapsto \varphi_{\mathrm{in}}(x, v) - v^2 / 2$. -/
def IsKineticInitData (φ_in : ℝ → ℝ → ℝ) (M : ℝ) (L : NNReal) : Prop :=
  0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
    (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2))
lemma isKineticInitData_def : IsKineticInitData = fun φ_in M L ↦
    0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
      (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  funext φ_in M L; rw [IsKineticInitData]
@[simp, grind =] lemma isKineticInitData_iff (φ_in : ℝ → ℝ → ℝ) (M : ℝ) (L : NNReal) :
    IsKineticInitData φ_in M L ↔ 0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
      (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  rw [IsKineticInitData]

/-- Combined initial-data assumption on $(\varphi_{\mathrm{in}}, \mu_{\mathrm{in}})$ in the
semi-discrete setting (uniform kinetic and macroscopic bounds over $\varepsilon \in (0, 1]$ and
spatial $L$-Lipschitz regularity). -/
def SatisfiesInitBounds (φ_in : ℝ → ℝ → ℝ) (μ_in : ℝ → ℝ) (dv M : ℝ) (L : NNReal) : Prop :=
  0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, |μ_in x + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
    (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2))
lemma satisfiesInitBounds_def : SatisfiesInitBounds = fun φ_in μ_in dv M L ↦
    0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, |μ_in x + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
      (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  funext φ_in μ_in dv M L; rw [SatisfiesInitBounds]
@[simp, grind =] lemma satisfiesInitBounds_iff (φ_in : ℝ → ℝ → ℝ) (μ_in : ℝ → ℝ)
    (dv M : ℝ) (L : NNReal) : SatisfiesInitBounds φ_in μ_in dv M L ↔
      0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x : ℝ, |μ_in x + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
        (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  rw [SatisfiesInitBounds]

/-- Combined initial-data assumption on $(\varphi_{\mathrm{in}}, \mu_{\mathrm{in}})$ on the
discrete spatial grid $i \in \mathbb{Z}$. -/
def SatisfiesDiscInitBounds (φ_in : ℝ → ℝ → ℝ) (μ_in : ℤ → ℝ) (dv M : ℝ) (L : NNReal) : Prop :=
  0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ i : ℤ, |μ_in i + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
    (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2))
lemma satisfiesDiscInitBounds_def : SatisfiesDiscInitBounds = fun φ_in μ_in dv M L ↦
    0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ i : ℤ, |μ_in i + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
      (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  funext φ_in μ_in dv M L; rw [SatisfiesDiscInitBounds]
@[simp, grind =] lemma satisfiesDiscInitBounds_iff (φ_in : ℝ → ℝ → ℝ) (μ_in : ℤ → ℝ)
    (dv M : ℝ) (L : NNReal) : SatisfiesDiscInitBounds φ_in μ_in dv M L ↔
      0 < M ∧ (∀ x v : ℝ, |φ_in x v - v ^ 2 / 2| ≤ M) ∧
        (∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ i : ℤ, |μ_in i + ε * Real.log (discGaussianConst ε dv)| ≤ M) ∧
        (∀ v : ℝ, LipschitzWith L (fun x ↦ φ_in x v - v ^ 2 / 2)) := by
  rw [SatisfiesDiscInitBounds]

theorem SatisfiesInitBounds.isKineticInitData {φ_in : ℝ → ℝ → ℝ} {μ_in : ℝ → ℝ}
    {dv M : ℝ} {L : NNReal} (h : SatisfiesInitBounds φ_in μ_in dv M L) :
    IsKineticInitData φ_in M L := ⟨h.1, h.2.1, h.2.2.2⟩

theorem SatisfiesDiscInitBounds.isKineticInitData {φ_in : ℝ → ℝ → ℝ} {μ_in : ℤ → ℝ}
    {dv M : ℝ} {L : NNReal} (h : SatisfiesDiscInitBounds φ_in μ_in dv M L) :
    IsKineticInitData φ_in M L := ⟨h.1, h.2.1, h.2.2.2⟩

/-- For any kinetic initial datum `φ_in` satisfying `IsKineticInitData φ_in M₀ L` and `0 < dv`,
the semi-discrete initial pair `(φ_in, semiTVInitMu dt dv φ_in)` satisfies `SatisfiesInitBounds`
for the explicit constant `M₀ + max |log dv| |log (√(2π) + dv)|`. -/
theorem satisfiesInitBounds_semiTVInitMu {φ_in : ℝ → ℝ → ℝ} {M₀ : ℝ} {L : NNReal}
    (hφ : IsKineticInitData φ_in M₀ L) {dv : ℝ} (hdv : 0 < dv) (dt : ℝ) :
    SatisfiesInitBounds φ_in (semiTVInitMu dt dv φ_in) dv
      (M₀ + max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|) L := by
  let C : ℝ := max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM : 0 < M₀ + C := lt_of_lt_of_le hφ.1 (le_add_of_nonneg_right hC)
  refine ⟨hM, fun x v ↦ (hφ.2.1 x v).trans (le_add_of_nonneg_right hC), fun ε hε x ↦ ?_, hφ.2.2⟩
  have h_lower : ∀ j : ℤ, -M₀ + (velNode dv j) ^ 2 / 2 ≤
      φ_in (x - dt * velNode dv j) (velNode dv j) :=
    fun j ↦ by linarith [(abs_le.mp (hφ.2.1 (x - dt * velNode dv j) (velNode dv j))).1]
  have h_mu_lo : -M₀ ≤ semiTVInitMu dt dv φ_in x := by
    rw [semiTVInitMu_apply]
    exact le_ciInf fun j ↦ le_trans (by linarith [sq_nonneg (velNode dv j)]) (h_lower j)
  have h_mu_hi : semiTVInitMu dt dv φ_in x ≤ M₀ := by
    rw [semiTVInitMu_apply]
    exact (ciInf_le (bddBelow_of_quadratic_lower_bound h_lower) 0).trans <| by
      simpa [velNode_zero] using (abs_le.mp (hφ.2.1 x 0)).2
  have h_log_abs : |ε * Real.log (discGaussianConst ε dv)| ≤ C := by
    linarith [abs_mul_log_discGaussianConst_le hdv hε, mul_le_mul_of_nonneg_right hε.2 hC]
  exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨h_mu_lo, h_mu_hi⟩) h_log_abs)

/-- For any kinetic initial datum `φ_in` satisfying `IsKineticInitData φ_in M₀ L` and `0 < dv`,
the fully discrete initial pair `(φ_in, fullInitMu dt dx dv φ_in)` satisfies
`SatisfiesDiscInitBounds` for `M₀ + max |log dv| |log (√(2π) + dv)|`. -/
theorem satisfiesDiscInitBounds_fullInitMu {φ_in : ℝ → ℝ → ℝ} {M₀ : ℝ} {L : NNReal}
    (hφ : IsKineticInitData φ_in M₀ L) {dv : ℝ} (hdv : 0 < dv) (dt dx : ℝ) :
    SatisfiesDiscInitBounds φ_in (fullInitMu dt dx dv φ_in) dv
      (M₀ + max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|) L := by
  let C : ℝ := max |Real.log dv| |Real.log (Real.sqrt (2 * Real.pi) + dv)|
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM : 0 < M₀ + C := lt_of_lt_of_le hφ.1 (le_add_of_nonneg_right hC)
  refine ⟨hM, fun x v ↦ (hφ.2.1 x v).trans (le_add_of_nonneg_right hC), fun ε hε i ↦ ?_, hφ.2.2⟩
  have h_lower : ∀ j : ℤ, -M₀ + (velNode dv j) ^ 2 / 2 ≤
      transportInterp dt dx dv (fullInitPhi dx dv φ_in) i j := fun j ↦ by
    have h1 := (abs_le.mp (hφ.2.1 (posNode dx (footIndex dt dx dv i j)) (velNode dv j))).1
    have h2 := (abs_le.mp (hφ.2.1 (posNode dx (footIndex dt dx dv i j - 1)) (velNode dv j))).1
    have hmin := min_le_transportInterp dt dx dv (fullInitPhi dx dv φ_in) i j
    simp only [fullInitPhi_apply] at hmin
    have hle := (le_min (show -M₀ + (velNode dv j) ^ 2 / 2 ≤
        φ_in (posNode dx (footIndex dt dx dv i j)) (velNode dv j) by linarith)
      (show -M₀ + (velNode dv j) ^ 2 / 2 ≤
        φ_in (posNode dx (footIndex dt dx dv i j - 1)) (velNode dv j) by linarith)).trans hmin
    exact hle
  have h_mu_lo : -M₀ ≤ fullInitMu dt dx dv φ_in i := by
    rw [fullInitMu_apply, fullMin_apply]
    exact le_ciInf fun j ↦ le_trans (by linarith [sq_nonneg (velNode dv j)]) (h_lower j)
  have h_mu_hi : fullInitMu dt dx dv φ_in i ≤ M₀ := by
    rw [fullInitMu_apply, fullMin_apply]
    refine (ciInf_le (bddBelow_of_quadratic_lower_bound h_lower) 0).trans ?_
    have hmax := transportInterp_le_max dt dx dv (fullInitPhi dx dv φ_in) i 0
    have h1 := (abs_le.mp (hφ.2.1 (posNode dx (footIndex dt dx dv i 0)) 0)).2
    have h2 := (abs_le.mp (hφ.2.1 (posNode dx (footIndex dt dx dv i 0 - 1)) 0)).2
    simp only [fullInitPhi_apply, velNode_zero] at hmax
    exact hmax.trans (max_le (by linarith) (by linarith))
  have h_log_abs : |ε * Real.log (discGaussianConst ε dv)| ≤ C := by
    linarith [abs_mul_log_discGaussianConst_le hdv hε, mul_le_mul_of_nonneg_right hε.2 hC]
  exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨h_mu_lo, h_mu_hi⟩) h_log_abs)

end InitialDataPredicates

end Papers.arxiv_2509_10323
