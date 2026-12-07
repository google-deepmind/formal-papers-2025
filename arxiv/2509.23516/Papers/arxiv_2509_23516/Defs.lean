module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, "Network-Optimised Spiking
   Neural Network for Event-Driven Networking", arXiv:2509.23516 (v4),
   https://arxiv.org/abs/2509.23516v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Block

/-!
# Core Definitions and Bounded Excitability for Network-Optimised Spiking (NOS)

This module formalizes the core mathematical carriers, state dynamics, reset maps, surrogate
gradient schedules, per-link queue gates, causal shot-noise smoothing kernels, and Jacobian
operators of the Network-Optimised Spiking (NOS) model under standard Lean axioms, together with
the analytic slope bounds of the bounded excitability nonlinearity.

## Main declarations

- `Papers.arxiv_2509_23516.fSat`, `fSatDeriv`, `fSatSecondDeriv`, `fSatDerivMax`: bounded
  excitability $f_{\mathrm{sat}}(v) = \frac{\alpha v^2}{1 + \kappa v^2}$, its first two
  derivatives, and its global slope ceiling $\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$.
- `Papers.arxiv_2509_23516.hasDerivAt_fSat`, `tendsto_fSat_atTop`, `isGreatest_range_fSatDeriv`:
  small-signal quadratic asymptotic, saturation ceiling $\alpha / \kappa$, exact derivative, and
  unique global slope maximum at $v = 1 / \sqrt{3\kappa}$.
- `Papers.arxiv_2509_23516.nosVDriftGen`, `nosVDrift`, `nosUDrift`, `nosVNullcline`,
  `nosUNullcline`, `nosLinSlope`, `nosConstDrive`, `nosEqMap`, `netDrain`, `netMargin`, `opMargin`:
  two-state node ODEs, nullclines, scalar steady-state reduction, net drain $\Lambda$, and
  stability/operational margins.
- `Papers.arxiv_2509_23516.nosDamping`, `nosNodeJacobian`, `nosNodeTrace`, `nosNodeDet`,
  `kStar`, `gStar`, `nosEffJacobian`, `nosBlockJacobian`: local $2 \times 2$ Jacobian, effective
  eigenmode Jacobian, scalar coupling threshold, and $2N \times 2N$ block network Jacobian.
- `Papers.arxiv_2509_23516.softExpResetV`, `discreteSoftResetV`, `logisticSigmoid`,
  `contPullback`, `fastSigmoidDeriv`, `homotopySharpness`, `capacityFadeGate`, `linkLogisticGate`,
  `linkQueueDrift`, `leakyLinkQueueDrift`, `effWeight`, `heavisideStep`, `expShotKernel`,
  `normExpShotKernel`: differentiable resets, `Real.sigmoid`-based gates, surrogate gradient
  homotopy, per-link queue gating maps, and causal exponential shot-noise kernels.

## Source correspondence

- `references.tex` (`arXiv:2509.23516v4`):
  Equations (2)–(5), (17), (16), (20), (26)–(29), (30)–(33), (39)–(42), (43)–(47), (51),
  (62)–(70), (79), (95), and (96).

## Formalization notes

None in this module; see `## Formalization Notes` in `README.md` for downstream statement repairs
and counterexamples.
-/

public section

namespace Papers.arxiv_2509_23516

open Filter Topology

/-! ### Bounded excitability and analytic slope bounds -/

/-- Bounded excitability nonlinearity $f_{\mathrm{sat}}(v) = \frac{\alpha v^2}{1 + \kappa v^2}$. -/
noncomputable def fSat (α κ v : ℝ) : ℝ :=
  α * v ^ 2 / (1 + κ * v ^ 2)

theorem fSat_eq (α κ v : ℝ) : fSat α κ v = α * v ^ 2 / (1 + κ * v ^ 2) := by rfl

theorem fSat_def (α κ : ℝ) : fSat α κ = fun v ↦ α * v ^ 2 / (1 + κ * v ^ 2) := by rfl

@[simp]
theorem fSat_zero (α κ : ℝ) : fSat α κ 0 = 0 := by
  simp [fSat]

@[simp]
theorem fSat_neg (α κ v : ℝ) : fSat α κ (-v) = fSat α κ v := by
  simp [fSat]

/-- First derivative $f'_{\mathrm{sat}}(v) = \frac{2\alpha v}{(1 + \kappa v^2)^2}$ of bounded
excitability. -/
noncomputable def fSatDeriv (α κ v : ℝ) : ℝ :=
  2 * α * v / (1 + κ * v ^ 2) ^ 2

theorem fSatDeriv_eq (α κ v : ℝ) : fSatDeriv α κ v = 2 * α * v / (1 + κ * v ^ 2) ^ 2 := by rfl

theorem fSatDeriv_def (α κ : ℝ) :
    fSatDeriv α κ = fun v ↦ 2 * α * v / (1 + κ * v ^ 2) ^ 2 := by rfl

@[simp]
theorem fSatDeriv_zero (α κ : ℝ) : fSatDeriv α κ 0 = 0 := by
  simp [fSatDeriv]

@[simp]
theorem fSatDeriv_neg (α κ v : ℝ) : fSatDeriv α κ (-v) = -fSatDeriv α κ v := by
  simp [fSatDeriv, neg_div]

/-- Second derivative $f''_{\mathrm{sat}}(v) = \frac{2\alpha(1 - 3\kappa v^2)}{(1 + \kappa v^2)^3}$
of bounded excitability. -/
noncomputable def fSatSecondDeriv (α κ v : ℝ) : ℝ :=
  2 * α * (1 - 3 * κ * v ^ 2) / (1 + κ * v ^ 2) ^ 3

theorem fSatSecondDeriv_eq (α κ v : ℝ) :
    fSatSecondDeriv α κ v = 2 * α * (1 - 3 * κ * v ^ 2) / (1 + κ * v ^ 2) ^ 3 := by rfl

/-- Global slope maximum $\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$ of
$f'_{\mathrm{sat}}$ for $\alpha, \kappa > 0$. -/
noncomputable def fSatDerivMax (α κ : ℝ) : ℝ :=
  3 * Real.sqrt 3 / 8 * (α / Real.sqrt κ)

theorem fSatDerivMax_eq (α κ : ℝ) :
    fSatDerivMax α κ = 3 * Real.sqrt 3 / 8 * (α / Real.sqrt κ) := by rfl

/-- Nonnegativity $0 \le f_{\mathrm{sat}}(v)$ for $\alpha, \kappa \ge 0$. -/
theorem fSat_nonneg {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 ≤ κ) (v : ℝ) : 0 ≤ fSat α κ v := by
  rw [fSat_eq]
  positivity

/-- For $\alpha > 0$ and $\kappa > 0$, $f_{\mathrm{sat}}(v)$ is strictly bounded above by
$\alpha / \kappa$. -/
theorem fSat_lt_div {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (v : ℝ) :
    fSat α κ v < α / κ := by
  have hden : 0 < 1 + κ * v ^ 2 := by positivity
  rw [fSat_eq, div_lt_div_iff₀ hden hκ]
  nlinarith

/-- Small-signal quadratic approximation error:
$f_{\mathrm{sat}}(v) - \alpha v^2 = -\frac{\alpha \kappa v^4}{1 + \kappa v^2}$. -/
theorem fSat_sub_quad_eq {κ v : ℝ} (α : ℝ) (hden : 1 + κ * v ^ 2 ≠ 0) :
    fSat α κ v - α * v ^ 2 = -(α * κ * v ^ 4) / (1 + κ * v ^ 2) := by
  rw [fSat_eq, div_sub' hden]
  congr 1
  ring

/-- Small-signal asymptotic $\lim_{v \to 0, v \ne 0} \frac{f_{\mathrm{sat}}(v)}{\alpha v^2} = 1$
for $\alpha \ne 0$. -/
theorem tendsto_fSat_div_quad_zero {α κ : ℝ} (hα : α ≠ 0) :
    Tendsto (fun v ↦ fSat α κ v / (α * v ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun v : ℝ ↦ (1 + κ * v ^ 2)⁻¹) 0 := by
    refine ContinuousAt.inv₀ ?_ (by norm_num)
    fun_prop
  have hlim : Tendsto (fun v : ℝ ↦ (1 + κ * v ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : v ≠ 0 := Set.mem_compl_singleton_iff.mp hv
  have hv2 : α * v ^ 2 ≠ 0 := mul_ne_zero hα (pow_ne_zero 2 hv0)
  rw [fSat_eq, div_right_comm, div_self hv2, one_div]

/-- Heavy-load saturation limit $\lim_{v \to +\infty} f_{\mathrm{sat}}(v) = \alpha / \kappa$ for
$\kappa > 0$. -/
theorem tendsto_fSat_atTop {α κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fSat α κ) atTop (𝓝 (α / κ)) := by
  have hsub : fSat α κ = fun v ↦ α / κ - α / (κ * (1 + κ * v ^ 2)) := by
    ext v
    have hden : 1 + κ * v ^ 2 ≠ 0 := by positivity
    have hκ0 : κ ≠ 0 := hκ.ne'
    rw [fSat_eq]
    field_simp
    ring
  rw [hsub]
  have hinv : Tendsto (fun v : ℝ ↦ α / (κ * (1 + κ * v ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun v : ℝ ↦ v ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hmul : Tendsto (fun v : ℝ ↦ κ * (1 + κ * v ^ 2)) atTop atTop := by
      refine Filter.Tendsto.const_mul_atTop hκ ?_
      exact Filter.tendsto_atTop_add_const_left _ 1 (Filter.Tendsto.const_mul_atTop hκ hsq)
    exact tendsto_const_nhds.div_atTop hmul
  have hlim : Tendsto (fun v : ℝ ↦ α / κ - α / (κ * (1 + κ * v ^ 2))) atTop (𝓝 (α / κ - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at hlim
  exact hlim

/-- Exact derivative formula `HasDerivAt (fSat α κ) (fSatDeriv α κ v) v` whenever
$1 + \kappa v^2 \ne 0$. -/
theorem hasDerivAt_fSat {α κ v : ℝ} (hden : 1 + κ * v ^ 2 ≠ 0) :
    HasDerivAt (fSat α κ) (fSatDeriv α κ v) v := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
    simpa using hasDerivAt_pow 2 v
  have hnum : HasDerivAt (fun x : ℝ ↦ α * x ^ 2) (α * (2 * v)) v := hpow.const_mul α
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + κ * x ^ 2) (κ * (2 * v)) v := by
    simpa using (hpow.const_mul κ).const_add 1
  have hq := hnum.div hden_d hden
  rw [fSat_def, fSatDeriv_eq]
  refine hq.congr_deriv ?_
  field_simp
  ring

theorem deriv_fSat {α κ v : ℝ} (hκ : 0 ≤ κ) :
    deriv (fSat α κ) v = fSatDeriv α κ v :=
  (hasDerivAt_fSat (by positivity)).deriv

/-- Smoothness $C^\infty$ of $f_{\mathrm{sat}}$ when $\kappa \ge 0$. -/
theorem contDiff_fSat {α κ : ℝ} (hκ : 0 ≤ κ) :
    ContDiff ℝ (⊤ : ℕ∞) (fSat α κ) := by
  rw [fSat_def]
  refine ContDiff.div (by fun_prop) (by fun_prop) ?_
  intro x
  positivity

/-- Exact second-derivative formula `HasDerivAt (fSatDeriv α κ) (fSatSecondDeriv α κ v) v`. -/
theorem hasDerivAt_fSatDeriv {α κ v : ℝ} (hden : 1 + κ * v ^ 2 ≠ 0) :
    HasDerivAt (fSatDeriv α κ) (fSatSecondDeriv α κ v) v := by
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * α * x) (2 * α) v := by
    simpa using (hasDerivAt_id v).const_mul (2 * α)
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v := by
    simpa using hasDerivAt_pow 2 v
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + κ * x ^ 2) (2 * κ * v) v := by
    have hd := (hpow.const_mul κ).const_add 1
    exact hd.congr_deriv (by ring)
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * (1 + κ * v ^ 2)) (1 + κ * v ^ 2) := by
    simpa using hasDerivAt_pow 2 (1 + κ * v ^ 2)
  have hcomp := hsq.comp v hbase
  have hden_d : HasDerivAt (fun x : ℝ ↦ (1 + κ * x ^ 2) ^ 2)
      (2 * (1 + κ * v ^ 2) * (2 * κ * v)) v := hcomp
  have hq := hnum.div hden_d (pow_ne_zero 2 hden)
  rw [fSatDeriv_def, fSatSecondDeriv_eq]
  refine hq.congr_deriv ?_
  field_simp
  ring

/-- Nonnegativity of $f'_{\mathrm{sat}}(v)$ on $v \ge 0$ for $\alpha, \kappa \ge 0$. -/
theorem fSatDeriv_nonneg {α κ v : ℝ} (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hv : 0 ≤ v) :
    0 ≤ fSatDeriv α κ v := by
  rw [fSatDeriv_eq]
  positivity

/-- Global upper bound $f'_{\mathrm{sat}}(v) \le \frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$
for $\alpha, \kappa > 0$ and all $v \in \mathbb{R}$. -/
theorem fSatDeriv_le_fSatDerivMax {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (v : ℝ) :
    fSatDeriv α κ v ≤ fSatDerivMax α κ := by
  have hmax_pos : 0 < fSatDerivMax α κ := by
    rw [fSatDerivMax_eq]
    positivity
  by_cases hv : v ≤ 0
  · have hle : fSatDeriv α κ v ≤ 0 := by
      rw [fSatDeriv_eq]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  · push Not at hv
    set s := Real.sqrt (3 * κ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 3 * κ := Real.sq_sqrt (by positivity)
    have hs_split : s = Real.sqrt 3 * Real.sqrt κ :=
      Real.sqrt_mul (by norm_num) κ
    set t := s * v
    have hkv2 : κ * v ^ 2 = t ^ 2 / 3 := by
      have h1 : t ^ 2 = s ^ 2 * v ^ 2 := by ring
      rw [h1, hs_sq]
      ring
    have hdiff : fSatDerivMax α κ - fSatDeriv α κ v =
        3 * Real.sqrt 3 * α / (8 * Real.sqrt κ * (3 + t ^ 2) ^ 2) *
          ((t - 1) ^ 2 * ((t + 1) ^ 2 + 8)) := by
      have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h1kv : 1 + κ * v ^ 2 = (3 + t ^ 2) / 3 := by
        rw [hkv2]
        ring
      have hv_eq : v = t / (Real.sqrt 3 * Real.sqrt κ) := by
        have hne : Real.sqrt 3 * Real.sqrt κ ≠ 0 := by positivity
        dsimp [t]
        rw [hs_split]
        field_simp
      rw [fSatDerivMax_eq, fSatDeriv_eq, h1kv]
      nth_rw 1 [hv_eq]
      field_simp
      nlinarith [hr3]
    have hnonneg : 0 ≤ fSatDerivMax α κ - fSatDeriv α κ v := by
      rw [hdiff]
      positivity
    linarith

/-- Symmetric Lipschitz slope bound $|f'_{\mathrm{sat}}(v)| \le f'_{\mathrm{sat,max}}$ for
$\alpha, \kappa > 0$. -/
theorem abs_fSatDeriv_le_fSatDerivMax {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (v : ℝ) :
    |fSatDeriv α κ v| ≤ fSatDerivMax α κ := by
  rw [abs_le]
  refine ⟨?_, fSatDeriv_le_fSatDerivMax hα hκ v⟩
  have hneg := fSatDeriv_le_fSatDerivMax hα hκ (-v)
  rw [fSatDeriv_neg] at hneg
  linarith

/-- Characterization of the maximizer: $f'_{\mathrm{sat}}(v) =
\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$ if and only if $v = \frac{1}{\sqrt{3\kappa}}$. -/
theorem fSatDeriv_eq_fSatDerivMax_iff {α κ v : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    fSatDeriv α κ v = fSatDerivMax α κ ↔ v = 1 / Real.sqrt (3 * κ) := by
  constructor
  · intro heq
    have hv_pos : 0 < v := by
      by_contra hnp
      push Not at hnp
      have hle : fSatDeriv α κ v ≤ 0 := by
        rw [fSatDeriv_eq]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      have hmax_pos : 0 < fSatDerivMax α κ := by
        rw [fSatDerivMax_eq]
        positivity
      linarith
    set s := Real.sqrt (3 * κ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 3 * κ := Real.sq_sqrt (by positivity)
    have hs_split : s = Real.sqrt 3 * Real.sqrt κ := Real.sqrt_mul (by norm_num) κ
    set t := s * v
    have hkv2 : κ * v ^ 2 = t ^ 2 / 3 := by
      have h1 : t ^ 2 = s ^ 2 * v ^ 2 := by ring
      rw [h1, hs_sq]
      ring
    have hdiff : fSatDerivMax α κ - fSatDeriv α κ v =
        3 * Real.sqrt 3 * α / (8 * Real.sqrt κ * (3 + t ^ 2) ^ 2) *
          ((t - 1) ^ 2 * ((t + 1) ^ 2 + 8)) := by
      have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h1kv : 1 + κ * v ^ 2 = (3 + t ^ 2) / 3 := by rw [hkv2]; ring
      have hv_eq : v = t / (Real.sqrt 3 * Real.sqrt κ) := by
        dsimp [t]; rw [hs_split]; field_simp
      rw [fSatDerivMax_eq, fSatDeriv_eq, h1kv]
      nth_rw 1 [hv_eq]
      field_simp
      nlinarith [hr3]
    have hzero : 3 * Real.sqrt 3 * α / (8 * Real.sqrt κ * (3 + t ^ 2) ^ 2) *
        ((t - 1) ^ 2 * ((t + 1) ^ 2 + 8)) = 0 := by
      linarith [hdiff]
    have hpref : 3 * Real.sqrt 3 * α / (8 * Real.sqrt κ * (3 + t ^ 2) ^ 2) ≠ 0 := by
      positivity
    have hfac_ne : (t + 1) ^ 2 + 8 ≠ 0 := by positivity
    have hprod : (t - 1) ^ 2 * ((t + 1) ^ 2 + 8) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hpref
    have ht1 : (t - 1) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hfac_ne
    have ht_eq : s * v = 1 := by
      have hsub : t - 1 = 0 := sq_eq_zero_iff.mp ht1
      linarith
    exact (eq_div_iff hs_pos.ne').mpr (by simpa [mul_comm] using ht_eq)
  · intro hv
    rw [hv, fSatDeriv_eq, fSatDerivMax_eq]
    have hs_pos : 0 < Real.sqrt (3 * κ) := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : Real.sqrt (3 * κ) ^ 2 = 3 * κ := Real.sq_sqrt (by positivity)
    have hs_split : Real.sqrt (3 * κ) = Real.sqrt 3 * Real.sqrt κ :=
      Real.sqrt_mul (by norm_num) κ
    have hr3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1kv : 1 + κ * (1 / Real.sqrt (3 * κ)) ^ 2 = 4 / 3 := by
      have hsq : (1 / Real.sqrt (3 * κ)) ^ 2 = 1 / (3 * κ) := by
        rw [div_pow, one_pow, hs_sq]
      rw [hsq]
      field_simp
      ring
    rw [h1kv, hs_split]
    field_simp
    nlinarith [hr3]

/-- Exact global maximum theorem for `fSatDeriv`: $f'_{\mathrm{sat}}(1/\sqrt{3\kappa}) =
\frac{3\sqrt{3}}{8}\frac{\alpha}{\sqrt{\kappa}}$ is the greatest value of $f'_{\mathrm{sat}}$ on
$\mathbb{R}$. -/
theorem isGreatest_range_fSatDeriv {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    IsGreatest (Set.range (fSatDeriv α κ)) (fSatDerivMax α κ) := by
  refine ⟨⟨1 / Real.sqrt (3 * κ), (fSatDeriv_eq_fSatDerivMax_iff hα hκ).mpr rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact fSatDeriv_le_fSatDerivMax hα hκ v

/-! ### Two-state NOS node dynamics, nullclines, and steady-state operators -/

/-- General $v$-state drift $\dot v_i = f_{\mathrm{sat}}(v_i) + \beta v_i + \gamma - \xi u_i + I_i
- \lambda v_i - \chi(v_i - v_{\mathrm{rest}})$ retaining explicit recovery scaling $\xi$. -/
noncomputable def nosVDriftGen (α κ β γ ξ lam χ vRest I v u : ℝ) : ℝ :=
  fSat α κ v + β * v + γ - ξ * u + I - lam * v - χ * (v - vRest)

theorem nosVDriftGen_eq (α κ β γ ξ lam χ vRest I v u : ℝ) :
    nosVDriftGen α κ β γ ξ lam χ vRest I v u =
      fSat α κ v + β * v + γ - ξ * u + I - lam * v - χ * (v - vRest) := by rfl

/-- Standard normalised $v$-state drift ($\xi = 1$). -/
noncomputable def nosVDrift (α κ β γ lam χ vRest I v u : ℝ) : ℝ :=
  nosVDriftGen α κ β γ 1 lam χ vRest I v u

theorem nosVDrift_eq (α κ β γ lam χ vRest I v u : ℝ) :
    nosVDrift α κ β γ lam χ vRest I v u =
      fSat α κ v + β * v + γ - u + I - lam * v - χ * (v - vRest) := by
  simp [nosVDrift, nosVDriftGen]

/-- Recovery $u$-state drift $\dot u_i = a(b v_i - u_i) - \mu u_i$. -/
def nosUDrift (a b μ v u : ℝ) : ℝ :=
  a * (b * v - u) - μ * u

theorem nosUDrift_eq (a b μ v u : ℝ) : nosUDrift a b μ v u = a * (b * v - u) - μ * u := by rfl

theorem nosUDrift_linear_eq (a b μ v u : ℝ) :
    nosUDrift a b μ v u = a * b * v - (a + μ) * u := by
  rw [nosUDrift_eq]
  ring

/-- No-input $v$-nullcline $u = f_{\mathrm{sat}}(v) + (\beta - \lambda - \chi) v + \gamma +
\chi v_{\mathrm{rest}}$. -/
noncomputable def nosVNullcline (α κ β γ lam χ vRest v : ℝ) : ℝ :=
  fSat α κ v + (β - lam - χ) * v + γ + χ * vRest

theorem nosVNullcline_eq (α κ β γ lam χ vRest v : ℝ) :
    nosVNullcline α κ β γ lam χ vRest v =
      fSat α κ v + (β - lam - χ) * v + γ + χ * vRest := by rfl

/-- Recovery $u$-nullcline $u = \frac{ab}{a + \mu} v$. -/
noncomputable def nosUNullcline (a b μ v : ℝ) : ℝ :=
  a * b / (a + μ) * v

theorem nosUNullcline_eq (a b μ v : ℝ) :
    nosUNullcline a b μ v = a * b / (a + μ) * v := by rfl

/-- Effective linear slope $L = \beta - \lambda - \chi - \frac{ab}{a + \mu}$ in the scalar
equilibrium reduction ($\xi = 1$). -/
noncomputable def nosLinSlope (β lam χ a b μ : ℝ) : ℝ :=
  β - lam - χ - a * b / (a + μ)

theorem nosLinSlope_eq (β lam χ a b μ : ℝ) :
    nosLinSlope β lam χ a b μ = β - lam - χ - a * b / (a + μ) := by rfl

/-- Effective constant baseline $C = \gamma + \chi v_{\mathrm{rest}} + I^*$ in the scalar
equilibrium reduction. -/
def nosConstDrive (γ χ vRest IStar : ℝ) : ℝ :=
  γ + χ * vRest + IStar

theorem nosConstDrive_eq (γ χ vRest IStar : ℝ) :
    nosConstDrive γ χ vRest IStar = γ + χ * vRest + IStar := by rfl

/-- Scalar subthreshold equilibrium map $F(v) = f_{\mathrm{sat}}(v) + L v + C$. -/
noncomputable def nosEqMap (α κ L C v : ℝ) : ℝ :=
  fSat α κ v + L * v + C

theorem nosEqMap_eq (α κ L C v : ℝ) :
    nosEqMap α κ L C v = fSat α κ v + L * v + C := by rfl

theorem nosEqMap_def (α κ L C : ℝ) :
    nosEqMap α κ L C = fun v ↦ fSat α κ v + L * v + C := by rfl

@[simp]
theorem nosEqMap_zero (α κ L C : ℝ) : nosEqMap α κ L C 0 = C := by
  simp [nosEqMap]

/-- Net drain $\Lambda_{\xi} = \lambda + \chi + \frac{\xi a b}{a + \mu} - \beta$ with explicit
recovery-rate coupling $\xi$. -/
noncomputable def netDrainGen (ξ β lam χ a b μ : ℝ) : ℝ :=
  lam + χ + ξ * a * b / (a + μ) - β

theorem netDrainGen_eq (ξ β lam χ a b μ : ℝ) :
    netDrainGen ξ β lam χ a b μ = lam + χ + ξ * a * b / (a + μ) - β := by rfl

/-- Net drain $\Lambda = \lambda + \chi + \frac{ab}{a + \mu} - \beta$ ($\xi = 1$). -/
noncomputable def netDrain (β lam χ a b μ : ℝ) : ℝ :=
  lam + χ + a * b / (a + μ) - β

theorem netDrain_eq (β lam χ a b μ : ℝ) :
    netDrain β lam χ a b μ = lam + χ + a * b / (a + μ) - β := by rfl

theorem nosLinSlope_eq_neg_netDrain (β lam χ a b μ : ℝ) :
    nosLinSlope β lam χ a b μ = -netDrain β lam χ a b μ := by
  rw [nosLinSlope_eq, netDrain_eq]
  ring

/-- Network small-signal operational margin
$\Delta_{\mathrm{net}} = \Lambda - f'_{\mathrm{sat}}(v^*) - g \rho(W)$. -/
noncomputable def netMargin (α κ β lam χ a b μ g ρW vStar : ℝ) : ℝ :=
  netDrain β lam χ a b μ - fSatDeriv α κ vStar - g * ρW

theorem netMargin_eq (α κ β lam χ a b μ g ρW vStar : ℝ) :
    netMargin α κ β lam χ a b μ g ρW vStar =
      netDrain β lam χ a b μ - fSatDeriv α κ vStar - g * ρW := by rfl

/-- Quadratic small-signal operational margin
$\Delta_{\mathrm{op}} = \frac{L^2}{4\alpha} - (\gamma + I_{\max})$ ($v_{\mathrm{rest}} = 0$). -/
noncomputable def opMargin (α L γ IMax : ℝ) : ℝ :=
  L ^ 2 / (4 * α) - (γ + IMax)

theorem opMargin_eq (α L γ IMax : ℝ) :
    opMargin α L γ IMax = L ^ 2 / (4 * α) - (γ + IMax) := by rfl

/-- General quadratic small-signal operational margin
$\frac{L^2}{4\alpha} - (\gamma + \chi v_{\mathrm{rest}} + I_{\max})$. -/
noncomputable def opMarginRest (α L γ χ vRest IMax : ℝ) : ℝ :=
  L ^ 2 / (4 * α) - (γ + χ * vRest + IMax)

theorem opMarginRest_eq (α L γ χ vRest IMax : ℝ) :
    opMarginRest α L γ χ vRest IMax = L ^ 2 / (4 * α) - (γ + χ * vRest + IMax) := by rfl

/-! ### Local Jacobian, Perron-mode Jacobian, and block network Jacobian -/

/-- Local linearised $v$-diagonal entry
$\bar d = f'_{\mathrm{sat}}(v^*) + \beta - \lambda - \chi$. -/
def nosDamping (fDeriv β lam χ : ℝ) : ℝ :=
  fDeriv + β - lam - χ

theorem nosDamping_eq (fDeriv β lam χ : ℝ) :
    nosDamping fDeriv β lam χ = fDeriv + β - lam - χ := by rfl

/-- Single-node $2 \times 2$ Jacobian
$J_i = \begin{bmatrix} \bar d & -1 \\ ab & -(a + \mu) \end{bmatrix}$. -/
def nosNodeJacobian (dBar a b μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then dBar else -1)
    else (if j = 0 then a * b else -(a + μ))

theorem nosNodeJacobian_eq (dBar a b μ : ℝ) :
    nosNodeJacobian dBar a b μ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then dBar else -1)
        else (if j = 0 then a * b else -(a + μ)) := by rfl

@[simp]
theorem nosNodeJacobian_zero_zero (dBar a b μ : ℝ) :
    nosNodeJacobian dBar a b μ 0 0 = dBar := by rfl

@[simp]
theorem nosNodeJacobian_zero_one (dBar a b μ : ℝ) :
    nosNodeJacobian dBar a b μ 0 1 = -1 := by rfl

@[simp]
theorem nosNodeJacobian_one_zero (dBar a b μ : ℝ) :
    nosNodeJacobian dBar a b μ 1 0 = a * b := by rfl

@[simp]
theorem nosNodeJacobian_one_one (dBar a b μ : ℝ) :
    nosNodeJacobian dBar a b μ 1 1 = -(a + μ) := by rfl

/-- Trace $T_i = \bar d - (a + \mu)$ of the single-node Jacobian. -/
def nosNodeTrace (dBar a μ : ℝ) : ℝ :=
  dBar - (a + μ)

theorem nosNodeTrace_eq (dBar a μ : ℝ) : nosNodeTrace dBar a μ = dBar - (a + μ) := by rfl

/-- Determinant $\Delta_i = ab - \bar d (a + \mu)$ of the single-node Jacobian. -/
def nosNodeDet (dBar a b μ : ℝ) : ℝ :=
  a * b - dBar * (a + μ)

theorem nosNodeDet_eq (dBar a b μ : ℝ) :
    nosNodeDet dBar a b μ = a * b - dBar * (a + μ) := by rfl

/-- Critical scalar coupling threshold
$k^\star = \min\{a + \mu - \bar d,\; \frac{ab}{a + \mu} - \bar d\}$. -/
noncomputable def kStar (dBar a b μ : ℝ) : ℝ :=
  min (a + μ - dBar) (a * b / (a + μ) - dBar)

theorem kStar_eq (dBar a b μ : ℝ) :
    kStar dBar a b μ = min (a + μ - dBar) (a * b / (a + μ) - dBar) := by rfl

/-- Critical network coupling gain $g_\star = k^\star / \rho(W)$. -/
noncomputable def gStar (dBar a b μ ρW : ℝ) : ℝ :=
  kStar dBar a b μ / ρW

theorem gStar_eq (dBar a b μ ρW : ℝ) :
    gStar dBar a b μ ρW = kStar dBar a b μ / ρW := by rfl

/-- Effective $2 \times 2$ complex eigenmode Jacobian
$J_{\mathrm{eff}}(\omega) =
\begin{bmatrix} \bar d + g\omega & -1 \\ ab & -(a+\mu) \end{bmatrix}$. -/
def nosEffJacobian (dBar g a b μ : ℝ) (ω : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (dBar : ℂ) + (g : ℂ) * ω else -1)
    else (if j = 0 then ((a * b : ℝ) : ℂ) else -((a + μ : ℝ) : ℂ))

theorem nosEffJacobian_eq (dBar g a b μ : ℝ) (ω : ℂ) :
    nosEffJacobian dBar g a b μ ω =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (dBar : ℂ) + (g : ℂ) * ω else -1)
        else (if j = 0 then ((a * b : ℝ) : ℂ) else -((a + μ : ℝ) : ℂ)) := by rfl

@[simp]
theorem nosEffJacobian_zero_zero (dBar g a b μ : ℝ) (ω : ℂ) :
    nosEffJacobian dBar g a b μ ω 0 0 = (dBar : ℂ) + (g : ℂ) * ω := by rfl

@[simp]
theorem nosEffJacobian_zero_one (dBar g a b μ : ℝ) (ω : ℂ) :
    nosEffJacobian dBar g a b μ ω 0 1 = -1 := by rfl

@[simp]
theorem nosEffJacobian_one_zero (dBar g a b μ : ℝ) (ω : ℂ) :
    nosEffJacobian dBar g a b μ ω 1 0 = ((a * b : ℝ) : ℂ) := by rfl

@[simp]
theorem nosEffJacobian_one_one (dBar g a b μ : ℝ) (ω : ℂ) :
    nosEffJacobian dBar g a b μ ω 1 1 = -((a + μ : ℝ) : ℂ) := by rfl

/-- Coupled $2N \times 2N$ block network Jacobian
$\mathcal{J} = \begin{bmatrix} D + G & -I_N \\ ab I_N & -(a + \mu) I_N \end{bmatrix}$. -/
def nosBlockJacobian {ι : Type*} [DecidableEq ι] (dVec : ι → ℝ) (G : Matrix ι ι ℝ)
    (a b μ : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal dVec + G) (-1)
    ((a * b) • (1 : Matrix ι ι ℝ)) (-(a + μ) • (1 : Matrix ι ι ℝ))

theorem nosBlockJacobian_eq {ι : Type*} [DecidableEq ι] (dVec : ι → ℝ) (G : Matrix ι ι ℝ)
    (a b μ : ℝ) :
    nosBlockJacobian dVec G a b μ =
      Matrix.fromBlocks (Matrix.diagonal dVec + G) (-1)
        ((a * b) • (1 : Matrix ι ι ℝ)) (-(a + μ) • (1 : Matrix ι ι ℝ)) := by rfl

/-! ### Differentiable resets, surrogate gradient homotopy, and per-link gates -/

/-- Event-triggered exponential soft reset $v^+ = c + (v - c) e^{-r_{\mathrm{reset}} \Delta t}$. -/
noncomputable def softExpResetV (c rReset dt v : ℝ) : ℝ :=
  c + (v - c) * Real.exp (-rReset * dt)

theorem softExpResetV_eq (c rReset dt v : ℝ) :
    softExpResetV c rReset dt v = c + (v - c) * Real.exp (-rReset * dt) := by rfl

@[simp]
theorem softExpResetV_self (c rReset dt : ℝ) : softExpResetV c rReset dt c = c := by
  simp [softExpResetV]

/-- Discrete-time gated soft reset
$v_{t+1} = (1 - S)\tilde v + S (c + (\tilde v - c) e^{-r_{\mathrm{reset}} \Delta t})$. -/
noncomputable def discreteSoftResetV (c rReset dt s vTilde : ℝ) : ℝ :=
  (1 - s) * vTilde + s * softExpResetV c rReset dt vTilde

theorem discreteSoftResetV_eq (c rReset dt s vTilde : ℝ) :
    discreteSoftResetV c rReset dt s vTilde =
      (1 - s) * vTilde + s * softExpResetV c rReset dt vTilde := by rfl

@[simp]
theorem discreteSoftResetV_zero (c rReset dt vTilde : ℝ) :
    discreteSoftResetV c rReset dt 0 vTilde = vTilde := by
  simp [discreteSoftResetV]

@[simp]
theorem discreteSoftResetV_one (c rReset dt vTilde : ℝ) :
    discreteSoftResetV c rReset dt 1 vTilde = softExpResetV c rReset dt vTilde := by
  simp [discreteSoftResetV]

/-- Logistic sigmoid $\sigma_{\kappa_\sigma}(x) = \mathrm{sigmoid}(\kappa_\sigma x) =
\frac{1}{1 + e^{-\kappa_\sigma x}}$. -/
noncomputable def logisticSigmoid (κσ x : ℝ) : ℝ :=
  Real.sigmoid (κσ * x)

theorem logisticSigmoid_eq_sigmoid (κσ x : ℝ) :
    logisticSigmoid κσ x = Real.sigmoid (κσ * x) := by rfl

theorem logisticSigmoid_eq (κσ x : ℝ) :
    logisticSigmoid κσ x = 1 / (1 + Real.exp (-κσ * x)) := by
  rw [logisticSigmoid_eq_sigmoid, Real.sigmoid_def, neg_mul, one_div]

/-- Continuous differentiable pullback term
$-r_{\mathrm{reset}} \sigma_{\kappa_\sigma}(v - v_{\mathrm{th}})(v - c)$. -/
noncomputable def contPullback (rReset κσ vTh c v : ℝ) : ℝ :=
  -rReset * logisticSigmoid κσ (v - vTh) * (v - c)

theorem contPullback_eq (rReset κσ vTh c v : ℝ) :
    contPullback rReset κσ vTh c v = -rReset * logisticSigmoid κσ (v - vTh) * (v - c) := by rfl

/-- Fast-sigmoid surrogate derivative $\widehat{\sigma}'(x) = \frac{1}{(1 + \alpha_{\mathrm{sg}}
|x|)^2}$. -/
noncomputable def fastSigmoidDeriv (αsg x : ℝ) : ℝ :=
  1 / (1 + αsg * |x|) ^ 2

theorem fastSigmoidDeriv_eq (αsg x : ℝ) :
    fastSigmoidDeriv αsg x = 1 / (1 + αsg * |x|) ^ 2 := by rfl

@[simp]
theorem fastSigmoidDeriv_zero (αsg : ℝ) : fastSigmoidDeriv αsg 0 = 1 := by
  simp [fastSigmoidDeriv]

@[simp]
theorem fastSigmoidDeriv_neg (αsg x : ℝ) :
    fastSigmoidDeriv αsg (-x) = fastSigmoidDeriv αsg x := by
  simp [fastSigmoidDeriv]

/-- Sharpness homotopy schedule
$\kappa_\sigma(t) = \kappa_{\sigma,0} + (\kappa_{\sigma,\mathrm{final}} - \kappa_{\sigma,0})
\min\{1, t / T_h\}$. -/
noncomputable def homotopySharpness (κ0 κFinal Th t : ℝ) : ℝ :=
  κ0 + (κFinal - κ0) * min 1 (t / Th)

theorem homotopySharpness_eq (κ0 κFinal Th t : ℝ) :
    homotopySharpness κ0 κFinal Th t = κ0 + (κFinal - κ0) * min 1 (t / Th) := by rfl

/-- Capacity-fade link gate $g(x) = (1 - x)^p$. -/
noncomputable def capacityFadeGate (p x : ℝ) : ℝ :=
  (1 - x) ^ p

theorem capacityFadeGate_eq (p x : ℝ) : capacityFadeGate p x = (1 - x) ^ p := by rfl

/-- Logistic per-link gate $g(x) = \mathrm{sigmoid}(k(\theta - x)) =
\frac{1}{1 + \exp(k(x - \theta))}$. -/
noncomputable def linkLogisticGate (k θ x : ℝ) : ℝ :=
  Real.sigmoid (k * (θ - x))

theorem linkLogisticGate_eq_sigmoid (k θ x : ℝ) :
    linkLogisticGate k θ x = Real.sigmoid (k * (θ - x)) := by rfl

theorem linkLogisticGate_eq (k θ x : ℝ) :
    linkLogisticGate k θ x = 1 / (1 + Real.exp (k * (x - θ))) := by
  rw [linkLogisticGate_eq_sigmoid, Real.sigmoid_def, show -(k * (θ - x)) = k * (x - θ) by ring,
    one_div]

/-- General per-link queue drift $\dot q_{ij} = -\zeta q_{ij} + \Phi(S_j) - \Psi(q_{ij})$. -/
def linkQueueDrift (ζ : ℝ) (Φ Ψ : ℝ → ℝ) (s q : ℝ) : ℝ :=
  -ζ * q + Φ s - Ψ q

theorem linkQueueDrift_eq (ζ : ℝ) (Φ Ψ : ℝ → ℝ) (s q : ℝ) :
    linkQueueDrift ζ Φ Ψ s q = -ζ * q + Φ s - Ψ q := by rfl

/-- Dimensionless leaky-accumulator link-queue drift
$\dot q_{ij} = \tau_q^{-1}(-q_{ij} + \sigma_s(S_j))$. -/
noncomputable def leakyLinkQueueDrift (τq : ℝ) (σs : ℝ → ℝ) (s q : ℝ) : ℝ :=
  (-q + σs s) / τq

theorem leakyLinkQueueDrift_eq (τq : ℝ) (σs : ℝ → ℝ) (s q : ℝ) :
    leakyLinkQueueDrift τq σs s q = (-q + σs s) / τq := by rfl

/-- Effective gated coupling matrix $W^{\mathrm{eff}}_{ij} = W_{ij} g_{ij}$. -/
def effWeight {ι : Type*} (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ W i j * gate i j

theorem effWeight_eq {ι : Type*} (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) :
    effWeight W gate = Matrix.of fun i j ↦ W i j * gate i j := by rfl

@[simp]
theorem effWeight_apply {ι : Type*} (W : Matrix ι ι ℝ) (gate : ι → ι → ℝ) (i j : ι) :
    effWeight W gate i j = W i j * gate i j := by rfl

/-! ### Causal exponential shot-noise smoothing kernels -/

/-- Right-continuous Heaviside unit step $H(t) = \mathbf{1}_{[0, \infty)}(t)$. -/
noncomputable def heavisideStep (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

theorem heavisideStep_eq (t : ℝ) : heavisideStep t = if 0 ≤ t then 1 else 0 := by rfl

/-- Causal exponential smoothing kernel $\kappa_s(t) = e^{-t/\tau_s}\mathbf{1}_{t\ge 0}$. -/
noncomputable def expShotKernel (τs t : ℝ) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (-s / τs)) t

theorem expShotKernel_eq (τs t : ℝ) :
    expShotKernel τs t = (Set.Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (-s / τs)) t := by rfl

theorem expShotKernel_of_nonneg {t : ℝ} (τs : ℝ) (ht : 0 ≤ t) :
    expShotKernel τs t = Real.exp (-t / τs) := by rw [expShotKernel_eq, Set.indicator_of_mem ht]

/-- Causality of the exponential shot-noise kernel: $\kappa_s(t) = 0$ for $t < 0$. -/
theorem expShotKernel_of_neg {t : ℝ} (τs : ℝ) (ht : t < 0) : expShotKernel τs t = 0 := by
  rw [expShotKernel_eq, Set.indicator_of_notMem (not_le.mpr ht)]

/-- Pointwise factorization $\kappa_s(t) = e^{-t/\tau_s} H(t)$ in terms of `heavisideStep`. -/
theorem expShotKernel_eq_mul_heavisideStep (τs t : ℝ) :
    expShotKernel τs t = Real.exp (-t / τs) * heavisideStep t := by
  rw [heavisideStep_eq]; split_ifs with ht
  · rw [expShotKernel_of_nonneg τs ht, mul_one]
  · rw [expShotKernel_of_neg τs (lt_of_not_ge ht), mul_zero]

/-- Unit-area normalised exponential smoothing kernel $\tau_s^{-1}\kappa_s(t)$. -/
noncomputable def normExpShotKernel (τs t : ℝ) : ℝ := (1 / τs) * expShotKernel τs t

theorem normExpShotKernel_eq (τs t : ℝ) :
    normExpShotKernel τs t = (1 / τs) * expShotKernel τs t := by rfl

/-- Physical rate $r_{\mathrm{phys}} = r / \Delta t$ in $\mathrm{s}^{-1}$ corresponding to a
dimensionless per-bin rate $r$ with bin width $\Delta t$ (Section 2.2). -/
noncomputable def physRate (r dt : ℝ) : ℝ := r / dt

theorem physRate_eq (r dt : ℝ) : physRate r dt = r / dt := by rfl

theorem physRate_five_ms (r : ℝ) : physRate r (5 / 1000) = 200 * r := by
  rw [physRate_eq]
  ring

/-- Continuous-time graph-local delayed synaptic and exogenous drive
$I_i(t) = \sum_j w_{ij}\,g(q_{ij}(t))\,S_j(t - \tau_{ij}) + \eta_i(t)$
(Equation (6), Fig. 1). -/
noncomputable def nosGraphDelayedInput {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    (g : ℝ → ℝ) (q : ι → ι → ℝ → ℝ) (S : ι → ℝ → ℝ) (τ : ι → ι → ℝ)
    (η : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  (∑ j : ι, W i j * g (q i j t) * S j (t - τ i j)) + η i t

theorem nosGraphDelayedInput_eq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    (g : ℝ → ℝ) (q : ι → ι → ℝ → ℝ) (S : ι → ℝ → ℝ) (τ : ι → ι → ℝ)
    (η : ι → ℝ → ℝ) (i : ι) (t : ℝ) :
    nosGraphDelayedInput W g q S τ η i t =
      (∑ j : ι, W i j * g (q i j t) * S j (t - τ i j)) + η i t := by rfl

/-- Adaptive firing threshold $v_{\mathrm{th}}(t) = v_{\mathrm{th,base}} + \sigma\,\xi(t)$
(Equations (15) and (25)). -/
def adaptThreshold (vThBase σ ξ : ℝ) : ℝ := vThBase + σ * ξ

theorem adaptThreshold_eq (vThBase σ ξ : ℝ) : adaptThreshold vThBase σ ξ = vThBase + σ * ξ := by rfl

/-- Activity-dependent recovery rate $a(t) = a_0 + \kappa_{\mathrm{adapt}}\,\overline{S}_i(t)$
(Equation (15)). -/
def adaptRecoveryRate (a₀ κAdapt sBar : ℝ) : ℝ := a₀ + κAdapt * sBar

theorem adaptRecoveryRate_eq (a₀ κAdapt sBar : ℝ) :
    adaptRecoveryRate a₀ κAdapt sBar = a₀ + κAdapt * sBar := by rfl

/-- Coupled network state $(v, u, \mathrm{buf})$ of the discrete-time NOS simulator (Algorithm 1,
`L2280`), storing `v`, `u`, and per-edge FIFO spike arrival buffers `buf j i`. -/
@[ext]
structure NosSimState (ι : Type*) where
  /-- Node membrane / congestion states $v_i$. -/
  v : ι → ℝ
  /-- Node recovery states $u_i$. -/
  u : ι → ℝ
  /-- Per-edge scheduled spike ring buffers `buf j i` for directed edges $j \to i$. -/
  buf : ι → ι → List ℝ

end Papers.arxiv_2509_23516

end
