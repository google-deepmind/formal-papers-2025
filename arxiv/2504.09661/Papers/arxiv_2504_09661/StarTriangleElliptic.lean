module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# Baxter–Enting Auxiliary Integrals, Legendre ODE, and Elliptic-Integral Determination

Analytic and elliptic-integral core of Section 4 (`chapter:4`, L2595–2980) of "Ising 100: review
of solutions" (`arXiv:2504.09661v1`).

## Main declarations
- `baxterA`, `baxterB`, `baxterC`, `hasDerivAt_baxterA_K`, `hasDerivAt_baxterB_K`,
  `hasDerivAt_baxterC_K`, `hasDerivAt_baxterA_k`, `mul_deriv_baxterA_k`,
  `hasDerivAt_baxterB_k`, `mul_deriv_one_sub_sq_mul_baxterB_k`:
  repaired Baxter–Enting auxiliary integrals and their $K$- and $k$-derivative identities.
- `ode_elimination_legendre`, `ode_elimination_sturm_liouville`:
  elimination of the coupled Baxter–Enting system to Legendre's second-order differential equation.
- `baxterA_eq_legendreF_lowTemp`, `tendsto_baxterA_lowTemp`, `baxterB_eq_legendre_lowTemp`,
  `tendsto_baxterB_lowTemp`, `baxterALow`, `baxterBLow`, `hasDerivAt_baxterALow`,
  `hasDerivAt_baxterBLow`, `baxterLow_normalization`:
  low-temperature ($0 < k < 1$) complete elliptic-integral limits, coupled ODE verification, and
  Legendre normalization $a(k) A(\infty, k) - b(k) B(\infty, k) = 1$.
- `baxterA_eq_legendreF_highTemp`, `tendsto_baxterA_highTemp`, `baxterB_eq_legendre_highTemp`,
  `tendsto_baxterB_highTemp`, `baxterAHigh`, `baxterBHigh`, `hasDerivAt_baxterAHigh`,
  `hasDerivAt_baxterBHigh`, `baxterHigh_normalization`:
  high-temperature ($1 < k$) complete elliptic-integral limits, coupled ODE verification, and
  Legendre normalization.
- `landenModulus`, `baxterAUnified`, `baxterBUnified`, `baxterAUnified_eq_low`,
  `baxterBUnified_eq_low`, `baxterAUnified_eq_high`, `baxterBUnified_eq_high`,
  `tendsto_legendreK_landenModulus_sub_log`, `tendsto_baxterBUnified_singularity`:
  Landen unification of the low- and high-temperature branches and the symmetric logarithmic
  critical singularity of $b(k)$ at $k = 1$.

## Source correspondence
- Section 4 (`chapter:4`, L2595–2980) of `arXiv:2504.09661v1`.

## Formalization notes
- Eqs. `integrals` (L2601–2604): printed `\sinh^2 2x` is repaired to `\sinh^2 x` so that
  $\partial_K A$ and $\partial_K B$ match eq. `fprime` (L2591) and the substitution at L2859.
- L2788: printed `a'(k) = k b'(k) + (1 + k^2) c(k)` is repaired to
  `a(k) = k b'(k) + (1 + k^2) c(k)`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Filter Topology Set TauCeti.Real

/-! ### 1. Baxter–Enting Auxiliary Integrals and Coupled Differential Identities -/

/-- The first Baxter–Enting auxiliary integral
$A(K, k) = \int_0^{2K} \frac{dx}{\sqrt{1 + k^2 \sinh^2 x}}$. -/
noncomputable def baxterA (K k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * K), 1 / √(1 + k ^ 2 * Real.sinh x ^ 2)

/-- The second Baxter–Enting auxiliary integral
$B(K, k) = \int_0^{2K} \frac{\tanh^2 x}{\sqrt{1 + k^2 \sinh^2 x}}\,dx$. -/
noncomputable def baxterB (K k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * K), Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2)

/-- The Baxter–Enting boundary term
$C(K, k) = \frac{\tanh(2K)}{\sqrt{1 + k^2 \sinh^2(2K)}}$. -/
noncomputable def baxterC (K k : ℝ) : ℝ :=
  Real.tanh (2 * K) / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2)

/-- Definitional unfolding of `baxterA`. -/
theorem baxterA_def (K k : ℝ) :
    baxterA K k = ∫ x in (0 : ℝ)..(2 * K), 1 / √(1 + k ^ 2 * Real.sinh x ^ 2) := by rfl

/-- Definitional unfolding of `baxterB`. -/
theorem baxterB_def (K k : ℝ) :
    baxterB K k = ∫ x in (0 : ℝ)..(2 * K), Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2) := by
  rfl

/-- Definitional unfolding of `baxterC`. -/
theorem baxterC_def (K k : ℝ) :
    baxterC K k = Real.tanh (2 * K) / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) := by rfl

private lemma one_add_sq_sinh_pos (k x : ℝ) : 0 < 1 + k ^ 2 * Real.sinh x ^ 2 := by positivity

private lemma continuous_baxterA_integrand (k : ℝ) :
    Continuous fun x : ℝ ↦ 1 / √(1 + k ^ 2 * Real.sinh x ^ 2) := by
  refine continuous_const.div ?_ fun x ↦ (Real.sqrt_pos.mpr (one_add_sq_sinh_pos k x)).ne'
  fun_prop

private lemma continuous_tanh_fun : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma continuous_baxterB_integrand (k : ℝ) :
    Continuous fun x : ℝ ↦ Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2) := by
  refine (continuous_tanh_fun.pow 2).div ?_ fun x ↦
    (Real.sqrt_pos.mpr (one_add_sq_sinh_pos k x)).ne'
  fun_prop

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfn : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma hasDerivAt_baxterC_inner (k x : ℝ) :
    HasDerivAt (fun t ↦ Real.tanh t / √(1 + k ^ 2 * Real.sinh t ^ 2))
      ((1 + k ^ 2 * Real.sinh x ^ 2 - k ^ 2 * Real.sinh x ^ 2 * Real.cosh x ^ 2) /
        (Real.cosh x ^ 2 * (1 + k ^ 2 * Real.sinh x ^ 2) *
          √(1 + k ^ 2 * Real.sinh x ^ 2))) x := by
  have hD := one_add_sq_sinh_pos k x
  have hsq : √(1 + k ^ 2 * Real.sinh x ^ 2) ^ 2 = 1 + k ^ 2 * Real.sinh x ^ 2 :=
    Real.sq_sqrt hD.le
  have hr : √(1 + k ^ 2 * Real.sinh x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hinner : HasDerivAt (fun t ↦ 1 + k ^ 2 * Real.sinh t ^ 2)
      (k ^ 2 * (2 * Real.sinh x * Real.cosh x)) x := by
    have h1 := ((Real.hasDerivAt_sinh x).pow 2).const_mul (k ^ 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1.const_add 1
  have hsqrt : HasDerivAt (fun t ↦ √(1 + k ^ 2 * Real.sinh t ^ 2))
      (k ^ 2 * (2 * Real.sinh x * Real.cosh x) / (2 * √(1 + k ^ 2 * Real.sinh x ^ 2))) x :=
    hinner.sqrt hD.ne'
  refine ((hasDerivAt_tanh x).div hsqrt hr).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hr, hD.ne']
  rw [hsq]

private lemma continuous_baxterC_deriv (k : ℝ) :
    Continuous fun x : ℝ ↦
      (1 + k ^ 2 * Real.sinh x ^ 2 - k ^ 2 * Real.sinh x ^ 2 * Real.cosh x ^ 2) /
        (Real.cosh x ^ 2 * (1 + k ^ 2 * Real.sinh x ^ 2) *
          √(1 + k ^ 2 * Real.sinh x ^ 2)) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  have h1 := (Real.cosh_pos x).ne'
  have h2 := (one_add_sq_sinh_pos k x).ne'
  have h3 := (Real.sqrt_pos.mpr (one_add_sq_sinh_pos k x)).ne'
  positivity

private lemma baxterC_eq_integral (K k : ℝ) :
    baxterC K k = ∫ x in (0 : ℝ)..(2 * K),
      (1 + k ^ 2 * Real.sinh x ^ 2 - k ^ 2 * Real.sinh x ^ 2 * Real.cosh x ^ 2) /
        (Real.cosh x ^ 2 * (1 + k ^ 2 * Real.sinh x ^ 2) *
          √(1 + k ^ 2 * Real.sinh x ^ 2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_baxterC_inner k x)
    ((continuous_baxterC_deriv k).intervalIntegrable _ _)]
  simp [baxterC_def, Real.tanh_eq_sinh_div_cosh]

/-- Derivative of `baxterA K k` with respect to `K`:
$\frac{\partial A}{\partial K} = \frac{2}{\sqrt{1 + k^2 \sinh^2(2K)}}$. -/
theorem hasDerivAt_baxterA_K (K k : ℝ) :
    HasDerivAt (fun u ↦ baxterA u k) (2 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2)) K := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / √(1 + k ^ 2 * Real.sinh x ^ 2))
      MeasureTheory.volume 0 (2 * K) := (continuous_baxterA_integrand k).intervalIntegrable _ _
  have hF : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, 1 / √(1 + k ^ 2 * Real.sinh x ^ 2))
      (1 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2)) (2 * K) :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_baxterA_integrand k).stronglyMeasurableAtFilter _ _)
      (continuous_baxterA_integrand k).continuousAt
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 K := by
    simpa using (hasDerivAt_id' K).const_mul 2
  simpa [baxterA_def, Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm] using
    hF.comp K hmul

/-- Derivative of `baxterB K k` with respect to `K`:
$\frac{\partial B}{\partial K} = \frac{2 \tanh^2(2K)}{\sqrt{1 + k^2 \sinh^2(2K)}}$. -/
theorem hasDerivAt_baxterB_K (K k : ℝ) :
    HasDerivAt (fun u ↦ baxterB u k)
      (2 * Real.tanh (2 * K) ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2)) K := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2))
      MeasureTheory.volume 0 (2 * K) := (continuous_baxterB_integrand k).intervalIntegrable _ _
  have hF : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2))
      (Real.tanh (2 * K) ^ 2 / √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2)) (2 * K) :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_baxterB_integrand k).stronglyMeasurableAtFilter _ _)
      (continuous_baxterB_integrand k).continuousAt
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 K := by
    simpa using (hasDerivAt_id' K).const_mul 2
  simpa [baxterB_def, Function.comp_def, mul_div_assoc, mul_comm, mul_left_comm] using
    hF.comp K hmul

/-- Derivative of `baxterC K k` with respect to `K`. -/
theorem hasDerivAt_baxterC_K (K k : ℝ) :
    HasDerivAt (fun u ↦ baxterC u k)
      (2 * (1 + k ^ 2 * Real.sinh (2 * K) ^ 2 -
          k ^ 2 * Real.sinh (2 * K) ^ 2 * Real.cosh (2 * K) ^ 2) /
        (Real.cosh (2 * K) ^ 2 * (1 + k ^ 2 * Real.sinh (2 * K) ^ 2) *
          √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2))) K := by
  have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 K := by
    simpa using (hasDerivAt_id' K).const_mul 2
  refine ((hasDerivAt_baxterC_inner k (2 * K)).comp K hmul).congr_deriv ?_
  ring

private lemma contDiff_one_add_sq_sinh_inv_sqrt :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ 1 / √(1 + z.1 ^ 2 * Real.sinh z.2 ^ 2)) := by
  have hg : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ 1 + z.1 ^ 2 * Real.sinh z.2 ^ 2) :=
    contDiff_const.add ((contDiff_fst.pow 2).mul ((Real.contDiff_sinh.comp contDiff_snd).pow 2))
  have hsqrt : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ √(1 + z.1 ^ 2 * Real.sinh z.2 ^ 2)) := by
    have hrpow := hg.rpow_const_of_ne (p := (1 / 2 : ℝ)) (fun z ↦ (one_add_sq_sinh_pos z.1 z.2).ne')
    simpa only [← Real.sqrt_eq_rpow] using hrpow
  exact contDiff_const.div hsqrt fun z ↦ (Real.sqrt_pos.mpr (one_add_sq_sinh_pos z.1 z.2)).ne'

private lemma hasDerivAt_inv_sqrt_k (k x : ℝ) :
    HasDerivAt (fun t ↦ 1 / √(1 + t ^ 2 * Real.sinh x ^ 2))
      (-(k * Real.sinh x ^ 2) / ((1 + k ^ 2 * Real.sinh x ^ 2) *
        √(1 + k ^ 2 * Real.sinh x ^ 2))) k := by
  have hD := one_add_sq_sinh_pos k x
  have hr : √(1 + k ^ 2 * Real.sinh x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq : √(1 + k ^ 2 * Real.sinh x ^ 2) ^ 2 = 1 + k ^ 2 * Real.sinh x ^ 2 :=
    Real.sq_sqrt hD.le
  have h1 : HasDerivAt (fun t ↦ 1 + t ^ 2 * Real.sinh x ^ 2) (2 * k * Real.sinh x ^ 2) k := by
    simpa [mul_assoc] using (((hasDerivAt_id' k).pow 2).mul_const (Real.sinh x ^ 2)).const_add 1
  have h2 := h1.sqrt hD.ne'
  refine ((hasDerivAt_const k (1 : ℝ)).div h2 hr).congr_deriv ?_
  field_simp [hr, hD.ne']
  rw [hsq]
  ring

/-- Derivative of `baxterA K` in the modulus `k`:
$\frac{\partial A}{\partial k} = -\int_0^{2K} \frac{k \sinh^2 x}{(1 + k^2 \sinh^2 x)^{3/2}}\,dx$. -/
theorem hasDerivAt_baxterA_k (K k : ℝ) :
    HasDerivAt (baxterA K)
      (∫ x in (0 : ℝ)..(2 * K),
        -(k * Real.sinh x ^ 2) / ((1 + k ^ 2 * Real.sinh x ^ 2) *
          √(1 + k ^ 2 * Real.sinh x ^ 2))) k := by
  let G : ℝ × ℝ → ℝ := fun z ↦ 1 / √(1 + z.1 ^ 2 * Real.sinh z.2 ^ 2)
  have hG : ContDiffOn ℝ 1 G Set.univ := contDiff_one_add_sq_sinh_inv_sqrt.contDiffOn
  obtain ⟨-, h⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (Set.subset_univ ({k} ×ˢ uIcc 0 (2 * K)))
  refine h.congr_deriv (intervalIntegral.integral_congr fun x _ ↦ ?_)
  have hGz := ((hG.differentiableOn one_ne_zero (k, x) (Set.mem_univ _)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ _))).hasFDerivAt
  have hd := hGz.comp_hasDerivAt k ((hasDerivAt_id k).prodMk (hasDerivAt_const k x))
  exact hd.unique (hasDerivAt_inv_sqrt_k k x)

/-- First Baxter–Enting modulus differential identity:
$k \frac{\partial A(K, k)}{\partial k} = B(K, k) - A(K, k) + C(K, k)$. -/
theorem mul_deriv_baxterA_k (K k : ℝ) :
    k * deriv (baxterA K) k = baxterB K k - baxterA K k + baxterC K k := by
  rw [(hasDerivAt_baxterA_k K k).deriv, ← intervalIntegral.integral_const_mul,
    baxterB_def, baxterA_def, baxterC_eq_integral K k]
  have hBA : IntervalIntegrable
      (fun x : ℝ ↦ Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2) -
        1 / √(1 + k ^ 2 * Real.sinh x ^ 2)) MeasureTheory.volume 0 (2 * K) :=
    ((continuous_baxterB_integrand k).sub (continuous_baxterA_integrand k)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub ((continuous_baxterB_integrand k).intervalIntegrable _ _)
      ((continuous_baxterA_integrand k).intervalIntegrable _ _),
    ← intervalIntegral.integral_add hBA ((continuous_baxterC_deriv k).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hD := one_add_sq_sinh_pos k x
  have hsq := Real.sq_sqrt hD.le
  have hr : √(1 + k ^ 2 * Real.sinh x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hr, hD.ne']
  have hcs := Real.cosh_sq_sub_sinh_sq x
  nlinarith [hsq]

/-- Derivative of `baxterB K` in the modulus `k`:
$\frac{\partial B}{\partial k} =
-\int_0^{2K} \frac{k \tanh^2 x \sinh^2 x}{(1 + k^2 \sinh^2 x)^{3/2}}\,dx$. -/
theorem hasDerivAt_baxterB_k (K k : ℝ) :
    HasDerivAt (baxterB K)
      (∫ x in (0 : ℝ)..(2 * K),
        -(k * Real.tanh x ^ 2 * Real.sinh x ^ 2) / ((1 + k ^ 2 * Real.sinh x ^ 2) *
          √(1 + k ^ 2 * Real.sinh x ^ 2))) k := by
  let G : ℝ × ℝ → ℝ := fun z ↦ Real.tanh z.2 ^ 2 / √(1 + z.1 ^ 2 * Real.sinh z.2 ^ 2)
  have ht : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.tanh z.2 ^ 2) := by
    have h1 : (fun z : ℝ × ℝ ↦ Real.tanh z.2) = fun z ↦ Real.sinh z.2 / Real.cosh z.2 :=
      funext fun z ↦ Real.tanh_eq_sinh_div_cosh z.2
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.tanh z.2) := by
      rw [h1]
      exact (Real.contDiff_sinh.comp contDiff_snd).div (Real.contDiff_cosh.comp contDiff_snd)
        fun z ↦ (Real.cosh_pos z.2).ne'
    exact h2.pow 2
  have hG : ContDiffOn ℝ 1 G Set.univ := by
    have heq : G = fun z ↦ Real.tanh z.2 ^ 2 * (1 / √(1 + z.1 ^ 2 * Real.sinh z.2 ^ 2)) := by
      ext z; simp [G, div_eq_mul_inv]
    rw [heq]
    exact (ht.mul contDiff_one_add_sq_sinh_inv_sqrt).contDiffOn
  obtain ⟨-, h⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (Set.subset_univ ({k} ×ˢ uIcc 0 (2 * K)))
  refine h.congr_deriv (intervalIntegral.integral_congr fun x _ ↦ ?_)
  have hGz := ((hG.differentiableOn one_ne_zero (k, x) (Set.mem_univ _)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ _))).hasFDerivAt
  have hd := hGz.comp_hasDerivAt k ((hasDerivAt_id k).prodMk (hasDerivAt_const k x))
  have hpt : HasDerivAt (fun t ↦ G (t, x))
      (-(k * Real.tanh x ^ 2 * Real.sinh x ^ 2) /
        ((1 + k ^ 2 * Real.sinh x ^ 2) * √(1 + k ^ 2 * Real.sinh x ^ 2))) k := by
    have hmul := (hasDerivAt_inv_sqrt_k k x).const_mul (Real.tanh x ^ 2)
    have hfn : (fun t ↦ Real.tanh x ^ 2 * (1 / √(1 + t ^ 2 * Real.sinh x ^ 2))) =
        (fun t ↦ G (t, x)) := by ext t; simp [G, div_eq_mul_inv]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    ring
  exact hd.unique hpt

/-- Second Baxter–Enting modulus differential identity:
$k \frac{\partial}{\partial k}\bigl((1 - k^2) B(K, k)\bigr) =
(1 - k^2) B(K, k) - A(K, k) + C(K, k)$. -/
theorem mul_deriv_one_sub_sq_mul_baxterB_k (K k : ℝ) :
    k * deriv (fun t ↦ (1 - t ^ 2) * baxterB K t) k =
      (1 - k ^ 2) * baxterB K k - baxterA K k + baxterC K k := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * k)) k := by
    simpa using ((hasDerivAt_id' k).pow 2).const_sub 1
  have hd : HasDerivAt (fun t ↦ (1 - t ^ 2) * baxterB K t)
      (-(2 * k) * baxterB K k + (1 - k ^ 2) * ∫ x in (0 : ℝ)..(2 * K),
        -(k * Real.tanh x ^ 2 * Real.sinh x ^ 2) /
          ((1 + k ^ 2 * Real.sinh x ^ 2) * √(1 + k ^ 2 * Real.sinh x ^ 2))) k :=
    hd1.mul (hasDerivAt_baxterB_k K k)
  rw [hd.deriv]
  have hcontB' : Continuous fun x : ℝ ↦
      -(k * Real.tanh x ^ 2 * Real.sinh x ^ 2) /
        ((1 + k ^ 2 * Real.sinh x ^ 2) * √(1 + k ^ 2 * Real.sinh x ^ 2)) := by
    refine Continuous.div ?_ (by fun_prop) fun x ↦ ?_
    · exact ((continuous_const.mul (continuous_tanh_fun.pow 2)).mul
        (Real.continuous_sinh.pow 2)).neg
    · have h2 := (one_add_sq_sinh_pos k x).ne'
      have h3 := (Real.sqrt_pos.mpr (one_add_sq_sinh_pos k x)).ne'
      positivity
  have hL1 : IntervalIntegrable
      (fun x : ℝ ↦ (k * -(2 * k)) * (Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2)))
      MeasureTheory.volume 0 (2 * K) :=
    ((continuous_baxterB_integrand k).const_mul _).intervalIntegrable _ _
  have hL2 : IntervalIntegrable
      (fun x : ℝ ↦ (k * (1 - k ^ 2)) * (-(k * Real.tanh x ^ 2 * Real.sinh x ^ 2) /
        ((1 + k ^ 2 * Real.sinh x ^ 2) * √(1 + k ^ 2 * Real.sinh x ^ 2))))
      MeasureTheory.volume 0 (2 * K) :=
    (hcontB'.const_mul _).intervalIntegrable _ _
  have hR1 : IntervalIntegrable
      (fun x : ℝ ↦ (1 - k ^ 2) * (Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2)) -
        1 / √(1 + k ^ 2 * Real.sinh x ^ 2)) MeasureTheory.volume 0 (2 * K) :=
    (((continuous_baxterB_integrand k).const_mul _).sub
      (continuous_baxterA_integrand k)).intervalIntegrable _ _
  rw [mul_add, baxterB_def, baxterA_def, baxterC_eq_integral K k,
    ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hL1 hL2,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub
      (((continuous_baxterB_integrand k).const_mul _).intervalIntegrable _ _)
      ((continuous_baxterA_integrand k).intervalIntegrable _ _),
    ← intervalIntegral.integral_add hR1 ((continuous_baxterC_deriv k).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hD := one_add_sq_sinh_pos k x
  have hsq := Real.sq_sqrt hD.le
  have hr : √(1 + k ^ 2 * Real.sinh x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc, hr, hD.ne']
  have hcs := Real.cosh_sq_sub_sinh_sq x
  nlinarith [hsq]

/-! ### 2. ODE Elimination to Legendre's Differential Equation -/

/-- **ODE elimination to Legendre's equation**: if $a, b, c$ satisfy the coupled Baxter–Enting
system $b(x) = (1 - x^2) c(x)$, $x a'(x) = a(x) - c(x)$, and $x b'(x) = a(x) - (1 + x^2) c(x)$ on
an open set $U$ with $c \in C^2(U)$, then for every $k \in U$ with $k \ne 0$,
$$k (1 - k^2) c''(k) + (1 - 3 k^2) c'(k) - k c(k) = 0.$$ -/
theorem ode_elimination_legendre {a b c : ℝ → ℝ} {U : Set ℝ} {k : ℝ}
    (hU : IsOpen U) (hkU : k ∈ U) (hk0 : k ≠ 0)
    (hc : ContDiffOn ℝ 2 c U)
    (hb_eq : ∀ x ∈ U, b x = (1 - x ^ 2) * c x)
    (ha_ode : ∀ x ∈ U, x * deriv a x = a x - c x)
    (hb_ode : ∀ x ∈ U, x * deriv b x = a x - (1 + x ^ 2) * c x) :
    k * (1 - k ^ 2) * deriv^[2] c k + (1 - 3 * k ^ 2) * deriv c k - k * c k = 0 := by
  have hc_d1 : ∀ x ∈ U, HasDerivAt c (deriv c x) x := fun x hx ↦
    ((hc.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasDerivAt
  have hcd : ContDiffOn ℝ 1 (deriv c) U := hc.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hc_d2 : HasDerivAt (deriv c) (deriv (deriv c) k) k :=
    ((hcd.differentiableOn one_ne_zero k hkU).differentiableAt (hU.mem_nhds hkU)).hasDerivAt
  have hb_d1 : ∀ x ∈ U, HasDerivAt b ((1 - x ^ 2) * deriv c x - 2 * x * c x) x := by
    intro x hx
    have hp : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_sub 1
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * c t)
        ((1 - x ^ 2) * deriv c x - 2 * x * c x) x :=
      (hp.mul (hc_d1 x hx)).congr_deriv (by ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hb_eq y hy
  have hb_d2 : HasDerivAt (deriv b)
      ((1 - k ^ 2) * deriv (deriv c) k - 4 * k * deriv c k - 2 * c k) k := by
    have hp : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * k)) k := by
      simpa using ((hasDerivAt_id' k).pow 2).const_sub 1
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 k := by
      simpa using (hasDerivAt_id' k).const_mul 2
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * deriv c t - 2 * t * c t)
        ((1 - k ^ 2) * deriv (deriv c) k - 4 * k * deriv c k - 2 * c k) k :=
      ((hp.mul hc_d2).sub (h2t.mul (hc_d1 k hkU))).congr_deriv (by ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hkU] with y hy
    exact (hb_d1 y hy).deriv
  have ha_eq : ∀ x ∈ U, a x = x * deriv b x + (1 + x ^ 2) * c x := by
    intro x hx; linarith [hb_ode x hx]
  have ha_d1 : HasDerivAt a
      (deriv b k + k * ((1 - k ^ 2) * deriv (deriv c) k - 4 * k * deriv c k - 2 * c k) +
        2 * k * c k + (1 + k ^ 2) * deriv c k) k := by
    have hp : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * k) k := by
      simpa using ((hasDerivAt_id' k).pow 2).const_add 1
    have h1 : HasDerivAt (fun t : ℝ ↦ t * deriv b t + (1 + t ^ 2) * c t)
        (deriv b k + k * ((1 - k ^ 2) * deriv (deriv c) k - 4 * k * deriv c k - 2 * c k) +
          2 * k * c k + (1 + k ^ 2) * deriv c k) k :=
      (((hasDerivAt_id' k).mul hb_d2).add (hp.mul (hc_d1 k hkU))).congr_deriv (by ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hkU] with y hy
    exact ha_eq y hy
  have hka := ha_ode k hkU
  rw [ha_d1.deriv, ha_eq k hkU] at hka
  have hmul :
      k * (k * (1 - k ^ 2) * deriv^[2] c k + (1 - 3 * k ^ 2) * deriv c k - k * c k) = 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left hk0

/-- Self-adjoint (Sturm–Liouville) form of the eliminated Legendre ODE:
$\frac{d}{dk}\bigl(k (1 - k^2) c'(k)\bigr) = k c(k)$. -/
theorem ode_elimination_sturm_liouville {a b c : ℝ → ℝ} {U : Set ℝ} {k : ℝ}
    (hU : IsOpen U) (hkU : k ∈ U) (hk0 : k ≠ 0)
    (hc : ContDiffOn ℝ 2 c U)
    (hb_eq : ∀ x ∈ U, b x = (1 - x ^ 2) * c x)
    (ha_ode : ∀ x ∈ U, x * deriv a x = a x - c x)
    (hb_ode : ∀ x ∈ U, x * deriv b x = a x - (1 + x ^ 2) * c x) :
    HasDerivAt (fun x ↦ x * (1 - x ^ 2) * deriv c x) (k * c k) k := by
  have hode := ode_elimination_legendre hU hkU hk0 hc hb_eq ha_ode hb_ode
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hode
  have hcd : ContDiffOn ℝ 1 (deriv c) U := hc.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hc_d2 : HasDerivAt (deriv c) (deriv (deriv c) k) k :=
    ((hcd.differentiableOn one_ne_zero k hkU).differentiableAt (hU.mem_nhds hkU)).hasDerivAt
  have hp : HasDerivAt (fun x : ℝ ↦ x * (1 - x ^ 2)) (1 - 3 * k ^ 2) k := by
    have h1 := (hasDerivAt_id' k).mul (((hasDerivAt_id' k).pow 2).const_sub 1)
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  refine (hp.mul hc_d2).congr_deriv ?_
  linarith

/-! ### 3. Low-Temperature Complete Elliptic Integrals & Normalization ($0 < k < 1$) -/

private lemma tendsto_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    Filter.tendsto_atTop.mp Real.tendsto_exp_atTop (2 * b + 1)] with x hx hexp
  have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Real.sinh_eq]
  linarith

private lemma hasDerivAt_arctan_sinh (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (Real.sinh t)) (1 / Real.cosh x) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_arctan (Real.sinh x)).comp x (Real.hasDerivAt_sinh x)).congr_deriv ?_
  have h1 : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [h1]
  field_simp [hc]

private lemma sin_arctan_sinh (x : ℝ) :
    Real.sin (Real.arctan (Real.sinh x)) = Real.tanh x := by
  rw [Real.sin_arctan, Real.tanh_eq_sinh_div_cosh]
  have h1 : 1 + Real.sinh x ^ 2 = Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  rw [h1, Real.sqrt_sq (Real.cosh_pos x).le]

/-- Exact finite-$K$ identification of `baxterA K k` with Legendre's incomplete elliptic integral
of the first kind for $0 < k < 1$:
$A(K, k) = F\bigl(\arctan(\sinh(2K)), \sqrt{1 - k^2}\bigr)$. -/
theorem baxterA_eq_legendreF_lowTemp {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (K : ℝ) :
    baxterA K k = legendreF (Real.arctan (Real.sinh (2 * K))) √(1 - k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk'sq : (√(1 - k ^ 2)) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hk'lt : (√(1 - k ^ 2)) ^ 2 < 1 := by rw [hk'sq]; nlinarith
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦ legendreF (Real.arctan (Real.sinh t)) √(1 - k ^ 2))
        (1 / √(1 + k ^ 2 * Real.sinh x ^ 2)) x := by
    intro x
    have hcomp := (hasDerivAt_legendreF hk'lt (Real.arctan (Real.sinh x))).comp x
      (hasDerivAt_arctan_sinh x)
    refine hcomp.congr_deriv ?_
    rw [legendreF_integrand_eq_inv_sqrt, hk'sq, sin_arctan_sinh, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    have hD : 0 < 1 + k ^ 2 * Real.sinh x ^ 2 := one_add_sq_sinh_pos k x
    have hrad : 1 - (1 - k ^ 2) * (Real.sinh x / Real.cosh x) ^ 2 =
        (1 + k ^ 2 * Real.sinh x ^ 2) / Real.cosh x ^ 2 := by
      field_simp [hc.ne']
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hrad, Real.sqrt_div hD.le, Real.sqrt_sq hc.le]
    field_simp [hc.ne', (Real.sqrt_pos.mpr hD).ne']
  rw [baxterA_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_baxterA_integrand k).intervalIntegrable _ _)]
  simp

/-- Low-temperature limit $A(\infty, k) = \mathcal{K}(\sqrt{1 - k^2})$ for $0 < k < 1$. -/
theorem tendsto_baxterA_lowTemp {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Tendsto (fun K ↦ baxterA K k) atTop (𝓝 (legendreK √(1 - k ^ 2))) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk'lt : (√(1 - k ^ 2)) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
  have h2K : Tendsto (fun K : ℝ ↦ 2 * K) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_id
  have harctan : Tendsto (fun K : ℝ ↦ Real.arctan (Real.sinh (2 * K))) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_sinh_atTop.comp h2K)
  have hF := ((continuous_legendreF hk'lt).tendsto (π / 2)).comp harctan
  rw [← legendreK_def] at hF
  exact hF.congr fun K ↦ (baxterA_eq_legendreF_lowTemp hk₀ hk₁ K).symm

/-- Exact finite-$K$ identification of `baxterB K k` in terms of Legendre's incomplete elliptic
integrals of the first and second kinds for $0 < k < 1$. -/
theorem baxterB_eq_legendre_lowTemp {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) (K : ℝ) :
    baxterB K k =
      (legendreF (Real.arctan (Real.sinh (2 * K))) √(1 - k ^ 2) -
        legendreE (Real.arctan (Real.sinh (2 * K))) √(1 - k ^ 2)) / (1 - k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk'sq : (√(1 - k ^ 2)) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hk'lt : (√(1 - k ^ 2)) ^ 2 < 1 := by rw [hk'sq]; nlinarith
  have h1k : 1 - k ^ 2 ≠ 0 := by linarith
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦ (legendreF (Real.arctan (Real.sinh t)) √(1 - k ^ 2) -
          legendreE (Real.arctan (Real.sinh t)) √(1 - k ^ 2)) / (1 - k ^ 2))
        (Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2)) x := by
    intro x
    have hF := (hasDerivAt_legendreF hk'lt (Real.arctan (Real.sinh x))).comp x
      (hasDerivAt_arctan_sinh x)
    have hE := (hasDerivAt_legendreE √(1 - k ^ 2) (Real.arctan (Real.sinh x))).comp x
      (hasDerivAt_arctan_sinh x)
    refine ((hF.sub hE).div_const (1 - k ^ 2)).congr_deriv ?_
    rw [legendreF_integrand_eq_inv_sqrt, ← Real.sqrt_eq_rpow, hk'sq, sin_arctan_sinh]
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    have hD : 0 < 1 + k ^ 2 * Real.sinh x ^ 2 := one_add_sq_sinh_pos k x
    have hrad : 1 - (1 - k ^ 2) * Real.tanh x ^ 2 =
        (1 + k ^ 2 * Real.sinh x ^ 2) / Real.cosh x ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc.ne']
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hrad, Real.sqrt_div hD.le, Real.sqrt_sq hc.le]
    have hsq := Real.sq_sqrt hD.le
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [h1k, hc.ne', (Real.sqrt_pos.mpr hD).ne']
    have hcs := Real.cosh_sq_sub_sinh_sq x
    nlinarith [hsq]
  rw [baxterB_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_baxterB_integrand k).intervalIntegrable _ _)]
  simp

/-- Low-temperature limit
$B(\infty, k) = \frac{\mathcal{K}(\sqrt{1 - k^2}) - \mathcal{E}(\sqrt{1 - k^2})}{1 - k^2}$
for $0 < k < 1$. -/
theorem tendsto_baxterB_lowTemp {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Tendsto (fun K ↦ baxterB K k) atTop
      (𝓝 ((legendreK √(1 - k ^ 2) - legendreEc √(1 - k ^ 2)) / (1 - k ^ 2))) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hk'lt : (√(1 - k ^ 2)) ^ 2 < 1 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
  have h2K : Tendsto (fun K : ℝ ↦ 2 * K) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_id
  have harctan : Tendsto (fun K : ℝ ↦ Real.arctan (Real.sinh (2 * K))) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_sinh_atTop.comp h2K)
  have hF := ((continuous_legendreF hk'lt).tendsto (π / 2)).comp harctan
  have hE := ((continuous_legendreE √(1 - k ^ 2)).tendsto (π / 2)).comp harctan
  have h := (hF.sub hE).div_const (1 - k ^ 2)
  rw [← legendreK_def, ← legendreEc_def] at h
  exact h.congr fun K ↦ (baxterB_eq_legendre_lowTemp hk₀ hk₁ K).symm

/-- Low-temperature Baxter–Enting coefficient $a(k) = \frac{2}{\pi} \mathcal{E}(k)$. -/
noncomputable def baxterALow (k : ℝ) : ℝ := (2 / π) * legendreEc k

/-- Low-temperature Baxter–Enting coefficient $b(k) = \frac{2}{\pi} (1 - k^2) \mathcal{K}(k)$. -/
noncomputable def baxterBLow (k : ℝ) : ℝ := (2 / π) * (1 - k ^ 2) * legendreK k

/-- Definitional unfolding of `baxterALow`. -/
theorem baxterALow_def (k : ℝ) : baxterALow k = (2 / π) * legendreEc k := by rfl

/-- Definitional unfolding of `baxterBLow`. -/
theorem baxterBLow_def (k : ℝ) : baxterBLow k = (2 / π) * (1 - k ^ 2) * legendreK k := by rfl

/-- First coupled ODE for the low-temperature branch:
$k a'(k) = a(k) - c(k)$ with $c(k) = \frac{2}{\pi} \mathcal{K}(k)$. -/
theorem hasDerivAt_baxterALow {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    HasDerivAt baxterALow ((baxterALow k - (2 / π) * legendreK k) / k) k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h := (hasDerivAt_legendreEc hk2).const_mul (2 / π)
  refine h.congr_deriv ?_
  rw [baxterALow_def]
  field_simp [hk₀.ne', Real.pi_ne_zero]

/-- Second coupled ODE for the low-temperature branch:
$k b'(k) = a(k) - (1 + k^2) c(k)$ with $c(k) = \frac{2}{\pi} \mathcal{K}(k)$. -/
theorem hasDerivAt_baxterBLow {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    HasDerivAt baxterBLow ((baxterALow k - (1 + k ^ 2) * ((2 / π) * legendreK k)) / k) k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h1k : 1 - k ^ 2 ≠ 0 := by linarith
  have hp : HasDerivAt (fun t : ℝ ↦ (2 / π) * (1 - t ^ 2)) ((2 / π) * -(2 * k)) k := by
    refine ((((hasDerivAt_id' k).pow 2).const_sub 1).const_mul (2 / π)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  have h := hp.mul (hasDerivAt_legendreK hk2)
  refine h.congr_deriv ?_
  rw [baxterALow_def]
  field_simp [hk₀.ne', h1k, Real.pi_ne_zero]
  ring

/-- Low-temperature Legendre normalization $a(k) A(\infty, k) - b(k) B(\infty, k) = 1$
for $0 < k < 1$. -/
theorem baxterLow_normalization {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    baxterALow k * legendreK √(1 - k ^ 2) -
      baxterBLow k * ((legendreK √(1 - k ^ 2) - legendreEc √(1 - k ^ 2)) / (1 - k ^ 2)) = 1 := by
  have h1k : 1 - k ^ 2 ≠ 0 := by nlinarith
  have hleg := legendre_relation hk₀ hk₁
  rw [baxterALow_def, baxterBLow_def]
  field_simp [h1k, Real.pi_ne_zero]
  linarith

/-! ### 4. High-Temperature Complete Elliptic Integrals & Normalization ($1 < k$) -/

private lemma hasDerivAt_arctan_mul_sinh (k x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (k * Real.sinh t))
      (k * Real.cosh x / (1 + k ^ 2 * Real.sinh x ^ 2)) x := by
  have h1 := ((Real.hasDerivAt_arctan (k * Real.sinh x)).comp x
    ((Real.hasDerivAt_sinh x).const_mul k))
  refine h1.congr_deriv ?_
  ring

private lemma sin_arctan_mul_sinh (k x : ℝ) :
    Real.sin (Real.arctan (k * Real.sinh x)) =
      k * Real.sinh x / √(1 + k ^ 2 * Real.sinh x ^ 2) := by
  rw [Real.sin_arctan]; ring_nf

/-- Exact finite-$K$ identification of `baxterA K k` with Legendre's incomplete elliptic integral
of the first kind for $1 < k$:
$A(K, k) = \frac{1}{k} F\bigl(\arctan(k \sinh(2K)), \sqrt{1 - k^{-2}}\bigr)$. -/
theorem baxterA_eq_legendreF_highTemp {k : ℝ} (hk : 1 < k) (K : ℝ) :
    baxterA K k =
      (1 / k) * legendreF (Real.arctan (k * Real.sinh (2 * K))) √(1 - (1 / k) ^ 2) := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  have hl2 : (1 / k) ^ 2 < 1 := by nlinarith
  have hl'sq : (√(1 - (1 / k) ^ 2)) ^ 2 = 1 - (1 / k) ^ 2 := Real.sq_sqrt (by linarith)
  have hl'lt : (√(1 - (1 / k) ^ 2)) ^ 2 < 1 := by rw [hl'sq]; nlinarith
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦ (1 / k) * legendreF (Real.arctan (k * Real.sinh t)) √(1 - (1 / k) ^ 2))
        (1 / √(1 + k ^ 2 * Real.sinh x ^ 2)) x := by
    intro x
    have hcomp := ((hasDerivAt_legendreF hl'lt (Real.arctan (k * Real.sinh x))).comp x
      (hasDerivAt_arctan_mul_sinh k x)).const_mul (1 / k)
    refine hcomp.congr_deriv ?_
    rw [legendreF_integrand_eq_inv_sqrt, hl'sq, sin_arctan_mul_sinh]
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    have hD : 0 < 1 + k ^ 2 * Real.sinh x ^ 2 := one_add_sq_sinh_pos k x
    have hsq := Real.sq_sqrt hD.le
    have hrad : 1 - (1 - (1 / k) ^ 2) * (k * Real.sinh x / √(1 + k ^ 2 * Real.sinh x ^ 2)) ^ 2 =
        Real.cosh x ^ 2 / (1 + k ^ 2 * Real.sinh x ^ 2) := by
      rw [div_pow (k * Real.sinh x), hsq]
      field_simp [hk0.ne', hD.ne']
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hrad, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hc.le]
    field_simp [hk0.ne', hc.ne', hD.ne', (Real.sqrt_pos.mpr hD).ne']
    nlinarith [hsq]
  rw [baxterA_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_baxterA_integrand k).intervalIntegrable _ _)]
  simp

/-- High-temperature limit $A(\infty, k) = l \mathcal{K}(\sqrt{1 - l^2})$ with $l = 1/k$ for
$1 < k$. -/
theorem tendsto_baxterA_highTemp {k : ℝ} (hk : 1 < k) :
    Tendsto (fun K ↦ baxterA K k) atTop
      (𝓝 ((1 / k) * legendreK √(1 - (1 / k) ^ 2))) := by
  have hk0 : 0 < k := by linarith
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  have hl'lt : (√(1 - (1 / k) ^ 2)) ^ 2 < 1 := by
    rw [Real.sq_sqrt (by nlinarith [div_pos one_pos hk0])]; nlinarith [div_pos one_pos hk0]
  have h2K : Tendsto (fun K : ℝ ↦ 2 * K) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_id
  have hksinh : Tendsto (fun K : ℝ ↦ k * Real.sinh (2 * K)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hk0 (tendsto_sinh_atTop.comp h2K)
  have harctan : Tendsto (fun K : ℝ ↦ Real.arctan (k * Real.sinh (2 * K))) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hksinh
  have hF := (((continuous_legendreF hl'lt).tendsto (π / 2)).comp harctan).const_mul (1 / k)
  rw [← legendreK_def] at hF
  exact hF.congr fun K ↦ (baxterA_eq_legendreF_highTemp hk K).symm

private lemma highTemp_bounds {k : ℝ} (hk : 1 < k) :
    0 < k ∧ k ^ 2 - 1 ≠ 0 ∧ 0 < 1 / k ∧ 1 / k < 1 ∧ (1 / k) ^ 2 < 1 ∧ 1 - (1 / k) ^ 2 ≠ 0 := by
  have hk0 : 0 < k := by linarith
  have hk2ne : k ^ 2 - 1 ≠ 0 := by nlinarith
  have hl0 : 0 < 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  have hl2 : (1 / k) ^ 2 < 1 := by nlinarith
  exact ⟨hk0, hk2ne, hl0, hl1, hl2, by linarith⟩

/-- Exact finite-$K$ identification of `baxterB K k` for $1 < k$ in terms of Legendre's incomplete
elliptic integrals and the boundary term `baxterC K k`. -/
theorem baxterB_eq_legendre_highTemp {k : ℝ} (hk : 1 < k) (K : ℝ) :
    baxterB K k =
      (1 / k) * (legendreE (Real.arctan (k * Real.sinh (2 * K))) √(1 - (1 / k) ^ 2) -
        (1 / k) ^ 2 * legendreF (Real.arctan (k * Real.sinh (2 * K))) √(1 - (1 / k) ^ 2)) /
          (1 - (1 / k) ^ 2) - baxterC K k := by
  obtain ⟨hk0, hk2ne, hl0, hl1, hl2, h1l⟩ := highTemp_bounds hk
  have hl'sq : (√(1 - (1 / k) ^ 2)) ^ 2 = 1 - (1 / k) ^ 2 := Real.sq_sqrt (by linarith)
  have hl'lt : (√(1 - (1 / k) ^ 2)) ^ 2 < 1 := by rw [hl'sq]; nlinarith
  have hd : ∀ x : ℝ,
      HasDerivAt (fun t ↦
          (1 / k) * (legendreE (Real.arctan (k * Real.sinh t)) √(1 - (1 / k) ^ 2) -
            (1 / k) ^ 2 * legendreF (Real.arctan (k * Real.sinh t)) √(1 - (1 / k) ^ 2)) /
              (1 - (1 / k) ^ 2) - Real.tanh t / √(1 + k ^ 2 * Real.sinh t ^ 2))
        (Real.tanh x ^ 2 / √(1 + k ^ 2 * Real.sinh x ^ 2)) x := by
    intro x
    have hE := (hasDerivAt_legendreE √(1 - (1 / k) ^ 2) (Real.arctan (k * Real.sinh x))).comp x
      (hasDerivAt_arctan_mul_sinh k x)
    have hF := ((hasDerivAt_legendreF hl'lt (Real.arctan (k * Real.sinh x))).comp x
      (hasDerivAt_arctan_mul_sinh k x)).const_mul ((1 / k) ^ 2)
    have hC := hasDerivAt_baxterC_inner k x
    refine ((((hE.sub hF).const_mul (1 / k)).div_const (1 - (1 / k) ^ 2)).sub hC).congr_deriv ?_
    rw [legendreF_integrand_eq_inv_sqrt, ← Real.sqrt_eq_rpow, hl'sq, sin_arctan_mul_sinh]
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    have hD : 0 < 1 + k ^ 2 * Real.sinh x ^ 2 := one_add_sq_sinh_pos k x
    have hsq := Real.sq_sqrt hD.le
    have hr : √(1 + k ^ 2 * Real.sinh x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hrad : 1 - (1 - (1 / k) ^ 2) * (k * Real.sinh x / √(1 + k ^ 2 * Real.sinh x ^ 2)) ^ 2 =
        Real.cosh x ^ 2 / (1 + k ^ 2 * Real.sinh x ^ 2) := by
      rw [div_pow (k * Real.sinh x), hsq]
      field_simp [hk0.ne', hD.ne']
      linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [hrad, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hc.le, Real.tanh_eq_sinh_div_cosh]
    field_simp [hk0.ne', hk2ne, h1l, hc.ne', hD.ne', hr]
    rw [hsq, show Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 by linarith [Real.cosh_sq_sub_sinh_sq x]]
    ring
  rw [baxterB_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_baxterB_integrand k).intervalIntegrable _ _)]
  simp [baxterC_def, Real.tanh_eq_sinh_div_cosh]

/-- High-temperature limit
$B(\infty, k) = l (\mathcal{E}(\sqrt{1 - l^2}) - l^2 \mathcal{K}(\sqrt{1 - l^2})) / (1 - l^2)$
with $l = 1 / k$ for $1 < k$. -/
theorem tendsto_baxterB_highTemp {k : ℝ} (hk : 1 < k) :
    Tendsto (fun K ↦ baxterB K k) atTop
      (𝓝 ((1 / k) * (legendreEc √(1 - (1 / k) ^ 2) -
        (1 / k) ^ 2 * legendreK √(1 - (1 / k) ^ 2)) / (1 - (1 / k) ^ 2))) := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  have hl'lt : (√(1 - (1 / k) ^ 2)) ^ 2 < 1 := by
    rw [Real.sq_sqrt (by nlinarith)]; nlinarith
  have h2K : Tendsto (fun K : ℝ ↦ 2 * K) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos tendsto_id
  have hksinh : Tendsto (fun K : ℝ ↦ k * Real.sinh (2 * K)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hk0 (tendsto_sinh_atTop.comp h2K)
  have harctan : Tendsto (fun K : ℝ ↦ Real.arctan (k * Real.sinh (2 * K))) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hksinh
  have hE := ((continuous_legendreE √(1 - (1 / k) ^ 2)).tendsto (π / 2)).comp harctan
  have hF := (((continuous_legendreF hl'lt).tendsto (π / 2)).comp harctan).const_mul ((1 / k) ^ 2)
  have hmain := ((hE.sub hF).const_mul (1 / k)).div_const (1 - (1 / k) ^ 2)
  have hC0 : Tendsto (fun K : ℝ ↦ baxterC K k) atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℝ ↦ (k * Real.sinh (2 * K))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hksinh
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [hksinh.eventually_gt_atTop 0] with K hK
    rw [baxterC_def, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (one_add_sq_sinh_pos k (2 * K))), inv_eq_one_div]
    have ht1 : |Real.tanh (2 * K)| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
        div_le_one (Real.cosh_pos _)]
      have hcs := Real.cosh_sq_sub_sinh_sq (2 * K)
      rw [abs_le]
      constructor <;> nlinarith [Real.cosh_pos (2 * K)]
    have hge : k * Real.sinh (2 * K) ≤ √(1 + k ^ 2 * Real.sinh (2 * K) ^ 2) := by
      rw [← Real.sqrt_sq hK.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact (div_le_div_of_nonneg_right ht1 (Real.sqrt_nonneg _)).trans
      (one_div_le_one_div_of_le hK hge)
  have h := hmain.sub hC0
  rw [sub_zero, ← legendreK_def, ← legendreEc_def] at h
  exact h.congr fun K ↦ (baxterB_eq_legendre_highTemp hk K).symm

/-- High-temperature Baxter–Enting coefficient
$a(k) = \frac{2}{\pi l}\bigl(\mathcal{E}(l) - (1 - l^2)\mathcal{K}(l)\bigr)$ with $l = 1/k$. -/
noncomputable def baxterAHigh (k : ℝ) : ℝ :=
  (2 / π) * (legendreEc (1 / k) - (1 - (1 / k) ^ 2) * legendreK (1 / k)) / (1 / k)

/-- High-temperature Baxter–Enting coefficient
$b(k) = -\frac{2}{\pi l}(1 - l^2)\mathcal{K}(l)$ with $l = 1/k$. -/
noncomputable def baxterBHigh (k : ℝ) : ℝ :=
  -(2 / π) * (1 - (1 / k) ^ 2) * legendreK (1 / k) / (1 / k)

/-- Definitional unfolding of `baxterAHigh`. -/
theorem baxterAHigh_def (k : ℝ) :
    baxterAHigh k =
      (2 / π) * (legendreEc (1 / k) - (1 - (1 / k) ^ 2) * legendreK (1 / k)) / (1 / k) := by rfl

/-- Definitional unfolding of `baxterBHigh`. -/
theorem baxterBHigh_def (k : ℝ) :
    baxterBHigh k = -(2 / π) * (1 - (1 / k) ^ 2) * legendreK (1 / k) / (1 / k) := by rfl

/-- First coupled ODE for the high-temperature branch ($1 < k$):
$k a'(k) = a(k) - c(k)$ with $c(k) = \frac{2}{\pi k} \mathcal{K}(1/k)$. -/
theorem hasDerivAt_baxterAHigh {k : ℝ} (hk : 1 < k) :
    HasDerivAt baxterAHigh ((baxterAHigh k - (2 / π) * (1 / k) * legendreK (1 / k)) / k) k := by
  obtain ⟨hk0, hk2ne, _, _, hl2, h1l⟩ := highTemp_bounds hk
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / k ^ 2)) k := by
    simpa [one_div] using hasDerivAt_inv hk0.ne'
  have hE := (hasDerivAt_legendreEc hl2).comp k hinv
  have hK := (hasDerivAt_legendreK hl2).comp k hinv
  have h1lsq : HasDerivAt (fun t : ℝ ↦ 1 - (1 / t) ^ 2) (2 / k ^ 3) k := by
    refine ((hinv.pow 2).const_sub 1).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hk0.ne']
  have hfn : baxterAHigh = fun t ↦
      (2 / π) * t * (legendreEc (1 / t) - (1 - (1 / t) ^ 2) * legendreK (1 / t)) := by
    ext t; simp [baxterAHigh_def]; ring
  rw [hfn]
  have hd := (((hasDerivAt_id' k).const_mul (2 / π)).mul (hE.sub (h1lsq.mul hK)))
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, mul_one]
  set E := legendreEc (1 / k)
  set K := legendreK (1 / k)
  field_simp [hk0.ne', hk2ne, h1l, Real.pi_ne_zero]
  ring

/-- Second coupled ODE for the high-temperature branch ($1 < k$):
$k b'(k) = a(k) - (1 + k^2) c(k)$ with $c(k) = \frac{2}{\pi k} \mathcal{K}(1/k)$. -/
theorem hasDerivAt_baxterBHigh {k : ℝ} (hk : 1 < k) :
    HasDerivAt baxterBHigh
      ((baxterAHigh k - (1 + k ^ 2) * ((2 / π) * (1 / k) * legendreK (1 / k))) / k) k := by
  obtain ⟨hk0, hk2ne, _, _, hl2, h1l⟩ := highTemp_bounds hk
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / k ^ 2)) k := by
    simpa [one_div] using hasDerivAt_inv hk0.ne'
  have hK := (hasDerivAt_legendreK hl2).comp k hinv
  have hpre : HasDerivAt (fun t : ℝ ↦ (2 / π) * (1 / t - t)) ((2 / π) * (-(1 / k ^ 2) - 1)) k :=
    (hinv.sub (hasDerivAt_id' k)).const_mul (2 / π)
  have hfn : ∀ᶠ t in 𝓝 k, baxterBHigh t = (2 / π) * (1 / t - t) * legendreK (1 / t) := by
    filter_upwards [eventually_ne_nhds hk0.ne'] with t ht
    rw [baxterBHigh_def]
    field_simp [ht, Real.pi_ne_zero]
    ring
  refine ((hpre.mul hK).congr_of_eventuallyEq hfn).congr_deriv ?_
  rw [baxterAHigh_def]
  simp only [Function.comp_apply]
  set E := legendreEc (1 / k)
  set K := legendreK (1 / k)
  field_simp [hk0.ne', hk2ne, h1l, Real.pi_ne_zero]
  ring

/-- High-temperature Legendre normalization $a(k) A(\infty, k) - b(k) B(\infty, k) = 1$
for $1 < k$. -/
theorem baxterHigh_normalization {k : ℝ} (hk : 1 < k) :
    baxterAHigh k * ((1 / k) * legendreK √(1 - (1 / k) ^ 2)) -
      baxterBHigh k * ((1 / k) * (legendreEc √(1 - (1 / k) ^ 2) -
        (1 / k) ^ 2 * legendreK √(1 - (1 / k) ^ 2)) / (1 - (1 / k) ^ 2)) = 1 := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  have h1l : 1 - (1 / k) ^ 2 ≠ 0 := by nlinarith
  set l := 1 / k
  set l' := √(1 - l ^ 2)
  have hleg : legendreEc l * legendreK l' + legendreEc l' * legendreK l -
      legendreK l * legendreK l' = π / 2 := legendre_relation hl0 hl1
  rw [baxterAHigh_def, baxterBHigh_def]
  change (2 / π) * (legendreEc l - (1 - l ^ 2) * legendreK l) / l * (l * legendreK l') -
      -(2 / π) * (1 - l ^ 2) * legendreK l / l *
        (l * (legendreEc l' - l ^ 2 * legendreK l') / (1 - l ^ 2)) = 1
  field_simp [hl0.ne', h1l, Real.pi_ne_zero]
  linear_combination 2 * hleg

/-! ### 5. Landen Unification & Logarithmic Critical Singularity at $k = 1$ -/

/-- The Landen modulus $k_1 = \frac{2\sqrt{k}}{1 + k}$ unifying the low- and high-temperature
branches across $k = 1$. -/
noncomputable def landenModulus (k : ℝ) : ℝ := 2 * √k / (1 + k)

/-- Unified Landen formula for
$a(k) = \frac{(1 + k)\mathcal{E}(k_1) + (1 - k)\mathcal{K}(k_1)}{\pi}$. -/
noncomputable def baxterAUnified (k : ℝ) : ℝ :=
  ((1 + k) * legendreEc (landenModulus k) + (1 - k) * legendreK (landenModulus k)) / π

/-- Unified Landen formula for $b(k) = \frac{2(1 - k)\mathcal{K}(k_1)}{\pi}$. -/
noncomputable def baxterBUnified (k : ℝ) : ℝ :=
  2 * (1 - k) * legendreK (landenModulus k) / π

/-- Definitional unfolding of `landenModulus`. -/
theorem landenModulus_def (k : ℝ) : landenModulus k = 2 * √k / (1 + k) := by rfl

/-- Definitional unfolding of `baxterAUnified`. -/
theorem baxterAUnified_def (k : ℝ) :
    baxterAUnified k =
      ((1 + k) * legendreEc (landenModulus k) + (1 - k) * legendreK (landenModulus k)) / π := by rfl

/-- Definitional unfolding of `baxterBUnified`. -/
theorem baxterBUnified_def (k : ℝ) :
    baxterBUnified k = 2 * (1 - k) * legendreK (landenModulus k) / π := by rfl

/-- Invariance of the Landen modulus under $k \mapsto 1/k$ for $k > 0$. -/
theorem landenModulus_one_div {k : ℝ} (hk : 0 < k) :
    landenModulus (1 / k) = landenModulus k := by
  rw [landenModulus_def, landenModulus_def, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hs : √k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have h1k : 1 + k ≠ 0 := by linarith
  field_simp [hk.ne', hs, h1k]
  rw [Real.sq_sqrt hk.le]
  ring

/-- Agreement of `baxterAUnified` with `baxterALow` for $0 < k < 1$. -/
theorem baxterAUnified_eq_low {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    baxterAUnified k = baxterALow k := by
  rw [baxterAUnified_def, baxterALow_def, landenModulus_def,
    legendreEc_two_mul_sqrt_div_one_add hk₀.le hk₁,
    legendreK_two_mul_sqrt_div_one_add hk₀.le hk₁]
  have h1k : 1 + k ≠ 0 := by linarith
  field_simp [h1k, Real.pi_ne_zero]
  ring

/-- Agreement of `baxterBUnified` with `baxterBLow` for $0 < k < 1$. -/
theorem baxterBUnified_eq_low {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    baxterBUnified k = baxterBLow k := by
  rw [baxterBUnified_def, baxterBLow_def, landenModulus_def,
    legendreK_two_mul_sqrt_div_one_add hk₀.le hk₁]
  field_simp [Real.pi_ne_zero]
  ring

/-- Agreement of `baxterAUnified` with `baxterAHigh` for $1 < k$. -/
theorem baxterAUnified_eq_high {k : ℝ} (hk : 1 < k) :
    baxterAUnified k = baxterAHigh k := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 ≤ 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [baxterAUnified_def, baxterAHigh_def, ← landenModulus_one_div hk0, landenModulus_def,
    legendreEc_two_mul_sqrt_div_one_add hl0 hl1,
    legendreK_two_mul_sqrt_div_one_add hl0 hl1]
  have h1l : 1 + 1 / k ≠ 0 := by positivity
  field_simp [hk0.ne', h1l, Real.pi_ne_zero]
  ring

/-- Agreement of `baxterBUnified` with `baxterBHigh` for $1 < k$. -/
theorem baxterBUnified_eq_high {k : ℝ} (hk : 1 < k) :
    baxterBUnified k = baxterBHigh k := by
  have hk0 : 0 < k := by linarith
  have hl0 : 0 ≤ 1 / k := by positivity
  have hl1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [baxterBUnified_def, baxterBHigh_def, ← landenModulus_one_div hk0, landenModulus_def,
    legendreK_two_mul_sqrt_div_one_add hl0 hl1]
  field_simp [hk0.ne', Real.pi_ne_zero]
  ring

private lemma eventually_pos_ne_one : ∀ᶠ k : ℝ in 𝓝[≠] 1, 0 < k ∧ k ≠ 1 := by
  have hpos : ∀ᶠ k : ℝ in 𝓝 (1 : ℝ), 0 < k := isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioi 0)
  exact (hpos.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

/-- Logarithmic divergence of $\mathcal{K}(k_1(k))$ near $k = 1$ from both sides:
$\mathcal{K}(k_1(k)) - \ln\bigl(16 / |1 - k^2|\bigr) \to 0$ as $k \to 1$, $k \ne 1$. -/
theorem tendsto_legendreK_landenModulus_sub_log :
    Tendsto (fun k : ℝ ↦ legendreK (landenModulus k) - Real.log (16 / |1 - k ^ 2|))
      (𝓝[≠] 1) (𝓝 0) := by
  have hlanden : Tendsto landenModulus (𝓝[≠] 1) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt landenModulus 1 := by
        unfold landenModulus
        exact (continuousAt_const.mul (Real.continuous_sqrt.continuousAt)).div
          (continuousAt_const.add continuousAt_id) (by norm_num)
      have hval : landenModulus 1 = 1 := by norm_num [landenModulus]
      simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_pos_ne_one] with k ⟨hk0, hk1⟩
      rw [Set.mem_Iio, landenModulus_def, div_lt_one (by linarith)]
      have hsq : (√k - 1) ^ 2 > 0 := sq_pos_of_ne_zero fun h ↦ hk1 (by
        have h1 : √k = 1 := by linarith
        have h2 := congrArg (· ^ 2) h1
        simpa [Real.sq_sqrt hk0.le] using h2)
      nlinarith [Real.sq_sqrt hk0.le]
  have hK := tendsto_legendreK_sub_log_nhdsLT_one.comp hlanden
  have hdiff : Tendsto (fun k : ℝ ↦ 2 * Real.log ((1 + k) / 2)) (𝓝[≠] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun k : ℝ ↦ 2 * Real.log ((1 + k) / 2)) 1 :=
      continuousAt_const.mul
        (((continuousAt_const.add continuousAt_id).div_const 2).log (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hK.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_pos_ne_one] with k ⟨hk0, hk1⟩
  simp only [Function.comp_apply]
  have h1pk : 0 < 1 + k := by linarith
  have h1mk : |1 - k| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hk1.symm)
  have h1mk2 : |1 - k ^ 2| = |1 - k| * (1 + k) := by
    rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, abs_mul, abs_of_pos h1pk]
  have hrad : 1 - landenModulus k ^ 2 = ((1 - k) / (1 + k)) ^ 2 := by
    rw [landenModulus_def]
    field_simp [h1pk.ne']
    nlinarith [Real.sq_sqrt hk0.le]
  have hsqrt : √(1 - landenModulus k ^ 2) = |1 - k| / (1 + k) := by
    rw [hrad, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos h1pk]
  have hquot : 4 / √(1 - landenModulus k ^ 2) =
      (16 / |1 - k ^ 2|) * ((1 + k) / 2) ^ 2 := by
    rw [hsqrt, h1mk2]
    field_simp [h1pk.ne', h1mk]
    ring
  have h1mk2_ne : |1 - k ^ 2| ≠ 0 := by rw [h1mk2]; exact mul_ne_zero h1mk h1pk.ne'
  rw [hquot, Real.log_mul (div_ne_zero (by norm_num) h1mk2_ne) (by positivity), Real.log_pow]
  push_cast
  ring

/-- **Symmetric logarithmic critical singularity at $k = 1$**:
as $k \to 1$ from either the low-temperature ($k < 1$) or high-temperature ($k > 1$) side,
$$\frac{b(k) - \frac{1 - k^2}{\pi} \ln(16 / |1 - k^2|)}{1 - k} \longrightarrow 0.$$ -/
theorem tendsto_baxterBUnified_singularity :
    Tendsto
      (fun k : ℝ ↦
        (baxterBUnified k - ((1 - k ^ 2) / π) * Real.log (16 / |1 - k ^ 2|)) / (1 - k))
      (𝓝[≠] 1) (𝓝 0) := by
  have h1 : Tendsto
      (fun k : ℝ ↦ (2 / π) * (legendreK (landenModulus k) - Real.log (16 / |1 - k ^ 2|)))
      (𝓝[≠] 1) (𝓝 0) := by
    simpa using tendsto_legendreK_landenModulus_sub_log.const_mul (2 / π)
  have h2 : Tendsto (fun k : ℝ ↦ ((1 - k) / π) * Real.log (16 / |1 - k ^ 2|))
      (𝓝[≠] 1) (𝓝 0) := by
    have ha : Tendsto (fun k : ℝ ↦ (1 - k) * Real.log 16) (𝓝[≠] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun k : ℝ ↦ (1 - k) * Real.log 16) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun k : ℝ ↦ (1 - k) * Real.log (1 - k)) (𝓝[≠] 1) (𝓝 0) := by
      have hc : Continuous fun k : ℝ ↦ (1 - k) * Real.log (1 - k) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun k : ℝ ↦ (1 - k) * Real.log (1 + k)) (𝓝[≠] 1) (𝓝 0) := by
      have hcont : ContinuousAt (fun k : ℝ ↦ (1 - k) * Real.log (1 + k)) 1 :=
        (continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).log (by norm_num))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := ((ha.sub hb).sub hc).div_const π
    simp only [sub_self, zero_div] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_pos_ne_one] with k ⟨hk0, hk1⟩
    have h1pk : 0 < 1 + k := by linarith
    have h1mk : 1 - k ≠ 0 := sub_ne_zero.mpr hk1.symm
    have h1mk2 : |1 - k ^ 2| = |1 - k| * (1 + k) := by
      rw [show 1 - k ^ 2 = (1 - k) * (1 + k) by ring, abs_mul, abs_of_pos h1pk]
    rw [h1mk2, Real.log_div (by norm_num) (mul_pos (abs_pos.mpr h1mk) h1pk).ne',
      Real.log_mul (abs_ne_zero.mpr h1mk) h1pk.ne', Real.log_abs]
    ring
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have h1mk : 1 - k ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hk).symm
  rw [baxterBUnified_def]
  field_simp [h1mk, Real.pi_ne_zero]
  ring

end Papers.arxiv_2504_09661
