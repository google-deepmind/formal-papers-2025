module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2511_07838.AdaptiveSplitting
public import Papers.arxiv_2511_07838.ExpPoly
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# NLS Twisting Variables, Lower-Part Taylor Gain, and Integration by Parts

Formalizes Section 4 of `arXiv:2511.07838` under standard Lean axioms: cubic NLS twisting variables
$v_k(t) = e^{i t k^2} u_k(t)$ and `\eqref{NLS4}`, first-step Poincaré–Dulac integration by parts
and substitution, dominant/lower splitting $\Phi = \Phi_{\mathrm{dom}} + \Phi_{\mathrm{low}}$,
regularity gain of lower-part versus full Taylor expansion (`\eqref{Taylor_low}`), the formal
`ExpPoly` antiderivative `ibpExpPoly`, the sharp repaired Proposition `prop_inte_parts`
(`\eqref{expression_integration}`), and explicit counterexamples to both printed errors.

## Main declarations

- `nlsFreqTriples`, `twistedMode`, `nlsPhase`, `nlsDomPhase`, `nlsLowPhase`,
  `hasDerivAt_twisted_nls_mode`, `first_step_ibp_cubic`, `first_step_ibp_subst_second`.
- `nlsCorollaDomPhase`, `nlsCorollaLowPhase`, `freqDeg_nlsCorollaLowPhase_pow`,
  `freqDeg_nlsCorollaPhase_pow`, `norm_exp_I_add_sub_dom_mul_expITaylor_le`,
  `norm_exp_I_sub_fullTaylor_le`.
- `ibpExpPoly`, `derivExpPoly_ibpExpPoly`, `hasDerivAt_ibpSum`, `hasDerivAt_ibpSum_zero`,
  `hasDerivAt_ibpSum_choose`, `prop_inte_parts_general`, `prop_inte_parts_nls`,
  `integral_deriv_exp_mul_cubic`.
- `prop_inte_parts_printed_outer_counterexample`, `prop_inte_parts_printed_sign_counterexample`.

## Formalization Notes

- Section 4 (`arXiv:2511.07838`, Proposition `prop_inte_parts`, `\eqref{expression_integration}`):
  the printed identity places $t^{n-m}/(n-m)!$ outside $\partial_t(\cdot)$ instead of inside and
  writes $i^{n-m-1}$ instead of $i^{n+m-1}$ (from $-i^{n+1}/i = -i^n = i^{n+2}$ in the induction).
  Both fail independently on 1D NLS frequencies $k_1 = (1), k_2 = (0), k_3 = (-1)$
  ($\Phi_{\mathrm{dom}} = \Phi_{\mathrm{low}} = 2$), $n = 1$, $t = 0$, $v_{k_j} \equiv 1$
  (`prop_inte_parts_printed_outer_counterexample`, `prop_inte_parts_printed_sign_counterexample`).
  The repaired identity (`prop_inte_parts_general`, `prop_inte_parts_nls`) matches $i^{p+q-1}$ in
  Section 5 Proposition `partial_derivative`.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Cubic NLS twisting variables, phase splitting, and first-step IBP -/

/-- Set of cubic resonance frequency triples `(k₁, k₂, k₃)` satisfying `-k₁ + k₂ + k₃ = k`. -/
def nlsFreqTriples (d : ℕ) (k : Fin d → ℤ) :
    Set ((Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)) :=
  {p | -p.1 + p.2.1 + p.2.2 = k}

theorem nlsFreqTriples_def (d : ℕ) (k : Fin d → ℤ) :
    nlsFreqTriples d k = {p | -p.1 + p.2.1 + p.2.2 = k} := by rfl

@[simp] theorem mem_nlsFreqTriples {d : ℕ} {k : Fin d → ℤ}
    {p : (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ)} :
    p ∈ nlsFreqTriples d k ↔ -p.1 + p.2.1 + p.2.2 = k := Iff.rfl

/-- Twisting Fourier variable $v_k(t) = e^{i t k^2} u_k(t)$ associated with Fourier modes `u`. -/
noncomputable def twistedMode {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ) (k : Fin d → ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) * u k t

theorem twistedMode_def {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ) (k : Fin d → ℤ) :
    twistedMode u k = fun t : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) * u k t := by rfl

@[simp, grind =]
theorem twistedMode_apply {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ) (k : Fin d → ℤ) (t : ℝ) :
    twistedMode u k t = Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) * u k t := by rfl

/-- Cubic NLS resonance phase $\Phi(\bar{k}) = (-k_1 + k_2 + k_3)^2 + k_1^2 - k_2^2 - k_3^2$. -/
def nlsPhase {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) : ℝ :=
  freqVecPow 2 (-k₁ + k₂ + k₃) + freqVecPow 2 k₁ - freqVecPow 2 k₂ - freqVecPow 2 k₃

theorem nlsPhase_def {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    nlsPhase k₁ k₂ k₃ =
      freqVecPow 2 (-k₁ + k₂ + k₃) + freqVecPow 2 k₁ - freqVecPow 2 k₂ - freqVecPow 2 k₃ := by rfl

/-- Dominant part $\Phi_{\mathrm{dom}}(\bar{k}) = 2 k_1^2$ of the cubic NLS phase. -/
def nlsDomPhase {d : ℕ} (k₁ : Fin d → ℤ) : ℝ := 2 * freqVecPow 2 k₁

theorem nlsDomPhase_def {d : ℕ} (k₁ : Fin d → ℤ) : nlsDomPhase k₁ = 2 * freqVecPow 2 k₁ := by rfl

/-- Lower part $\Phi_{\mathrm{low}}(\bar{k}) = -2 k_1 \cdot (k_2 + k_3) + 2 k_2 \cdot k_3$. -/
def nlsLowPhase {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) : ℝ :=
  -2 * freqVecDot k₁ (k₂ + k₃) + 2 * freqVecDot k₂ k₃

theorem nlsLowPhase_def {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    nlsLowPhase k₁ k₂ k₃ = -2 * freqVecDot k₁ (k₂ + k₃) + 2 * freqVecDot k₂ k₃ := by rfl

/-- Explicit form of `nlsPhase` for a frequency relation `k = -k₁ + k₂ + k₃`. -/
theorem nlsPhase_eq_of_eq {d : ℕ} {k k₁ k₂ k₃ : Fin d → ℤ} (hk : k = -k₁ + k₂ + k₃) :
    freqVecPow 2 k + freqVecPow 2 k₁ - freqVecPow 2 k₂ - freqVecPow 2 k₃ =
      nlsPhase k₁ k₂ k₃ := by subst hk; rfl

/-- Concrete dominant/lower decomposition $\Phi = \Phi_{\mathrm{dom}} + \Phi_{\mathrm{low}}$. -/
theorem nlsPhase_eq_dom_add_low {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    nlsPhase k₁ k₂ k₃ = nlsDomPhase k₁ + nlsLowPhase k₁ k₂ k₃ := by
  simp only [nlsPhase_def, nlsDomPhase_def, nlsLowPhase_def, freqVecPow_def, freqVecDot_def,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.add_apply,
    Pi.neg_apply, Int.cast_add, Int.cast_neg]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma hasDerivAt_exp_I_mul_real (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * (Complex.I * (ω : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (ω : ℂ)) (Complex.I * (ω : ℂ)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).mul_const (ω : ℂ)
  exact hlin.cexp

private lemma hasDerivAt_star_fun {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ star (f s)) (star f') t := by
  simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf

/-- Pointwise cancellation of twisting phases in a cubic NLS resonant interaction. -/
theorem exp_nlsPhase_mul_twisted_cubic {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ)
    {k k₁ k₂ k₃ : Fin d → ℤ} (hk : k = -k₁ + k₂ + k₃) (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) *
        (star (twistedMode u k₁ t) * twistedMode u k₂ t * twistedMode u k₃ t) =
      Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) *
        (star (u k₁ t) * u k₂ t * u k₃ t) := by
  simp only [twistedMode_apply, star_mul]
  have hconj : star (Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k₁ : ℂ))) =
      Complex.exp (-(Complex.I * (t : ℂ) * (freqVecPow 2 k₁ : ℂ))) := by
    change (starRingEnd ℂ) (Complex.exp _) = _; rw [← Complex.exp_conj]; simp [mul_assoc]
  have hphase : (nlsPhase k₁ k₂ k₃ : ℂ) = (freqVecPow 2 k : ℂ) + (freqVecPow 2 k₁ : ℂ) -
      (freqVecPow 2 k₂ : ℂ) - (freqVecPow 2 k₃ : ℂ) := by
    rw [← nlsPhase_eq_of_eq hk]; push_cast; ring
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) *
        Complex.exp (-(Complex.I * (t : ℂ) * (freqVecPow 2 k₁ : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k₂ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k₃ : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hphase]; congr 1; ring
  rw [hconj, ← hexp]; ring

/-- Summability and exact value of the twisted cubic NLS resonance series. -/
theorem hasSum_twisted_nls_rhs {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ) (k : Fin d → ℤ)
    (t : ℝ) (u' : ℂ)
    (hEq : HasSum (fun p : nlsFreqTriples d k ↦ star (u p.1.1 t) * u p.1.2.1 t * u p.1.2.2 t)
      (Complex.I * u' - (freqVecPow 2 k : ℂ) * u k t)) :
    HasSum (fun p : nlsFreqTriples d k ↦
        Complex.exp (Complex.I * (t : ℂ) * (nlsPhase p.1.1 p.1.2.1 p.1.2.2 : ℂ)) *
          (star (twistedMode u p.1.1 t) * twistedMode u p.1.2.1 t * twistedMode u p.1.2.2 t))
      (Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) *
        (Complex.I * u' - (freqVecPow 2 k : ℂ) * u k t)) :=
  (hEq.mul_left _).congr_fun fun p ↦ exp_nlsPhase_mul_twisted_cubic u p.2.symm t

/-- Twisting variable equivalence for cubic NLS: if Fourier modes `u` satisfy
$i \partial_t u_k - k^2 u_k = \sum_{k = -k_1 + k_2 + k_3} \bar{u}_{k_1} u_{k_2} u_{k_3}$, then
$v_k(t) = e^{i t k^2} u_k(t)$ satisfies the twisted Fourier NLS equation. -/
theorem hasDerivAt_twisted_nls_mode {d : ℕ} (u : (Fin d → ℤ) → ℝ → ℂ) (k : Fin d → ℤ)
    (t : ℝ) (u' : ℂ) (hu : HasDerivAt (u k) u' t)
    (hEq : HasSum (fun p : nlsFreqTriples d k ↦ star (u p.1.1 t) * u p.1.2.1 t * u p.1.2.2 t)
      (Complex.I * u' - (freqVecPow 2 k : ℂ) * u k t)) :
    HasDerivAt (twistedMode u k)
      (-Complex.I * ∑' p : nlsFreqTriples d k,
        Complex.exp (Complex.I * (t : ℂ) * (nlsPhase p.1.1 p.1.2.1 p.1.2.2 : ℂ)) *
          (star (twistedMode u p.1.1 t) * twistedMode u p.1.2.1 t *
            twistedMode u p.1.2.2 t)) t := by
  rw [(hasSum_twisted_nls_rhs u k t u' hEq).tsum_eq, twistedMode_def]
  convert (hasDerivAt_exp_I_mul_real (freqVecPow 2 k) t).fun_mul hu using 1
  linear_combination -Complex.exp (Complex.I * (t : ℂ) * (freqVecPow 2 k : ℂ)) * u' * Complex.I_sq

/-- Derivative identity $\partial_t (e^{i t \omega} / (i \omega)) = e^{i t \omega}$ for `ω ≠ 0`. -/
theorem hasDerivAt_exp_div_I_mul {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) t := by
  have hωR : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  convert (hasDerivAt_exp_I_mul_real ω t).div_const (Complex.I * (ω : ℂ)) using 1
  field_simp [Complex.I_ne_zero, hωR]

/-- Product-rule derivative for the first-step Poincaré–Dulac integration by parts term. -/
theorem hasDerivAt_exp_div_mul_cubic {ω : ℝ} (hω : ω ≠ 0) {v₁ v₂ v₃ : ℝ → ℂ}
    {v₁' v₂' v₃' : ℂ} {t : ℝ} (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t)
    (hv₃ : HasDerivAt v₃ v₃' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
        (star (v₁ s) * v₂ s * v₃ s))
      (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) +
        Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
          (star v₁' * v₂ t * v₃ t + star (v₁ t) * v₂' * v₃ t + star (v₁ t) * v₂ t * v₃')) t := by
  have hcub : HasDerivAt (fun s : ℝ ↦ star (v₁ s) * v₂ s * v₃ s)
      (star v₁' * v₂ t * v₃ t + star (v₁ t) * v₂' * v₃ t + star (v₁ t) * v₂ t * v₃') t := by
    convert ((hasDerivAt_star_fun hv₁).fun_mul hv₂).fun_mul hv₃ using 1; ring
  exact (hasDerivAt_exp_div_I_mul hω t).fun_mul hcub

/-- First-step Poincaré–Dulac integration by parts on $e^{i t \omega} \bar{v}_1 v_2 v_3$. -/
theorem first_step_ibp_cubic {ω : ℝ} (hω : ω ≠ 0) {v₁ v₂ v₃ : ℝ → ℂ}
    {v₁' v₂' v₃' : ℂ} {t : ℝ} (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t)
    (hv₃ : HasDerivAt v₃ v₃' t) :
    Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) =
      deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
          (star (v₁ s) * v₂ s * v₃ s)) t -
        Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
          (deriv (fun s : ℝ ↦ star (v₁ s)) t * v₂ t * v₃ t) -
        Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
          (star (v₁ t) * deriv v₂ t * v₃ t) -
        Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ)) *
          (star (v₁ t) * v₂ t * deriv v₃ t) := by
  rw [(hasDerivAt_exp_div_mul_cubic hω hv₁ hv₂ hv₃).deriv,
    (hasDerivAt_star_fun hv₁).deriv, hv₂.deriv, hv₃.deriv]; ring

/-- Summability and value from substituting the twisted NLS equation into $\partial_t v_{k_2}$. -/
theorem hasSum_first_step_ibp_subst_second {d : ℕ} (v : (Fin d → ℤ) → ℝ → ℂ)
    {k₁ k₂ k₃ : Fin d → ℤ} (hΦ : nlsPhase k₁ k₂ k₃ ≠ 0) {t : ℝ} {v₂' : ℂ}
    (hv₂ : HasDerivAt (v k₂) v₂' t)
    (hEq₂ : HasSum (fun q : nlsFreqTriples d k₂ ↦
        (-Complex.I) * (Complex.exp (Complex.I * (t : ℂ) * (nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℂ)) *
          (star (v q.1.1 t) * v q.1.2.1 t * v q.1.2.2 t))) v₂') :
    HasSum (fun q : nlsFreqTriples d k₂ ↦
        (1 / (nlsPhase k₁ k₂ k₃ : ℂ)) * Complex.exp (Complex.I * (t : ℂ) *
            ((nlsPhase k₁ k₂ k₃ + nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℝ) : ℂ)) *
          (star (v k₁ t) * v k₃ t * star (v q.1.1 t) * v q.1.2.1 t * v q.1.2.2 t))
      (-(Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) /
          (Complex.I * (nlsPhase k₁ k₂ k₃ : ℂ)) * (star (v k₁ t) * deriv (v k₂) t * v k₃ t))) := by
  set c : ℂ := -(Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) /
      (Complex.I * (nlsPhase k₁ k₂ k₃ : ℂ))) * (star (v k₁ t) * v k₃ t)
  have hmul := hEq₂.mul_left c
  rw [show c * v₂' = -(Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) /
      (Complex.I * (nlsPhase k₁ k₂ k₃ : ℂ)) * (star (v k₁ t) * deriv (v k₂) t * v k₃ t)) by
        rw [hv₂.deriv]; simp only [c]; ring] at hmul
  refine hmul.congr_fun fun q ↦ ?_
  have hΦC : (nlsPhase k₁ k₂ k₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΦ
  have hexp : Complex.exp (Complex.I * (t : ℂ) *
        ((nlsPhase k₁ k₂ k₃ + nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [c]; rw [hexp]; field_simp [Complex.I_ne_zero, hΦC]

/-- Single-term substitution identity after first-step IBP on $\partial_t v_{k_2}$. -/
theorem first_step_ibp_subst_second {d : ℕ} (v : (Fin d → ℤ) → ℝ → ℂ)
    {k₁ k₂ k₃ : Fin d → ℤ} (hΦ : nlsPhase k₁ k₂ k₃ ≠ 0) {t : ℝ} {v₂' : ℂ}
    (hv₂ : HasDerivAt (v k₂) v₂' t)
    (hEq₂ : HasSum (fun q : nlsFreqTriples d k₂ ↦
        (-Complex.I) * (Complex.exp (Complex.I * (t : ℂ) * (nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℂ)) *
          (star (v q.1.1 t) * v q.1.2.1 t * v q.1.2.2 t))) v₂') :
    -(Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) /
        (Complex.I * (nlsPhase k₁ k₂ k₃ : ℂ)) * (star (v k₁ t) * deriv (v k₂) t * v k₃ t)) =
      ∑' q : nlsFreqTriples d k₂, (1 / (nlsPhase k₁ k₂ k₃ : ℂ)) * Complex.exp (Complex.I *
          (t : ℂ) * ((nlsPhase k₁ k₂ k₃ + nlsPhase q.1.1 q.1.2.1 q.1.2.2 : ℝ) : ℂ)) *
        (star (v k₁ t) * v k₃ t * star (v q.1.1 t) * v q.1.2.1 t * v q.1.2.2 t) :=
  (hasSum_first_step_ibp_subst_second v hΦ hv₂ hEq₂).tsum_eq.symm

/-! ### 2. Symbolic NLS phase splitting, regularity gain, and lower-part Taylor remainder -/

/-- Symbolic dominant part $2 k_1^2$ of the cubic NLS corolla phase. -/
noncomputable def nlsCorollaDomPhase (d : ℕ) : FreqPoly (Fin 3) d :=
  MvPolynomial.C 2 * symFreqPow d 2 (symVar 0)

theorem nlsCorollaDomPhase_def (d : ℕ) :
    nlsCorollaDomPhase d = MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by rfl

/-- Symbolic lower part $-2 k_1 \cdot (k_2 + k_3) + 2 k_2 \cdot k_3$ of the cubic NLS phase. -/
noncomputable def nlsCorollaLowPhase (d : ℕ) : FreqPoly (Fin 3) d :=
  -MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
    MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2)

theorem nlsCorollaLowPhase_def (d : ℕ) :
    nlsCorollaLowPhase d = -MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
      MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2) := by rfl

/-- Symbolic phase splitting $\Phi = \Phi_{\mathrm{dom}} + \Phi_{\mathrm{low}}$. -/
theorem nlsCorollaPhase_eq_dom_add_low (d : ℕ) :
    nlsCorollaPhase d = nlsCorollaDomPhase d + nlsCorollaLowPhase d := nlsCorollaPhase_eq d

/-- In positive dimension `d > 0`, `projDom` extracts `nlsCorollaDomPhase d`. -/
theorem projDom_nlsCorollaPhase_eq {d : ℕ} (hd : 0 < d) :
    projDom (nlsCorollaPhase d) = nlsCorollaDomPhase d := projDom_nlsCorollaPhase hd

/-- In positive dimension `d > 0`, `projLow` extracts `nlsCorollaLowPhase d`. -/
theorem projLow_nlsCorollaPhase_eq {d : ℕ} (hd : 0 < d) :
    projLow (nlsCorollaPhase d) = nlsCorollaLowPhase d := by
  rw [projLow_def, projDom_nlsCorollaPhase_eq hd, nlsCorollaPhase_eq_dom_add_low]; ring

/-- Specialization of `nlsCorollaDomPhase d` to concrete Fourier modes `(k₁, k₂, k₃)`. -/
theorem evalFreqPoly_nlsCorollaDomPhase {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    evalFreqPoly ![k₁, k₂, k₃] (nlsCorollaDomPhase d) = nlsDomPhase k₁ := by
  simp [nlsCorollaDomPhase_def, nlsDomPhase_def]

/-- Specialization of `nlsCorollaLowPhase d` to concrete Fourier modes `(k₁, k₂, k₃)`. -/
theorem evalFreqPoly_nlsCorollaLowPhase {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    evalFreqPoly ![k₁, k₂, k₃] (nlsCorollaLowPhase d) = nlsLowPhase k₁ k₂ k₃ := by
  simp [nlsCorollaLowPhase_def, nlsLowPhase_def]

/-- Specialization of `nlsCorollaPhase d` to concrete Fourier modes `(k₁, k₂, k₃)`. -/
theorem evalFreqPoly_nlsCorollaPhase {d : ℕ} (k₁ k₂ k₃ : Fin d → ℤ) :
    evalFreqPoly ![k₁, k₂, k₃] (nlsCorollaPhase d) = nlsPhase k₁ k₂ k₃ := by
  rw [nlsCorollaPhase_eq_dom_add_low, map_add, evalFreqPoly_nlsCorollaDomPhase,
    evalFreqPoly_nlsCorollaLowPhase, nlsPhase_eq_dom_add_low]

/-- The lower phase `nlsCorollaLowPhase d` has individual-frequency degree at most `1`. -/
theorem freqDeg_nlsCorollaLowPhase_le (d : ℕ) : freqDeg (nlsCorollaLowPhase d) ≤ 1 := by
  rw [nlsCorollaLowPhase_def]
  refine (freqDeg_add_le _ _).trans (max_le ?_ ?_)
  · rw [neg_mul, freqDeg_neg, symFreqDot_add_right]
    exact (freqDeg_C_mul_le _ _).trans ((freqDeg_add_le _ _).trans (max_le
      (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))
      (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))))
  · exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))

/-- Upper bound `freqDeg (nlsCorollaLowPhase d ^ k) ≤ k` in all spatial dimensions. -/
theorem freqDeg_nlsCorollaLowPhase_pow_le (d k : ℕ) : freqDeg (nlsCorollaLowPhase d ^ k) ≤ k :=
  (freqDeg_pow_le _ k).trans
    ((Nat.mul_le_mul_left k (freqDeg_nlsCorollaLowPhase_le d)).trans (by simp))

private lemma le_freqDeg_of_apply {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    {μ : (ι × Fin d) →₀ ℕ} (hμ : μ ∈ P.support) (i : ι) (r : Fin d) :
    μ (i, r) ≤ freqDeg P := by
  have h1 : μ (i, r) ≤ monomDegAt μ i := by
    rw [monomDegAt_def]
    exact Finset.single_le_sum (f := fun r' ↦ μ (i, r')) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ r)
  exact h1.trans ((le_monomFreqDeg μ i).trans (le_freqDeg_of_mem_support hμ))

private lemma natDegree_aeval_indicator_X_le {ι : Type*} {d : ℕ}
    (cond : ι × Fin d → Prop) [DecidablePred cond] (P : FreqPoly ι d) {B : ℕ}
    (hB : ∀ μ ∈ P.support, (∑ p ∈ μ.support, if cond p then μ p else 0) ≤ B) :
    (MvPolynomial.aeval (fun p : ι × Fin d ↦
        if cond p then (Polynomial.X : Polynomial ℝ) else 0) P).natDegree ≤ B := by
  classical
  rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le P.support _ fun μ hμ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ ?_).trans (hB μ hμ))
  split_ifs
  · simp
  · cases μ p <;> simp

/-- In positive dimension `d > 0`, the `k`-th power of the lower cubic NLS phase has exact
individual-frequency degree `k` (`r + 1` derivatives for the `(r + 1)`-st remainder). -/
theorem freqDeg_nlsCorollaLowPhase_pow {d : ℕ} (hd : 0 < d) (k : ℕ) :
    freqDeg (nlsCorollaLowPhase d ^ k) = k := by
  classical
  refine le_antisymm (freqDeg_nlsCorollaLowPhase_pow_le d k) ?_
  let r₀ : Fin d := ⟨0, hd⟩
  let cond : Fin 3 × Fin d → Prop := fun p ↦ p.1 ≠ 0 ∧ p.2 = r₀
  let φ : FreqPoly (Fin 3) d →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval fun p : Fin 3 × Fin d ↦ if cond p then (Polynomial.X : Polynomial ℝ) else 0
  have hdeg_le : (φ (nlsCorollaLowPhase d ^ k)).natDegree ≤
      2 * freqDeg (nlsCorollaLowPhase d ^ k) := by
    refine natDegree_aeval_indicator_X_le cond (nlsCorollaLowPhase d ^ k) fun μ hμ ↦ ?_
    have hsub : μ.support.filter cond ⊆ ({((1 : Fin 3), r₀), ((2 : Fin 3), r₀)} :
        Finset (Fin 3 × Fin d)) := by
      intro ⟨i, r⟩ hp; rcases Finset.mem_filter.mp hp with ⟨_, hi, hr⟩
      dsimp only at hi hr; subst hr; fin_cases i <;> [exact absurd rfl hi; simp; simp]
    have hsum : (∑ p ∈ μ.support, if cond p then μ p else 0) ≤ μ (1, r₀) + μ (2, r₀) := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset hsub).trans_eq
        (Finset.sum_pair (by simp : ((1 : Fin 3), r₀) ≠ ((2 : Fin 3), r₀)))
    have h1 := le_freqDeg_of_apply hμ 1 r₀
    have h2 := le_freqDeg_of_apply hμ 2 r₀
    omega
  have hval : φ (nlsCorollaLowPhase d) = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 := by
    have h0 : φ (symFreqDot d (symVar 0) (symVar 1 + symVar 2)) = 0 := by
      simp [φ, symFreqDot_def, cond]
    have hdot : φ (symFreqDot d (symVar 1) (symVar 2)) = Polynomial.X ^ 2 := by
      simp only [φ, symFreqDot_def, symFreqCoord_symVar, map_sum, map_mul, MvPolynomial.aeval_X]
      rw [Finset.sum_eq_single r₀]
      · simp [cond, sq]
      · intro r _ hr; simp [cond, hr]
      · exact fun h ↦ absurd (Finset.mem_univ r₀) h
    rw [nlsCorollaLowPhase_def, map_add, map_mul, map_mul, h0, hdot]; simp [φ]
  have hnat : (φ (nlsCorollaLowPhase d ^ k)).natDegree = 2 * k := by
    rw [map_pow, hval, mul_pow, ← map_pow, ← pow_mul,
      Polynomial.natDegree_C_mul_X_pow (2 * k) ((2 : ℝ) ^ k) (by positivity)]
  omega

/-- In positive dimension `d > 0`, the `k`-th power of the full cubic NLS phase has exact
individual-frequency degree `2 * k` (`2 * (r + 1)` derivatives for full Taylor expansion). -/
theorem freqDeg_nlsCorollaPhase_pow {d : ℕ} (hd : 0 < d) (k : ℕ) :
    freqDeg (nlsCorollaPhase d ^ k) = 2 * k := by
  classical
  have hle : freqDeg (nlsCorollaPhase d ^ k) ≤ 2 * k := by
    have h1 := freqDeg_pow_le (nlsCorollaPhase d) k; rw [freqDeg_nlsCorollaPhase hd] at h1; omega
  refine le_antisymm hle ?_
  let r₀ : Fin d := ⟨0, hd⟩
  let cond : Fin 3 × Fin d → Prop := fun p ↦ p.1 = 0 ∧ p.2 = r₀
  let ψ : FreqPoly (Fin 3) d →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval fun p : Fin 3 × Fin d ↦ if cond p then (Polynomial.X : Polynomial ℝ) else 0
  have hdeg_le : (ψ (nlsCorollaPhase d ^ k)).natDegree ≤ freqDeg (nlsCorollaPhase d ^ k) := by
    refine natDegree_aeval_indicator_X_le cond (nlsCorollaPhase d ^ k) fun μ hμ ↦ ?_
    have hsub : μ.support.filter cond ⊆ ({((0 : Fin 3), r₀)} : Finset (Fin 3 × Fin d)) := by
      intro ⟨i, r⟩ hp; rcases Finset.mem_filter.mp hp with ⟨_, hi, hr⟩
      dsimp only at hi hr; subst hi; subst hr; simp
    have hsum : (∑ p ∈ μ.support, if cond p then μ p else 0) ≤ μ (0, r₀) := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_singleton _ _)
    exact hsum.trans (le_freqDeg_of_apply hμ 0 r₀)
  have hval : ψ (nlsCorollaPhase d) = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 := by
    have hdom : ψ (nlsCorollaDomPhase d) = Polynomial.C (2 : ℝ) * Polynomial.X ^ 2 := by
      rw [nlsCorollaDomPhase_def, map_mul, symFreqPow_symVar, map_sum]
      have hsum : (∑ r : Fin d, ψ ((MvPolynomial.X (0, r) : FreqPoly (Fin 3) d) ^ 2)) =
          Polynomial.X ^ 2 := by
        rw [Finset.sum_eq_single r₀]
        · simp [ψ, cond]
        · intro r _ hr; simp [ψ, cond, hr]
        · exact fun h ↦ absurd (Finset.mem_univ r₀) h
      rw [hsum]; simp [ψ]
    have hlow : ψ (nlsCorollaLowPhase d) = 0 := by
      simp [ψ, nlsCorollaLowPhase_def, symFreqDot_def, cond]
    rw [nlsCorollaPhase_eq_dom_add_low, map_add, hdom, hlow, add_zero]
  have hnat : (ψ (nlsCorollaPhase d ^ k)).natDegree = 2 * k := by
    rw [map_pow, hval, mul_pow, ← map_pow, ← pow_mul,
      Polynomial.natDegree_C_mul_X_pow (2 * k) ((2 : ℝ) ^ k) (by positivity)]
  omega

/-- Strict regularity gain of lower-part over full Taylor expansion in dimension `d > 0`. -/
theorem freqDeg_nlsCorollaLowPhase_pow_lt_full {d : ℕ} (hd : 0 < d) (r : ℕ) :
    freqDeg (nlsCorollaLowPhase d ^ (r + 1)) < freqDeg (nlsCorollaPhase d ^ (r + 1)) := by
  rw [freqDeg_nlsCorollaLowPhase_pow hd, freqDeg_nlsCorollaPhase_pow hd]; omega

/-- Pointwise remainder bound for the lower-part exponential Taylor expansion. -/
theorem norm_exp_I_add_sub_dom_mul_expITaylor_le (r : ℕ) (t ω_dom ω_low : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * ((ω_dom + ω_low : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * expITaylor r (t * ω_low)‖ ≤
      |t| ^ (r + 1) * |ω_low| ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  have hsplit : Complex.exp (Complex.I * (t : ℂ) * ((ω_dom + ω_low : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) *
        Complex.exp (Complex.I * ((t * ω_low : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, ← mul_sub, norm_mul, norm_exp_I_mul_real, one_mul]
  have h := norm_exp_I_sub_expITaylor_le r (t * ω_low)
  rwa [abs_mul, mul_pow] at h

/-- Term-by-term lower-part Taylor remainder bound multiplied by a complex amplitude `g`. -/
theorem norm_exp_I_mul_sub_dom_mul_expITaylor_mul_le (r : ℕ) (t ω_dom ω_low : ℝ) (g : ℂ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * ((ω_dom + ω_low : ℝ) : ℂ)) * g -
        ∑ n ∈ Finset.range (r + 1),
          ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (ω_low : ℂ) ^ n *
            Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * g‖ ≤
      |t| ^ (r + 1) * |ω_low| ^ (r + 1) / ((r + 1).factorial : ℝ) * ‖g‖ := by
  have hsum : (∑ n ∈ Finset.range (r + 1),
        ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (ω_low : ℂ) ^ n *
          Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * g) =
      Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * expITaylor r (t * ω_low) * g := by
    rw [expITaylor_def, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  rw [hsum, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_exp_I_add_sub_dom_mul_expITaylor_le r t ω_dom ω_low) (norm_nonneg g)

/-- Specialized lower-part Taylor remainder bound for the cubic NLS phase splitting. -/
theorem norm_exp_I_nlsPhase_sub_lowTaylor_le {d : ℕ} (r : ℕ) (t : ℝ)
    (k₁ k₂ k₃ : Fin d → ℤ) (g : ℂ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (nlsPhase k₁ k₂ k₃ : ℂ)) * g -
        ∑ n ∈ Finset.range (r + 1),
          ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n *
            Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) * g‖ ≤
      |t| ^ (r + 1) * |nlsLowPhase k₁ k₂ k₃| ^ (r + 1) / ((r + 1).factorial : ℝ) * ‖g‖ := by
  rw [nlsPhase_eq_dom_add_low]
  exact norm_exp_I_mul_sub_dom_mul_expITaylor_mul_le r t (nlsDomPhase k₁) (nlsLowPhase k₁ k₂ k₃) g

/-- Full exponential Taylor remainder bound for comparison with the lower-part expansion. -/
theorem norm_exp_I_sub_fullTaylor_le (r : ℕ) (t ω : ℝ) (g : ℂ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * g -
        ∑ n ∈ Finset.range (r + 1),
          ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (ω : ℂ) ^ n * g‖ ≤
      |t| ^ (r + 1) * |ω| ^ (r + 1) / ((r + 1).factorial : ℝ) * ‖g‖ := by
  simpa using norm_exp_I_mul_sub_dom_mul_expITaylor_mul_le r t 0 ω g

/-! ### 3. Exponential-polynomial IBP antiderivative and repaired Proposition `prop_inte_parts` -/

/-- Exact integration-by-parts antiderivative of `expBasis k ω` in `ExpPoly`. -/
noncomputable def ibpExpPoly (k : ℕ) (ω : ℝ) : ExpPoly := by
  classical
  exact if ω = 0 then (((k + 1 : ℕ) : ℂ)⁻¹) • expBasis (k + 1) 0
    else ∑ q ∈ Finset.range (k + 1),
      (((k.factorial : ℂ) / ((k - q).factorial : ℂ)) *
        (Complex.I ^ ((q : ℤ) - 1) / (ω : ℂ) ^ (q + 1))) • expBasis (k - q) ω

@[simp]
theorem ibpExpPoly_zero (k : ℕ) :
    ibpExpPoly k 0 = (((k + 1 : ℕ) : ℂ)⁻¹) • expBasis (k + 1) 0 := by classical simp [ibpExpPoly]

/-- Explicit finite-sum formula for `ibpExpPoly k ω` when `ω ≠ 0`. -/
theorem ibpExpPoly_of_ne_zero (k : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    ibpExpPoly k ω = ∑ q ∈ Finset.range (k + 1),
      (((k.factorial : ℂ) / ((k - q).factorial : ℂ)) *
        (Complex.I ^ ((q : ℤ) - 1) / (ω : ℂ) ^ (q + 1))) • expBasis (k - q) ω := by
  classical simp [ibpExpPoly, hω]

private lemma ibpExpPoly_succ_of_ne_zero (k : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    ibpExpPoly (k + 1) ω = (Complex.I⁻¹ / (ω : ℂ)) • expBasis (k + 1) ω +
      (((k + 1 : ℕ) : ℂ) * Complex.I / (ω : ℂ)) • ibpExpPoly k ω := by
  rw [ibpExpPoly_of_ne_zero (k + 1) hω, ibpExpPoly_of_ne_zero k hω,
    Finset.sum_range_succ', Finset.smul_sum, add_comm]
  congr 1
  · have hfac : ((k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
    simp only [Nat.sub_zero, Nat.cast_zero, zero_sub, zpow_neg_one, zero_add, pow_one,
      div_self hfac, one_mul]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [smul_smul, Nat.succ_sub_succ]; congr 1
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    have hI : Complex.I ^ (((q + 1 : ℕ) : ℤ) - 1) = Complex.I * Complex.I ^ ((q : ℤ) - 1) := by
      rw [show (((q + 1 : ℕ) : ℤ) - 1) = (1 : ℤ) + ((q : ℤ) - 1) by omega,
        zpow_add₀ Complex.I_ne_zero, zpow_one]
    rw [hfac, hI, pow_succ]; ring

/-- Formal derivative identity `derivExpPoly (ibpExpPoly k ω) = expBasis k ω`. -/
@[simp]
theorem derivExpPoly_ibpExpPoly (k : ℕ) (ω : ℝ) : derivExpPoly (ibpExpPoly k ω) = expBasis k ω := by
  by_cases hω : ω = 0
  · subst hω
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [ibpExpPoly_zero, expBasis_def, derivExpPoly_single_succ, Complex.ofReal_zero,
      mul_zero, AddMonoidAlgebra.single_zero, add_zero, AddMonoidAlgebra.smul_single, smul_eq_mul,
      mul_one]
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, inv_mul_cancel₀ hne]
  · have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    induction k with
    | zero =>
      simp only [ibpExpPoly_of_ne_zero 0 hω, Finset.sum_range_one, expBasis_def,
        derivExpPoly_single_zero, AddMonoidAlgebra.smul_single, Nat.sub_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Nat.cast_zero, zero_sub, zpow_neg_one, zero_add, pow_one, mul_one,
        one_mul, smul_eq_mul]
      congr 1; field_simp [Complex.I_ne_zero, hωC]
    | succ k ih =>
      simp only [ibpExpPoly_succ_of_ne_zero k hω, map_add, map_smul, ih, expBasis_def,
        derivExpPoly_single_succ, AddMonoidAlgebra.smul_single, mul_one, smul_eq_mul]
      have hterm1 : (Complex.I⁻¹ / (ω : ℂ)) * ((k : ℂ) + 1) +
          ((k + 1 : ℕ) : ℂ) * Complex.I / (ω : ℂ) = 0 := by rw [Complex.inv_I]; push_cast; ring
      have hterm2 : (Complex.I⁻¹ / (ω : ℂ)) * (Complex.I * (ω : ℂ)) = 1 := by
        field_simp [Complex.I_ne_zero, hωC]
      rw [hterm2, add_right_comm, ← AddMonoidAlgebra.single_add, hterm1,
        AddMonoidAlgebra.single_zero, zero_add]

/-- Analytic derivative of the exponential-polynomial IBP sum for `ω ≠ 0`. -/
theorem hasDerivAt_ibpSum (k : ℕ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ q ∈ Finset.range (k + 1),
        ((s : ℂ) ^ (k - q) / ((k - q).factorial : ℂ)) *
          (Complex.I ^ ((q : ℤ) - 1) / (ω : ℂ) ^ (q + 1)) *
          Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)))
      (((t : ℂ) ^ k / (k.factorial : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) t := by
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  convert hasDerivAt_evalExpPoly (((k.factorial : ℂ)⁻¹) • ibpExpPoly k ω) t using 1
  · ext s; rw [ibpExpPoly_of_ne_zero k hω, map_smul, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [map_smul, evalExpPoly_expBasis, smul_eq_mul]; field_simp [hfac]
  · rw [map_smul, derivExpPoly_ibpExpPoly, map_smul, evalExpPoly_expBasis, smul_eq_mul]; ring

/-- Companion `ω = 0` derivative identity for monomial integration. -/
theorem hasDerivAt_ibpSum_zero (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ))
      ((t : ℂ) ^ k / (k.factorial : ℂ)) t := by
  have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
    exact_mod_cast Nat.factorial_succ k
  convert hasDerivAt_evalExpPoly (((k.factorial : ℂ)⁻¹) • ibpExpPoly k 0) t using 1
  · ext s; simp only [ibpExpPoly_zero, map_smul, evalExpPoly_expBasis, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, smul_eq_mul, hfac]; ring
  · simp only [map_smul, derivExpPoly_ibpExpPoly, evalExpPoly_expBasis, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, smul_eq_mul]; ring

/-- Binomial-weighted IBP derivative identity with exponent $i^{p + q - 1}$. -/
theorem hasDerivAt_ibpSum_choose (m p : ℕ) {ω_dom : ℝ} (hω : ω_dom ≠ 0) (ω_low t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ q ∈ Finset.range (m + p + 1),
        ((Nat.choose (m + p) p : ℂ) * ((s : ℂ) ^ (m + p - q) / ((m + p - q).factorial : ℂ)) *
          Complex.I ^ ((p : ℤ) + (q : ℤ) - 1) * ((ω_low : ℂ) ^ p / (ω_dom : ℂ) ^ (q + 1)) *
          Complex.exp (Complex.I * (s : ℂ) * (ω_dom : ℂ))))
      (((t : ℂ) ^ (m + p) / ((m.factorial : ℂ) * (p.factorial : ℂ))) * Complex.I ^ p *
        (ω_low : ℂ) ^ p * Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ))) t := by
  have hnat : Nat.choose (m + p) p * (m.factorial * p.factorial) = (m + p).factorial := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p m)
    rw [Nat.add_sub_cancel] at h0; linarith
  have hchoose : ((Nat.choose (m + p) p : ℕ) : ℂ) * ((m.factorial : ℂ) * (p.factorial : ℂ)) =
      ((m + p).factorial : ℂ) := by exact_mod_cast hnat
  have hmf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hpf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  have hmpf : ((m + p).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + p)
  convert (hasDerivAt_ibpSum (m + p) hω t).const_mul
    ((Nat.choose (m + p) p : ℂ) * Complex.I ^ p * (ω_low : ℂ) ^ p) using 1
  · ext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hI : Complex.I ^ p * Complex.I ^ ((q : ℤ) - 1) = Complex.I ^ ((p : ℤ) + (q : ℤ) - 1) := by
      rw [← zpow_natCast Complex.I p, ← zpow_add₀ Complex.I_ne_zero]; congr 1; omega
    rw [← hI]; ring
  · field_simp [hmf, hpf, hmpf]; rw [← hchoose]; ring

/-- Sharp repaired Proposition `prop_inte_parts` for any differentiable function `g : ℝ → ℂ`
with `HasDerivAt g g' t` and nonzero dominant phase `ω_dom`. -/
theorem prop_inte_parts_general (n : ℕ) {ω_dom : ℝ} (hω : ω_dom ≠ 0) (ω_low : ℝ)
    {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (ω_low : ℂ) ^ n *
        Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * g t =
      ∑ m ∈ Finset.range (n + 1),
        Complex.I ^ ((n : ℤ) + (m : ℤ) - 1) * ((ω_low : ℂ) ^ n / (ω_dom : ℂ) ^ (m + 1)) *
          (deriv (fun s : ℝ ↦ ((s : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
              Complex.exp (Complex.I * (s : ℂ) * (ω_dom : ℂ)) * g s) t -
            ((t : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * g') := by
  let A (m : ℕ) (s : ℝ) : ℂ := ((s : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
    Complex.exp (Complex.I * (s : ℂ) * (ω_dom : ℂ))
  let c (m : ℕ) : ℂ :=
    Complex.I ^ ((n : ℤ) + (m : ℤ) - 1) * ((ω_low : ℂ) ^ n / (ω_dom : ℂ) ^ (m + 1))
  have hA : ∀ m : ℕ, DifferentiableAt ℝ (A m) t := fun m ↦ by
    have hfun : A m = fun s : ℝ ↦
        evalExpPoly s ((((n - m).factorial : ℂ)⁻¹) • expBasis (n - m) ω_dom) := by
      ext s; simp only [A, map_smul, evalExpPoly_expBasis, smul_eq_mul]; ring
    rw [hfun]; exact (hasDerivAt_evalExpPoly _ t).differentiableAt
  have hsum_deriv : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 1), c m * A m s)
      (∑ m ∈ Finset.range (n + 1), c m * deriv (A m) t) t :=
    HasDerivAt.fun_sum fun m _ ↦ (hA m).hasDerivAt.const_mul (c m)
  have hsum_ibp : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 1), c m * A m s)
      (((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (ω_low : ℂ) ^ n *
        Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ))) t := by
    convert (hasDerivAt_ibpSum n hω t).const_mul (Complex.I ^ n * (ω_low : ℂ) ^ n) using 1
    · ext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hI : Complex.I ^ n * Complex.I ^ ((m : ℤ) - 1) =
          Complex.I ^ ((n : ℤ) + (m : ℤ) - 1) := by
        rw [← zpow_natCast Complex.I n, ← zpow_add₀ Complex.I_ne_zero]; congr 1; omega
      simp only [c, A]; rw [← hI]; ring
    · ring
  rw [← hsum_deriv.unique hsum_ibp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [((hA m).hasDerivAt.fun_mul hg).deriv]; ring

/-- Specialized repaired Proposition `prop_inte_parts` for the cubic NLS interaction. -/
theorem prop_inte_parts_nls {d : ℕ} (n : ℕ) {k₁ k₂ k₃ : Fin d → ℤ}
    (hdom : nlsDomPhase k₁ ≠ 0) {v₁ v₂ v₃ : ℝ → ℂ} {v₁' v₂' v₃' : ℂ} {t : ℝ}
    (hv₁ : HasDerivAt v₁ v₁' t) (hv₂ : HasDerivAt v₂ v₂' t) (hv₃ : HasDerivAt v₃ v₃' t) :
    ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n *
        Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) =
      ∑ m ∈ Finset.range (n + 1),
        Complex.I ^ ((n : ℤ) + (m : ℤ) - 1) *
          ((nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n / (nlsDomPhase k₁ : ℂ) ^ (m + 1)) *
          (deriv (fun s : ℝ ↦ ((s : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
              Complex.exp (Complex.I * (s : ℂ) * (nlsDomPhase k₁ : ℂ)) *
              (star (v₁ s) * v₂ s * v₃ s)) t -
            ((t : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) *
              deriv (fun s : ℝ ↦ star (v₁ s) * v₂ s * v₃ s) t) := by
  have hcub := ((hasDerivAt_star_fun hv₁).fun_mul hv₂).fun_mul hv₃
  rw [hcub.deriv]; exact prop_inte_parts_general n hdom (nlsLowPhase k₁ k₂ k₃) hcub

/-- Fundamental theorem of calculus evaluation of the integrated dominant-phase derivative. -/
theorem integral_deriv_exp_mul_cubic (ω_dom : ℝ) {v₁ v₂ v₃ : ℝ → ℂ} {v₁' v₂' v₃' : ℝ → ℂ} (t : ℝ)
    (hv₁ : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt v₁ (v₁' s) s)
    (hv₂ : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt v₂ (v₂' s) s)
    (hv₃ : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt v₃ (v₃' s) s)
    (hint : IntervalIntegrable (fun s : ℝ ↦ deriv (fun u : ℝ ↦
        Complex.exp (Complex.I * (u : ℂ) * (ω_dom : ℂ)) * (star (v₁ u) * v₂ u * v₃ u)) s)
      MeasureTheory.volume 0 t) :
    ∫ s in (0 : ℝ)..t, deriv (fun u : ℝ ↦
        Complex.exp (Complex.I * (u : ℂ) * (ω_dom : ℂ)) * (star (v₁ u) * v₂ u * v₃ u)) s =
      Complex.exp (Complex.I * (t : ℂ) * (ω_dom : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) -
        star (v₁ 0) * v₂ 0 * v₃ 0 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (ω_dom : ℂ)) *
          (star (v₁ u) * v₂ u * v₃ u))
        (deriv (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ) * (ω_dom : ℂ)) *
          (star (v₁ u) * v₂ u * v₃ u)) s) s := fun s hs ↦ by
    have hmul := (hasDerivAt_exp_I_mul_real ω_dom s).fun_mul
      (((hasDerivAt_star_fun (hv₁ s hs)).fun_mul (hv₂ s hs)).fun_mul (hv₃ s hs))
    rwa [hmul.deriv]
  simpa [mul_assoc] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### 4. Counterexamples to the two errors in printed Proposition `prop_inte_parts` -/

private lemma nlsDomPhase_cex : nlsDomPhase (![(1 : ℤ)] : Fin 1 → ℤ) = 2 := by
  simp [nlsDomPhase_def, freqVecPow_def]

private lemma nlsLowPhase_cex :
    nlsLowPhase (![(1 : ℤ)] : Fin 1 → ℤ) ![(0 : ℤ)] ![(-1 : ℤ)] = 2 := by
  simp [nlsLowPhase_def, freqVecDot_def]

private lemma nlsPhase_cex : nlsPhase (![(1 : ℤ)] : Fin 1 → ℤ) ![(0 : ℤ)] ![(-1 : ℤ)] = 4 := by
  rw [nlsPhase_eq_dom_add_low, nlsDomPhase_cex, nlsLowPhase_cex]; norm_num

private lemma deriv_exp_two_zero :
    deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * ((2 : ℝ) : ℂ)) *
      (star (1 : ℂ) * 1 * 1)) 0 = Complex.I * 2 := by
  simpa using (hasDerivAt_exp_I_mul_real 2 0).deriv

/-- Counterexample 1 to printed Proposition `prop_inte_parts`: keeping $t^{n-m}/(n-m)!$ outside
$\partial_t(\cdot)$ fails on genuine 1D cubic NLS frequencies $k_1 = (1), k_2 = (0), k_3 = (-1)$
($\Phi_{\mathrm{dom}} = \Phi_{\mathrm{low}} = 2$, $\Phi = 4$) with $v_{k_j} \equiv 1$ at
$n = 1, t = 0$ (LHS $= 0$, RHS $= 1 \neq 0$). -/
theorem prop_inte_parts_printed_outer_counterexample :
    ∃ (k₁ k₂ k₃ : Fin 1 → ℤ) (v₁ v₂ v₃ : ℝ → ℂ) (n : ℕ) (t : ℝ),
      nlsDomPhase k₁ ≠ 0 ∧ nlsLowPhase k₁ k₂ k₃ ≠ 0 ∧ nlsPhase k₁ k₂ k₃ ≠ 0 ∧
      (∀ s, HasDerivAt v₁ 0 s) ∧ (∀ s, HasDerivAt v₂ 0 s) ∧ (∀ s, HasDerivAt v₃ 0 s) ∧
      v₁ t ≠ 0 ∧ v₂ t ≠ 0 ∧ v₃ t ≠ 0 ∧
      ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n *
          Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) ≠
        ∑ m ∈ Finset.range (n + 1),
          ((t : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) * Complex.I ^ ((n : ℤ) - (m : ℤ) - 1) *
            ((nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n / (nlsDomPhase k₁ : ℂ) ^ (m + 1)) *
            (deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (nlsDomPhase k₁ : ℂ)) *
                (star (v₁ s) * v₂ s * v₃ s)) t -
              Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) *
                deriv (fun s : ℝ ↦ star (v₁ s) * v₂ s * v₃ s) t) := by
  refine ⟨![(1 : ℤ)], ![(0 : ℤ)], ![(-1 : ℤ)], fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 0,
    by rw [nlsDomPhase_cex]; norm_num, by rw [nlsLowPhase_cex]; norm_num,
    by rw [nlsPhase_cex]; norm_num, fun s ↦ hasDerivAt_const s 1, fun s ↦ hasDerivAt_const s 1,
    fun s ↦ hasDerivAt_const s 1, one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
  rw [nlsDomPhase_cex, nlsLowPhase_cex, Finset.sum_range_succ, Finset.sum_range_one,
    deriv_exp_two_zero, deriv_const]
  simp only [Complex.ofReal_zero, pow_one, zero_mul, Nat.sub_zero, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, div_one, one_mul,
    mul_zero, sub_zero, Complex.ofReal_ofNat, zero_add]
  norm_num [zpow_neg_one, Complex.inv_I]

/-- Counterexample 2 to printed Proposition `prop_inte_parts`: even after moving
$t^{n-m}/(n-m)!$ inside $\partial_t(\cdot)$, retaining the printed power $i^{n-m-1}$ fails on the
same 1D cubic NLS frequencies $k_1 = (1), k_2 = (0), k_3 = (-1)$ with $v_{k_j} \equiv 1$ at
$n = 1, t = 0$ (LHS $= 0$, RHS $= 2 \neq 0$). -/
theorem prop_inte_parts_printed_sign_counterexample :
    ∃ (k₁ k₂ k₃ : Fin 1 → ℤ) (v₁ v₂ v₃ : ℝ → ℂ) (n : ℕ) (t : ℝ),
      nlsDomPhase k₁ ≠ 0 ∧ nlsLowPhase k₁ k₂ k₃ ≠ 0 ∧ nlsPhase k₁ k₂ k₃ ≠ 0 ∧
      (∀ s, HasDerivAt v₁ 0 s) ∧ (∀ s, HasDerivAt v₂ 0 s) ∧ (∀ s, HasDerivAt v₃ 0 s) ∧
      v₁ t ≠ 0 ∧ v₂ t ≠ 0 ∧ v₃ t ≠ 0 ∧
      ((t : ℂ) ^ n / (n.factorial : ℂ)) * Complex.I ^ n * (nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n *
          Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) * (star (v₁ t) * v₂ t * v₃ t) ≠
        ∑ m ∈ Finset.range (n + 1),
          Complex.I ^ ((n : ℤ) - (m : ℤ) - 1) *
            ((nlsLowPhase k₁ k₂ k₃ : ℂ) ^ n / (nlsDomPhase k₁ : ℂ) ^ (m + 1)) *
            (deriv (fun s : ℝ ↦ ((s : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
                Complex.exp (Complex.I * (s : ℂ) * (nlsDomPhase k₁ : ℂ)) *
                (star (v₁ s) * v₂ s * v₃ s)) t -
              ((t : ℂ) ^ (n - m) / ((n - m).factorial : ℂ)) *
                Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase k₁ : ℂ)) *
                deriv (fun s : ℝ ↦ star (v₁ s) * v₂ s * v₃ s) t) := by
  refine ⟨![(1 : ℤ)], ![(0 : ℤ)], ![(-1 : ℤ)], fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 0,
    by rw [nlsDomPhase_cex]; norm_num, by rw [nlsLowPhase_cex]; norm_num,
    by rw [nlsPhase_cex]; norm_num, fun s ↦ hasDerivAt_const s 1, fun s ↦ hasDerivAt_const s 1,
    fun s ↦ hasDerivAt_const s 1, one_ne_zero, one_ne_zero, one_ne_zero, ?_⟩
  rw [nlsDomPhase_cex, nlsLowPhase_cex]
  have hd0 : deriv (fun s : ℝ ↦ ((s : ℂ) ^ (1 - 0) / (((1 - 0).factorial : ℕ) : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * ((2 : ℝ) : ℂ)) * (star (1 : ℂ) * 1 * 1)) 0 = 1 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).fun_mul
      (hasDerivAt_exp_I_mul_real 2 0)).deriv
  have hd1 : deriv (fun s : ℝ ↦ ((s : ℂ) ^ (1 - 1) / (((1 - 1).factorial : ℕ) : ℂ)) *
        Complex.exp (Complex.I * (s : ℂ) * ((2 : ℝ) : ℂ)) *
        (star (1 : ℂ) * 1 * 1)) 0 = Complex.I * 2 := by simpa using deriv_exp_two_zero
  rw [Finset.sum_range_succ, Finset.sum_range_one, hd0, hd1, deriv_const]
  simp only [Complex.ofReal_zero, pow_one, zero_mul, Nat.sub_zero, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Nat.cast_zero, div_one, one_mul,
    mul_zero, sub_zero, Complex.ofReal_ofNat]
  norm_num [zpow_neg_one, Complex.inv_I]
  intro heq
  have h2 : (0 : ℂ) = 2 := by linear_combination heq - Complex.I_sq
  norm_num at h2

end Papers.arxiv_2511_07838
