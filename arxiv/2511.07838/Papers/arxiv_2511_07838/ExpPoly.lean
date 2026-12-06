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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillatory Exponential-Polynomial Algebra and Exact Exponential Taylor Remainders

This module formalizes the commutative $\mathbb{C}$-algebra $\mathcal{C}$ of oscillatory
exponential-polynomial functions $t \mapsto \sum_j c_j t^{m_j} e^{i t \omega_j}$ as the canonical
additive monoid algebra `AddMonoidAlgebra ℂ (ℕ × ℝ)`, together with evaluation, time-monomial
truncation $\mathcal{P}_r$, formal differentiation, exact integration $\int_0^t$, and the sharp
complex exponential Taylor remainder bound for real phases.

## Main declarations

- `ExpPoly`, `expBasis`, `evalExpPoly`: oscillatory exponential-polynomial algebra $\mathcal{C}$
  and evaluation homomorphism at $t \in \mathbb{R}$.
- `truncExpPoly`, `truncTailNorm`, `norm_evalExpPoly_sub_truncExpPoly_le`: monomial-degree
  truncation operator $\mathcal{P}_r$ removing terms $t^p e^{i t \omega}$ with $p > r$, and
  quantitative $O(|t|^{r+1})$ remainder bound.
- `derivExpPoly`, `hasDerivAt_evalExpPoly`, `continuous_evalExpPoly`: formal differentiation on
  `ExpPoly` matching analytic derivatives of `evalExpPoly`.
- `intExpPoly`, `evalExpPoly_intExpPoly_zero`, `hasDerivAt_evalExpPoly_intExpPoly`,
  `evalExpPoly_intExpPoly_eq_integral`: exact antiderivative operator on `ExpPoly` matching the
  interval integral $\int_0^t$.
- `expITaylor`, `norm_exp_I_sub_expITaylor_le`: sharp complex exponential Taylor remainder
  $\|e^{ix} - \sum_{p=0}^N (ix)^p / p!\| \le |x|^{N+1} / (N+1)!$ for all $x \in \mathbb{R}$.

## Source correspondence

- Space $\mathcal{C}$ of exponential-polynomial oscillatory functions (`arXiv:2511.07838`,
  Section 2, preceding `\eqref{def_Pi}`): `ExpPoly`, `evalExpPoly`, `intExpPoly`.
- Time-monomial truncation $\mathcal{P}_r$ (`arXiv:2511.07838`, Section 5): `truncExpPoly`,
  `norm_evalExpPoly_sub_truncExpPoly_le`.
- Lower-part exponential Taylor expansion (`arXiv:2511.07838`, Section 4 `\eqref{Taylor_low}`,
  Section 5 `\label{partial_derivative}`): `expITaylor`, `norm_exp_I_sub_expITaylor_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Exponential-polynomial algebra `ExpPoly` and evaluation -/

/-- The commutative $\mathbb{C}$-algebra of finite linear combinations of monomial-exponential
modes $t^m e^{i t \omega}$ (`m : ℕ`, `ω : ℝ`), realized as `AddMonoidAlgebra ℂ (ℕ × ℝ)`. -/
abbrev ExpPoly := AddMonoidAlgebra ℂ (ℕ × ℝ)

/-- Basis element representing $t^m e^{i t \omega}$ in `ExpPoly`. -/
noncomputable def expBasis (m : ℕ) (ω : ℝ) : ExpPoly :=
  AddMonoidAlgebra.single (m, ω) (1 : ℂ)

theorem expBasis_def (m : ℕ) (ω : ℝ) :
    expBasis m ω = AddMonoidAlgebra.single (m, ω) (1 : ℂ) := by rfl

@[simp]
theorem expBasis_zero_zero : expBasis 0 0 = 1 := by
  rw [expBasis_def]; rfl

@[simp]
theorem expBasis_mul_expBasis (m₁ m₂ : ℕ) (ω₁ ω₂ : ℝ) :
    expBasis m₁ ω₁ * expBasis m₂ ω₂ = expBasis (m₁ + m₂) (ω₁ + ω₂) := by
  simp [expBasis_def, AddMonoidAlgebra.single_mul_single]

/-- Linear lift of a basis map `(ℕ × ℝ) → ExpPoly` to a `ℂ`-linear endomorphism of `ExpPoly`. -/
private noncomputable def liftExpPolyLin (F : ℕ × ℝ → ExpPoly) : ExpPoly →ₗ[ℂ] ExpPoly :=
  (Finsupp.lsum ℂ fun p : ℕ × ℝ ↦ LinearMap.toSpanSingleton ℂ ExpPoly (F p)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private lemma liftExpPolyLin_single (F : ℕ × ℝ → ExpPoly) (p : ℕ × ℝ) (c : ℂ) :
    liftExpPolyLin F (AddMonoidAlgebra.single p c) = c • F p := by
  simp [liftExpPolyLin]

private lemma expPoly_induction_linear {P : ExpPoly → Prop} (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ m ω c, P (AddMonoidAlgebra.single (m, ω) c)) (f : ExpPoly) : P f := by
  rw [← AddMonoidAlgebra.ofCoeff_coeff f]
  induction f.coeff using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => simpa [AddMonoidAlgebra.ofCoeff_add] using hadd _ _ hx hy
  | single p c =>
    rcases p with ⟨m, ω⟩
    exact hsingle m ω c

/-- Multiplicative character `(m, ω) ↦ t^m e^{i t ω}` used to evaluate `ExpPoly` at `t : ℝ`. -/
private noncomputable def evalModeHom (t : ℝ) : Multiplicative (ℕ × ℝ) →* ℂ where
  toFun p :=
    let q := Multiplicative.toAdd p
    (t : ℂ) ^ q.1 * Complex.exp (Complex.I * (t : ℂ) * (q.2 : ℂ))
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, Complex.ofReal_add, mul_add,
      Complex.exp_add]
    ring

/-- Evaluation $\mathbb{C}$-algebra homomorphism `ExpPoly →ₐ[ℂ] ℂ` sending
$t^m e^{i t \omega} \mapsto t^m e^{i t \omega}$ at a real time `t : ℝ`. -/
noncomputable def evalExpPoly (t : ℝ) : ExpPoly →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℕ × ℝ) (evalModeHom t)

@[simp, grind =]
theorem evalExpPoly_single (t : ℝ) (m : ℕ) (ω : ℝ) (c : ℂ) :
    evalExpPoly t (AddMonoidAlgebra.single (m, ω) c) =
      c * ((t : ℂ) ^ m * Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) := by
  simp [evalExpPoly, AddMonoidAlgebra.lift_single, evalModeHom]

@[simp, grind =]
theorem evalExpPoly_expBasis (t : ℝ) (m : ℕ) (ω : ℝ) :
    evalExpPoly t (expBasis m ω) =
      (t : ℂ) ^ m * Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) := by
  simp [expBasis_def]

/-- Evaluation at `t = 0` keeps only degree-0 modes `m = 0`. -/
theorem evalExpPoly_single_zero (m : ℕ) (ω : ℝ) (c : ℂ) :
    evalExpPoly 0 (AddMonoidAlgebra.single (m, ω) c) = if m = 0 then c else 0 := by
  cases m with
  | zero => simp
  | succ m => simp

/-- Explicit finite-sum expansion of `evalExpPoly t f`. -/
theorem evalExpPoly_eq_sum (t : ℝ) (f : ExpPoly) :
    evalExpPoly t f =
      f.coeff.sum fun p c ↦
        c * ((t : ℂ) ^ p.1 * Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ))) := by
  classical
  induction f using expPoly_induction_linear with
  | h0 => simp
  | hadd f g hf hg =>
    rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add]
    exact (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)).symm
  | hsingle m ω c =>
    simp [Finsupp.sum_single_index]

/-- Evaluation of a real phase exponential has unit norm. -/
theorem norm_exp_I_mul_real (t ω : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))‖ = 1 := by
  have h : Complex.I * (t : ℂ) * (ω : ℂ) = ((t * ω : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-! ### 2. Time-monomial truncation $\mathcal{P}_r$ -/

/-- Time-monomial truncation operator $\mathcal{P}_r : \mathcal{C} \to \mathcal{C}$ keeping all
terms $t^m e^{i t \omega}$ with $m \le r$ and discarding terms with $m > r$. -/
noncomputable def truncExpPoly (r : ℕ) : ExpPoly →ₗ[ℂ] ExpPoly :=
  liftExpPolyLin fun p ↦ if p.1 ≤ r then AddMonoidAlgebra.single p (1 : ℂ) else 0

@[simp, grind =]
theorem truncExpPoly_single (r : ℕ) (m : ℕ) (ω : ℝ) (c : ℂ) :
    truncExpPoly r (AddMonoidAlgebra.single (m, ω) c) =
      if m ≤ r then AddMonoidAlgebra.single (m, ω) c else 0 := by
  rw [truncExpPoly, liftExpPolyLin_single]
  split_ifs with h
  · simp [AddMonoidAlgebra.smul_single]
  · simp

@[simp]
theorem truncExpPoly_expBasis (r m : ℕ) (ω : ℝ) :
    truncExpPoly r (expBasis m ω) = if m ≤ r then expBasis m ω else 0 := by
  simp [expBasis_def]

/-- Total $\ell^1$ norm of all coefficients in `f : ExpPoly` with monomial degree strictly above
`r`. -/
noncomputable def truncTailNorm (r : ℕ) (f : ExpPoly) : ℝ :=
  f.coeff.sum fun p c ↦ if r < p.1 then ‖c‖ else 0

theorem truncTailNorm_def (r : ℕ) (f : ExpPoly) :
    truncTailNorm r f = f.coeff.sum fun p c ↦ if r < p.1 then ‖c‖ else 0 := by rfl

/-- Nonnegativity of `truncTailNorm r f`. -/
theorem truncTailNorm_nonneg (r : ℕ) (f : ExpPoly) : 0 ≤ truncTailNorm r f := by
  rw [truncTailNorm_def]
  exact Finsupp.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- For every `f : ExpPoly`, `r : ℕ`, and `|t| ≤ 1`, the truncation error
`evalExpPoly t f - evalExpPoly t (truncExpPoly r f)` is bounded by
`|t| ^ (r + 1) * truncTailNorm r f`. -/
theorem norm_evalExpPoly_sub_truncExpPoly_le (r : ℕ) (f : ExpPoly) {t : ℝ} (ht : |t| ≤ 1) :
    ‖evalExpPoly t f - evalExpPoly t (truncExpPoly r f)‖ ≤
      |t| ^ (r + 1) * truncTailNorm r f := by
  classical
  have hsub : f - truncExpPoly r f =
      ∑ p ∈ f.coeff.support, if r < p.1 then AddMonoidAlgebra.single p (f.coeff p) else 0 := by
    have hf : f = ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p (f.coeff p) := by
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]
      conv_lhs => rw [← Finsupp.sum_single f.coeff]
      simp [Finsupp.sum]
    conv_lhs => rw [hf]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨m, ω⟩
    rw [truncExpPoly_single]
    by_cases hle : m ≤ r
    · have hlt : ¬ r < m := by omega
      simp [hle, hlt]
    · have hlt : r < m := by omega
      simp [hle, hlt]
  rw [← map_sub, hsub, map_sum]
  calc
    ‖∑ p ∈ f.coeff.support,
        evalExpPoly t (if r < p.1 then AddMonoidAlgebra.single p (f.coeff p) else 0)‖
      ≤ ∑ p ∈ f.coeff.support,
          ‖evalExpPoly t (if r < p.1 then AddMonoidAlgebra.single p (f.coeff p) else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ f.coeff.support, |t| ^ (r + 1) * (if r < p.1 then ‖f.coeff p‖ else 0) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rcases p with ⟨m, ω⟩
        split_ifs with hlt
        · rw [evalExpPoly_single, norm_mul, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, norm_exp_I_mul_real, mul_one]
          have hpow : |t| ^ m ≤ |t| ^ (r + 1) :=
            pow_le_pow_of_le_one (abs_nonneg t) ht hlt
          calc
            ‖f.coeff (m, ω)‖ * |t| ^ m ≤ ‖f.coeff (m, ω)‖ * |t| ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
            _ = |t| ^ (r + 1) * ‖f.coeff (m, ω)‖ := mul_comm _ _
        · simp
    _ = |t| ^ (r + 1) * truncTailNorm r f := by
        rw [← Finset.mul_sum, truncTailNorm_def, Finsupp.sum]

/-! ### 3. Formal differentiation on `ExpPoly` -/

/-- Formal time-derivative on basis modes `(m, ω)`. -/
private noncomputable def derivBasis (p : ℕ × ℝ) : ExpPoly :=
  match p.1 with
  | 0 => AddMonoidAlgebra.single (0, p.2) (Complex.I * (p.2 : ℂ))
  | m + 1 =>
      AddMonoidAlgebra.single (m, p.2) ((m + 1 : ℂ)) +
        AddMonoidAlgebra.single (m + 1, p.2) (Complex.I * (p.2 : ℂ))

/-- Formal time-derivative linear endomorphism on `ExpPoly`. -/
noncomputable def derivExpPoly : ExpPoly →ₗ[ℂ] ExpPoly :=
  liftExpPolyLin derivBasis

@[simp]
theorem derivExpPoly_single_zero (ω : ℝ) (c : ℂ) :
    derivExpPoly (AddMonoidAlgebra.single (0, ω) c) =
      AddMonoidAlgebra.single (0, ω) (c * (Complex.I * (ω : ℂ))) := by
  rw [derivExpPoly, liftExpPolyLin_single]
  simp [derivBasis, AddMonoidAlgebra.smul_single]

@[simp]
theorem derivExpPoly_single_succ (m : ℕ) (ω : ℝ) (c : ℂ) :
    derivExpPoly (AddMonoidAlgebra.single (m + 1, ω) c) =
      AddMonoidAlgebra.single (m, ω) (c * (m + 1 : ℂ)) +
        AddMonoidAlgebra.single (m + 1, ω) (c * (Complex.I * (ω : ℂ))) := by
  rw [derivExpPoly, liftExpPolyLin_single, derivBasis, smul_add,
    AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single]
  rfl

private lemma hasDerivAt_mode (m : ℕ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ m * Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)))
      (evalExpPoly t (derivBasis (m, ω))) t := by
  have hexp :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) * (Complex.I * (ω : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) * (ω : ℂ))
        (Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (h1.const_mul Complex.I).mul_const (ω : ℂ)
    exact hlin.cexp
  cases m with
  | zero =>
    simpa [derivBasis, mul_comm, mul_left_comm, mul_assoc] using hexp
  | succ m =>
    have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa using h1.fun_pow (m + 1)
    have hmul := hpow.mul hexp
    convert hmul using 1
    simp only [derivBasis, map_add, evalExpPoly_single, Nat.cast_add, Nat.cast_one]
    ring

/-- Every element `f : ExpPoly` evaluates to a smooth function of `t : ℝ` whose derivative equals
`evalExpPoly t (derivExpPoly f)`. -/
theorem hasDerivAt_evalExpPoly (f : ExpPoly) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evalExpPoly s f) (evalExpPoly t (derivExpPoly f)) t := by
  induction f using expPoly_induction_linear with
  | h0 =>
    simpa using hasDerivAt_const t (0 : ℂ)
  | hadd f g hf hg =>
    simpa only [map_add] using hf.fun_add hg
  | hsingle m ω c =>
    have h1 := (hasDerivAt_mode m ω t).const_mul c
    convert h1 using 1
    · ext s; simp
    · cases m with
      | zero =>
        simp only [derivExpPoly_single_zero, derivBasis, evalExpPoly_single]
        ring
      | succ m =>
        simp only [derivExpPoly_single_succ, derivBasis, map_add, evalExpPoly_single]
        ring

/-- Every `f : ExpPoly` evaluates to a continuous function on `ℝ`. -/
theorem continuous_evalExpPoly (f : ExpPoly) : Continuous (fun t : ℝ ↦ evalExpPoly t f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_evalExpPoly f t).continuousAt

/-- Product rule for `derivExpPoly` evaluated at any `t : ℝ`. -/
theorem evalExpPoly_derivExpPoly_mul (f g : ExpPoly) (t : ℝ) :
    evalExpPoly t (derivExpPoly (f * g)) =
      evalExpPoly t (derivExpPoly f) * evalExpPoly t g +
        evalExpPoly t f * evalExpPoly t (derivExpPoly g) := by
  have h1 := hasDerivAt_evalExpPoly (f * g) t
  have h2 := (hasDerivAt_evalExpPoly f t).mul (hasDerivAt_evalExpPoly g t)
  have hfun : (fun s : ℝ ↦ evalExpPoly s (f * g)) =
      (fun s : ℝ ↦ evalExpPoly s f * evalExpPoly s g) := by
    ext s; exact map_mul (evalExpPoly s) f g
  rw [hfun] at h1
  exact h1.unique h2

/-! ### 4. Exact integration $\int_0^t$ on `ExpPoly` -/

/-- Exact antiderivative in `ExpPoly` of $t^m e^{i t \omega}$ vanishing at `t = 0`. -/
private noncomputable def intBasis : ℕ → ℝ → ExpPoly
  | m, ω =>
    by
      classical
      exact
        if ω = 0 then
          AddMonoidAlgebra.single (m + 1, (0 : ℝ)) (((m + 1 : ℂ))⁻¹)
        else
          match m with
          | 0 =>
              AddMonoidAlgebra.single (0, ω) ((Complex.I * (ω : ℂ))⁻¹) -
                AddMonoidAlgebra.single (0, (0 : ℝ)) ((Complex.I * (ω : ℂ))⁻¹)
          | m + 1 =>
              AddMonoidAlgebra.single (m + 1, ω) ((Complex.I * (ω : ℂ))⁻¹) -
                (((m + 1 : ℂ) * (Complex.I * (ω : ℂ))⁻¹) • intBasis m ω)

private lemma evalExpPoly_intBasis_zero (m : ℕ) (ω : ℝ) :
    evalExpPoly 0 (intBasis m ω) = 0 := by
  classical
  induction m with
  | zero =>
    unfold intBasis
    split_ifs <;> simp
  | succ m ih =>
    conv_lhs => unfold intBasis
    split_ifs with hω
    · simp
    · simp [ih]

private lemma hasDerivAt_evalExpPoly_intBasis (m : ℕ) (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evalExpPoly s (intBasis m ω))
      (evalExpPoly t (expBasis m ω)) t := by
  classical
  induction m with
  | zero =>
    unfold intBasis
    split_ifs with hω
    · subst hω
      have h := hasDerivAt_evalExpPoly (AddMonoidAlgebra.single (0 + 1, (0 : ℝ)) ((1 : ℂ)⁻¹)) t
      convert h using 1
      · simp
      · rw [derivExpPoly_single_succ]; simp
    · have h := hasDerivAt_evalExpPoly
        (AddMonoidAlgebra.single (0, ω) ((Complex.I * (ω : ℂ))⁻¹) -
          AddMonoidAlgebra.single (0, (0 : ℝ)) ((Complex.I * (ω : ℂ))⁻¹)) t
      convert h using 1
      have hωC : Complex.I * (ω : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
      simp only [map_sub, derivExpPoly_single_zero, evalExpPoly_single, evalExpPoly_expBasis,
        pow_zero, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      rw [inv_mul_cancel₀ hωC]; ring
  | succ m ih =>
    have hfun : (fun s : ℝ ↦ evalExpPoly s (intBasis (m + 1) ω)) =
        if ω = 0 then
          fun s : ℝ ↦ evalExpPoly s (AddMonoidAlgebra.single (m + 2, (0 : ℝ)) (((m + 2 : ℂ))⁻¹))
        else
          fun s : ℝ ↦
            evalExpPoly s (AddMonoidAlgebra.single (m + 1, ω) ((Complex.I * (ω : ℂ))⁻¹)) -
              ((m + 1 : ℂ) * (Complex.I * (ω : ℂ))⁻¹) * evalExpPoly s (intBasis m ω) := by
      split_ifs with hω
      · ext s
        conv_lhs => unfold intBasis
        rw [ite_eq_left hω]
        have hcast : ((m + 1 : ℕ) + 1 : ℂ) = (m + 2 : ℂ) := by push_cast; ring
        rw [hcast]
      · ext s
        conv_lhs => unfold intBasis
        rw [ite_eq_right hω]
        simp only [map_sub, map_smul, smul_eq_mul]
    rw [hfun]
    split_ifs with hω
    · subst hω
      have h := hasDerivAt_evalExpPoly
        (AddMonoidAlgebra.single (m + 2, (0 : ℝ)) (((m + 2 : ℂ))⁻¹)) t
      convert h using 1
      have hne : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      simp only [derivExpPoly_single_succ, map_add, evalExpPoly_single, evalExpPoly_expBasis,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hcast : ((m + 1 : ℕ) : ℂ) + 1 = (m + 2 : ℂ) := by push_cast; ring
      rw [hcast, inv_mul_cancel₀ hne]; ring
    · have h1 := hasDerivAt_evalExpPoly
        (AddMonoidAlgebra.single (m + 1, ω) ((Complex.I * (ω : ℂ))⁻¹)) t
      have h2 := ih.const_mul ((m + 1 : ℂ) * (Complex.I * (ω : ℂ))⁻¹)
      have hsub := h1.fun_sub h2
      convert hsub using 1
      have hωR : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      have hωC : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hωR
      simp only [derivExpPoly_single_succ, map_add, evalExpPoly_single, evalExpPoly_expBasis]
      field_simp [hωC, hωR]
      ring

/-- Exact linear integration operator on `ExpPoly` representing $f \mapsto \int_0^t f(s)\,ds$. -/
noncomputable def intExpPoly : ExpPoly →ₗ[ℂ] ExpPoly :=
  liftExpPolyLin fun p ↦ intBasis p.1 p.2

@[simp]
theorem evalExpPoly_intExpPoly_zero (f : ExpPoly) :
    evalExpPoly 0 (intExpPoly f) = 0 := by
  induction f using expPoly_induction_linear with
  | h0 => simp
  | hadd f g hf hg => simp [map_add, hf, hg]
  | hsingle m ω c =>
    rw [intExpPoly, liftExpPolyLin_single, map_smul, evalExpPoly_intBasis_zero, smul_zero]

/-- The time derivative of `evalExpPoly t (intExpPoly f)` equals `evalExpPoly t f`. -/
theorem hasDerivAt_evalExpPoly_intExpPoly (f : ExpPoly) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evalExpPoly s (intExpPoly f)) (evalExpPoly t f) t := by
  induction f using expPoly_induction_linear with
  | h0 => simpa using hasDerivAt_const t (0 : ℂ)
  | hadd f g hf hg => simpa only [map_add] using hf.fun_add hg
  | hsingle m ω c =>
    have h1 := (hasDerivAt_evalExpPoly_intBasis m ω t).const_mul c
    convert h1 using 1
    · ext s
      rw [intExpPoly, liftExpPolyLin_single, map_smul, smul_eq_mul]
    · simp

/-- Fundamental theorem of calculus for `intExpPoly`: `evalExpPoly t (intExpPoly f)` equals
the interval integral $\int_0^t \mathrm{evalExpPoly}\, s\, f\, ds$. -/
theorem evalExpPoly_intExpPoly_eq_integral (f : ExpPoly) (t : ℝ) :
    evalExpPoly t (intExpPoly f) = ∫ s in (0 : ℝ)..t, evalExpPoly s f := by
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ evalExpPoly s (intExpPoly f))
      (f' := fun s : ℝ ↦ evalExpPoly s f)
      (a := (0 : ℝ)) (b := t)
      (fun s _ ↦ hasDerivAt_evalExpPoly_intExpPoly f s)
      ((continuous_evalExpPoly f).intervalIntegrable 0 t)
  rw [evalExpPoly_intExpPoly_zero, sub_zero] at hftc
  exact hftc.symm

/-! ### 5. Sharp complex exponential Taylor remainder for real phases -/

/-- Degree-`N` Maclaurin polynomial $\sum_{p=0}^N \frac{(i x)^p}{p!}$ of $e^{i x}$. -/
noncomputable def expITaylor (N : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ Finset.range (N + 1), (Complex.I * (x : ℂ)) ^ p / (p.factorial : ℂ)

theorem expITaylor_def (N : ℕ) (x : ℝ) :
    expITaylor N x =
      ∑ p ∈ Finset.range (N + 1), (Complex.I * (x : ℂ)) ^ p / (p.factorial : ℂ) := by rfl

@[simp]
theorem expITaylor_zero_arg (N : ℕ) : expITaylor N 0 = 1 := by
  rw [expITaylor_def, Finset.sum_range_succ']
  simp

private lemma hasDerivAt_expITaylor_succ (N : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ expITaylor (N + 1) u) (Complex.I * expITaylor N x) x := by
  have hfun : (fun u : ℝ ↦ expITaylor (N + 1) u) =
      fun u : ℝ ↦
        (1 : ℂ) + ∑ p ∈ Finset.range (N + 1),
          (Complex.I * (u : ℂ)) ^ (p + 1) / ((p + 1).factorial : ℂ) := by
    ext u; rw [expITaylor_def, Finset.sum_range_succ']; simp [add_comm]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ p ∈ Finset.range (N + 1),
            (Complex.I * (u : ℂ)) ^ (p + 1) / ((p + 1).factorial : ℂ))
        (∑ p ∈ Finset.range (N + 1),
          Complex.I * ((Complex.I * (x : ℂ)) ^ p / (p.factorial : ℂ))) x := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I x := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
    have hpow := (hlin.fun_pow (p + 1)).div_const (((p + 1).factorial : ℂ))
    convert hpow using 1
    have hfac : ((p + 1).factorial : ℂ) = ((p + 1 : ℕ) : ℂ) * (p.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ p
    have hne : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    rw [hfac, Nat.add_sub_cancel]
    field_simp [hne]
  convert (hasDerivAt_const x (1 : ℂ)).fun_add hsum using 1
  rw [zero_add, expITaylor_def, Finset.mul_sum]

private lemma integral_abs_pow_le (k : ℕ) (x : ℝ) :
    |∫ u in (0 : ℝ)..x, |u| ^ k| = |x| ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  rcases le_total 0 x with hx | hx
  · have hcongr : ∫ u in (0 : ℝ)..x, |u| ^ k = ∫ u in (0 : ℝ)..x, u ^ k := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hx] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
  · have hcongr : ∫ u in (0 : ℝ)..x, |u| ^ k = ∫ u in (0 : ℝ)..x, (-u) ^ k := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_ge hx] at hu
      rw [abs_of_nonpos hu.2]
    rw [hcongr, intervalIntegral.integral_symm, abs_neg]
    have hcomp : ∫ u in x..(0 : ℝ), (-u) ^ k = ∫ v in (0 : ℝ)..(-x), v ^ k := by
      simpa using (intervalIntegral.integral_comp_neg (fun v : ℝ ↦ v ^ k) (a := x) (b := 0))
    have hneg : 0 ≤ -x := by linarith
    rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, abs_of_nonpos hx,
      abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]

/-- Sharp complex exponential Taylor remainder bound for real phases: for every `N : ℕ` and
`x : ℝ`, $\|e^{i x} - \sum_{p=0}^N (i x)^p / p!\| \le |x|^{N+1} / (N+1)!$. -/
theorem norm_exp_I_sub_expITaylor_le (N : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - expITaylor N x‖ ≤
      |x| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
  induction N generalizing x with
  | zero =>
    have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - 1)
        (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := fun u ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I u := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      have h1 := (hlin.cexp).fun_sub (hasDerivAt_const u (1 : ℂ))
      convert h1 using 1
      ring
    have hcont : Continuous (fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - 1)
        (f' := fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ)))
        (a := (0 : ℝ)) (b := x) (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 x)
    have hrem : Complex.exp (Complex.I * (x : ℂ)) - expITaylor 0 x =
        ∫ u in (0 : ℝ)..x, Complex.I * Complex.exp (Complex.I * (u : ℂ)) := by
      have h0 : expITaylor 0 x = 1 := by simp [expITaylor_def]
      rw [h0, hftc]; simp
    rw [hrem]
    have hbound :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x) (C := (1 : ℝ))
        (f := fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) fun u _ ↦ by
          have hnorm : ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I u
          simp [hnorm]
    simpa [sub_zero] using hbound
  | succ N ih =>
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - expITaylor (N + 1) s)
          (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - expITaylor N u)) u := fun u ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I u := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
      have h1 := (hlin.cexp).fun_sub (hasDerivAt_expITaylor_succ N u)
      convert h1 using 1; ring
    have hcont : Continuous
        (fun u : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - expITaylor N u)) := by
      refine continuous_const.mul ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).sub ?_)
      have hfun : expITaylor N =
          fun u : ℝ ↦ ∑ p ∈ Finset.range (N + 1), (Complex.I * (u : ℂ)) ^ p / (p.factorial : ℂ) :=
        funext fun u ↦ expITaylor_def N u
      rw [hfun]
      fun_prop
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)) - expITaylor (N + 1) s)
        (f' := fun u : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - expITaylor N u))
        (a := (0 : ℝ)) (b := x) (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 x)
    have hrem : Complex.exp (Complex.I * (x : ℂ)) - expITaylor (N + 1) x =
        ∫ u in (0 : ℝ)..x, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - expITaylor N u) := by
      rw [hftc, Complex.ofReal_zero, mul_zero, Complex.exp_zero, expITaylor_zero_arg,
        sub_self, sub_zero]
    rw [hrem]
    have hcontB : Continuous (fun u : ℝ ↦ |u| ^ (N + 1) / ((N + 1).factorial : ℝ)) :=
      (continuous_abs.pow (N + 1)).div_const _
    have hbound :=
      intervalIntegral.norm_integral_le_abs_of_norm_le
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := x)
        (f := fun u : ℝ ↦ Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - expITaylor N u))
        (g := fun u : ℝ ↦ |u| ^ (N + 1) / ((N + 1).factorial : ℝ))
        (Filter.Eventually.of_forall fun u ↦ by simpa using ih u)
        (hcontB.intervalIntegrable 0 x)
    have hint : |∫ u in (0 : ℝ)..x, |u| ^ (N + 1) / ((N + 1).factorial : ℝ)| =
        |x| ^ (N + 2) / ((N + 2).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((N + 1).factorial : ℝ)),
        integral_abs_pow_le (N + 1) x, div_div]
      congr 1
      have hfac : ((N + 2).factorial : ℝ) = ((N + 2 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (N + 1)
      rw [hfac]
    exact hbound.trans_eq hint

end Papers.arxiv_2511_07838
