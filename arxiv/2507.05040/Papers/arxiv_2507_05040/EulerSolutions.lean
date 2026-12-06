module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Rodríguez, Piergiulio Tempesta,
   "A new discretization of the Euler equation via the finite operator theory", arXiv:2507.05040
   (v1), https://arxiv.org/abs/2507.05040. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05040.DiscreteEuler
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Solutions of the Continuous and Discrete Euler Equations (Section 4.3)

This module formalizes Section 4.3 of Rodríguez and Tempesta (`arXiv:2507.05040v1`):

1. Continuous exact solution regimes of `x^2 u'' + a x u' + b u = 0` on `(0, ∞)` across all
   three root regimes of the indicial equation `\Lambda_r = r(r - 1) + a r + b = 0`:
   - distinct real roots `r₁ ≠ r₂`: linearly independent power solutions `x ^ r₁`, `x ^ r₂`;
   - repeated real root `r = (1 - a) / 2` (`(a - 1)^2 = 4 b`): linearly independent solutions
     `x ^ r` and `x ^ r * log x`;
   - complex conjugate roots `(a - 1)^2 < 4 b`: linearly independent trigonometric-logarithmic
     solutions `x ^ α * cos (β * log x)` and `x ^ α * sin (β * log x)`.
2. Discrete exact solutions `\label{solDE}`: `discreteEulerBasisSol r n = Nat.descFactorial n r`
   (matching `p_r(n) = n! / (n - r)!` for `n ≥ r` and `0` for `n < r`), verified directly via
   eqs. (38)–(40), together with step-`h` scaling, linear independence for distinct natural roots
   `r₁ ≠ r₂`, and complete Newton-Gregory classification of all solutions to `IsDiscreteEulerSol`.

## Main declarations

- `continuousEulerSol_rpow`, `continuousEulerSol_rpow_linearIndependent`:
  real distinct-root regime on `Set.Ioi 0`.
- `continuousEulerSol_rpow_mul_log`, `continuousEulerSol_repeated_linearIndependent`:
  repeated real-root logarithmic regime on `Set.Ioi 0`.
- `continuousEulerSol_complex_roots`, `continuousEulerSol_complex_linearIndependent`:
  complex conjugate-root regime on `Set.Ioi 0`.
- `discreteEulerBasisSol`, `discreteEulerBasisSol_eq_factorial_div`,
  `discreteEulerBasisSol_isDiscreteEulerSol`: eq. `\label{solDE}` and direct proof (38)–(40).
- `discreteEulerBasisSol_linearIndependent`,
  `isDiscreteEulerSol_iff_indicial_mul_zetaCoeff_eq_zero`: complete Newton-Gregory
  characterization and solution classification for the discrete Euler equation.

## Source correspondence

- Section 4.3, eqs. `\label{solDE}` and (38)–(40) in
  `OCNMP_RT_finale_submitted_21_jan_2024.tex` (`arXiv:2507.05040v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05040

open Polynomial Polynomial.Rota Topology

section ContinuousExactSolutions

private lemma deriv_rpow_const_on_Ioi (r : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ), deriv (fun t : ℝ ↦ t ^ r) x = r * x ^ (r - 1) := by
  intro x hx
  exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv

private lemma deriv2_rpow_const_on_Ioi (r : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun t : ℝ ↦ t ^ r)) x = r * (r - 1) * x ^ (r - 2) := by
  intro x hx
  have hev : deriv (fun t : ℝ ↦ t ^ r) =ᶠ[𝓝 x] fun t : ℝ ↦ r * t ^ (r - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_rpow_const_on_Ioi r y hy
  have hd : HasDerivAt (fun t : ℝ ↦ r * t ^ (r - 1)) (r * ((r - 1) * x ^ (r - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul r
  rw [hev.deriv_eq, hd.deriv]
  have hsub : r - 1 - 1 = r - 2 := by ring
  rw [hsub]
  ring

/-- Every real root `r` of the indicial equation yields an exact power solution `x ^ r` of the
continuous Euler equation (`\label{hom}`) on `Set.Ioi 0`. -/
theorem continuousEulerSol_rpow {a b r : ℝ} (hr : indicial a b r = 0) :
    IsContinuousEulerSol a b (fun x : ℝ ↦ x ^ r) (Set.Ioi 0) := by
  rw [isContinuousEulerSol_def]
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  rw [deriv2_rpow_const_on_Ioi r x hx, deriv_rpow_const_on_Ioi r x hx]
  have hp2 : x ^ 2 * x ^ (r - 2) = x ^ r := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
    norm_num
  have hp1 : x * x ^ (r - 1) = x ^ r := by
    conv_lhs => left; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hxpos]
    norm_num
  calc
    x ^ 2 * (r * (r - 1) * x ^ (r - 2)) + a * x * (r * x ^ (r - 1)) + b * x ^ r
        = r * (r - 1) * (x ^ 2 * x ^ (r - 2)) + a * r * (x * x ^ (r - 1)) + b * x ^ r := by ring
    _ = (r * (r - 1) + a * r + b) * x ^ r := by rw [hp2, hp1]; ring
    _ = indicial a b r * x ^ r := by rw [indicial_def]
    _ = 0 := by rw [hr, zero_mul]

/-- Linear independence of `x ^ r₁` and `x ^ r₂` on `Set.Ioi (0 : ℝ)` whenever `r₁ ≠ r₂`. -/
theorem continuousEulerSol_rpow_linearIndependent {r₁ r₂ : ℝ} (hne : r₁ ≠ r₂) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ) ^ (if i = 0 then r₁ else r₂)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrFun hc ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩
  have h2 := congrFun hc ⟨2, Set.mem_Ioi.mpr (by norm_num)⟩
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, Real.one_rpow, mul_one] at h1 h2
  have hpow_ne : (2 : ℝ) ^ r₁ ≠ (2 : ℝ) ^ r₂ := by
    intro heq
    exact hne ((Real.rpow_right_inj
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp heq)
  have hc0 : c 0 = 0 := by
    have hmul : c 0 * ((2 : ℝ) ^ r₁ - (2 : ℝ) ^ r₂) = 0 := by
      have hc1 : c 1 = -c 0 := eq_neg_of_add_eq_zero_right h1
      rw [hc1] at h2
      calc
        c 0 * ((2 : ℝ) ^ r₁ - (2 : ℝ) ^ r₂) = c 0 * (2 : ℝ) ^ r₁ + -c 0 * (2 : ℝ) ^ r₂ := by ring
        _ = 0 := h2
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpow_ne)
  have hc1 : c 1 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

private lemma deriv_rpow_mul_log_on_Ioi (r : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ t ^ r * Real.log t) x = (r * Real.log x + 1) * x ^ (r - 1) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hpow := Real.hasDerivAt_rpow_const (p := r) (Or.inl hxpos.ne')
  have hlog := Real.hasDerivAt_log hxpos.ne'
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ r * Real.log t)
      (r * x ^ (r - 1) * Real.log x + x ^ r * x⁻¹) x :=
    hpow.mul hlog
  rw [hmul.deriv]
  have hxmul : x ^ r * x⁻¹ = x ^ (r - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  calc
    r * x ^ (r - 1) * Real.log x + x ^ r * x⁻¹
        = r * Real.log x * x ^ (r - 1) + x ^ (r - 1) := by rw [hxmul]; ring
    _ = (r * Real.log x + 1) * x ^ (r - 1) := by ring

private lemma deriv2_rpow_mul_log_on_Ioi (r : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun t : ℝ ↦ t ^ r * Real.log t)) x =
        (r * (r - 1) * Real.log x + (2 * r - 1)) * x ^ (r - 2) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hev : deriv (fun t : ℝ ↦ t ^ r * Real.log t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (r * Real.log t + 1) * t ^ (r - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_rpow_mul_log_on_Ioi r y hy
  have hd1 : HasDerivAt (fun t : ℝ ↦ r * Real.log t + 1) (r * x⁻¹) x :=
    ((Real.hasDerivAt_log hxpos.ne').const_mul r).add_const 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (r - 1)) ((r - 1) * x ^ (r - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
  have hmul : HasDerivAt (fun t : ℝ ↦ (r * Real.log t + 1) * t ^ (r - 1))
      (r * x⁻¹ * x ^ (r - 1) + (r * Real.log x + 1) * ((r - 1) * x ^ (r - 1 - 1))) x :=
    hd1.mul hd2
  rw [hev.deriv_eq, hmul.deriv]
  have hsub : r - 1 - 1 = r - 2 := by ring
  have hinv : x⁻¹ * x ^ (r - 1) = x ^ (r - 2) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  rw [hsub]
  calc
    r * x⁻¹ * x ^ (r - 1) + (r * Real.log x + 1) * ((r - 1) * x ^ (r - 2))
        = r * (x⁻¹ * x ^ (r - 1)) + (r * Real.log x + 1) * (r - 1) * x ^ (r - 2) := by ring
    _ = r * x ^ (r - 2) + (r * Real.log x + 1) * (r - 1) * x ^ (r - 2) := by rw [hinv]
    _ = (r * (r - 1) * Real.log x + (2 * r - 1)) * x ^ (r - 2) := by ring

/-- Repeated real-root regime (`(a - 1)^2 = 4 b`, double root `r = (1 - a) / 2`): both
`x ^ r` and `x ^ r * log x` solve the continuous Euler ODE on `Set.Ioi 0`. -/
theorem continuousEulerSol_rpow_mul_log {a b : ℝ} (hdisc : (a - 1) ^ 2 = 4 * b) :
    let r : ℝ := (1 - a) / 2
    IsContinuousEulerSol a b (fun x : ℝ ↦ x ^ r) (Set.Ioi 0) ∧
      IsContinuousEulerSol a b (fun x : ℝ ↦ x ^ r * Real.log x) (Set.Ioi 0) := by
  intro r
  have hr : indicial a b r = 0 := by
    rw [indicial_def]
    dsimp only [r]
    linarith [hdisc]
  have hlin : 2 * r + a - 1 = 0 := by
    dsimp only [r]
    ring
  refine ⟨continuousEulerSol_rpow hr, (isContinuousEulerSol_def _ _ _ _).mpr fun x hx ↦ ?_⟩
  have hxpos : (0 : ℝ) < x := hx
  rw [deriv2_rpow_mul_log_on_Ioi r x hx, deriv_rpow_mul_log_on_Ioi r x hx]
  have hp2 : x ^ 2 * x ^ (r - 2) = x ^ r := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
    norm_num
  have hp1 : x * x ^ (r - 1) = x ^ r := by
    conv_lhs => left; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hxpos]
    norm_num
  calc
    x ^ 2 * ((r * (r - 1) * Real.log x + (2 * r - 1)) * x ^ (r - 2)) +
        a * x * ((r * Real.log x + 1) * x ^ (r - 1)) + b * (x ^ r * Real.log x)
        = (r * (r - 1) * Real.log x + (2 * r - 1)) * (x ^ 2 * x ^ (r - 2)) +
            a * (r * Real.log x + 1) * (x * x ^ (r - 1)) + b * Real.log x * x ^ r := by ring
    _ = ((r * (r - 1) + a * r + b) * Real.log x + (2 * r + a - 1)) * x ^ r := by
          rw [hp2, hp1]
          ring
    _ = (indicial a b r * Real.log x + (2 * r + a - 1)) * x ^ r := by rw [indicial_def]
    _ = 0 := by rw [hr, hlin]; ring

/-- Linear independence of `x ^ r` and `x ^ r * log x` on `Set.Ioi (0 : ℝ)`. -/
theorem continuousEulerSol_repeated_linearIndependent (r : ℝ) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      fun x : Set.Ioi (0 : ℝ) ↦ if i = 0 then (x : ℝ) ^ r else (x : ℝ) ^ r * Real.log (x : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrFun hc ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩
  have he := congrFun hc ⟨Real.exp 1, Set.mem_Ioi.mpr (Real.exp_pos 1)⟩
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, Real.one_rpow, Real.log_one, mul_zero,
    add_zero, mul_one, Real.log_exp] at h1 he
  have hc0 : c 0 = 0 := h1
  have hexp : (Real.exp 1) ^ r ≠ 0 := (Real.rpow_pos_of_pos (Real.exp_pos 1) r).ne'
  rw [hc0, zero_mul, zero_add, mul_eq_zero] at he
  have hc1 : c 1 = 0 := he.resolve_right hexp
  intro i
  fin_cases i <;> assumption

private lemma deriv_rpow_cos_on_Ioi (α β : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ t ^ α * Real.cos (β * Real.log t)) x =
        (α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) * x ^ (α - 1) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl hxpos.ne')
  have hlog : HasDerivAt (fun t : ℝ ↦ β * Real.log t) (β * x⁻¹) x :=
    (Real.hasDerivAt_log hxpos.ne').const_mul β
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (β * Real.log t))
      (-Real.sin (β * Real.log x) * (β * x⁻¹)) x :=
    hlog.cos
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ α * Real.cos (β * Real.log t))
      (α * x ^ (α - 1) * Real.cos (β * Real.log x) +
        x ^ α * (-Real.sin (β * Real.log x) * (β * x⁻¹))) x :=
    hpow.mul hcos
  rw [hmul.deriv]
  have hxmul : x ^ α * x⁻¹ = x ^ (α - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  calc
    α * x ^ (α - 1) * Real.cos (β * Real.log x) +
        x ^ α * (-Real.sin (β * Real.log x) * (β * x⁻¹))
        = α * Real.cos (β * Real.log x) * x ^ (α - 1) -
            β * Real.sin (β * Real.log x) * (x ^ α * x⁻¹) := by ring
    _ = (α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) * x ^ (α - 1) := by
          rw [hxmul]
          ring

private lemma deriv_rpow_sin_on_Ioi (α β : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (fun t : ℝ ↦ t ^ α * Real.sin (β * Real.log t)) x =
        (α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) * x ^ (α - 1) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl hxpos.ne')
  have hlog : HasDerivAt (fun t : ℝ ↦ β * Real.log t) (β * x⁻¹) x :=
    (Real.hasDerivAt_log hxpos.ne').const_mul β
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (β * Real.log t))
      (Real.cos (β * Real.log x) * (β * x⁻¹)) x :=
    hlog.sin
  have hmul : HasDerivAt (fun t : ℝ ↦ t ^ α * Real.sin (β * Real.log t))
      (α * x ^ (α - 1) * Real.sin (β * Real.log x) +
        x ^ α * (Real.cos (β * Real.log x) * (β * x⁻¹))) x :=
    hpow.mul hsin
  rw [hmul.deriv]
  have hxmul : x ^ α * x⁻¹ = x ^ (α - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  calc
    α * x ^ (α - 1) * Real.sin (β * Real.log x) +
        x ^ α * (Real.cos (β * Real.log x) * (β * x⁻¹))
        = α * Real.sin (β * Real.log x) * x ^ (α - 1) +
            β * Real.cos (β * Real.log x) * (x ^ α * x⁻¹) := by ring
    _ = (α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) * x ^ (α - 1) := by
          rw [hxmul]
          ring

private lemma deriv2_rpow_cos_on_Ioi (α β : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun t : ℝ ↦ t ^ α * Real.cos (β * Real.log t))) x =
        ((α * (α - 1) - β ^ 2) * Real.cos (β * Real.log x) -
          (2 * α - 1) * β * Real.sin (β * Real.log x)) * x ^ (α - 2) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hev : deriv (fun t : ℝ ↦ t ^ α * Real.cos (β * Real.log t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (α * Real.cos (β * Real.log t) - β * Real.sin (β * Real.log t)) *
        t ^ (α - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_rpow_cos_on_Ioi α β y hy
  have hlog : HasDerivAt (fun t : ℝ ↦ β * Real.log t) (β * x⁻¹) x :=
    (Real.hasDerivAt_log hxpos.ne').const_mul β
  have hcos := hlog.cos.const_mul α
  have hsin := hlog.sin.const_mul β
  have hpow := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hxpos.ne')
  have hmul : HasDerivAt
      (fun t : ℝ ↦ (α * Real.cos (β * Real.log t) - β * Real.sin (β * Real.log t)) *
        t ^ (α - 1))
      ((α * (-Real.sin (β * Real.log x) * (β * x⁻¹)) -
          β * (Real.cos (β * Real.log x) * (β * x⁻¹))) * x ^ (α - 1) +
        (α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) *
          ((α - 1) * x ^ (α - 1 - 1))) x :=
    (hcos.sub hsin).mul hpow
  rw [hev.deriv_eq, hmul.deriv]
  have hsub : α - 1 - 1 = α - 2 := by ring
  have hinv : x⁻¹ * x ^ (α - 1) = x ^ (α - 2) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  rw [hsub]
  calc
    (α * (-Real.sin (β * Real.log x) * (β * x⁻¹)) -
          β * (Real.cos (β * Real.log x) * (β * x⁻¹))) * x ^ (α - 1) +
        (α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) *
          ((α - 1) * x ^ (α - 2))
        = (-α * β * Real.sin (β * Real.log x) - β ^ 2 * Real.cos (β * Real.log x)) *
            (x⁻¹ * x ^ (α - 1)) +
          (α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) *
            (α - 1) * x ^ (α - 2) := by ring
    _ = ((α * (α - 1) - β ^ 2) * Real.cos (β * Real.log x) -
            (2 * α - 1) * β * Real.sin (β * Real.log x)) * x ^ (α - 2) := by
          rw [hinv]
          ring

private lemma deriv2_rpow_sin_on_Ioi (α β : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun t : ℝ ↦ t ^ α * Real.sin (β * Real.log t))) x =
        ((α * (α - 1) - β ^ 2) * Real.sin (β * Real.log x) +
          (2 * α - 1) * β * Real.cos (β * Real.log x)) * x ^ (α - 2) := by
  intro x hx
  have hxpos : (0 : ℝ) < x := hx
  have hev : deriv (fun t : ℝ ↦ t ^ α * Real.sin (β * Real.log t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (α * Real.sin (β * Real.log t) + β * Real.cos (β * Real.log t)) *
        t ^ (α - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_rpow_sin_on_Ioi α β y hy
  have hlog : HasDerivAt (fun t : ℝ ↦ β * Real.log t) (β * x⁻¹) x :=
    (Real.hasDerivAt_log hxpos.ne').const_mul β
  have hsin := hlog.sin.const_mul α
  have hcos := hlog.cos.const_mul β
  have hpow := Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hxpos.ne')
  have hmul : HasDerivAt
      (fun t : ℝ ↦ (α * Real.sin (β * Real.log t) + β * Real.cos (β * Real.log t)) *
        t ^ (α - 1))
      ((α * (Real.cos (β * Real.log x) * (β * x⁻¹)) +
          β * (-Real.sin (β * Real.log x) * (β * x⁻¹))) * x ^ (α - 1) +
        (α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) *
          ((α - 1) * x ^ (α - 1 - 1))) x :=
    (hsin.add hcos).mul hpow
  rw [hev.deriv_eq, hmul.deriv]
  have hsub : α - 1 - 1 = α - 2 := by ring
  have hinv : x⁻¹ * x ^ (α - 1) = x ^ (α - 2) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
    ring_nf
  rw [hsub]
  calc
    (α * (Real.cos (β * Real.log x) * (β * x⁻¹)) +
          β * (-Real.sin (β * Real.log x) * (β * x⁻¹))) * x ^ (α - 1) +
        (α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) *
          ((α - 1) * x ^ (α - 2))
        = (α * β * Real.cos (β * Real.log x) - β ^ 2 * Real.sin (β * Real.log x)) *
            (x⁻¹ * x ^ (α - 1)) +
          (α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) *
            (α - 1) * x ^ (α - 2) := by ring
    _ = ((α * (α - 1) - β ^ 2) * Real.sin (β * Real.log x) +
            (2 * α - 1) * β * Real.cos (β * Real.log x)) * x ^ (α - 2) := by
          rw [hinv]
          ring

/-- Complex conjugate-root regime (`(a - 1)^2 < 4 b`, roots `α ± i β`): both
`x ^ α * cos (β * log x)` and `x ^ α * sin (β * log x)` solve the continuous Euler ODE on
`Set.Ioi 0`. -/
theorem continuousEulerSol_complex_roots {a b : ℝ} (hdisc : (a - 1) ^ 2 < 4 * b) :
    let α : ℝ := (1 - a) / 2
    let β : ℝ := Real.sqrt (4 * b - (a - 1) ^ 2) / 2
    IsContinuousEulerSol a b (fun x : ℝ ↦ x ^ α * Real.cos (β * Real.log x)) (Set.Ioi 0) ∧
      IsContinuousEulerSol a b (fun x : ℝ ↦ x ^ α * Real.sin (β * Real.log x)) (Set.Ioi 0) := by
  intro α β
  have hβsq : β ^ 2 = (4 * b - (a - 1) ^ 2) / 4 := by
    dsimp only [β]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    ring
  have hreal : α * (α - 1) - β ^ 2 + a * α + b = 0 := by
    dsimp only [α]
    rw [hβsq]
    ring
  have himag : 2 * α + a - 1 = 0 := by
    dsimp only [α]
    ring
  constructor
  · rw [isContinuousEulerSol_def]
    intro x hx
    have hxpos : (0 : ℝ) < x := hx
    rw [deriv2_rpow_cos_on_Ioi α β x hx, deriv_rpow_cos_on_Ioi α β x hx]
    have hp2 : x ^ 2 * x ^ (α - 2) = x ^ α := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
      norm_num
    have hp1 : x * x ^ (α - 1) = x ^ α := by
      conv_lhs => left; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      norm_num
    calc
      x ^ 2 * (((α * (α - 1) - β ^ 2) * Real.cos (β * Real.log x) -
            (2 * α - 1) * β * Real.sin (β * Real.log x)) * x ^ (α - 2)) +
          a * x * ((α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) *
            x ^ (α - 1)) +
          b * (x ^ α * Real.cos (β * Real.log x))
          = ((α * (α - 1) - β ^ 2 + a * α + b) * Real.cos (β * Real.log x) -
              (2 * α + a - 1) * β * Real.sin (β * Real.log x)) * x ^ α := by
            have h1 : x ^ 2 * (((α * (α - 1) - β ^ 2) * Real.cos (β * Real.log x) -
                (2 * α - 1) * β * Real.sin (β * Real.log x)) * x ^ (α - 2)) =
                ((α * (α - 1) - β ^ 2) * Real.cos (β * Real.log x) -
                (2 * α - 1) * β * Real.sin (β * Real.log x)) * (x ^ 2 * x ^ (α - 2)) := by ring
            have h2 : a * x * ((α * Real.cos (β * Real.log x) - β * Real.sin (β * Real.log x)) *
                x ^ (α - 1)) = a * (α * Real.cos (β * Real.log x) -
                β * Real.sin (β * Real.log x)) * (x * x ^ (α - 1)) := by ring
            rw [h1, h2, hp2, hp1]
            ring
      _ = 0 := by rw [hreal, himag]; ring
  · rw [isContinuousEulerSol_def]
    intro x hx
    have hxpos : (0 : ℝ) < x := hx
    rw [deriv2_rpow_sin_on_Ioi α β x hx, deriv_rpow_sin_on_Ioi α β x hx]
    have hp2 : x ^ 2 * x ^ (α - 2) = x ^ α := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hxpos]
      norm_num
    have hp1 : x * x ^ (α - 1) = x ^ α := by
      conv_lhs => left; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      norm_num
    calc
      x ^ 2 * (((α * (α - 1) - β ^ 2) * Real.sin (β * Real.log x) +
            (2 * α - 1) * β * Real.cos (β * Real.log x)) * x ^ (α - 2)) +
          a * x * ((α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) *
            x ^ (α - 1)) +
          b * (x ^ α * Real.sin (β * Real.log x))
          = ((α * (α - 1) - β ^ 2 + a * α + b) * Real.sin (β * Real.log x) +
              (2 * α + a - 1) * β * Real.cos (β * Real.log x)) * x ^ α := by
            have h1 : x ^ 2 * (((α * (α - 1) - β ^ 2) * Real.sin (β * Real.log x) +
                (2 * α - 1) * β * Real.cos (β * Real.log x)) * x ^ (α - 2)) =
                ((α * (α - 1) - β ^ 2) * Real.sin (β * Real.log x) +
                (2 * α - 1) * β * Real.cos (β * Real.log x)) * (x ^ 2 * x ^ (α - 2)) := by ring
            have h2 : a * x * ((α * Real.sin (β * Real.log x) + β * Real.cos (β * Real.log x)) *
                x ^ (α - 1)) = a * (α * Real.sin (β * Real.log x) +
                β * Real.cos (β * Real.log x)) * (x * x ^ (α - 1)) := by ring
            rw [h1, h2, hp2, hp1]
            ring
      _ = 0 := by rw [hreal, himag]; ring

/-- Linear independence of `x ^ α * cos (β * log x)` and `x ^ α * sin (β * log x)` on
`Set.Ioi (0 : ℝ)` whenever `β ≠ 0`. -/
theorem continuousEulerSol_complex_linearIndependent (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    LinearIndependent ℝ (fun i : Fin 2 ↦
      fun x : Set.Ioi (0 : ℝ) ↦
        if i = 0 then (x : ℝ) ^ α * Real.cos (β * Real.log (x : ℝ))
        else (x : ℝ) ^ α * Real.sin (β * Real.log (x : ℝ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 := congrFun hc ⟨1, Set.mem_Ioi.mpr (by norm_num)⟩
  let xπ : ℝ := Real.exp (Real.pi / (2 * β))
  have hxπ_pos : (0 : ℝ) < xπ := Real.exp_pos _
  have h2 := congrFun hc ⟨xπ, Set.mem_Ioi.mpr hxπ_pos⟩
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false, Real.one_rpow, Real.log_one, mul_zero,
    Real.cos_zero, Real.sin_zero, mul_one, add_zero] at h1 h2
  have hc0 : c 0 = 0 := h1
  have harg : β * Real.log xπ = Real.pi / 2 := by
    dsimp only [xπ]
    rw [Real.log_exp]
    field_simp
  rw [hc0, zero_mul, zero_add, harg, Real.sin_pi_div_two, mul_one, mul_eq_zero] at h2
  have hxpow : xπ ^ α ≠ 0 := (Real.rpow_pos_of_pos hxπ_pos α).ne'
  have hc1 : c 1 = 0 := h2.resolve_right hxpow
  intro i
  fin_cases i <;> assumption

end ContinuousExactSolutions

section DiscreteExactSolutions

/-- Discrete basis solution (eq. `\label{solDE}`): `p_r(n) = Nat.descFactorial n r`, matching
`n! / (n - r)!` for `n ≥ r` and `0` for `n < r`. -/
def discreteEulerBasisSol (r n : ℕ) : ℝ :=
  (Nat.descFactorial n r : ℝ)

theorem discreteEulerBasisSol_def (r n : ℕ) :
    discreteEulerBasisSol r n = (Nat.descFactorial n r : ℝ) := by
  rfl

/-- Agreement with `(x)_r` at `h = 1`, `x = n`. -/
theorem discreteEulerBasisSol_eq_fallingStepPoly (r n : ℕ) :
    discreteEulerBasisSol r n = (fallingStepPoly (1 : ℝ) r).eval (n : ℝ) := by
  rw [discreteEulerBasisSol_def, ← mul_one (n : ℝ), ← latticePoint_def 1 n,
    eval_latticePoint_fallingStepPoly]
  simp

/-- Factorial ratio formula (eq. `\label{solDE}`): for `r ≤ n`, `u_n = n! / (n - r)!`. -/
theorem discreteEulerBasisSol_eq_factorial_div {r n : ℕ} (hrn : r ≤ n) :
    discreteEulerBasisSol r n = (n.factorial : ℝ) / ((n - r).factorial : ℝ) := by
  rw [discreteEulerBasisSol_eq_fallingStepPoly, ← mul_one (n : ℝ), ← latticePoint_def 1 n,
    eval_latticePoint_fallingStepPoly_factorial 1 hrn]
  simp

/-- Newton-Gregory expansion coefficients of `discreteEulerBasisSol r` are the indicator at `r`.
-/
theorem zetaCoeff_discreteEulerBasisSol {h : ℝ} (hh : h ≠ 0) (r k : ℕ) :
    zetaCoeff h (fun n ↦ h ^ r * discreteEulerBasisSol r n) k = if k = r then 1 else 0 := by
  have heq : (fun n ↦ h ^ r * discreteEulerBasisSol r n) =
      fun n ↦ (fallingStepPoly h r).eval (latticePoint h n) := by
    ext n
    rw [discreteEulerBasisSol_def, eval_latticePoint_fallingStepPoly]
  rw [heq]
  exact zetaCoeff_eval_fallingStepPoly hh r k

/-- Exact algebraic reduction (eqs. (38)–(40)) for `discreteEulerBasisSol r`: when `n ≥ r + 2`,
substituting into `discreteEulerLHS` factors through `(n!/(n-r)!) * indicial a b r`. -/
theorem discreteEulerLHS_basisSol_eq_of_le {a b : ℝ} {r n : ℕ} (hn : r + 2 ≤ n) :
    discreteEulerLHS a b (discreteEulerBasisSol r) n =
      ((Nat.descFactorial n r : ℕ) : ℝ) * indicial a b r := by
  rw [discreteEulerLHS_def, discreteEulerBasisSol_eq_factorial_div (by omega : r ≤ n),
    discreteEulerBasisSol_eq_factorial_div (by omega : r ≤ n - 1),
    discreteEulerBasisSol_eq_factorial_div (by omega : r ≤ n - 2)]
  have hf_n : (n.factorial : ℝ) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    have hnat : n.factorial = n * (n - 1) * (n - 2).factorial := by
      rcases n with _ | _ | k
      · omega
      · omega
      · have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
        have hs2 : k + 1 + 1 - 2 = k := by omega
        rw [hs1, hs2, Nat.factorial_succ, Nat.factorial_succ]
        ring
    exact_mod_cast hnat
  have hf_n1 : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      rcases n with _ | _ | k
      · omega
      · omega
      · have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
        have hs2 : k + 1 + 1 - 2 = k := by omega
        rw [hs1, hs2, Nat.factorial_succ]
    exact_mod_cast hnat
  have hdesc : ((Nat.descFactorial n r : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((n - r).factorial : ℝ) := by
    have h1 := discreteEulerBasisSol_eq_factorial_div (r := r) (n := n) (by omega)
    simpa [discreteEulerBasisSol_def] using h1
  have hsub1 : n - 1 - r = (n - 2 - r) + 1 := by omega
  have hsub0 : n - r = (n - 2 - r) + 2 := by omega
  have hnr1 : ((n - 1 - r).factorial : ℝ) =
      ((n - 2 - r + 1 : ℕ) : ℝ) * ((n - 2 - r).factorial : ℝ) := by
    rw [hsub1, Nat.factorial_succ, Nat.cast_mul]
  have hnr0 : ((n - r).factorial : ℝ) =
      ((n - 2 - r + 2 : ℕ) : ℝ) * ((n - 2 - r + 1 : ℕ) : ℝ) * ((n - 2 - r).factorial : ℝ) := by
    rw [hsub0, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hner : ((n - 2 - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_nr1 : ((n - 2 - r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hne_nr2 : ((n - 2 - r + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [hdesc, hf_n, hf_n1, hnr0, hnr1, indicial_def]
  have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hnr1c : ((n - 2 - r + 1 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  have hnr2c : ((n - 2 - r + 2 : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ n - 2), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    ring
  rw [hn1c, hnr1c, hnr2c]
  have hnr1_ne : (n : ℝ) - (r : ℝ) - 1 ≠ 0 := by
    rw [← hnr1c]
    exact hne_nr1
  have hnr2_ne : (n : ℝ) - (r : ℝ) ≠ 0 := by
    rw [← hnr2c]
    exact hne_nr2
  field_simp
  ring

/-- Direct proof of eq. `\label{solDE}`: if `r : ℕ` is a root of the indicial equation
`r(r - 1) + a r + b = 0`, then `u_n = (n)_r` is an exact solution of the discrete Euler equation
for all `n : ℕ`. -/
theorem discreteEulerBasisSol_isDiscreteEulerSol {a b : ℝ} {r : ℕ} (hr : indicial a b r = 0) :
    IsDiscreteEulerSol a b (discreteEulerBasisSol r) := by
  rw [isDiscreteEulerSol_def]
  intro n
  rcases lt_or_ge n r with hlt | hge
  · have h0 : discreteEulerBasisSol r n = 0 := by
      rw [discreteEulerBasisSol_def, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
      exact hlt
    have h1 : discreteEulerBasisSol r (n - 1) = 0 := by
      rw [discreteEulerBasisSol_def, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have h2 : discreteEulerBasisSol r (n - 2) = 0 := by
      rw [discreteEulerBasisSol_def, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [discreteEulerLHS_def, h0, h1, h2]
    ring
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · have h0 : discreteEulerBasisSol r r = (r.factorial : ℝ) := by
        simp [discreteEulerBasisSol_def, Nat.descFactorial_self]
      have h1 : (r : ℝ) * (a + 2 * (r : ℝ) - 2) * discreteEulerBasisSol r (r - 1) = 0 := by
        rcases r with _ | m
        · simp
        · have hz : discreteEulerBasisSol (m + 1) (m + 1 - 1) = 0 := by
            simp [discreteEulerBasisSol_def]
          rw [hz, mul_zero]
      have h2 : (r : ℝ) * ((r : ℝ) - 1) * discreteEulerBasisSol r (r - 2) = 0 := by
        rcases r with _ | _ | m
        · simp
        · simp
        · have hz : discreteEulerBasisSol (m + 2) (m + 2 - 2) = 0 := by
            simp [discreteEulerBasisSol_def]
          rw [hz, mul_zero]
      rw [discreteEulerLHS_def, h0, h1, h2, sub_zero, add_zero]
      rw [indicial_def] at hr
      calc
        ((r : ℝ) ^ 2 + (a - 1) * (r : ℝ) + b) * (r.factorial : ℝ)
            = ((r : ℝ) * ((r : ℝ) - 1) + a * (r : ℝ) + b) * (r.factorial : ℝ) := by ring
        _ = 0 := by rw [hr, zero_mul]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h_eq1 | hgt2
      · have hn1 : n = r + 1 := h_eq1.symm
        subst hn1
        have h0 : discreteEulerBasisSol r (r + 1) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
          rw [discreteEulerBasisSol_eq_factorial_div (by omega), Nat.add_sub_cancel_left,
            Nat.factorial_one, Nat.cast_one, div_one, Nat.factorial_succ, Nat.cast_mul]
        have h1 : discreteEulerBasisSol r (r + 1 - 1) = (r.factorial : ℝ) := by
          simp [discreteEulerBasisSol_def, Nat.descFactorial_self]
        have h2 : ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) *
            discreteEulerBasisSol r (r + 1 - 2) = 0 := by
          rcases r with _ | m
          · simp
          · have hz : discreteEulerBasisSol (m + 1) (m + 1 + 1 - 2) = 0 := by
              simp [discreteEulerBasisSol_def]
            rw [hz, mul_zero]
        rw [discreteEulerLHS_def, h0, h1, h2, add_zero]
        rw [indicial_def] at hr
        have hfac : ((((r + 1 : ℕ) : ℝ) ^ 2 + (a - 1) * ((r + 1 : ℕ) : ℝ) + b) *
              (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) -
            ((r + 1 : ℕ) : ℝ) * (a + 2 * ((r + 1 : ℕ) : ℝ) - 2) * (r.factorial : ℝ)) =
            ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) *
              ((r : ℝ) * ((r : ℝ) - 1) + a * (r : ℝ) + b) := by
          push_cast
          ring
        rw [hfac, hr, mul_zero]
      · rw [discreteEulerLHS_basisSol_eq_of_le (by omega), hr, mul_zero]

/-- Rescaled step-`h` exact solution `u_n = (n h)_r = h^r * (n)_r` of the discrete Euler equation.
-/
theorem stepScaled_discreteEulerBasisSol_isDiscreteEulerSol (h : ℝ) {a b : ℝ} {r : ℕ}
    (hr : indicial a b r = 0) :
    IsDiscreteEulerSol a b (fun n ↦ (fallingStepPoly h r).eval (latticePoint h n)) := by
  rw [isDiscreteEulerSol_def]
  intro n
  have heq : (fun m ↦ (fallingStepPoly h r).eval (latticePoint h m)) =
      fun m ↦ h ^ r * discreteEulerBasisSol r m := by
    ext m
    rw [discreteEulerBasisSol_def, eval_latticePoint_fallingStepPoly]
  rw [heq, discreteEulerLHS_def]
  have hsol := (isDiscreteEulerSol_def a b (discreteEulerBasisSol r)).mp
    (discreteEulerBasisSol_isDiscreteEulerSol hr) n
  rw [discreteEulerLHS_def] at hsol
  calc
    ((n : ℝ) ^ 2 + (a - 1) * (n : ℝ) + b) * (h ^ r * discreteEulerBasisSol r n) -
        (n : ℝ) * (a + 2 * (n : ℝ) - 2) * (h ^ r * discreteEulerBasisSol r (n - 1)) +
        (n : ℝ) * ((n : ℝ) - 1) * (h ^ r * discreteEulerBasisSol r (n - 2))
        = h ^ r * (((n : ℝ) ^ 2 + (a - 1) * (n : ℝ) + b) * discreteEulerBasisSol r n -
            (n : ℝ) * (a + 2 * (n : ℝ) - 2) * discreteEulerBasisSol r (n - 1) +
            (n : ℝ) * ((n : ℝ) - 1) * discreteEulerBasisSol r (n - 2)) := by ring
    _ = 0 := by rw [hsol, mul_zero]

/-- Linear independence of the discrete exact solutions `discreteEulerBasisSol r₁` and
`discreteEulerBasisSol r₂` whenever `r₁ ≠ r₂`. -/
theorem discreteEulerBasisSol_linearIndependent {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ discreteEulerBasisSol (if i = 0 then r₁ else r₂)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := congrFun hc r₁
    have h2 := congrFun hc r₂
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h1 h2
    have h12 : discreteEulerBasisSol r₂ r₁ = 0 := by
      simp [discreteEulerBasisSol_def, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    have h11 : discreteEulerBasisSol r₁ r₁ ≠ 0 := by
      simp [discreteEulerBasisSol_def]
    have h22 : discreteEulerBasisSol r₂ r₂ ≠ 0 := by
      simp [discreteEulerBasisSol_def]
    rw [h12, mul_zero, add_zero, mul_eq_zero] at h1
    have hc0 : c 0 = 0 := h1.resolve_right h11
    rw [hc0, zero_mul, zero_add, mul_eq_zero] at h2
    have hc1 : c 1 = 0 := h2.resolve_right h22
    intro i
    fin_cases i <;> assumption
  · have h1 := congrFun hc r₂
    have h2 := congrFun hc r₁
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h1 h2
    have h21 : discreteEulerBasisSol r₁ r₂ = 0 := by
      simp [discreteEulerBasisSol_def, Nat.descFactorial_eq_zero_iff_lt.mpr hgt]
    have h22 : discreteEulerBasisSol r₂ r₂ ≠ 0 := by
      simp [discreteEulerBasisSol_def]
    have h11 : discreteEulerBasisSol r₁ r₁ ≠ 0 := by
      simp [discreteEulerBasisSol_def]
    rw [h21, mul_zero, zero_add, mul_eq_zero] at h1
    have hc1 : c 1 = 0 := h1.resolve_right h22
    rw [hc1, zero_mul, add_zero, mul_eq_zero] at h2
    have hc0 : c 0 = 0 := h2.resolve_right h11
    intro i
    fin_cases i <;> assumption

/-- Complete Newton-Gregory classification of solutions to the discrete Euler equation:
`u : ℕ → ℝ` solves `IsDiscreteEulerSol a b u` if and only if `\Lambda_k \zeta_k = 0` for every
`k : ℕ`, where `\zeta = zetaCoeff 1 u`. -/
theorem isDiscreteEulerSol_iff_indicial_mul_zetaCoeff_eq_zero (a b : ℝ) (u : ℕ → ℝ) :
    IsDiscreteEulerSol a b u ↔ ∀ k : ℕ, indicial a b k * zetaCoeff 1 u k = 0 := by
  rw [isDiscreteEulerSol_iff_rotaEulerExpr (one_ne_zero : (1 : ℝ) ≠ 0)]
  simp_rw [rotaEulerExpr_eq_indicial_sum (one_ne_zero : (1 : ℝ) ≠ 0) a b u]
  constructor
  · intro hsum k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hk := hsum k
      rw [Finset.sum_range_succ] at hk
      have hlow : ∑ i ∈ Finset.range k,
          indicial a b i * zetaCoeff 1 u i * (fallingStepPoly 1 i).eval (latticePoint 1 k) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [ih i (Finset.mem_range.mp hi), zero_mul]
      rw [hlow, zero_add] at hk
      have hfac : (fallingStepPoly (1 : ℝ) k).eval (latticePoint 1 k) = (k.factorial : ℝ) := by
        rw [eval_latticePoint_fallingStepPoly, one_pow, one_mul, Nat.descFactorial_self]
      rw [hfac, mul_eq_zero] at hk
      exact hk.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · intro hcoeff n
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hcoeff k, zero_mul]

/-- Every solution `u` of the discrete Euler equation equals the finite Newton-Gregory
superposition of `discreteEulerBasisSol k` over the roots `k ≤ n` of `indicial a b`. -/
theorem isDiscreteEulerSol_expansion_over_roots {a b : ℝ} {u : ℕ → ℝ}
    (hu : IsDiscreteEulerSol a b u) (n : ℕ) :
    u n = ∑ k ∈ Finset.range (n + 1),
      (if indicial a b k = 0 then zetaCoeff 1 u k else 0) * discreteEulerBasisSol k n := by
  have hcls := (isDiscreteEulerSol_iff_indicial_mul_zetaCoeff_eq_zero a b u).mp hu
  have hinv := latticeFromZeta_zetaCoeff (one_ne_zero : (1 : ℝ) ≠ 0) u n
  rw [← hinv, latticeFromZeta_eq_eval_fallingStepPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlat : latticePoint (1 : ℝ) n = (n : ℝ) := by
    rw [latticePoint_def, mul_one]
  rw [hlat, ← discreteEulerBasisSol_eq_fallingStepPoly]
  by_cases h0 : indicial a b k = 0
  · simp [h0]
  · have hzk : zetaCoeff 1 u k = 0 := (mul_eq_zero.mp (hcls k)).resolve_left h0
    simp [h0, hzk]

end DiscreteExactSolutions

end Papers.arxiv_2507_05040

end
