module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Muhammad Aamir Ali, Yanrong An,
   "New Interval Calculus with Application to Interval Differential Equations", arXiv:2511.21696
   (v1), https://arxiv.org/abs/2511.21696. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Papers.arxiv_2511_21696.Functions

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational

/-!
# Derivative of Interval-Valued Functions and Comparison with `gH`-Differentiability

This module formalizes Section 4 of Liu, Ali, and An, *New Interval Calculus with Application to
Interval Differential Equations* (`arXiv:2511.21696v1`):

- Interval differentiability: `HasDerivWithinAt f f' (Set.Icc a b) x₀`,
  characterized both by the real slope `(y - x₀)⁻¹ • (f y - f x₀)` and by the interval quotient
  `(f y - f x₀) / RI.ofReal (y - x₀)`.
- Center-radius and multiplicative derivative theorem:
  `\ol f'(x) = \langle f_c'(x); f_w^*(x) \rangle`, where `f_w^*(x) = \exp((f_w'(x)) / f_w(x))`.
- Primitives, algebra of derivatives (`\label{prop4.5}`, Corollary), chain
  rule, and differentiability implies continuity.
- Comparison with the generalized Hukuhara (`gH`) derivative (`HasGHDerivWithinAt`): forward
  implication and endpoint-differentiability repair of Theorem `\label{diff-ghdiff}`, together with
  Examples `\label{ex4}`, and `\label{ex415}`.

## Main declarations

- `Papers.arxiv_2511_21696.HasMulDerivWithinAt`, `Papers.arxiv_2511_21696.IsPrimitiveOn`,
  `Papers.arxiv_2511_21696.HasGHDerivWithinAt`,
  `Papers.arxiv_2511_21696.hasGHDerivWithinAt_univ_iff`.
- `Papers.arxiv_2511_21696.hasDerivWithinAt_ri_iff_c_logw`,
  `Papers.arxiv_2511_21696.hasDerivWithinAt_ri_iff_c_mulDeriv`,
  `Papers.arxiv_2511_21696.hasDerivWithinAt_ri_iff_c_w`.
- `Papers.arxiv_2511_21696.prop4_5`, `Papers.arxiv_2511_21696.prop4_5_real_cor`,
  `Papers.arxiv_2511_21696.hasDerivWithinAt_ri_comp`,
  `Papers.arxiv_2511_21696.differentiableOn_ri_continuousOn_endpoints`.
- `Papers.arxiv_2511_21696.diff_ghdiff_forward`,
  `Papers.arxiv_2511_21696.differentiableOn_ri_iff_endpoints`,
  `Papers.arxiv_2511_21696.example_ex4_gh_vs_new`,
  `Papers.arxiv_2511_21696.example_e6_abs`,
  `Papers.arxiv_2511_21696.example_e5_rational`,
  `Papers.arxiv_2511_21696.example_ex415_no_switching`.

## Source correspondence

Corresponds to `New_interval_operator.tex` (L1305–1572):
- `\label{def1}`–`\label{mulder}` (L1314–1345): `hasDerivWithinAt_ri_iff_tendsto_div_ofReal`,
  `HasMulDerivWithinAt`, `hasDerivWithinAt_ri_iff_c_mulDeriv`, `hasDerivWithinAt_ri_iff_c_w`.
- `\label{primitive}` (L1352–1358): `IsPrimitiveOn`.
- `\label{prop4.5}`–`\label{thmdiff-cont}` (L1362–1453): `prop4_5`, `prop4_5_real_cor`,
  `hasDerivWithinAt_ri_comp`, `differentiableOn_ri_continuousOn_endpoints`.
- `\label{diff-ghdiff}`–`\label{ex415}` (L1461–1572): `HasGHDerivWithinAt`,
  `diff_ghdiff_forward`, `differentiableOn_ri_iff_endpoints`, `example_ex4_gh_vs_new`,
  `example_e6_abs`, `example_e5_rational`, `example_ex415_no_switching`.

## Formalization Notes

- Theorem `\label{diff-ghdiff}` (L1461): claims that every continuous `gH`-differentiable IVF is
  differentiable in the new sense; false at switching points such as `f(x) = [|x|, 1 - |x|]`.
  Formalized as the sound forward implication (`diff_ghdiff_forward`) and exact endpoint
  characterization (`differentiableOn_ri_iff_endpoints`); counterexample in
  `ErrataCounterexamples.lean`.
- Example `\label{ex4}` (L1474–1495): writes `[0, 1](1 - x^2 sin(1/x))`, mixing Moore scaling
  in `f'_{gH}` (which leaves `RI` for large `x`) with new scaling in `f'`. Verified in
  `example_ex4_gh_vs_new` both globally on `Set.univ` under new scaling and on `[-1/2, 1/2]`
  for Moore scaling without silent clamping (global Moore exit proved in
  `ErrataCounterexamples.lean`).
- Example `\label{e6}` (L1515): claims `f(x) = [-|x|, |x| + 1]` is not `gH`-differentiable at `0`
  because `f_l` and `f_r` are not differentiable at `0`; actually `HasGHDerivWithinAt f [-1, 1]
  univ 0` holds, proved in `example_e6_abs` (and recorded in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2511_21696

open Real Filter Set
open NumericalAnalysis (RealInterval)
open scoped Topology

noncomputable section

/-! ### Subsection 4.1: Interval Derivative, Multiplicative Derivative, and Rules -/

/-- Quotient by `RI.ofReal r` equals scalar multiplication by `r⁻¹`. -/
theorem div_ofReal_eq_inv_smul (a : RI) (r : ℝ) : a / RI.ofReal r = r⁻¹ • a := by
  apply RI.ext_cr
  · rw [RI.div_c, RI.ofReal_c, RI.smul_c, div_eq_inv_mul]
  · rw [← Real.log_injOn_pos.eq_iff (a / RI.ofReal r).w_pos (r⁻¹ • a).w_pos,
      RI.div_log_w, RI.ofReal_log_w, RI.smul_log_w, div_eq_inv_mul]

/-- Definition `\label{def1}`: `HasDerivWithinAt` on `RI` agrees with the limit of
`(f y - f x₀) / RI.ofReal (y - x₀)` as `y → x₀` within `s \ {x₀}`. -/
theorem hasDerivWithinAt_ri_iff_tendsto_div_ofReal {f : ℝ → RI} {f' : RI} {s : Set ℝ} {x₀ : ℝ} :
    HasDerivWithinAt f f' s x₀ ↔
      Tendsto (fun y ↦ (f y - f x₀) / RI.ofReal (y - x₀)) (𝓝[s \ {x₀}] x₀) (𝓝 f') := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine tendsto_congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [slope_def_module, div_ofReal_eq_inv_smul]

/-- Coordinatewise characterization of differentiability in `RI` via `c` and `log w`. -/
theorem hasDerivWithinAt_ri_iff_c_logw {f : ℝ → RI} {f' : RI} {s : Set ℝ} {x₀ : ℝ} :
    HasDerivWithinAt f f' s x₀ ↔
      HasDerivWithinAt (fun t ↦ (f t).c) f'.c s x₀ ∧
      HasDerivWithinAt (fun t ↦ Real.log (f t).w) (Real.log f'.w) s x₀ := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · exact RI.cCLM.hasFDerivAt.comp_hasDerivWithinAt x₀ hf
    · exact RI.logwCLM.hasFDerivAt.comp_hasDerivWithinAt x₀ hf
  · rintro ⟨hc, hlog⟩
    have hprod : HasDerivWithinAt (fun t ↦ ((f t).c, Real.log (f t).w))
        (f'.c, Real.log f'.w) s x₀ := hc.prodMk hlog
    have hcomp := RI.toProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x₀
      hprod
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      show ∀ t, RI.toProdCLE.symm ((f t).c, Real.log (f t).w) = f t from
        fun t ↦ RI.toProdCLE.symm_apply_apply (f t),
      show RI.toProdCLE.symm (f'.c, Real.log f'.w) = f' from
        RI.toProdCLE.symm_apply_apply f'] using hcomp

/-- Real embedding preserves derivatives: `HasDerivWithinAt (RI.ofReal ∘ g) (RI.ofReal g') s x₀`
if and only if `HasDerivWithinAt g g' s x₀`. -/
theorem hasDerivWithinAt_ofReal_iff {g : ℝ → ℝ} {g' : ℝ} {s : Set ℝ} {x₀ : ℝ} :
    HasDerivWithinAt (fun t ↦ RI.ofReal (g t)) (RI.ofReal g') s x₀ ↔
      HasDerivWithinAt g g' s x₀ := by
  rw [hasDerivWithinAt_ri_iff_c_logw]
  simp only [RI.ofReal_c, RI.ofReal_log_w, and_self]

/-- Multiplicative derivative: `g^*(x₀) = lim_{y → x₀} (g y / g x₀) ^ (y - x₀)⁻¹`
with strictly positive limit `gstar > 0`. -/
@[expose]
def HasMulDerivWithinAt (g : ℝ → ℝ) (gstar : ℝ) (s : Set ℝ) (x₀ : ℝ) : Prop :=
  0 < gstar ∧ Tendsto (fun y ↦ (g y / g x₀) ^ (y - x₀)⁻¹) (𝓝[s \ {x₀}] x₀) (𝓝 gstar)

theorem hasMulDerivWithinAt_iff {g : ℝ → ℝ} {gstar : ℝ} {s : Set ℝ} {x₀ : ℝ} :
    HasMulDerivWithinAt g gstar s x₀ ↔
      0 < gstar ∧ Tendsto (fun y ↦ (g y / g x₀) ^ (y - x₀)⁻¹) (𝓝[s \ {x₀}] x₀) (𝓝 gstar) :=
  Iff.rfl

/-- For strictly positive `g`, `HasMulDerivWithinAt g gstar s x₀` holds iff `0 < gstar` and
`log ∘ g` has derivative `log gstar` within `s` at `x₀`. -/
theorem hasMulDerivWithinAt_iff_hasDerivWithinAt_log {g : ℝ → ℝ} {gstar : ℝ} {s : Set ℝ}
    {x₀ : ℝ} (hg : ∀ t, 0 < g t) :
    HasMulDerivWithinAt g gstar s x₀ ↔
      0 < gstar ∧ HasDerivWithinAt (fun t ↦ Real.log (g t)) (Real.log gstar) s x₀ := by
  refine and_congr_right fun hpos ↦ ?_
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hEq : ∀ y : ℝ, (g y / g x₀) ^ (y - x₀)⁻¹ =
      Real.exp (slope (fun t ↦ Real.log (g t)) x₀ y) := fun y ↦ by
    rw [Real.rpow_def_of_pos (div_pos (hg y) (hg x₀)),
      Real.log_div (hg y).ne' (hg x₀).ne', slope_def_field, mul_comm, div_eq_inv_mul]
  simp_rw [hEq]
  constructor
  · intro hlim
    have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hlim
    simpa only [Function.comp_def, Real.log_exp] using hlog
  · intro hlog
    have hexp := (Real.continuous_exp.tendsto (Real.log gstar)).comp hlog
    simpa only [Function.comp_def, Real.exp_log hpos] using hexp

/-- Theorem `\label{thmdiff}` (multiplicative derivative form): `f` has derivative `f'` within `s`
at `x₀` iff `f_c` has classical derivative `f'.c` and `f_w` has multiplicative derivative `f'.w`. -/
theorem hasDerivWithinAt_ri_iff_c_mulDeriv {f : ℝ → RI} {f' : RI} {s : Set ℝ} {x₀ : ℝ} :
    HasDerivWithinAt f f' s x₀ ↔
      HasDerivWithinAt (fun t ↦ (f t).c) f'.c s x₀ ∧
      HasMulDerivWithinAt (fun t ↦ (f t).w) f'.w s x₀ := by
  rw [hasDerivWithinAt_ri_iff_c_logw,
    hasMulDerivWithinAt_iff_hasDerivWithinAt_log (fun t ↦ (f t).w_pos)]
  exact ⟨fun ⟨hc, hw⟩ ↦ ⟨hc, f'.w_pos, hw⟩, fun ⟨hc, _, hw⟩ ↦ ⟨hc, hw⟩⟩

/-- Theorem `\label{thmdiff}` (classical derivative form): `f` has derivative `f'` within `s` at
`x₀` iff `f_c` has derivative `f'.c` and `f_w` has derivative `(Real.log f'.w) * (f x₀).w`, i.e.
`f'.w = exp ((f_w'(x₀)) / f_w(x₀))`. -/
theorem hasDerivWithinAt_ri_iff_c_w {f : ℝ → RI} {f' : RI} {s : Set ℝ} {x₀ : ℝ} :
    HasDerivWithinAt f f' s x₀ ↔
      HasDerivWithinAt (fun t ↦ (f t).c) f'.c s x₀ ∧
      HasDerivWithinAt (fun t ↦ (f t).w) (Real.log f'.w * (f x₀).w) s x₀ := by
  rw [hasDerivWithinAt_ri_iff_c_logw]
  refine and_congr_right fun _ ↦ ⟨fun hlog ↦ ?_, fun hw ↦ ?_⟩
  · have hexp : HasDerivWithinAt (fun t ↦ Real.exp (Real.log (f t).w))
        (Real.log f'.w * (f x₀).w) s x₀ := by
      convert hlog.exp using 1
      rw [Real.exp_log (f x₀).w_pos, mul_comm]
    exact hexp.congr (fun t _ ↦ (Real.exp_log (f t).w_pos).symm)
      (Real.exp_log (f x₀).w_pos).symm
  · have hlog := hw.log (f x₀).w_ne_zero
    rwa [mul_div_cancel_right₀ _ (f x₀).w_ne_zero] at hlog

/-- Derivative formula `\label{thmdiff}` from classical derivatives of `f_c` and `f_w`. -/
theorem hasDerivWithinAt_ri_of_c_w {f : ℝ → RI} {s : Set ℝ} {x₀ c' w' : ℝ}
    (hc : HasDerivWithinAt (fun t ↦ (f t).c) c' s x₀)
    (hw : HasDerivWithinAt (fun t ↦ (f t).w) w' s x₀) :
    HasDerivWithinAt f (RI.ofCR c' (Real.exp (w' / (f x₀).w)) (Real.exp_pos _)) s x₀ := by
  rw [hasDerivWithinAt_ri_iff_c_w, RI.ofCR_c, RI.ofCR_w, Real.log_exp,
    div_mul_cancel₀ _ (f x₀).w_ne_zero]
  exact ⟨hc, hw⟩

/-- Definition `\label{primitive}`: `F` is a primitive of `f` on `[a, b]` if
`HasDerivWithinAt F (f x) (Set.Icc a b) x` for every `x ∈ Set.Icc a b`. -/
@[expose]
def IsPrimitiveOn (F f : ℝ → RI) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x

theorem isPrimitiveOn_iff {F f : ℝ → RI} {a b : ℝ} :
    IsPrimitiveOn F f a b ↔ ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x :=
  Iff.rfl

/-- Constant-interval multiplication and addition rule (`\label{prop4.5}` (1)). -/
theorem hasDerivWithinAt_ri_const_mul_add {f g : ℝ → RI} {f' g' : RI} {s : Set ℝ} {x : ℝ}
    (c₁ c₂ : RI) (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun t ↦ c₁ * f t + c₂ * g t) (c₁ * f' + c₂ * g') s x := by
  rw [hasDerivWithinAt_ri_iff_c_logw] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · simp only [RI.add_c, RI.mul_c]
    exact (hf.1.const_mul c₁.c).add (hg.1.const_mul c₂.c)
  · have hfn : (fun t ↦ Real.log (c₁ * f t + c₂ * g t).w) =
        fun t ↦ Real.log c₁.w * Real.log (f t).w + Real.log c₂.w * Real.log (g t).w := by
      ext t; rw [RI.add_log_w, RI.mul_log_w, RI.mul_log_w]
    rw [hfn, RI.add_log_w, RI.mul_log_w, RI.mul_log_w]
    exact (hf.2.const_mul (Real.log c₁.w)).add (hg.2.const_mul (Real.log c₂.w))

/-- Product rule (`\label{prop4.5}` (2)): `(f * g)'(x) = f'(x) * g(x) + f(x) * g'(x)`. -/
theorem hasDerivWithinAt_ri_mul {f g : ℝ → RI} {f' g' : RI} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun t ↦ f t * g t) (f' * g x + f x * g') s x := by
  rw [hasDerivWithinAt_ri_iff_c_logw] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · have hfn : (fun t ↦ (f t * g t).c) = (fun t ↦ (f t).c) * (fun t ↦ (g t).c) := by
      ext t; exact RI.mul_c (f t) (g t)
    rw [hfn, RI.add_c, RI.mul_c, RI.mul_c]
    exact hf.1.mul hg.1
  · have hfn : (fun t ↦ Real.log (f t * g t).w) =
        fun t ↦ Real.log (f t).w * Real.log (g t).w := by
      ext t; exact RI.mul_log_w (f t) (g t)
    rw [hfn, RI.add_log_w, RI.mul_log_w, RI.mul_log_w]
    exact hf.2.mul hg.2

/-- Quotient rule (`\label{prop4.5}` (3)): under `(g x).c ≠ 0` and `(g x).w ≠ 1`,
`(f / g)'(x) = (f'(x) * g(x) - f(x) * g'(x)) / (g x) ^ 2`. -/
theorem hasDerivWithinAt_ri_div {f g : ℝ → RI} {f' g' : RI} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x)
    (hgc : (g x).c ≠ 0) (hgw : (g x).w ≠ 1) :
    HasDerivWithinAt (fun t ↦ f t / g t) ((f' * g x - f x * g') / g x ^ 2) s x := by
  have hlgw : Real.log (g x).w ≠ 0 := fun h ↦ hgw ((Real.log_eq_zero.mp h).elim
    (fun h0 ↦ absurd h0 (g x).w_ne_zero) (fun h' ↦ h'.elim id fun hm ↦ by linarith [(g x).w_pos]))
  rw [hasDerivWithinAt_ri_iff_c_logw] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · have hfn : (fun t ↦ (f t / g t).c) = (fun t ↦ (f t).c) / (fun t ↦ (g t).c) := by
      ext t; exact RI.div_c (f t) (g t)
    rw [hfn, RI.div_c, RI.sub_c, RI.mul_c, RI.mul_c, RI.pow_c]
    exact hf.1.div hg.1 hgc
  · have hfn : (fun t ↦ Real.log (f t / g t).w) =
        fun t ↦ Real.log (f t).w / Real.log (g t).w := by
      ext t; exact RI.div_log_w (f t) (g t)
    rw [hfn, RI.div_log_w, RI.sub_log_w, RI.mul_log_w, RI.mul_log_w, RI.pow_log_w]
    exact hf.2.div hg.2 hlgw

/-- Proposition `\label{prop4.5}` on `[a, b]`: linearity, product rule, and quotient rule (with
`g_c x ≠ 0 ∧ g_w x ≠ 1` for (3)). -/
theorem prop4_5 {f g f' g' : ℝ → RI} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x) :
    (∀ (c₁ c₂ : RI), ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ c₁ * f t + c₂ * g t) (c₁ * f' x + c₂ * g' x)
        (Set.Icc a b) x) ∧
    (∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ f t * g t) (f' x * g x + f x * g' x) (Set.Icc a b) x) ∧
    (∀ x ∈ Set.Icc a b, (g x).c ≠ 0 → (g x).w ≠ 1 →
      HasDerivWithinAt (fun t ↦ f t / g t) ((f' x * g x - f x * g' x) / g x ^ 2)
        (Set.Icc a b) x) :=
  ⟨fun c₁ c₂ x hx ↦ hasDerivWithinAt_ri_const_mul_add c₁ c₂ (hf x hx) (hg x hx),
   fun x hx ↦ hasDerivWithinAt_ri_mul (hf x hx) (hg x hx),
   fun x hx hgc hgw ↦ hasDerivWithinAt_ri_div (hf x hx) (hg x hx) hgc hgw⟩

/-- Corollary following `\label{prop4.5}`: mixed real-interval derivative rules (1)–(4). -/
theorem prop4_5_real_cor {f f' : ℝ → RI} {g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x) :
    (∀ (c₁ c₂ : RI), ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ c₁ * f t + c₂ * RI.ofReal (g t))
        (c₁ * f' x + c₂ * RI.ofReal (g' x)) (Set.Icc a b) x) ∧
    (∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ f t * RI.ofReal (g t))
        (f' x * RI.ofReal (g x) + f x * RI.ofReal (g' x)) (Set.Icc a b) x) ∧
    (∀ x ∈ Set.Icc a b, g x ≠ 0 →
      HasDerivWithinAt (fun t ↦ f t / RI.ofReal (g t))
        ((f' x * RI.ofReal (g x) - f x * RI.ofReal (g' x)) / RI.ofReal (g x) ^ 2)
        (Set.Icc a b) x) ∧
    (∀ x ∈ Set.Icc a b, (f x).c ≠ 0 → (f x).w ≠ 1 →
      HasDerivWithinAt (fun t ↦ RI.ofReal (g t) / f t)
        ((RI.ofReal (g' x) * f x - RI.ofReal (g x) * f' x) / f x ^ 2) (Set.Icc a b) x) := by
  have hgo : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t ↦ RI.ofReal (g t)) (RI.ofReal (g' x)) (Set.Icc a b) x :=
    fun x hx ↦ hasDerivWithinAt_ofReal_iff.mpr (hg x hx)
  refine ⟨fun c₁ c₂ x hx ↦ hasDerivWithinAt_ri_const_mul_add c₁ c₂ (hf x hx) (hgo x hx),
    fun x hx ↦ hasDerivWithinAt_ri_mul (hf x hx) (hgo x hx),
    fun x hx hgx ↦ hasDerivWithinAt_ri_div (hf x hx) (hgo x hx)
      (by simp [hgx]) (by simp [hgx]),
    fun x hx hfc hfw ↦ hasDerivWithinAt_ri_div (hgo x hx) (hf x hx) hfc hfw⟩

/-- Chain rule (Theorem following Corollary in Section 4.1):
`(\ol f ∘ g)'(x) = \ol f'(g(x)) * g'(x)`. -/
theorem hasDerivWithinAt_ri_comp {f : ℝ → RI} {g : ℝ → ℝ} {f' : RI} {g' : ℝ}
    {s₁ s₂ : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s₂ (g x)) (hg : HasDerivWithinAt g g' s₁ x)
    (hmaps : Set.MapsTo g s₁ s₂) :
    HasDerivWithinAt (f ∘ g) (f' * RI.ofReal g') s₁ x := by
  rw [(RI.mixed_real_mul_eq_smul f' g').1]
  exact hf.scomp x hg hmaps

/-- Theorem `\label{thmdiff-cont}`: differentiability on `[a, b]` implies continuity on `[a, b]`,
as well as differentiability of `f_c`, `f_w`, `f_l`, and `f_r` on `[a, b]`. -/
theorem differentiableOn_ri_continuousOn_endpoints {f : ℝ → RI} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc a b)) :
    ContinuousOn f (Set.Icc a b) ∧
    DifferentiableOn ℝ (fun t ↦ (f t).c) (Set.Icc a b) ∧
    DifferentiableOn ℝ (fun t ↦ (f t).w) (Set.Icc a b) ∧
    DifferentiableOn ℝ (fun t ↦ (f t).lo) (Set.Icc a b) ∧
    DifferentiableOn ℝ (fun t ↦ (f t).hi) (Set.Icc a b) := by
  have hc : DifferentiableOn ℝ (fun t ↦ (f t).c) (Set.Icc a b) := fun x hx ↦
    ((hasDerivWithinAt_ri_iff_c_w.mp (hf x hx).hasDerivWithinAt).1).differentiableWithinAt
  have hw : DifferentiableOn ℝ (fun t ↦ (f t).w) (Set.Icc a b) := fun x hx ↦
    ((hasDerivWithinAt_ri_iff_c_w.mp (hf x hx).hasDerivWithinAt).2).differentiableWithinAt
  have hlo : DifferentiableOn ℝ (fun t ↦ (f t).lo) (Set.Icc a b) := by
    have hfn : (fun t ↦ (f t).lo) = (fun t ↦ (f t).c) - (fun t ↦ (f t).w) := by
      ext t; simp [RI.lo_eq_c_sub_w]
    rw [hfn]
    exact hc.sub hw
  have hhi : DifferentiableOn ℝ (fun t ↦ (f t).hi) (Set.Icc a b) := by
    have hfn : (fun t ↦ (f t).hi) = (fun t ↦ (f t).c) + (fun t ↦ (f t).w) := by
      ext t; simp [RI.hi_eq_c_add_w]
    rw [hfn]
    exact hc.add hw
  exact ⟨hf.continuousOn, hc, hw, hlo, hhi⟩

/-! ### Subsection 4.2: Comparison with the `gH`-Derivative -/

/-- Generalized Hukuhara (`gH`) derivative within `s` at `x₀` (`\cite{SB09}`):
`(f y ⊖_{gH} f x₀) / (y - x₀) → d` as `y → x₀` within `s \ {x₀}`. -/
@[expose]
def HasGHDerivWithinAt (f : ℝ → RI) (d : RealInterval) (s : Set ℝ) (x₀ : ℝ) : Prop :=
  Tendsto
      (fun y ↦ (RealInterval.smul (y - x₀)⁻¹
        ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).lo)
      (𝓝[s \ {x₀}] x₀) (𝓝 d.lo) ∧
  Tendsto
      (fun y ↦ (RealInterval.smul (y - x₀)⁻¹
        ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).hi)
      (𝓝[s \ {x₀}] x₀) (𝓝 d.hi)

theorem hasGHDerivWithinAt_iff {f : ℝ → RI} {d : RealInterval} {s : Set ℝ} {x₀ : ℝ} :
    HasGHDerivWithinAt f d s x₀ ↔
      Tendsto
          (fun y ↦ (RealInterval.smul (y - x₀)⁻¹
            ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).lo)
          (𝓝[s \ {x₀}] x₀) (𝓝 d.lo) ∧
      Tendsto
          (fun y ↦ (RealInterval.smul (y - x₀)⁻¹
            ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).hi)
          (𝓝[s \ {x₀}] x₀) (𝓝 d.hi) :=
  Iff.rfl

/-- On `Set.univ`, `HasGHDerivWithinAt` is equivalent to `NumericalAnalysis.HasGHDerivAt`. -/
theorem hasGHDerivWithinAt_univ_iff {f : ℝ → RI} {d : RealInterval} {x₀ : ℝ} :
    HasGHDerivWithinAt f d Set.univ x₀ ↔
      NumericalAnalysis.HasGHDerivAt (fun t ↦ (f t).toRealInterval) d x₀ := by
  let S : ℝ → RealInterval := fun y ↦
    RealInterval.smul (y - x₀)⁻¹ ((f y).toRealInterval.gHSub (f x₀).toRealInterval)
  have hS (h : ℝ) :
      RealInterval.smul h⁻¹ ((f (x₀ + h)).toRealInterval.gHSub (f x₀).toRealInterval) =
        S (x₀ + h) := by
    simp [S, add_sub_cancel_left]
  have huniv : (Set.univ : Set ℝ) \ {x₀} = {x₀}ᶜ := by ext x; simp
  rw [hasGHDerivWithinAt_iff, huniv, NumericalAnalysis.hasGHDerivAt_def]
  simp_rw [hS]
  have hshift_fwd : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝[≠] 0) (𝓝[≠] x₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun h : ℝ ↦ x₀ + h) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      simpa using hh
  have hshift_bwd : Tendsto (fun y : ℝ ↦ y - x₀) (𝓝[≠] x₀) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ ↦ y - x₀) x₀ := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x₀)
      exact sub_ne_zero.mpr hy
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' : Tendsto (fun y ↦ |(S y).lo - d.lo|) (𝓝[≠] x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlo
    have hhi' : Tendsto (fun y ↦ |(S y).hi - d.hi|) (𝓝[≠] x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hhi
    have hmax : Tendsto (fun y ↦ ((S y).gHSub d).ivfNorm) (𝓝[≠] x₀) (𝓝 0) := by
      simp_rw [RealInterval.ivfNorm_gHSub_eq]
      simpa only [max_self] using hlo'.max hhi'
    exact hmax.comp hshift_fwd
  · intro h
    have hy : Tendsto (fun y ↦ ((S y).gHSub d).ivfNorm) (𝓝[≠] x₀) (𝓝 0) := by
      simpa only [Function.comp_def, add_sub_cancel] using h.comp hshift_bwd
    simp_rw [RealInterval.ivfNorm_gHSub_eq] at hy
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    · exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_left _ _) hy
    · exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ le_max_right _ _) hy

private theorem mul_min_of_nonpos {r a b : ℝ} (hr : r ≤ 0) :
    r * min a b = max (r * a) (r * b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (mul_le_mul_of_nonpos_left hab hr)]
  · rw [min_eq_right hba, max_eq_right (mul_le_mul_of_nonpos_left hba hr)]

private theorem mul_max_of_nonpos {r a b : ℝ} (hr : r ≤ 0) :
    r * max a b = min (r * a) (r * b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (mul_le_mul_of_nonpos_left hab hr)]
  · rw [max_eq_left hba, min_eq_left (mul_le_mul_of_nonpos_left hba hr)]

/-- Endpoint slope formulas for `(f y ⊖_{gH} f x₀) / (y - x₀)`. -/
theorem ghSlope_lo_eq (f : ℝ → RI) (x₀ y : ℝ) :
    (RealInterval.smul (y - x₀)⁻¹
      ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).lo =
      min (slope (fun t ↦ (f t).lo) x₀ y) (slope (fun t ↦ (f t).hi) x₀ y) := by
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x₀)⁻¹ with hr | hr
  · rw [RealInterval.smul_lo_of_nonneg hr, RealInterval.gHSub_lo, RI.toRealInterval_lo,
      RI.toRealInterval_hi, RI.toRealInterval_lo, RI.toRealInterval_hi, mul_min_of_nonneg _ _ hr]
  · rw [RealInterval.smul_lo_of_nonpos hr, RealInterval.gHSub_hi, RI.toRealInterval_lo,
      RI.toRealInterval_hi, RI.toRealInterval_lo, RI.toRealInterval_hi, mul_max_of_nonpos hr]

theorem ghSlope_hi_eq (f : ℝ → RI) (x₀ y : ℝ) :
    (RealInterval.smul (y - x₀)⁻¹
      ((f y).toRealInterval.gHSub (f x₀).toRealInterval)).hi =
      max (slope (fun t ↦ (f t).lo) x₀ y) (slope (fun t ↦ (f t).hi) x₀ y) := by
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x₀)⁻¹ with hr | hr
  · rw [RealInterval.smul_hi_of_nonneg hr, RealInterval.gHSub_hi, RI.toRealInterval_lo,
      RI.toRealInterval_hi, RI.toRealInterval_lo, RI.toRealInterval_hi, mul_max_of_nonneg _ _ hr]
  · rw [RealInterval.smul_hi_of_nonpos hr, RealInterval.gHSub_lo, RI.toRealInterval_lo,
      RI.toRealInterval_hi, RI.toRealInterval_lo, RI.toRealInterval_hi, mul_min_of_nonpos hr]

/-- If both endpoints `f_l` and `f_r` are differentiable within `s` at `x₀`, then `f` is
`gH`-differentiable within `s` at `x₀` with `d = [min f_l' f_r', max f_l' f_r']`. -/
theorem hasGHDerivWithinAt_of_endpoints {f : ℝ → RI} {l' r' : ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hlo : HasDerivWithinAt (fun t ↦ (f t).lo) l' s x₀)
    (hhi : HasDerivWithinAt (fun t ↦ (f t).hi) r' s x₀) :
    HasGHDerivWithinAt f ⟨min l' r', max l' r', min_le_max⟩ s x₀ := by
  have hs_lo := hasDerivWithinAt_iff_tendsto_slope.mp hlo
  have hs_hi := hasDerivWithinAt_iff_tendsto_slope.mp hhi
  constructor
  · simp_rw [ghSlope_lo_eq]
    exact hs_lo.min hs_hi
  · simp_rw [ghSlope_hi_eq]
    exact hs_lo.max hs_hi

/-- Forward direction of Theorem `\label{diff-ghdiff}`: new-sense differentiability implies
`gH`-differentiability. -/
theorem diff_ghdiff_forward {f : ℝ → RI} {f' : RI} {s : Set ℝ} {x₀ : ℝ}
    (hf : HasDerivWithinAt f f' s x₀) :
    ∃ d : RealInterval, HasGHDerivWithinAt f d s x₀ := by
  have ⟨hc, hw⟩ := hasDerivWithinAt_ri_iff_c_w.mp hf
  have hlo : HasDerivWithinAt (fun t ↦ (f t).lo)
      (f'.c - Real.log f'.w * (f x₀).w) s x₀ := by
    have hfn : (fun t ↦ (f t).lo) = (fun t ↦ (f t).c) - (fun t ↦ (f t).w) := by
      ext t; simp [RI.lo_eq_c_sub_w]
    rw [hfn]; exact hc.sub hw
  have hhi : HasDerivWithinAt (fun t ↦ (f t).hi)
      (f'.c + Real.log f'.w * (f x₀).w) s x₀ := by
    have hfn : (fun t ↦ (f t).hi) = (fun t ↦ (f t).c) + (fun t ↦ (f t).w) := by
      ext t; simp [RI.hi_eq_c_add_w]
    rw [hfn]; exact hc.add hw
  exact ⟨_, hasGHDerivWithinAt_of_endpoints hlo hhi⟩

/-- Exact endpoint-differentiability characterization (correcting Theorem `\label{diff-ghdiff}`):
`f` is differentiable on `[a, b]` iff both endpoint functions `f_l` and `f_r` are differentiable on
`[a, b]`. -/
theorem differentiableOn_ri_iff_endpoints {f : ℝ → RI} {a b : ℝ} :
    DifferentiableOn ℝ f (Set.Icc a b) ↔
      DifferentiableOn ℝ (fun t ↦ (f t).lo) (Set.Icc a b) ∧
      DifferentiableOn ℝ (fun t ↦ (f t).hi) (Set.Icc a b) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hlo, hhi⟩ x hx ↦ ?_⟩
  · have h := differentiableOn_ri_continuousOn_endpoints hf
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  · have hc : DifferentiableWithinAt ℝ (fun t ↦ (f t).c) (Set.Icc a b) x := by
      have hfn : (fun t ↦ (f t).c) = fun t ↦ ((f t).lo + (f t).hi) / 2 := by
        ext t; simp [RI.c_def]
      rw [hfn]; exact ((hlo x hx).add (hhi x hx)).div_const 2
    have hw : DifferentiableWithinAt ℝ (fun t ↦ (f t).w) (Set.Icc a b) x := by
      have hfn : (fun t ↦ (f t).w) = fun t ↦ ((f t).hi - (f t).lo) / 2 := by
        ext t; simp [RI.w_def]
      rw [hfn]; exact ((hhi x hx).sub (hlo x hx)).div_const 2
    exact (hasDerivWithinAt_ri_of_c_w hc.hasDerivWithinAt
      hw.hasDerivWithinAt).differentiableWithinAt

/-- Example `\label{ex4}`: for `a = [0, 1]` and `s(x) = 1 - x^2 sin(1/x)` (`s(0) = 1`),
the globally defined new-scaled function `f_new(x) = s(x) • a` satisfies both
`HasGHDerivWithinAt f_new [0, 0] Set.univ 0` and `HasDerivAt f_new 0 0`. Moreover, on
`[-1/2, 1/2]` where `0 < s(x)`, every `f_moore : ℝ → RI` agreeing with Moore scaling
`s(x) ⊙ a` on `[-1/2, 1/2]` satisfies `HasGHDerivWithinAt f_moore [0, 0] [-1/2, 1/2] 0`
and `HasDerivWithinAt f_moore 0 [-1/2, 1/2] 0` (such `f_moore` exists). -/
theorem example_ex4_gh_vs_new :
    let a : RI := ⟨0, 1, by norm_num⟩
    let s : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 1 - x ^ 2 * Real.sin x⁻¹
    let f_new : ℝ → RI := fun x ↦ s x • a
    (HasGHDerivWithinAt f_new (RealInterval.singleton 0) Set.univ 0 ∧ HasDerivAt f_new 0 0) ∧
    (∃ f_moore : ℝ → RI, ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      (f_moore x).toRealInterval = RealInterval.smul (s x) a.toRealInterval) ∧
    (∀ f_moore : ℝ → RI,
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        (f_moore x).toRealInterval = RealInterval.smul (s x) a.toRealInterval) →
      HasGHDerivWithinAt f_moore (RealInterval.singleton 0) (Set.Icc (-1 / 2) (1 / 2)) 0 ∧
      HasDerivWithinAt f_moore 0 (Set.Icc (-1 / 2) (1 / 2)) 0) := by
  intro a s f_new
  have hs0 : s 0 = 1 := by simp [s]
  have hderiv_s : HasDerivAt s 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun y hy_ne hy_ball ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy_ne
    rw [Real.dist_eq, sub_zero] at hy_ball
    have hsy : s y = 1 - y ^ 2 * Real.sin y⁻¹ := by simp [s, hy_ne]
    have hslope : slope s 0 y = -y * Real.sin y⁻¹ := by
      rw [slope_def_field, hsy, hs0, sub_zero]
      have hnum : 1 - y ^ 2 * Real.sin y⁻¹ - 1 = -(y ^ 2 * Real.sin y⁻¹) := by ring
      rw [hnum, div_eq_iff hy_ne]
      ring
    rw [hslope, Real.dist_eq, sub_zero, abs_mul, abs_neg]
    calc |y| * |Real.sin y⁻¹| ≤ |y| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |y| := mul_one _
      _ < ε := hy_ball
  have hs_pos : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < s x := fun x hx ↦ by
    dsimp only [s]
    split_ifs with hx0
    · norm_num
    · have hsq : x ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]
        have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        nlinarith [abs_nonneg x]
      nlinarith [Real.neg_one_le_sin x⁻¹, Real.sin_le_one x⁻¹]
  have hf_new_c : HasDerivAt (fun t ↦ (f_new t).c) 0 0 := by
    have hfn : (fun t ↦ (f_new t).c) = fun t ↦ s t * (1 / 2 : ℝ) := by
      ext t
      rw [show (f_new t).c = s t * a.c from RI.smul_c (s t) a]
      simp [a, RI.c_def]
    rw [hfn]; simpa using hderiv_s.mul_const (1 / 2 : ℝ)
  have hf_new_w : HasDerivAt (fun t ↦ (f_new t).w) 0 0 := by
    have haw : a.w = 1 / 2 := by simp [a, RI.w_def]
    have hfn : (fun t ↦ (f_new t).w) = fun t ↦ Real.exp (s t * Real.log (1 / 2)) := by
      ext t
      rw [show (f_new t).w = a.w ^ s t from RI.smul_w (s t) a, haw,
        Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hfn]
    simpa using (hderiv_s.mul_const (Real.log (1 / 2 : ℝ))).exp
  refine ⟨⟨?_, ?_⟩, ⟨fun x ↦ if hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      then ⟨0, s x, hs_pos x hx⟩ else a, fun x hx ↦ ?_⟩, fun f_moore hf_eq ↦ ?_⟩
  · have hlo : HasDerivWithinAt (fun t ↦ (f_new t).lo) 0 Set.univ 0 := by
      have hfn : (fun t ↦ (f_new t).lo) = fun t ↦ (f_new t).c - (f_new t).w := by
        ext t; exact RI.lo_eq_c_sub_w (f_new t)
      rw [hfn]
      convert (hf_new_c.sub hf_new_w).hasDerivWithinAt using 1
      norm_num
    have hhi : HasDerivWithinAt (fun t ↦ (f_new t).hi) 0 Set.univ 0 := by
      have hfn : (fun t ↦ (f_new t).hi) = fun t ↦ (f_new t).c + (f_new t).w := by
        ext t; exact RI.hi_eq_c_add_w (f_new t)
      rw [hfn]
      convert (hf_new_c.add hf_new_w).hasDerivWithinAt using 1
      norm_num
    have hgh := hasGHDerivWithinAt_of_endpoints hlo hhi
    rw [hasGHDerivWithinAt_iff] at hgh ⊢
    simpa using hgh
  · have hd := hasDerivWithinAt_ri_of_c_w (s := Set.univ)
      hf_new_c.hasDerivWithinAt hf_new_w.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at hd
    convert hd using 1
    apply RI.ext_cr <;> simp
  · dsimp only
    split_ifs
    ext
    · rw [RI.toRealInterval_lo, RealInterval.smul_lo_of_nonneg (hs_pos x hx).le]; simp [a]
    · rw [RI.toRealInterval_hi, RealInterval.smul_hi_of_nonneg (hs_pos x hx).le]; simp [a]
  · have hlo_eq : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (f_moore x).lo = 0 := fun x hx ↦ by
      have := congrArg RealInterval.lo (hf_eq x hx)
      rw [RI.toRealInterval_lo, RealInterval.smul_lo_of_nonneg (hs_pos x hx).le] at this
      simpa [a] using this
    have hhi_eq : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (f_moore x).hi = s x := fun x hx ↦ by
      have := congrArg RealInterval.hi (hf_eq x hx)
      rw [RI.toRealInterval_hi, RealInterval.smul_hi_of_nonneg (hs_pos x hx).le] at this
      simpa [a] using this
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have hlo : HasDerivWithinAt (fun t ↦ (f_moore t).lo) 0 (Set.Icc (-1 / 2) (1 / 2)) 0 :=
      (hasDerivWithinAt_const 0 (Set.Icc (-1 / 2) (1 / 2)) (0 : ℝ)).congr hlo_eq (hlo_eq 0 h0_mem)
    have hhi : HasDerivWithinAt (fun t ↦ (f_moore t).hi) 0 (Set.Icc (-1 / 2) (1 / 2)) 0 :=
      hderiv_s.hasDerivWithinAt.congr hhi_eq (hhi_eq 0 h0_mem)
    refine ⟨?_, ?_⟩
    · have hgh := hasGHDerivWithinAt_of_endpoints hlo hhi
      rw [hasGHDerivWithinAt_iff] at hgh ⊢
      simpa using hgh
    · have hc : HasDerivWithinAt (fun t ↦ (f_moore t).c) 0 (Set.Icc (-1 / 2) (1 / 2)) 0 := by
        simpa [RI.c_def] using (hlo.add hhi).div_const 2
      have hw : HasDerivWithinAt (fun t ↦ (f_moore t).w) 0 (Set.Icc (-1 / 2) (1 / 2)) 0 := by
        simpa [RI.w_def] using (hhi.sub hlo).div_const 2
      have hd := hasDerivWithinAt_ri_of_c_w hc hw
      convert hd using 1
      apply RI.ext_cr <;> simp

/-- Example `\label{e6}`: `f(x) = [-|x|, |x| + 1]` has distinct one-sided limits `⟨0; e²⟩` and
`⟨0; e⁻²⟩` at `0` so is not differentiable at `0` in the new sense, yet is `gH`-differentiable
at `0` with `f'_{gH}(0) = [-1, 1]`. -/
theorem example_e6_abs :
    let f : ℝ → RI := fun x ↦ ⟨-|x|, |x| + 1, by linarith [abs_nonneg x]⟩
    Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0) (𝓝 (RI.ofCR 0 (Real.exp 2) (Real.exp_pos 2))) ∧
    Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0)
      (𝓝 (RI.ofCR 0 (Real.exp (-2)) (Real.exp_pos (-2)))) ∧
    ¬ DifferentiableAt ℝ f 0 ∧
    HasGHDerivWithinAt f ⟨-1, 1, by norm_num⟩ Set.univ 0 := by
  intro f
  have hf0_c : (f 0).c = 1 / 2 := by simp [f, RI.c_def]
  have hf0_w : (f 0).w = 1 / 2 := by simp [f, RI.w_def]
  have hfc : ∀ x, (f x).c = 1 / 2 := fun x ↦ by simp [f, RI.c_def]
  have hfw : ∀ x, (f x).w = |x| + 1 / 2 := fun x ↦ by simp [f, RI.w_def]; ring
  have hpos_slope : Tendsto (fun h ↦ h⁻¹ * Real.log (2 * h + 1)) (𝓝[>] 0) (𝓝 2) := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ Real.log (2 * t + 1)) 2 (Set.Ioi 0) 0 := by
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * t + 1) 2 (Set.Ioi 0) 0 := by
        simpa using ((hasDerivWithinAt_id 0 (Set.Ioi 0)).const_mul 2).add_const (1 : ℝ)
      simpa using hlin.log (by norm_num)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hd
    refine hs.congr' (Eventually.of_forall fun y ↦ ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hneg_slope : Tendsto (fun h ↦ h⁻¹ * Real.log (1 - 2 * h)) (𝓝[<] 0) (𝓝 (-2)) := by
    have hd : HasDerivWithinAt (fun t : ℝ ↦ Real.log (1 - 2 * t)) (-2) (Set.Iio 0) 0 := by
      have hfn : (fun t : ℝ ↦ 1 - 2 * t) = (fun _ ↦ (1 : ℝ)) - (fun t ↦ 2 * t) := rfl
      have hlin : HasDerivWithinAt (fun t : ℝ ↦ 1 - 2 * t) (-2) (Set.Iio 0) 0 := by
        rw [hfn]
        simpa using (hasDerivWithinAt_const 0 (Set.Iio 0) (1 : ℝ)).sub
          ((hasDerivWithinAt_id 0 (Set.Iio 0)).const_mul 2)
      simpa using hlin.log (by norm_num)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Iio 0)).mp hd
    refine hs.congr' (Eventually.of_forall fun y ↦ ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hR : Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[>] 0)
      (𝓝 (RI.ofCR 0 (Real.exp 2) (Real.exp_pos 2))) := by
    rw [RI.tendsto_iff_c_w]
    refine ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun h ↦ ?_)
      simp [RI.smul_c, RI.sub_c, hfc]
    · have he := (Real.continuous_exp.tendsto 2).comp hpos_slope
      rw [RI.ofCR_w]
      refine he.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [Function.comp_def, RI.smul_w, RI.sub_w, hfw h, abs_of_pos hh, hf0_w]
      have hdiv : (h + 1 / 2) / (1 / 2) = 2 * h + 1 := by ring
      rw [hdiv, Real.rpow_def_of_pos (by linarith), mul_comm]
  have hL : Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[<] 0)
      (𝓝 (RI.ofCR 0 (Real.exp (-2)) (Real.exp_pos (-2)))) := by
    rw [RI.tendsto_iff_c_w]
    refine ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun h ↦ ?_)
      simp [RI.smul_c, RI.sub_c, hfc]
    · have he := (Real.continuous_exp.tendsto (-2)).comp hneg_slope
      rw [RI.ofCR_w]
      refine he.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      simp only [Function.comp_def, RI.smul_w, RI.sub_w, hfw h, abs_of_neg hh, hf0_w]
      have hdiv : (-h + 1 / 2) / (1 / 2) = 1 - 2 * h := by ring
      rw [hdiv, Real.rpow_def_of_pos (by linarith), mul_comm]
  refine ⟨hR, hL, fun hdiff ↦ ?_, ?_⟩
  · have hf' := hdiff.hasDerivAt
    have hR' := hf'.tendsto_slope_zero_right
    have hL' := hf'.tendsto_slope_zero_left
    have heqR : RI.ofCR 0 (Real.exp 2) (Real.exp_pos 2) = deriv f 0 :=
      tendsto_nhds_unique (by simpa using hR) (by simpa using hR')
    have heqL : RI.ofCR 0 (Real.exp (-2)) (Real.exp_pos (-2)) = deriv f 0 :=
      tendsto_nhds_unique (by simpa using hL) (by simpa using hL')
    have hw := congrArg RI.w (heqR.trans heqL.symm)
    simp only [RI.ofCR_w, Real.exp_eq_exp] at hw
    norm_num at hw
  · constructor
    · simp_rw [ghSlope_lo_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyn : y ≠ 0 := by simpa using hy.2
      simp only [f, slope_def_field, abs_zero, neg_zero, zero_add, sub_zero, add_sub_cancel_right]
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · simp only [abs_of_neg hlt, neg_div, neg_neg, div_self hyn]; norm_num
      · exact absurd rfl hyn
      · simp only [abs_of_pos hgt, neg_div, div_self hyn]; norm_num
    · simp_rw [ghSlope_hi_eq]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyn : y ≠ 0 := by simpa using hy.2
      simp only [f, slope_def_field, abs_zero, neg_zero, zero_add, sub_zero, add_sub_cancel_right]
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · simp only [abs_of_neg hlt, neg_div, neg_neg, div_self hyn]; norm_num
      · exact absurd rfl hyn
      · simp only [abs_of_pos hgt, neg_div, div_self hyn]; norm_num

/-- Example `\label{e5}`: `f(x) = [-1, x^2 + x]` (`x ∈ ℚ`) and `[x - 1, x^2]` (`x ∉ ℚ`) has
rational slope limit `⟨1/2; e⟩` and irrational slope limit `⟨1/2; e⁻¹⟩` at `0`, hence is not
differentiable at `0`, yet is `gH`-differentiable at `0` with `f'_{gH}(0) = [0, 1]`. -/
theorem example_e5_rational :
    let f : ℝ → RI := fun x ↦
      @ite RI (x ∈ Set.range ((↑) : ℚ → ℝ)) (Classical.propDecidable _)
        ⟨-1, x ^ 2 + x, by nlinarith⟩ ⟨x - 1, x ^ 2, by nlinarith⟩
    Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[Set.range ((↑) : ℚ → ℝ) \ {0}] 0)
      (𝓝 (RI.ofCR (1 / 2) (Real.exp 1) (Real.exp_pos 1))) ∧
    Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[(Set.range ((↑) : ℚ → ℝ))ᶜ \ {0}] 0)
      (𝓝 (RI.ofCR (1 / 2) (Real.exp (-1)) (Real.exp_pos (-1)))) ∧
    ¬ DifferentiableAt ℝ f 0 ∧
    HasGHDerivWithinAt f ⟨0, 1, by norm_num⟩ Set.univ 0 := by
  intro f
  have h0q : (0 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨0, Rat.cast_zero⟩
  have hf0 : f 0 = ⟨-1, 0, by norm_num⟩ := by
    dsimp only [f]; split_ifs; norm_num
  have hf0_c : (f 0).c = -1 / 2 := by simp [hf0, RI.c_def]
  have hf0_w : (f 0).w = 1 / 2 := by simp [hf0, RI.w_def]
  have hq_lim : Tendsto (fun h : ℝ ↦
      RI.ofCR ((h + 1) / 2) (Real.exp (h⁻¹ * Real.log (h ^ 2 + h + 1))) (Real.exp_pos _))
      (𝓝[≠] 0) (𝓝 (RI.ofCR (1 / 2) (Real.exp 1) (Real.exp_pos 1))) := by
    rw [RI.tendsto_iff_c_w]
    refine ⟨?_, ?_⟩
    · simp only [RI.ofCR_c]
      have hc : ContinuousAt (fun h : ℝ ↦ (h + 1) / 2) 0 := by fun_prop
      simpa using hc.mono_left nhdsWithin_le_nhds
    · simp only [RI.ofCR_w]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + t + 1)) 1 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t + 1) 1 0 := by
          simpa using (((hasDerivAt_pow 2 (0 : ℝ)).add (hasDerivAt_id 0)).add_const 1)
        simpa using hp.log (by norm_num)
      have hs : Tendsto (fun y : ℝ ↦ y⁻¹ * Real.log (y ^ 2 + y + 1)) (𝓝[≠] 0) (𝓝 1) :=
        hd.tendsto_slope.congr (fun y ↦ by simp [slope_def_field, div_eq_inv_mul])
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 1).comp hs
  have hirr_lim : Tendsto (fun h : ℝ ↦
      RI.ofCR ((h + 1) / 2) (Real.exp (h⁻¹ * Real.log (h ^ 2 - h + 1))) (Real.exp_pos _))
      (𝓝[≠] 0) (𝓝 (RI.ofCR (1 / 2) (Real.exp (-1)) (Real.exp_pos (-1)))) := by
    rw [RI.tendsto_iff_c_w]
    refine ⟨?_, ?_⟩
    · simp only [RI.ofCR_c]
      have hc : ContinuousAt (fun h : ℝ ↦ (h + 1) / 2) 0 := by fun_prop
      simpa using hc.mono_left nhdsWithin_le_nhds
    · simp only [RI.ofCR_w]
      have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 - t + 1)) (-1) 0 := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t + 1) (-1) 0 := by
          simpa using (((hasDerivAt_pow 2 (0 : ℝ)).sub (hasDerivAt_id 0)).add_const 1)
        simpa using hp.log (by norm_num)
      have hs : Tendsto (fun y : ℝ ↦ y⁻¹ * Real.log (y ^ 2 - y + 1)) (𝓝[≠] 0) (𝓝 (-1)) :=
        hd.tendsto_slope.congr (fun y ↦ by simp [slope_def_field, div_eq_inv_mul])
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto (-1)).comp hs
  have hq_eq : ∀ h ∈ Set.range ((↑) : ℚ → ℝ) \ {0}, h⁻¹ • (f h - f 0) =
      RI.ofCR ((h + 1) / 2) (Real.exp (h⁻¹ * Real.log (h ^ 2 + h + 1))) (Real.exp_pos _) := by
    rintro h ⟨hq, hne⟩
    have hhne : h ≠ 0 := by simpa using hne
    have hfh : f h = ⟨-1, h ^ 2 + h, by nlinarith⟩ := by
      dsimp only [f]; split_ifs; rfl
    apply RI.ext_cr
    · rw [RI.smul_c, RI.sub_c, hf0_c, RI.ofCR_c, hfh, RI.c_def]
      field_simp [hhne]; ring
    · rw [RI.smul_w, RI.sub_w, hf0_w, RI.ofCR_w, hfh, RI.w_def]
      have hdiv : ((h ^ 2 + h - -1) / 2) / (1 / 2) = h ^ 2 + h + 1 := by ring
      rw [hdiv, Real.rpow_def_of_pos (by nlinarith), mul_comm]
  have hirr_eq : ∀ h ∈ (Set.range ((↑) : ℚ → ℝ))ᶜ \ {0}, h⁻¹ • (f h - f 0) =
      RI.ofCR ((h + 1) / 2) (Real.exp (h⁻¹ * Real.log (h ^ 2 - h + 1))) (Real.exp_pos _) := by
    rintro h ⟨hirr, hne⟩
    have hhne : h ≠ 0 := by simpa using hne
    have hfh : f h = ⟨h - 1, h ^ 2, by nlinarith⟩ := by
      rw [Set.mem_compl_iff] at hirr
      dsimp only [f]; split_ifs; rfl
    apply RI.ext_cr
    · rw [RI.smul_c, RI.sub_c, hf0_c, RI.ofCR_c, hfh, RI.c_def]
      field_simp [hhne]; ring
    · rw [RI.smul_w, RI.sub_w, hf0_w, RI.ofCR_w, hfh, RI.w_def]
      have hdiv : ((h ^ 2 - (h - 1)) / 2) / (1 / 2) = h ^ 2 - h + 1 := by ring
      rw [hdiv, Real.rpow_def_of_pos (by nlinarith), mul_comm]
  have hQ : Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[Set.range ((↑) : ℚ → ℝ) \ {0}] 0)
      (𝓝 (RI.ofCR (1 / 2) (Real.exp 1) (Real.exp_pos 1))) :=
    (hq_lim.mono_left (nhdsWithin_mono 0
      (fun _ (hx : _ ∈ Set.range ((↑) : ℚ → ℝ) \ {0}) ↦ hx.2))).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hq_eq x hx).symm)
  have hI : Tendsto (fun h ↦ h⁻¹ • (f h - f 0)) (𝓝[(Set.range ((↑) : ℚ → ℝ))ᶜ \ {0}] 0)
      (𝓝 (RI.ofCR (1 / 2) (Real.exp (-1)) (Real.exp_pos (-1)))) :=
    (hirr_lim.mono_left (nhdsWithin_mono 0
      (fun _ (hx : _ ∈ (Set.range ((↑) : ℚ → ℝ))ᶜ \ {0}) ↦ hx.2))).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ (hirr_eq x hx).symm)
  refine ⟨hQ, hI, fun hdiff ↦ ?_, ?_⟩
  · have hf' := hdiff.hasDerivAt
    let q : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n + 1 : ℝ)
    let r : ℕ → ℝ := fun n ↦ Real.sqrt 2 / (n + 1 : ℝ)
    have hq_tend : Tendsto q atTop (𝓝[Set.range ((↑) : ℚ → ℝ) \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      refine Eventually.of_forall fun n ↦ ⟨⟨1 / (n + 1 : ℚ), by push_cast; rfl⟩, ?_⟩
      simp [q, Nat.cast_add_one_ne_zero]
    have hr_tend : Tendsto r atTop (𝓝[(Set.range ((↑) : ℚ → ℝ))ᶜ \ {0}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [r, div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt 2)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
      · refine Eventually.of_forall fun n ↦ ⟨?_, ?_⟩
        · intro ⟨q0, hq0⟩
          have hirr : Irrational (Real.sqrt 2 / (n + 1 : ℕ)) :=
            irrational_sqrt_two.div_natCast (by omega)
          exact hirr ⟨q0, by simpa [r] using hq0⟩
        · simp [r, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Nat.cast_add_one_ne_zero]
    have hq_ne0 : Tendsto q atTop (𝓝[≠] 0) :=
      hq_tend.mono_right (nhdsWithin_mono 0 fun _ (hx : _ ∈ _ \ {0}) ↦ hx.2)
    have hr_ne0 : Tendsto r atTop (𝓝[≠] 0) :=
      hr_tend.mono_right (nhdsWithin_mono 0 fun _ (hx : _ ∈ _ \ {0}) ↦ hx.2)
    have hf'_q : Tendsto (fun n ↦ (q n)⁻¹ • (f (q n) - f 0)) atTop (𝓝 (deriv f 0)) :=
      (hf'.tendsto_slope_zero.comp hq_ne0).congr (fun n ↦ by simp)
    have hf'_r : Tendsto (fun n ↦ (r n)⁻¹ • (f (r n) - f 0)) atTop (𝓝 (deriv f 0)) :=
      (hf'.tendsto_slope_zero.comp hr_ne0).congr (fun n ↦ by simp)
    have heq1 : RI.ofCR (1 / 2) (Real.exp 1) (Real.exp_pos 1) = deriv f 0 :=
      tendsto_nhds_unique (hQ.comp hq_tend) hf'_q
    have heq2 : RI.ofCR (1 / 2) (Real.exp (-1)) (Real.exp_pos (-1)) = deriv f 0 :=
      tendsto_nhds_unique (hI.comp hr_tend) hf'_r
    have hw := congrArg RI.w (heq1.trans heq2.symm)
    simp only [RI.ofCR_w, Real.exp_eq_exp] at hw
    norm_num at hw
  · constructor
    · simp_rw [ghSlope_lo_eq]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun y hy_ne hy ↦ ?_⟩
      have hyn : y ≠ 0 := by simpa using hy_ne
      rw [Real.dist_eq, sub_zero] at hy
      have hy_half : |y| < 1 / 2 := hy.trans_le (min_le_left _ _)
      have hy_eps : |y| < ε := hy.trans_le (min_le_right _ _)
      rw [Real.dist_eq, sub_zero]
      by_cases hq : y ∈ Set.range ((↑) : ℚ → ℝ)
      · have hfy : f y = ⟨-1, y ^ 2 + y, by nlinarith⟩ := by
          dsimp only [f]; split_ifs; rfl
        have hlo : slope (fun t ↦ (f t).lo) 0 y = 0 := by
          simp [hfy, hf0, slope_def_field]
        have hhi : slope (fun t ↦ (f t).hi) 0 y = y + 1 := by
          simp only [hfy, hf0, slope_def_field, sub_zero]
          field_simp [hyn]
        rw [hlo, hhi, min_eq_left (by linarith [abs_lt.mp hy_half]), abs_zero]
        exact hε
      · have hfy : f y = ⟨y - 1, y ^ 2, by nlinarith⟩ := by
          dsimp only [f]; split_ifs; rfl
        have hlo : slope (fun t ↦ (f t).lo) 0 y = 1 := by
          simp only [hfy, hf0, slope_def_field]
          field_simp [hyn]; ring
        have hhi : slope (fun t ↦ (f t).hi) 0 y = y := by
          simp only [hfy, hf0, slope_def_field, sub_zero]
          field_simp [hyn]
        rw [hlo, hhi, min_eq_right (by linarith [abs_lt.mp hy_half])]
        exact hy_eps
    · simp_rw [ghSlope_hi_eq]
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun y hy_ne hy ↦ ?_⟩
      have hyn : y ≠ 0 := by simpa using hy_ne
      rw [Real.dist_eq, sub_zero] at hy
      have hy_half : |y| < 1 / 2 := hy.trans_le (min_le_left _ _)
      have hy_eps : |y| < ε := hy.trans_le (min_le_right _ _)
      rw [Real.dist_eq]
      by_cases hq : y ∈ Set.range ((↑) : ℚ → ℝ)
      · have hfy : f y = ⟨-1, y ^ 2 + y, by nlinarith⟩ := by
          dsimp only [f]; split_ifs; rfl
        have hlo : slope (fun t ↦ (f t).lo) 0 y = 0 := by
          simp [hfy, hf0, slope_def_field]
        have hhi : slope (fun t ↦ (f t).hi) 0 y = y + 1 := by
          simp only [hfy, hf0, slope_def_field, sub_zero]
          field_simp [hyn]
        rw [hlo, hhi, max_eq_right (by linarith [abs_lt.mp hy_half])]
        simpa using hy_eps
      · have hfy : f y = ⟨y - 1, y ^ 2, by nlinarith⟩ := by
          dsimp only [f]; split_ifs; rfl
        have hlo : slope (fun t ↦ (f t).lo) 0 y = 1 := by
          simp only [hfy, hf0, slope_def_field]
          field_simp [hyn]; ring
        have hhi : slope (fun t ↦ (f t).hi) 0 y = y := by
          simp only [hfy, hf0, slope_def_field, sub_zero]
          field_simp [hyn]
        rw [hlo, hhi, max_eq_left (by linarith [abs_lt.mp hy_half]), sub_self, abs_zero]
        exact hε

/-- Example `\label{ex415}`: `f(x) = [x^2 / 2, 1 + x^2 / 2 + 2 sin^2 x]` is everywhere
differentiable without switching points, with derivative
`⟨x + sin(2x); exp(2 sin(2x) / (2 - cos(2x)))⟩`, whereas on `[0, 2π]` its `gH`-derivative swaps
orientation at the three switching points `π / 2`, `π`, and `3π / 2` across `[0, π/2]`,
`[π/2, π]`, `[π, 3π/2]`, and `[3π/2, 2π]`. -/
theorem example_ex415_no_switching :
    let f : ℝ → RI := fun t ↦
      ⟨t ^ 2 / 2, 1 + t ^ 2 / 2 + 2 * Real.sin t ^ 2, by linarith [sq_nonneg (Real.sin t)]⟩
    let d : ℝ → RI := fun t ↦
      RI.ofCR (t + Real.sin (2 * t))
        (Real.exp (2 * Real.sin (2 * t) / (2 - Real.cos (2 * t)))) (Real.exp_pos _)
    (∀ x : ℝ, HasDerivAt f (d x) x ∧
      (d x).lo = x + Real.sin (2 * x) -
        Real.exp (2 * Real.sin (2 * x) / (2 - Real.cos (2 * x))) ∧
      (d x).hi = x + Real.sin (2 * x) +
        Real.exp (2 * Real.sin (2 * x) / (2 - Real.cos (2 * x)))) ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / 2)),
      HasGHDerivWithinAt f ⟨t, t + 2 * Real.sin (2 * t),
        by
          have hs : 0 ≤ Real.sin (2 * t) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
          linarith⟩ (Set.Icc 0 (2 * Real.pi)) t) ∧
    (∀ t (ht : t ∈ Set.Icc (Real.pi / 2) Real.pi),
      HasGHDerivWithinAt f ⟨t + 2 * Real.sin (2 * t), t,
        by
          have hs : Real.sin (2 * t) ≤ 0 := by
            rw [← neg_neg (Real.sin (2 * t)), ← Real.sin_sub_pi]
            exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
              (by linarith [ht.2]))
          linarith⟩ (Set.Icc 0 (2 * Real.pi)) t) ∧
    (∀ t (ht : t ∈ Set.Icc Real.pi (3 * Real.pi / 2)),
      HasGHDerivWithinAt f ⟨t, t + 2 * Real.sin (2 * t),
        by
          have hs : 0 ≤ Real.sin (2 * t) := by
            rw [← Real.sin_sub_two_pi]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
          linarith⟩ (Set.Icc 0 (2 * Real.pi)) t) ∧
    (∀ t (ht : t ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi)),
      HasGHDerivWithinAt f ⟨t + 2 * Real.sin (2 * t), t,
        by
          have hs : Real.sin (2 * t) ≤ 0 := by
            rw [← Real.sin_sub_two_pi, ← neg_neg (Real.sin (2 * t - 2 * Real.pi)),
              ← Real.sin_sub_pi]
            exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
              (by linarith [ht.2]))
          linarith⟩ (Set.Icc 0 (2 * Real.pi)) t) ∧
    (HasGHDerivWithinAt f (RealInterval.singleton (Real.pi / 2))
        (Set.Icc 0 (2 * Real.pi)) (Real.pi / 2) ∧
      HasGHDerivWithinAt f (RealInterval.singleton Real.pi)
        (Set.Icc 0 (2 * Real.pi)) Real.pi ∧
      HasGHDerivWithinAt f (RealInterval.singleton (3 * Real.pi / 2))
        (Set.Icc 0 (2 * Real.pi)) (3 * Real.pi / 2) ∧
      0 < Real.sin (2 * (Real.pi / 4)) ∧
      Real.sin (2 * (3 * Real.pi / 4)) < 0 ∧
      0 < Real.sin (2 * (5 * Real.pi / 4)) ∧
      Real.sin (2 * (7 * Real.pi / 4)) < 0) := by
  intro f d
  have hnew : ∀ x : ℝ, HasDerivAt f (d x) x ∧
      (d x).lo = x + Real.sin (2 * x) -
        Real.exp (2 * Real.sin (2 * x) / (2 - Real.cos (2 * x))) ∧
      (d x).hi = x + Real.sin (2 * x) +
        Real.exp (2 * Real.sin (2 * x) / (2 - Real.cos (2 * x))) := fun x ↦ by
    have hc_fn : (fun t ↦ (f t).c) = fun t ↦ t ^ 2 / 2 + 1 / 2 + Real.sin t ^ 2 := by
      ext t; simp [f, RI.c_def]; ring
    have hw_fn : (fun t ↦ (f t).w) = fun t ↦ (2 - Real.cos (2 * t)) / 2 := by
      ext t
      simp only [f, RI.w_def]
      linarith [Real.cos_two_mul t, Real.sin_sq_add_cos_sq t]
    have hc_deriv : HasDerivAt (fun t ↦ (f t).c) (x + Real.sin (2 * x)) x := by
      rw [hc_fn]
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x := by
        have hfn : (fun t : ℝ ↦ Real.sin t ^ 2) = Real.sin ^ 2 := rfl
        rw [hfn]
        simpa using (hasDerivAt_sin x).pow 2
      have hsum := (h1.add_const (1 / 2 : ℝ)).add h2
      convert hsum using 1
      rw [Real.sin_two_mul]
    have hw_deriv : HasDerivAt (fun t ↦ (f t).w) (Real.sin (2 * x)) x := by
      rw [hw_fn]
      have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
        (hasDerivAt_cos (2 * x)).comp x h2x
      have hd := ((hasDerivAt_const x (2 : ℝ)).sub hcos).div_const 2
      convert hd using 1
      ring
    have hd_RI := hasDerivWithinAt_ri_of_c_w (s := Set.univ)
      hc_deriv.hasDerivWithinAt hw_deriv.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at hd_RI
    have hcos_pos : (f x).w = (2 - Real.cos (2 * x)) / 2 := congrFun hw_fn x
    have hcos_ne : 2 - Real.cos (2 * x) ≠ 0 := by linarith [Real.cos_le_one (2 * x)]
    have hdiv_eq :
        Real.sin (2 * x) / (f x).w = 2 * Real.sin (2 * x) / (2 - Real.cos (2 * x)) := by
      rw [hcos_pos]
      field_simp [hcos_ne]
    rw [hdiv_eq] at hd_RI
    exact ⟨hd_RI, rfl, rfl⟩
  have hgh : ∀ t : ℝ, HasGHDerivWithinAt f
      ⟨min t (t + 2 * Real.sin (2 * t)), max t (t + 2 * Real.sin (2 * t)), min_le_max⟩
      (Set.Icc 0 (2 * Real.pi)) t := fun t ↦ by
    have hlo : HasDerivWithinAt (fun u ↦ (f u).lo) t (Set.Icc 0 (2 * Real.pi)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hd.hasDerivWithinAt
    have hhi : HasDerivWithinAt (fun u ↦ (f u).hi) (t + 2 * Real.sin (2 * t))
        (Set.Icc 0 (2 * Real.pi)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).const_add 1
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 * Real.sin u ^ 2)
          (2 * (2 * Real.sin t * Real.cos t)) t := by
        have hfn : (fun u : ℝ ↦ Real.sin u ^ 2) = Real.sin ^ 2 := rfl
        simpa [hfn] using ((hasDerivAt_sin t).pow 2).const_mul 2
      have hsum := h1.add h2
      convert hsum.hasDerivWithinAt using 1
      rw [Real.sin_two_mul]
    exact hasGHDerivWithinAt_of_endpoints hlo hhi
  refine ⟨hnew, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hs : 0 ≤ Real.sin (2 * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    convert hgh t using 1
    ext <;> simp [min_eq_left (by linarith : t ≤ t + 2 * Real.sin (2 * t)),
      max_eq_right (by linarith : t ≤ t + 2 * Real.sin (2 * t))]
  · intro t ht
    have hs : Real.sin (2 * t) ≤ 0 := by
      rw [← neg_neg (Real.sin (2 * t)), ← Real.sin_sub_pi]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2]))
    convert hgh t using 1
    ext <;> simp [min_eq_right (by linarith : t + 2 * Real.sin (2 * t) ≤ t),
      max_eq_left (by linarith : t + 2 * Real.sin (2 * t) ≤ t)]
  · intro t ht
    have hs : 0 ≤ Real.sin (2 * t) := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    convert hgh t using 1
    ext <;> simp [min_eq_left (by linarith : t ≤ t + 2 * Real.sin (2 * t)),
      max_eq_right (by linarith : t ≤ t + 2 * Real.sin (2 * t))]
  · intro t ht
    have hs : Real.sin (2 * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi, ← neg_neg (Real.sin (2 * t - 2 * Real.pi)), ← Real.sin_sub_pi]
      exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2]))
    convert hgh t using 1
    ext <;> simp [min_eq_right (by linarith : t + 2 * Real.sin (2 * t) ≤ t),
      max_eq_left (by linarith : t + 2 * Real.sin (2 * t) ≤ t)]
  · convert hgh (Real.pi / 2) using 1
    ext <;> simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · convert hgh Real.pi using 1
    ext <;> simp
  · have hsin3 : Real.sin (2 * (3 * Real.pi / 2)) = 0 := by
      rw [show (2 : ℝ) * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi]
    convert hgh (3 * Real.pi / 2) using 1
    ext <;> simp [hsin3]
  · rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rw [show (2 : ℝ) * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi]
    norm_num
  · rw [show (2 : ℝ) * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
    norm_num
  · rw [show (2 : ℝ) * (7 * Real.pi / 4) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi,
      Real.cos_pi_div_two, Real.sin_pi]
    norm_num

end

end Papers.arxiv_2511_21696
