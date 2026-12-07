module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. E. M. Janssen, "Analysis of
   quantities determining the critical inverse temperature in the annealed Potts model with
   Pareto vertex weights", arXiv:2508.21409 (v3), https://arxiv.org/abs/2508.21409. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21409.ParetoRoots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Simple and Sharpened Upper Bounds for $t_c$, $t_c'$, and $t_c''$

Formalization of Sections 4–5 and Appendix A of A. J. E. M. Janssen, *Analysis of quantities
determining the critical inverse temperature in the annealed Potts model with Pareto vertex
weights* (`arXiv:2508.21409v3`).

## Main declarations

* `sec4ConvexWeight`, `paretoD_convexity_lower_bound`: convexity lower bound for
  $(q - 1) D(\alpha \ln(q - 1))$ (`\ref{e40}`–`\ref{e44}`).
* `paretoTc_lt_two_log`, `paretoTcPrime_lt_three_halves_log`, `paretoTcDoublePrime_lt_log`,
  `deriv_deriv_paretoK_log_pos`: simple upper bounds $t_c < 2\ln(q - 1)$,
  $t_c' < \frac{3}{2}\ln(q - 1)$, and $t_c'' < \ln(q - 1)$ (`\ref{e20}`, `\ref{e38}`–`\ref{e59}`).
* `annealedK_two_log_eq_newton_ratio`, `paretoTc_lt_sharpened`: first Newton-step identity at
  $2\ln(q - 1)$ and sharpened bound $t_c < 2\frac{\tau - 2}{\tau - 1}\ln(q - 1)$
  (`\ref{e22}`–`\ref{e23}`, `\ref{e60}`–`\ref{e65}`).
* `homogPsi`, `homogTcPrime`, `homogPsi_sub_one_pos`, `homogPsi_rpow_three_halves_neg`,
  `homogTcPrime_spec`: homogeneous derivative root $T = t_{H,c}' \in
  (\ln(q - 1), \frac{3}{2}\ln(q - 1))$
  (`\ref{e25}`, `\ref{e69}`–`\ref{e76}`, `\ref{a1}`–`\ref{a6}`).
* `deriv_paretoK_newton_ratio_at_homogTcPrime`, `paretoTcPrime_lt_homogTcPrime`: Newton ratio
  $\mathcal{K}'(T) / \mathcal{K}''(T) = T / (\tau - 2)$ and sharpened bound $t_c' < T$
  (`\ref{e26}`–`\ref{e27}`, `\ref{e66}`–`\ref{e67}`, `\ref{e77}`–`\ref{e78}`).

## Source correspondence

* `2026juliArxiv.tex` (`arXiv:2508.21409v3`), Section 4
  (`\ref{e20}`, `\ref{e38}`–`\ref{e59}`), Section 5 (`\ref{e22}`–`\ref{e28}`,
  `\ref{e60}`–`\ref{e78}`), and Appendix A (`\ref{a1}`–`\ref{a6}`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2508_21409

/-! ### Auxiliary Calculus Helpers -/

private lemma strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
  exact hpos x hx

private lemma inv_exp_add_one_strict_tangent {z₀ z : ℝ} (hz₀ : 0 ≤ z₀) (hz : z₀ < z) :
    1 / (Real.exp z₀ + 1) + (-Real.exp z₀ / (Real.exp z₀ + 1) ^ 2) * (z - z₀) <
      1 / (Real.exp z + 1) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (Real.exp x + 1)
  let g' : ℝ → ℝ := fun x ↦ -Real.exp x / (Real.exp x + 1) ^ 2
  let g'' : ℝ → ℝ := fun x ↦ Real.exp x * (Real.exp x - 1) / (Real.exp x + 1) ^ 3
  have hd1 : ∀ x ∈ Icc z₀ z, HasDerivAt g (g' x) x := by
    intro x _
    have hden : Real.exp x + 1 ≠ 0 := by linarith [Real.exp_pos x]
    convert ((Real.hasDerivAt_exp x).add_const 1).inv hden using 1
    ext u; simp [g, div_eq_mul_inv]
  have hd2 : ∀ x ∈ Icc z₀ z, HasDerivAt g' (g'' x) x := by
    intro x _
    have hden : Real.exp x + 1 ≠ 0 := by linarith [Real.exp_pos x]
    have hd := (Real.hasDerivAt_exp x).neg.div (((Real.hasDerivAt_exp x).add_const 1).pow 2)
      (pow_ne_zero 2 hden)
    convert hd using 1; dsimp [g'']; field_simp; ring
  have hg'_mono : StrictMonoOn g' (Icc z₀ z) := by
    refine strictMonoOn_of_hasDerivAt_pos hd2 fun x hx ↦ ?_
    have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr (lt_of_le_of_lt hz₀ hx.1)
    have hden : 0 < Real.exp x + 1 := by linarith
    dsimp [g'']; positivity
  let h : ℝ → ℝ := fun x ↦ g x - g z₀ - g' z₀ * (x - z₀)
  let h' : ℝ → ℝ := fun x ↦ g' x - g' z₀
  have hh_deriv : ∀ x ∈ Icc z₀ z, HasDerivAt h (h' x) x := by
    intro x hx
    have hlin : HasDerivAt (fun u ↦ g' z₀ * (u - z₀)) (g' z₀ * 1) x :=
      ((hasDerivAt_id x).sub_const z₀).const_mul (g' z₀)
    convert ((hd1 x hx).sub_const (g z₀)).sub hlin using 1; dsimp [h']; ring
  have hh_mono : StrictMonoOn h (Icc z₀ z) := by
    refine strictMonoOn_of_hasDerivAt_pos hh_deriv fun x hx ↦ ?_
    have hlt := hg'_mono ⟨le_rfl, hz.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    dsimp [h']; linarith
  have hgt := hh_mono ⟨le_rfl, hz.le⟩ ⟨hz.le, le_rfl⟩ hz
  dsimp [h, g, g'] at hgt; linarith

/-! ### Section 4: Convexity Lower Bound (`\ref{e40}`–`\ref{e44}`) -/

/-- Auxiliary weight function $f(w) = ((q - 1)^{\alpha w - 1} + 1)^{-1}$ (`\ref{e41}`). -/
noncomputable def sec4ConvexWeight (α q w : ℝ) : ℝ :=
  1 / ((q - 1) ^ (α * w - 1) + 1)

/-- First derivative of $f(w) = ((q - 1)^{\alpha w - 1} + 1)^{-1}$ at $w = 1$ (`\ref{e41}`,
`\ref{e46}`, `\ref{e51}`, `\ref{e58}`). -/
theorem deriv_sec4ConvexWeight_one {α q : ℝ} (hq : 2 < q) :
    deriv (sec4ConvexWeight α q) 1 =
      -α * (q - 1) ^ (α - 1) * Real.log (q - 1) / ((q - 1) ^ (α - 1) + 1) ^ 2 := by
  have hq1 : 0 < q - 1 := by linarith
  have hpow_eq : ∀ w : ℝ, (q - 1) ^ (α * w - 1) = Real.exp ((α * w - 1) * Real.log (q - 1)) :=
    fun w ↦ by rw [Real.rpow_def_of_pos hq1, mul_comm]
  have hden1 : (q - 1) ^ (α - 1) + 1 ≠ 0 := by
    have := Real.rpow_pos_of_pos hq1 (α - 1); linarith
  have hd_lin : HasDerivAt (fun w ↦ (α * w - 1) * Real.log (q - 1))
      (α * 1 * Real.log (q - 1)) 1 :=
    (((hasDerivAt_id (1 : ℝ)).const_mul α).sub_const 1).mul_const (Real.log (q - 1))
  have hd_exp : HasDerivAt (fun w ↦ (q - 1) ^ (α * w - 1) + 1)
      (Real.exp ((α * 1 - 1) * Real.log (q - 1)) * (α * 1 * Real.log (q - 1))) 1 := by
    convert (hd_lin.exp).add_const (1 : ℝ) using 1
    ext w; rw [hpow_eq w]
  have hd := hd_exp.inv (by simpa using hden1)
  have hd' : HasDerivAt (sec4ConvexWeight α q)
      (-α * (q - 1) ^ (α - 1) * Real.log (q - 1) / ((q - 1) ^ (α - 1) + 1) ^ 2) 1 := by
    convert hd using 1
    · ext w; simp [sec4ConvexWeight, div_eq_mul_inv]
    · have hp1 : Real.exp ((α * 1 - 1) * Real.log (q - 1)) = (q - 1) ^ (α - 1) := by
        rw [← hpow_eq 1, mul_one]
      rw [hp1]; field_simp
  exact hd'.deriv

private lemma paretoD_integrand_mul_sub_one {τ q α w : ℝ} (hq : 2 < q) :
    (q - 1) * (w ^ (-τ + 1) / (Real.exp (α * Real.log (q - 1) * w) + q - 1)) =
      w ^ (-τ + 1) * sec4ConvexWeight α q w := by
  have hq1 : 0 < q - 1 := by linarith
  dsimp only [sec4ConvexWeight]
  have hexp_eq : Real.exp (α * Real.log (q - 1) * w) = (q - 1) ^ (α * w - 1) * (q - 1) := by
    have he : α * Real.log (q - 1) * w = Real.log (q - 1) * (α * w - 1) + Real.log (q - 1) := by
      ring
    rw [he, Real.exp_add, ← Real.rpow_def_of_pos hq1, Real.exp_log hq1]
  have hden1 : (q - 1) ^ (α * w - 1) + 1 ≠ 0 := by
    have := Real.rpow_pos_of_pos hq1 (α * w - 1); linarith
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  have hden2 : (q - 1) ^ (α * w - 1) * (q - 1) + q - 1 =
      (q - 1) * ((q - 1) ^ (α * w - 1) + 1) := by ring
  rw [hexp_eq, hden2]; field_simp

/-- Convexity lower bound for $(q - 1) D(\alpha \ln(q - 1))$ (`\ref{e40}`–`\ref{e44}`): for
$\tau \ge 4$, $q > 2$, and $\alpha \ge 1$,
$$(q - 1) D(\alpha \ln(q - 1)) > \frac{f(1)}{\tau - 2} + \frac{f'(1)}{(\tau - 2)(\tau - 3)}.$$ -/
theorem paretoD_convexity_lower_bound {τ q α : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) (hα : 1 ≤ α) :
    sec4ConvexWeight α q 1 / (τ - 2) +
        deriv (sec4ConvexWeight α q) 1 / ((τ - 2) * (τ - 3)) <
      (q - 1) * paretoD τ q (α * Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have ht_nonneg : 0 ≤ α * Real.log (q - 1) := by positivity
  have hpow : Real.log (q - 1) * (α - 1) = (α - 1) * Real.log (q - 1) := mul_comm _ _
  let f1 : ℝ := sec4ConvexWeight α q 1
  let f1' : ℝ := deriv (sec4ConvexWeight α q) 1
  have hf1_eq : f1 = 1 / (Real.exp ((α - 1) * Real.log (q - 1)) + 1) := by
    dsimp [f1, sec4ConvexWeight]; rw [Real.rpow_def_of_pos hq1]; simp only [mul_one, hpow]
  have hf1'_eq : f1' =
      (-Real.exp ((α - 1) * Real.log (q - 1)) /
        (Real.exp ((α - 1) * Real.log (q - 1)) + 1) ^ 2) * (α * Real.log (q - 1)) := by
    dsimp [f1']; rw [deriv_sec4ConvexWeight_one hq, Real.rpow_def_of_pos hq1]
    have hden : Real.exp ((α - 1) * Real.log (q - 1)) + 1 ≠ 0 := by positivity
    simp only [hpow]; field_simp
  have hpointwise : ∀ w > 1, f1 + f1' * (w - 1) < sec4ConvexWeight α q w := by
    intro w hw
    have hz₀ : 0 ≤ (α - 1) * Real.log (q - 1) := mul_nonneg (by linarith) hlog_pos.le
    have hz_lt : (α - 1) * Real.log (q - 1) < (α * w - 1) * Real.log (q - 1) :=
      mul_lt_mul_of_pos_right (by nlinarith) hlog_pos
    have htan := inv_exp_add_one_strict_tangent hz₀ hz_lt
    have hpow_w : Real.log (q - 1) * (α * w - 1) = (α * w - 1) * Real.log (q - 1) := mul_comm _ _
    have hfw :
        sec4ConvexWeight α q w = 1 / (Real.exp ((α * w - 1) * Real.log (q - 1)) + 1) := by
      dsimp [sec4ConvexWeight]; rw [Real.rpow_def_of_pos hq1]; simp only [hpow_w]
    have hdiff : (α * w - 1) * Real.log (q - 1) - (α - 1) * Real.log (q - 1) =
        (α * Real.log (q - 1)) * (w - 1) := by ring
    rw [hf1_eq, hf1'_eq, hfw]; rw [hdiff] at htan; linarith
  have hcongr_lhs : EqOn
      (fun w ↦ (q - 1) * (w ^ (-τ + 1) / (Real.exp (α * Real.log (q - 1) * w) + q - 1)))
      (fun w ↦ w ^ (-τ + 1) * sec4ConvexWeight α q w) (Ioi (1 : ℝ)) :=
    fun _ _ ↦ paretoD_integrand_mul_sub_one hq
  have hlhs_eq : (q - 1) * paretoD τ q (α * Real.log (q - 1)) =
      ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) * sec4ConvexWeight α q w := by
    calc
      (q - 1) * paretoD τ q (α * Real.log (q - 1))
        = (q - 1) * ∫ w in Ioi (1 : ℝ),
            w ^ (-τ + 1) / (Real.exp (α * Real.log (q - 1) * w) + q - 1) := rfl
      _ = ∫ w in Ioi (1 : ℝ),
            (q - 1) * (w ^ (-τ + 1) / (Real.exp (α * Real.log (q - 1) * w) + q - 1)) :=
          (integral_const_mul _ _).symm
      _ = ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) * sec4ConvexWeight α q w :=
          setIntegral_congr_fun measurableSet_Ioi hcongr_lhs
  have hint_lhs :
      IntegrableOn (fun w ↦ w ^ (-τ + 1) * sec4ConvexWeight α q w) (Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun
      ((integrableOn_paretoD (by linarith : 2 < τ) hq ht_nonneg).const_mul (q - 1))
      hcongr_lhs measurableSet_Ioi
  have hint_p1 : IntegrableOn (fun w : ℝ ↦ w ^ (-τ + 1)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one
  have hint_p2 : IntegrableOn (fun w : ℝ ↦ w ^ (-τ + 2)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (a := -τ + 2) (by linarith) zero_lt_one
  have hcongr_rhs : EqOn (fun w : ℝ ↦ (f1 - f1') * w ^ (-τ + 1) + f1' * w ^ (-τ + 2))
      (fun w ↦ w ^ (-τ + 1) * (f1 + f1' * (w - 1))) (Ioi (1 : ℝ)) := by
    intro w hw
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hpow2 : w ^ (-τ + 2) = w ^ (-τ + 1) * w := by
      have he : -τ + 2 = (-τ + 1) + 1 := by ring
      rw [he, Real.rpow_add hw0, Real.rpow_one]
    dsimp only; rw [hpow2]; ring
  have hint_rhs :
      IntegrableOn (fun w ↦ w ^ (-τ + 1) * (f1 + f1' * (w - 1))) (Ioi (1 : ℝ)) :=
    IntegrableOn.congr_fun ((hint_p1.const_mul (f1 - f1')).add (hint_p2.const_mul f1'))
      hcongr_rhs measurableSet_Ioi
  have hrhs_eq : ∫ w in Ioi (1 : ℝ), w ^ (-τ + 1) * (f1 + f1' * (w - 1)) =
      f1 / (τ - 2) + f1' / ((τ - 2) * (τ - 3)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_rhs.symm,
      integral_add (hint_p1.const_mul (f1 - f1')) (hint_p2.const_mul f1'),
      integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -τ + 1) (by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (a := -τ + 2) (by linarith) zero_lt_one, one_rpow, one_rpow]
    have h1 : -τ + 1 + 1 ≠ 0 := by linarith
    have h2 : -τ + 2 + 1 ≠ 0 := by linarith
    have hτ2 : τ - 2 ≠ 0 := by linarith
    have hτ3 : τ - 3 ≠ 0 := by linarith
    field_simp; ring
  change f1 / (τ - 2) + f1' / ((τ - 2) * (τ - 3)) < (q - 1) * paretoD τ q (α * Real.log (q - 1))
  rw [hlhs_eq, ← hrhs_eq, ← sub_pos, ← integral_sub hint_lhs hint_rhs,
    setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (1 : ℝ) ⊆ Function.support
        (fun w ↦ w ^ (-τ + 1) * sec4ConvexWeight α q w -
          w ^ (-τ + 1) * (f1 + f1' * (w - 1))) := by
      intro w hw
      have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
      have hpos : 0 < w ^ (-τ + 1) * sec4ConvexWeight α q w -
          w ^ (-τ + 1) * (f1 + f1' * (w - 1)) := by
        rw [← mul_sub]
        exact mul_pos (Real.rpow_pos_of_pos hw0 _) (sub_pos.mpr (hpointwise w (mem_Ioi.mp hw)))
      exact hpos.ne'
    calc
      (0 : ℝ≥0∞) < volume (Ioi (1 : ℝ)) := by simp
      _ ≤ volume (Function.support _ ∩ Ioi (1 : ℝ)) := measure_mono (subset_inter hsub Subset.rfl)
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with w hw
    have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    dsimp only [Pi.zero_apply]; rw [sub_nonneg]
    exact mul_le_mul_of_nonneg_left (hpointwise w (mem_Ioi.mp hw)).le (Real.rpow_nonneg hw0.le _)
  · exact hint_lhs.sub hint_rhs

/-! ### Section 4: Simple Upper Bounds for $t_c$, $t_c'$, and $t_c''$
(`\ref{e20}`, `\ref{e38}`–`\ref{e59}`) -/

private lemma sq_sub_one_sub_two_mul_log_pos {x : ℝ} (hx : 1 < x) :
    0 < x ^ 2 - 1 - 2 * x * Real.log x := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 - 1 - 2 * u * Real.log u
  let g' : ℝ → ℝ := fun u ↦ 2 * u - 2 * Real.log u - 2
  let g'' : ℝ → ℝ := fun u ↦ 2 - 2 / u
  have hd1 : ∀ u ∈ Icc (1 : ℝ) x, HasDerivAt g (g' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hd := (((hasDerivAt_pow 2 u).sub_const 1).sub
      (((hasDerivAt_id u).const_mul 2).mul (Real.hasDerivAt_log hu0)))
    convert hd using 1
    · ext s; simp [g]
    · dsimp [g']; field_simp; ring
  have hd2 : ∀ u ∈ Icc (1 : ℝ) x, HasDerivAt g' (g'' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hd := (((hasDerivAt_id u).const_mul 2).sub
      ((Real.hasDerivAt_log hu0).const_mul 2)).sub_const 2
    convert hd using 1
    · ext s; simp [g']
    · dsimp [g'']; field_simp
  have hg'_mono : StrictMonoOn g' (Icc (1 : ℝ) x) := by
    refine strictMonoOn_of_hasDerivAt_pos hd2 fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.1]
    dsimp [g'']; rw [sub_pos, div_lt_iff₀ hu0]; linarith [hu.1]
  have hg_mono : StrictMonoOn g (Icc (1 : ℝ) x) := by
    refine strictMonoOn_of_hasDerivAt_pos hd1 fun u hu ↦ ?_
    have hlt := hg'_mono ⟨le_rfl, hx.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hg'1 : g' 1 = 0 := by simp [g']
    linarith
  have hgt := hg_mono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  have hg1 : g 1 = 0 := by simp [g]
  linarith

/-- Evaluation of $\mathcal{K}(2 \ln(q - 1))$ (`\ref{e45}`) for $\tau \ge 4$, $q > 2$. -/
theorem paretoK_two_log_eq {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    annealedK (paretoWeightMeasure τ) q (2 * Real.log (q - 1)) =
      Real.log (q - 1) * (1 / (τ - 1) - 1 / q +
        ((τ - 2) * (τ - 3) / (τ - 1)) * (q - 1) *
          paretoD τ q (2 * Real.log (q - 1))) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  rw [paretoK_eq hτ hq (by positivity)]
  have hexp : Real.exp (2 * Real.log (q - 1)) = (q - 1) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hq1, sq]
  have hquot : (Real.exp (2 * Real.log (q - 1)) + q - 1) / q = q - 1 := by
    rw [hexp]; field_simp; ring
  rw [hquot]; field_simp; ring

/-- Positivity $\mathcal{K}(2 \ln(q - 1)) > 0$ (`\ref{e39}`, `\ref{e48}`) for $\tau \ge 4$,
$q > 2$. -/
theorem paretoK_two_log_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < annealedK (paretoWeightMeasure τ) q (2 * Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hτ1 : 0 < τ - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have hconv := paretoD_convexity_lower_bound hτ hq (by norm_num : (1 : ℝ) ≤ 2)
  rw [deriv_sec4ConvexWeight_one hq] at hconv
  dsimp [sec4ConvexWeight] at hconv
  norm_num at hconv
  rw [paretoK_two_log_eq hτ hq]
  have hmul_conv : ((τ - 3) / (τ - 1)) * (1 / q) +
      (1 / (τ - 1)) * (-2 * (q - 1) * Real.log (q - 1) / q ^ 2) <
      ((τ - 2) * (τ - 3) / (τ - 1)) * (q - 1) *
        paretoD τ q (2 * Real.log (q - 1)) := by
    have h1 := mul_lt_mul_of_pos_left hconv (by positivity : 0 < (τ - 2) * (τ - 3) / (τ - 1))
    have hτ1_ne : τ - 1 ≠ 0 := hτ1.ne'
    have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
    have hτ3_ne : τ - 3 ≠ 0 := hτ3.ne'
    convert h1 using 1 <;> field_simp
  have hnum : 0 < (q - 1) ^ 2 - 1 - 2 * (q - 1) * Real.log (q - 1) :=
    sq_sub_one_sub_two_mul_log_pos (by linarith)
  have hid : 1 / (τ - 1) - 1 / q +
      (((τ - 3) / (τ - 1)) * (1 / q) +
        (1 / (τ - 1)) * (-2 * (q - 1) * Real.log (q - 1) / q ^ 2)) =
      ((q - 1) ^ 2 - 1 - 2 * (q - 1) * Real.log (q - 1)) / ((τ - 1) * q ^ 2) := by
    have hτ1_ne : τ - 1 ≠ 0 := hτ1.ne'
    field_simp; ring
  have hpos_div : 0 < ((q - 1) ^ 2 - 1 - 2 * (q - 1) * Real.log (q - 1)) /
      ((τ - 1) * q ^ 2) := by positivity
  exact mul_pos hlog_pos (by linarith)

/-- Simple upper bound $t_c < 2 \ln(q - 1)$ (`\ref{e20}`, `\ref{e38}`) for $\tau \ge 4$, $q > 2$. -/
theorem paretoTc_lt_two_log {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTc τ q < 2 * Real.log (q - 1) := by
  have ht_pos : 0 < 2 * Real.log (q - 1) := by
    have := Real.log_pos (by linarith : 1 < q - 1); positivity
  exact (paretoK_pos_iff hτ hq ht_pos).mp (paretoK_two_log_pos hτ hq)

private noncomputable def sec4Varphi (y : ℝ) : ℝ :=
  y ^ 2 * (1 + y) ^ 2 - (1 + y) * (1 + y ^ 2) - 3 * y * (1 + y ^ 2) * Real.log y

private lemma sec4Varphi_pos {y : ℝ} (hy : 1 < y) : 0 < sec4Varphi y := by
  let v1 : ℝ → ℝ := fun u ↦ 4 * u ^ 3 - 4 - 3 * (1 + 3 * u ^ 2) * Real.log u
  let v2 : ℝ → ℝ := fun u ↦ 12 * u ^ 2 - 9 * u - 3 / u - 18 * u * Real.log u
  let v3 : ℝ → ℝ := fun u ↦ 24 * u - 27 + 3 / u ^ 2 - 18 * Real.log u
  let v4 : ℝ → ℝ := fun u ↦ 24 - 18 / u - 6 / u ^ 3
  have hd1 : ∀ u ∈ Icc (1 : ℝ) y, HasDerivAt sec4Varphi (v1 u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have h_a := (hasDerivAt_pow 2 u).mul (((hasDerivAt_id u).const_add 1).pow 2)
    have h_b := ((hasDerivAt_id u).const_add 1).mul ((hasDerivAt_pow 2 u).const_add 1)
    have h_c := (((hasDerivAt_id u).const_mul 3).mul ((hasDerivAt_pow 2 u).const_add 1)).mul
      (Real.hasDerivAt_log hu0)
    exact ((h_a.sub h_b).sub h_c).congr_deriv (by dsimp [v1]; field_simp; ring)
  have hd2 : ∀ u ∈ Icc (1 : ℝ) y, HasDerivAt v1 (v2 u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hd := (((hasDerivAt_pow 3 u).const_mul 4).sub_const 4).sub
      ((((((hasDerivAt_pow 2 u).const_mul 3).const_add 1).const_mul 3).mul
        (Real.hasDerivAt_log hu0)))
    exact hd.congr_deriv (by dsimp [v2]; field_simp; ring)
  have hd3 : ∀ u ∈ Icc (1 : ℝ) y, HasDerivAt v2 (v3 u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hinv : HasDerivAt (fun s : ℝ ↦ 3 / s) (-(3 / u ^ 2)) u := by
      have h := ((hasDerivAt_id u).inv hu0).const_mul 3
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · simp only [id_eq]; field_simp
    have hd := (((((hasDerivAt_pow 2 u).const_mul 12).sub
      ((hasDerivAt_id u).const_mul 9)).sub hinv).sub
      (((hasDerivAt_id u).const_mul 18).mul (Real.hasDerivAt_log hu0)))
    exact hd.congr_deriv (by dsimp [v3]; field_simp; ring)
  have hd4 : ∀ u ∈ Icc (1 : ℝ) y, HasDerivAt v3 (v4 u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hinv2 : HasDerivAt (fun s : ℝ ↦ 3 / s ^ 2) (-6 / u ^ 3) u := by
      have h := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu0)).const_mul 3
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · field_simp; ring
    have hd := (((((hasDerivAt_id u).const_mul 24).sub_const 27).add hinv2).sub
      ((Real.hasDerivAt_log hu0).const_mul 18))
    exact hd.congr_deriv (by dsimp [v4]; field_simp; ring)
  have hv3_mono : StrictMonoOn v3 (Icc (1 : ℝ) y) := by
    refine strictMonoOn_of_hasDerivAt_pos hd4 fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 : 18 / u < 18 := by rw [div_lt_iff₀ hu0]; linarith [hu.1]
    have h2 : 6 / u ^ 3 < 6 := by
      have hu3 : 1 < u ^ 3 := one_lt_pow₀ hu.1 (by decide)
      rw [div_lt_iff₀ (by positivity)]; linarith
    dsimp [v4]; linarith
  have hv2_mono : StrictMonoOn v2 (Icc (1 : ℝ) y) := by
    refine strictMonoOn_of_hasDerivAt_pos hd3 fun u hu ↦ ?_
    have hlt := hv3_mono ⟨le_rfl, hy.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hv3_1 : v3 1 = 0 := by norm_num [v3]
    linarith
  have hv1_mono : StrictMonoOn v1 (Icc (1 : ℝ) y) := by
    refine strictMonoOn_of_hasDerivAt_pos hd2 fun u hu ↦ ?_
    have hlt := hv2_mono ⟨le_rfl, hy.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hv2_1 : v2 1 = 0 := by norm_num [v2]
    linarith
  have hv_mono : StrictMonoOn sec4Varphi (Icc (1 : ℝ) y) := by
    refine strictMonoOn_of_hasDerivAt_pos hd1 fun u hu ↦ ?_
    have hlt := hv1_mono ⟨le_rfl, hy.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hv1_1 : v1 1 = 0 := by norm_num [v1]
    linarith
  have hgt := hv_mono ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy
  have hv0 : sec4Varphi 1 = 0 := by norm_num [sec4Varphi]
  linarith

/-- Positivity $\mathcal{K}'(\frac{3}{2}\ln(q - 1)) > 0$ (`\ref{e39}`, `\ref{e49}`–`\ref{e55}`) for
$\tau \ge 4$, $q > 2$. -/
theorem deriv_paretoK_three_halves_log_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < deriv (annealedK (paretoWeightMeasure τ) q) ((3 / 2) * Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have ht_pos : 0 < (3 / 2) * Real.log (q - 1) := by positivity
  let y : ℝ := (q - 1) ^ ((1 : ℝ) / 2)
  have hy_gt : 1 < y := Real.one_lt_rpow (by linarith) (by norm_num)
  have hy_pos : 0 < y := by linarith
  have hy_sq : y ^ 2 = q - 1 := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq1.le]; norm_num
  have hq_eq : q = 1 + y ^ 2 := by linarith
  have hlogy : Real.log (q - 1) = 2 * Real.log y := by
    rw [← hy_sq, Real.log_pow]; push_cast; ring
  have hexp_eq : Real.exp ((3 / 2) * Real.log (q - 1)) = y ^ 3 := by
    dsimp [y]; rw [mul_comm, ← Real.rpow_def_of_pos hq1, ← Real.rpow_natCast,
      ← Real.rpow_mul hq1.le]; norm_num
  have hconv := paretoD_convexity_lower_bound hτ hq (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rw [deriv_sec4ConvexWeight_one hq] at hconv
  dsimp [sec4ConvexWeight] at hconv
  norm_num at hconv
  change (y + 1)⁻¹ / (τ - 2) + -(3 / 2 * y * Real.log (q - 1)) / (y + 1) ^ 2 /
      ((τ - 2) * (τ - 3)) < (q - 1) * paretoD τ q (3 / 2 * Real.log (q - 1)) at hconv
  rw [(hasDerivAt_paretoK hτ hq ht_pos).deriv, hexp_eq]
  have hden_eq : y ^ 3 + q - 1 = y ^ 2 * (1 + y) := by linarith
  have hy1_ne : 1 + y ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
  have hτ3_ne : τ - 3 ≠ 0 := hτ3.ne'
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  have hmul_conv : (τ - 3) * (1 / (y + 1)) +
      (-(3 / 2) * y * Real.log (q - 1) / (y + 1) ^ 2) <
      (τ - 2) * (τ - 3) * paretoD τ q ((3 / 2) * Real.log (q - 1)) * (q - 1) := by
    have h1 := mul_lt_mul_of_pos_left hconv (by positivity : 0 < (τ - 2) * (τ - 3))
    convert h1 using 1 <;> field_simp
  have hphi_pos : 0 < sec4Varphi y := sec4Varphi_pos hy_gt
  have hscale : (q - 1) * (1 / q - (τ - 2) / (y ^ 3 + q - 1) +
      (τ - 2) * (τ - 3) * paretoD τ q ((3 / 2) * Real.log (q - 1))) =
      (q - 1) / q - (τ - 2) / (1 + y) +
        (τ - 2) * (τ - 3) * paretoD τ q ((3 / 2) * Real.log (q - 1)) * (q - 1) := by
    rw [hden_eq, ← hy_sq]; field_simp
  have hlow : (q - 1) / q - (τ - 2) / (1 + y) +
      ((τ - 3) * (1 / (y + 1)) +
        (-(3 / 2) * y * Real.log (q - 1) / (y + 1) ^ 2)) =
      sec4Varphi y / ((1 + y ^ 2) * (1 + y) ^ 2) := by
    rw [hlogy, hq_eq]; dsimp [sec4Varphi]
    have hy2_ne : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hdiv_pos : 0 < sec4Varphi y / ((1 + y ^ 2) * (1 + y) ^ 2) := by positivity
  have hprod_pos : 0 < (q - 1) * (1 / q - (τ - 2) / (y ^ 3 + q - 1) +
      (τ - 2) * (τ - 3) * paretoD τ q ((3 / 2) * Real.log (q - 1))) := by linarith
  have hinner := pos_of_mul_pos_right hprod_pos hq1.le
  positivity

/-- Simple upper bound $t_c' < \frac{3}{2} \ln(q - 1)$ (`\ref{e20}`, `\ref{e38}`) for
$\tau \ge 4$, $q > 2$. -/
theorem paretoTcPrime_lt_three_halves_log {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTcPrime τ q < (3 / 2) * Real.log (q - 1) := by
  have ht_pos : 0 < (3 / 2) * Real.log (q - 1) := by
    have := Real.log_pos (by linarith : 1 < q - 1); positivity
  exact (deriv_paretoK_pos_iff hτ hq ht_pos).mp (deriv_paretoK_three_halves_log_pos hτ hq)

/-- Positivity $\mathcal{K}''(\ln(q - 1)) > 0$ (`\ref{e39}`, `\ref{e56}`–`\ref{e59}`) for
$\tau \ge 4$, $q > 2$. -/
theorem deriv_deriv_paretoK_log_pos {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    0 < deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hτ2 : 0 < τ - 2 := by linarith
  have hτ3 : 0 < τ - 3 := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have hconv := paretoD_convexity_lower_bound hτ hq le_rfl
  rw [deriv_sec4ConvexWeight_one hq] at hconv
  dsimp [sec4ConvexWeight] at hconv
  norm_num at hconv
  rw [(hasDerivAt_deriv_paretoK hτ hq hlog_pos).deriv, Real.exp_log hq1]
  have hden : q - 1 + q - 1 = 2 * (q - 1) := by ring
  rw [hden]
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  have hτ2_ne : τ - 2 ≠ 0 := hτ2.ne'
  have hτ3_ne : τ - 3 ≠ 0 := hτ3.ne'
  have hlog_ne : Real.log (q - 1) ≠ 0 := hlog_pos.ne'
  have hnum_lt : (1 / 2) * (τ - 3) - (1 / 4) * Real.log (q - 1) <
      (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (Real.log (q - 1)) := by
    have h1 := mul_lt_mul_of_pos_left hconv (by positivity : 0 < (τ - 2) * (τ - 3))
    convert h1 using 1 <;> field_simp; ring
  have hmul_conv : ((1 / 2) * (τ - 3) - (1 / 4) * Real.log (q - 1)) / Real.log (q - 1) <
      (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (Real.log (q - 1)) / Real.log (q - 1) :=
    div_lt_div_of_pos_right hnum_lt hlog_pos
  have hterm : Real.log (q - 1) * (q - 1) / (2 * (q - 1)) ^ 2 =
      Real.log (q - 1) / (4 * (q - 1)) := by field_simp; ring
  have hbr_eq : Real.log (q - 1) * (q - 1) / (2 * (q - 1)) ^ 2 -
      (τ - 3) / (2 * (q - 1)) + (τ - 2) * (τ - 3) * paretoD τ q (Real.log (q - 1)) =
      (Real.log (q - 1) / (q - 1)) * (1 / 4 - (τ - 3) / (2 * Real.log (q - 1)) +
        (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (Real.log (q - 1)) / Real.log (q - 1)) := by
    rw [hterm]; field_simp
  have hid : 1 / 4 - (τ - 3) / (2 * Real.log (q - 1)) +
      ((1 / 2) * (τ - 3) - (1 / 4) * Real.log (q - 1)) / Real.log (q - 1) = 0 := by
    field_simp; ring
  have hbr_pos : 0 < 1 / 4 - (τ - 3) / (2 * Real.log (q - 1)) +
      (τ - 2) * (τ - 3) * (q - 1) * paretoD τ q (Real.log (q - 1)) / Real.log (q - 1) := by
    linarith
  rw [hbr_eq]; positivity

/-- Simple upper bound $t_c'' < \ln(q - 1)$ (`\ref{e20}`, `\ref{e38}`) for $\tau \ge 4$, $q > 2$. -/
theorem paretoTcDoublePrime_lt_log {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTcDoublePrime τ q < Real.log (q - 1) :=
  (paretoTcDoublePrime_spec hτ hq).2.2.1

/-! ### Section 5 & Appendix A: Sharpened Upper Bounds for $t_c$ and $t_c'$
(`\ref{e22}`–`\ref{e28}`, `\ref{e60}`–`\ref{e78}`, `\ref{a1}`–`\ref{a6}`) -/

/-- Exact Newton-step ratio at $2 \ln(q - 1)$ (`\ref{e23}`, `\ref{e64}`) for $\tau \ge 4$,
$q > 2$:
$$\mathcal{K}(2 \ln(q - 1)) = \frac{2 \ln(q - 1)}{\tau - 1} \mathcal{K}'(2 \ln(q - 1)).$$ -/
theorem annealedK_two_log_eq_newton_ratio {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    annealedK (paretoWeightMeasure τ) q (2 * Real.log (q - 1)) =
      (2 * Real.log (q - 1) / (τ - 1)) *
        deriv (annealedK (paretoWeightMeasure τ) q) (2 * Real.log (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have ht_pos : 0 < 2 * Real.log (q - 1) := by
    have := Real.log_pos (by linarith : 1 < q - 1); positivity
  rw [paretoK_two_log_eq hτ hq, (hasDerivAt_paretoK hτ hq ht_pos).deriv]
  have hexp : Real.exp (2 * Real.log (q - 1)) = (q - 1) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hq1, sq]
  have hden : (q - 1) ^ 2 + q - 1 = q * (q - 1) := by ring
  have hq1_ne : q - 1 ≠ 0 := hq1.ne'
  rw [hexp, hden]; field_simp; ring

/-- Sharpened upper bound $t_c < 2 \frac{\tau - 2}{\tau - 1} \ln(q - 1)$ (`\ref{e22}`, `\ref{e65}`)
for $\tau \ge 4$, $q > 2$. -/
theorem paretoTc_lt_sharpened {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTc τ q < 2 * ((τ - 2) / (τ - 1)) * Real.log (q - 1) := by
  let T : ℝ := 2 * Real.log (q - 1)
  let tc : ℝ := paretoTc τ q
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have htc_spec := paretoTc_spec hτ hq
  have htc_pos : 0 < tc := htc_spec.1
  have htc_lt_T : tc < T := paretoTc_lt_two_log hτ hq
  have htc''_lt_tc : paretoTcDoublePrime τ q < tc :=
    lt_trans (paretoTcDoublePrime_lt_paretoTcPrime hτ hq) htc_spec.2.2.1
  let K : ℝ → ℝ := annealedK (paretoWeightMeasure τ) q
  let K' : ℝ → ℝ := deriv K
  let K'' : ℝ → ℝ := deriv K'
  have hK_deriv : ∀ s ∈ Icc tc T, HasDerivAt K (K' s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le htc_pos hs.1
    exact (hasDerivAt_paretoK hτ hq hs0).congr_deriv (hasDerivAt_paretoK hτ hq hs0).deriv.symm
  have hK'_deriv : ∀ s ∈ Icc tc T, HasDerivAt K' (K'' s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le htc_pos hs.1
    exact (hasDerivAt_deriv_paretoK hτ hq hs0).congr_deriv
      (hasDerivAt_deriv_paretoK hτ hq hs0).deriv.symm
  let g : ℝ → ℝ := fun s ↦ K s - K T - K' T * (s - T)
  let g' : ℝ → ℝ := fun s ↦ K' s - K' T
  have hg'_deriv : ∀ s ∈ Icc tc T, HasDerivAt g' (K'' s) s := fun s hs ↦ by
    simpa [g'] using (hK'_deriv s hs).sub_const (K' T)
  have hg'_mono : StrictMonoOn g' (Icc tc T) := by
    refine strictMonoOn_of_hasDerivAt_pos hg'_deriv fun s hs ↦ ?_
    exact (deriv_deriv_paretoK_pos_iff hτ hq (lt_trans htc_pos hs.1)).mpr
      (lt_trans htc''_lt_tc hs.1)
  have hneg_g_deriv : ∀ s ∈ Icc tc T, HasDerivAt (fun u ↦ -g u) (-g' s) s := by
    intro s hs
    have hlin : HasDerivAt (fun u ↦ K' T * (u - T)) (K' T * 1) s :=
      ((hasDerivAt_id s).sub_const T).const_mul (K' T)
    convert (((hK_deriv s hs).sub_const (K T)).sub hlin).neg using 1; dsimp [g']; ring
  have hneg_g_mono : StrictMonoOn (fun u ↦ -g u) (Icc tc T) := by
    refine strictMonoOn_of_hasDerivAt_pos hneg_g_deriv fun s hs ↦ ?_
    have hlt := hg'_mono ⟨hs.1.le, hs.2.le⟩ ⟨htc_lt_T.le, le_rfl⟩ hs.2
    dsimp [g']; linarith
  have hgt := hneg_g_mono ⟨le_rfl, htc_lt_T.le⟩ ⟨htc_lt_T.le, le_rfl⟩ htc_lt_T
  have hKtc : K tc = 0 := htc_spec.2.1
  dsimp [g] at hgt; rw [hKtc] at hgt
  have hKT_pos : 0 < K T := paretoK_two_log_pos hτ hq
  have hK'T_eq : K T = (T / (τ - 1)) * K' T := annealedK_two_log_eq_newton_ratio hτ hq
  have hK'T_pos : 0 < K' T := by
    have hfac : 0 < T / (τ - 1) := by
      have : 0 < τ - 1 := by linarith
      positivity
    rw [hK'T_eq] at hKT_pos; exact pos_of_mul_pos_right hKT_pos hfac.le
  have hmul : K' T * tc < K' T * T - K T := by linarith
  rw [hK'T_eq] at hmul
  have hτ1 : τ - 1 ≠ 0 := by linarith
  have hmul' : K' T * tc < K' T * (2 * ((τ - 2) / (τ - 1)) * Real.log (q - 1)) := by
    dsimp [T] at hmul; convert hmul using 1; field_simp; ring
  exact lt_of_mul_lt_mul_left hmul' hK'T_pos.le

/-- Auxiliary function $\psi(y) = y(1 + \ln y) + q - 1 - \frac{1}{q}(y + q - 1)^2$
characterizing the homogeneous critical derivative root $T = \ln Y$ (`\ref{e71}`). -/
noncomputable def homogPsi (q y : ℝ) : ℝ :=
  y * (1 + Real.log y) + q - 1 - (1 / q) * (y + q - 1) ^ 2

/-- Unfolding lemma for `homogPsi` (`\ref{e71}`). -/
theorem homogPsi_def (q y : ℝ) :
    homogPsi q y = y * (1 + Real.log y) + q - 1 - (1 / q) * (y + q - 1) ^ 2 := rfl

/-- Unique positive solution $T = t_{H,c}'$ of
$\frac{t e^t}{(e^t + q - 1)^2} + \frac{1}{e^t + q - 1} - \frac{1}{q} = 0$, serving as the
sharpened upper bound $t_c' < T < \frac{3}{2} \ln(q - 1)$ (`\ref{e25}`). -/
noncomputable def homogTcPrime (q : ℝ) : ℝ :=
  Classical.epsilon (fun t ↦ 0 < t ∧
    t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0)

/-- Positivity $\psi(q - 1) > 0$ for $q > 2$ (`\ref{e74}`, `\ref{a1}`, `\ref{a3}`). -/
theorem homogPsi_sub_one_pos {q : ℝ} (hq : 2 < q) :
    0 < homogPsi q (q - 1) := by
  let x : ℝ := q - 1
  have hx : 1 < x := by dsimp [x]; linarith
  have hx0 : 0 < x := by linarith
  have hq0 : q ≠ 0 := by linarith
  let h : ℝ → ℝ := fun u ↦ (u + 1) * Real.log u - 2 * u + 2
  let h' : ℝ → ℝ := fun u ↦ Real.log u + 1 / u - 1
  let h'' : ℝ → ℝ := fun u ↦ 1 / u - 1 / u ^ 2
  have hd1 : ∀ u ∈ Icc (1 : ℝ) x, HasDerivAt h (h' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hd := ((((hasDerivAt_id u).add_const 1).mul (Real.hasDerivAt_log hu0)).sub
      ((hasDerivAt_id u).const_mul 2)).add_const 2
    convert hd using 1
    · ext s; simp [h]
    · dsimp [h']; field_simp; ring
  have hd2 : ∀ u ∈ Icc (1 : ℝ) x, HasDerivAt h' (h'' u) u := by
    intro u hu
    have hu0 : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hd := ((Real.hasDerivAt_log hu0).add ((hasDerivAt_id u).inv hu0)).sub_const 1
    convert hd using 1
    · ext s; simp [h', div_eq_mul_inv]
    · simp only [id_eq]; dsimp [h'']; field_simp; ring
  have hh'_mono : StrictMonoOn h' (Icc (1 : ℝ) x) := by
    refine strictMonoOn_of_hasDerivAt_pos hd2 fun u hu ↦ ?_
    have hu0 : 0 < u := by linarith [hu.1]
    dsimp [h'']; rw [sub_pos, div_lt_div_iff₀ (by positivity) hu0]; nlinarith [hu.1]
  have hh_mono : StrictMonoOn h (Icc (1 : ℝ) x) := by
    refine strictMonoOn_of_hasDerivAt_pos hd1 fun u hu ↦ ?_
    have hlt := hh'_mono ⟨le_rfl, hx.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
    have hh'1 : h' 1 = 0 := by norm_num [h']
    linarith
  have hgt := hh_mono ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx
  have hh1 : h 1 = 0 := by norm_num [h]
  have hhx : 0 < h x := by linarith
  have hpsi_eq : homogPsi q (q - 1) = (x / (x + 1)) * h x := by
    have hq_eq : q = x + 1 := by simp [x]
    dsimp [homogPsi, h]
    have hx1 : x + 1 ≠ 0 := by linarith
    calc
      (q - 1) * (1 + Real.log (q - 1)) + q - 1 - 1 / q * (q - 1 + q - 1) ^ 2
        = x * (1 + Real.log x) + x - 1 / (x + 1) * (2 * x) ^ 2 := by rw [hq_eq]; ring_nf
      _ = x / (x + 1) * ((x + 1) * Real.log x - 2 * x + 2) := by field_simp; ring
  rw [hpsi_eq]; positivity

/-- Negativity $\psi((q - 1)^{3/2}) < 0$ for $q > 2$ (`\ref{e74}`, `\ref{a1}`,
`\ref{a4}`–`\ref{a6}`). -/
theorem homogPsi_rpow_three_halves_neg {q : ℝ} (hq : 2 < q) :
    homogPsi q ((q - 1) ^ ((3 : ℝ) / 2)) < 0 := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  let v : ℝ := (q - 1) ^ ((1 : ℝ) / 2)
  have hv_gt : 1 < v := Real.one_lt_rpow (by linarith) (by norm_num)
  have hv_pos : 0 < v := by linarith
  have hv_sq : v ^ 2 = q - 1 := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq1.le]; norm_num
  have hv_cube : v ^ 3 = (q - 1) ^ ((3 : ℝ) / 2) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq1.le]; norm_num
  have hq_eq : q = 1 + v ^ 2 := by linarith
  have hpsi_eq : homogPsi q ((q - 1) ^ ((3 : ℝ) / 2)) =
      -(v ^ 2 / (1 + v ^ 2)) * sec4Varphi v := by
    rw [← hv_cube, homogPsi, Real.log_pow]; push_cast; rw [hq_eq]; dsimp [sec4Varphi]
    have hden : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [hpsi_eq]
  have hphi_pos : 0 < sec4Varphi v := sec4Varphi_pos hv_gt
  have hfac_pos : 0 < v ^ 2 / (1 + v ^ 2) := by positivity
  nlinarith

/-- Existence, uniqueness, and enclosure $\ln(q - 1) < T < \frac{3}{2}\ln(q - 1)$ for the
homogeneous derivative root $T = \mathrm{homogTcPrime}\ q$ (`\ref{e25}`,
`\ref{e72}`–`\ref{e76}`). -/
theorem homogTcPrime_spec {q : ℝ} (hq : 2 < q) :
    0 < homogTcPrime q ∧
      homogTcPrime q * Real.exp (homogTcPrime q) / (Real.exp (homogTcPrime q) + q - 1) ^ 2 +
        1 / (Real.exp (homogTcPrime q) + q - 1) - 1 / q = 0 ∧
      Real.log (q - 1) < homogTcPrime q ∧
      homogTcPrime q < (3 / 2) * Real.log (q - 1) ∧
      ∀ t : ℝ, 0 < t →
        t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0 →
        t = homogTcPrime q := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hq_pos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log (q - 1) := Real.log_pos (by linarith)
  have heq_iff : ∀ t : ℝ,
      (t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0) ↔
        homogPsi q (Real.exp t) = 0 := by
    intro t
    have hexp : 0 < Real.exp t := Real.exp_pos t
    have hden : Real.exp t + q - 1 ≠ 0 := by linarith
    dsimp [homogPsi]; rw [Real.log_exp]
    constructor
    · intro h
      have h1 : q * (Real.exp t + q - 1) ^ 2 *
          (t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q) = 0 := by
        rw [h, mul_zero]
      field_simp at h1 ⊢; linarith
    · intro h
      have h1 : q * (Real.exp t * (1 + t) + q - 1 - (1 / q) * (Real.exp t + q - 1) ^ 2) = 0 := by
        rw [h, mul_zero]
      field_simp at h1 ⊢; linarith
  let y₁ : ℝ := q - 1
  let y₂ : ℝ := (q - 1) ^ ((3 : ℝ) / 2)
  have hy₁_gt : 1 < y₁ := by dsimp [y₁]; linarith
  have hy₁_lt_y₂ : y₁ < y₂ := by
    dsimp [y₁, y₂]; conv_lhs => rw [← Real.rpow_one (q - 1)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  let psi' : ℝ → ℝ := fun y ↦ Real.log y + 2 / q * (1 - y)
  let psi'' : ℝ → ℝ := fun y ↦ 1 / y - 2 / q
  have hd_psi : ∀ y > 0, HasDerivAt (homogPsi q) (psi' y) y := by
    intro y hy
    have hd := ((((hasDerivAt_id y).mul ((Real.hasDerivAt_log hy.ne').const_add 1)).add_const
      (q - 1)).sub ((((hasDerivAt_id y).add_const (q - 1)).pow 2).const_mul (1 / q)))
    convert hd using 1
    · ext s; simp [homogPsi]; ring
    · dsimp [psi']; field_simp; ring
  have hd_psi' : ∀ y > 0, HasDerivAt psi' (psi'' y) y := by
    intro y hy
    have hlin : HasDerivAt (fun u ↦ 2 / q * (1 - u)) (2 / q * (-1)) y :=
      ((hasDerivAt_id y).const_sub 1).const_mul (2 / q)
    exact ((Real.hasDerivAt_log hy.ne').add hlin).congr_deriv (by dsimp [psi'']; field_simp; ring)
  have hpsi_cont : ContinuousOn (homogPsi q) (Icc y₁ y₂) :=
    fun y hy ↦ (hd_psi y (by linarith [hy.1])).continuousAt.continuousWithinAt
  obtain ⟨Y, hY_mem, hY_zero⟩ := intermediate_value_Icc' hy₁_lt_y₂.le hpsi_cont
    ⟨(homogPsi_rpow_three_halves_neg hq).le, (homogPsi_sub_one_pos hq).le⟩
  have hY_gt1 : y₁ < Y := by
    refine lt_of_le_of_ne hY_mem.1 fun heq ↦ ?_
    have hpos : 0 < homogPsi q y₁ := homogPsi_sub_one_pos hq
    rw [heq] at hpos; linarith
  have hY_lt2 : Y < y₂ := by
    refine lt_of_le_of_ne hY_mem.2 fun heq ↦ ?_
    have hneg : homogPsi q y₂ < 0 := homogPsi_rpow_three_halves_neg hq
    rw [← heq] at hneg; linarith
  have hY_pos : 0 < Y := by linarith
  let t₀ : ℝ := Real.log Y
  have ht₀_gt : Real.log (q - 1) < t₀ := Real.log_lt_log hq1 hY_gt1
  have ht₀_lt : t₀ < (3 / 2) * Real.log (q - 1) := by
    have h1 : t₀ < Real.log y₂ := Real.log_lt_log hY_pos hY_lt2
    dsimp [y₂] at h1; rwa [Real.log_rpow hq1] at h1
  have ht₀_pos : 0 < t₀ := lt_trans hlog_pos ht₀_gt
  have ht₀_eq : homogPsi q (Real.exp t₀) = 0 := by dsimp [t₀]; rwa [Real.exp_log hY_pos]
  have hpsi_pos_left : ∀ y ∈ Ioc (1 : ℝ) (q / 2), 0 < homogPsi q y := by
    intro y hy
    have h1_lt_q2 : (1 : ℝ) < q / 2 := by linarith
    have hpsi'_mono : StrictMonoOn psi' (Icc (1 : ℝ) (q / 2)) := by
      refine strictMonoOn_of_hasDerivAt_pos (fun u hu ↦ hd_psi' u (by linarith [hu.1]))
        fun u hu ↦ ?_
      have hu0 : 0 < u := by linarith [hu.1]
      dsimp [psi'']; rw [sub_pos, div_lt_div_iff₀ hq_pos hu0]; linarith [hu.2]
    have hpsi_mono : StrictMonoOn (homogPsi q) (Icc (1 : ℝ) (q / 2)) := by
      refine strictMonoOn_of_hasDerivAt_pos (fun u hu ↦ hd_psi u (by linarith [hu.1]))
        fun u hu ↦ ?_
      have hlt := hpsi'_mono ⟨le_rfl, h1_lt_q2.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
      have hp'1 : psi' 1 = 0 := by simp [psi']
      linarith
    have hgt := hpsi_mono ⟨le_rfl, h1_lt_q2.le⟩ ⟨hy.1.le, hy.2⟩ hy.1
    have hp1 : homogPsi q 1 = 0 := by dsimp [homogPsi]; simp; field_simp; ring
    linarith
  have hY_uniq : ∀ Z > 1, homogPsi q Z = 0 → Z = Y := by
    have h_no_two : ∀ A B : ℝ, 1 < A → A < B → homogPsi q A = 0 → homogPsi q B ≠ 0 := by
      intro A B hA1 hAB hA0
      have hA_gt : q / 2 < A := by
        by_contra hle; push Not at hle; linarith [hpsi_pos_left A ⟨hA1, hle⟩]
      have hq2_pos : 0 < homogPsi q (q / 2) := hpsi_pos_left (q / 2) ⟨by linarith, le_rfl⟩
      have hneg_psi'_mono : StrictMonoOn (fun u ↦ -psi' u) (Icc (q / 2) B) := by
        refine strictMonoOn_of_hasDerivAt_pos
          (fun u hu ↦ (hd_psi' u (by linarith [hu.1])).neg) fun u hu ↦ ?_
        have hu0 : 0 < u := by linarith [hu.1]
        dsimp [psi'']; rw [neg_sub, sub_pos, div_lt_div_iff₀ hu0 hq_pos]; linarith [hu.1]
      have hp'A_neg : psi' A < 0 := by
        by_contra hge; push Not at hge
        have hmono : StrictMonoOn (homogPsi q) (Icc (q / 2) A) := by
          refine strictMonoOn_of_hasDerivAt_pos
            (fun u hu ↦ hd_psi u (by linarith [hu.1])) fun u hu ↦ ?_
          have hlt := hneg_psi'_mono ⟨hu.1.le, le_trans hu.2.le hAB.le⟩ ⟨hA_gt.le, hAB.le⟩ hu.2
          linarith
        have hlt := hmono ⟨le_rfl, hA_gt.le⟩ ⟨hA_gt.le, le_rfl⟩ hA_gt
        linarith
      have hneg_psi_mono : StrictMonoOn (fun u ↦ -homogPsi q u) (Icc A B) := by
        refine strictMonoOn_of_hasDerivAt_pos
          (fun u hu ↦ (hd_psi u (by linarith [hu.1])).neg) fun u hu ↦ ?_
        have hlt := hneg_psi'_mono ⟨hA_gt.le, hAB.le⟩
          ⟨le_trans hA_gt.le hu.1.le, hu.2.le⟩ hu.1
        linarith
      have hlt := hneg_psi_mono ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩ hAB
      linarith
    intro Z hZ1 hZ0
    rcases lt_trichotomy Z Y with hlt | rfl | hgt
    · exact absurd hY_zero (h_no_two Z Y hZ1 hlt hZ0)
    · rfl
    · exact absurd hZ0 (h_no_two Y Z (by linarith) hgt hY_zero)
  have hex : ∃ t : ℝ, 0 < t ∧
      t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0 :=
    ⟨t₀, ht₀_pos, (heq_iff t₀).mpr ht₀_eq⟩
  have hε := Classical.epsilon_spec hex
  have huniq : ∀ t : ℝ, 0 < t →
      t * Real.exp t / (Real.exp t + q - 1) ^ 2 + 1 / (Real.exp t + q - 1) - 1 / q = 0 →
      t = t₀ := by
    intro t ht heq
    have hY_eq := hY_uniq (Real.exp t) (Real.one_lt_exp_iff.mpr ht) ((heq_iff t).mp heq)
    rw [← Real.log_exp t, hY_eq]
  have hε_eq : homogTcPrime q = t₀ := huniq _ hε.1 hε.2
  refine ⟨hε.1, hε.2, hε_eq ▸ ht₀_gt, hε_eq ▸ ht₀_lt,
    fun t ht heq ↦ (huniq t ht heq).trans hε_eq.symm⟩

/-- Exact Newton-step ratio at $T = \mathrm{homogTcPrime}\ q$ (`\ref{e27}`, `\ref{e67}`) for
$\tau \ge 4$, $q > 2$:
$$\frac{\mathcal{K}'(T)}{\mathcal{K}''(T)} = \frac{T}{\tau - 2}.$$ -/
theorem deriv_paretoK_newton_ratio_at_homogTcPrime {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    deriv (annealedK (paretoWeightMeasure τ) q) (homogTcPrime q) /
        deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (homogTcPrime q) =
      homogTcPrime q / (τ - 2) := by
  obtain ⟨hT_pos, hT_eq, hlog_lt_T, _, _⟩ := homogTcPrime_spec hq
  have htc''_lt_T : paretoTcDoublePrime τ q < homogTcPrime q :=
    lt_trans (paretoTcDoublePrime_lt_log hτ hq) hlog_lt_T
  have hK''_pos : 0 < deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (homogTcPrime q) :=
    (deriv_deriv_paretoK_pos_iff hτ hq hT_pos).mpr htc''_lt_T
  have hK1 := (hasDerivAt_paretoK hτ hq hT_pos).deriv
  have hK2 := (hasDerivAt_deriv_paretoK hτ hq hT_pos).deriv
  have hK''_ne : deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (homogTcPrime q) ≠ 0 :=
    hK''_pos.ne'
  rw [hK2] at hK''_ne
  rw [hK1, hK2]
  have hq1 : q - 1 ≠ 0 := by linarith
  have hτ2 : τ - 2 ≠ 0 := by linarith
  have hT_ne : homogTcPrime q ≠ 0 := hT_pos.ne'
  have hden : Real.exp (homogTcPrime q) + q - 1 ≠ 0 := by
    have := Real.exp_pos (homogTcPrime q); linarith
  have hbr : 1 / q - (τ - 2) / (Real.exp (homogTcPrime q) + q - 1) =
      homogTcPrime q * Real.exp (homogTcPrime q) / (Real.exp (homogTcPrime q) + q - 1) ^ 2 -
        (τ - 3) / (Real.exp (homogTcPrime q) + q - 1) := by
    field_simp at hT_eq ⊢; linarith
  rw [hbr]
  set B : ℝ :=
    homogTcPrime q * Real.exp (homogTcPrime q) / (Real.exp (homogTcPrime q) + q - 1) ^ 2 -
      (τ - 3) / (Real.exp (homogTcPrime q) + q - 1) +
    (τ - 2) * (τ - 3) * paretoD τ q (homogTcPrime q)
  have hB_ne : B ≠ 0 := right_ne_zero_of_mul hK''_ne
  field_simp

/-- Sharpened upper bound $t_c' < \mathrm{homogTcPrime}\ q$ (`\ref{e26}`, `\ref{e78}`) for
$\tau \ge 4$, $q > 2$. -/
theorem paretoTcPrime_lt_homogTcPrime {τ q : ℝ} (hτ : 4 ≤ τ) (hq : 2 < q) :
    paretoTcPrime τ q < homogTcPrime q := by
  obtain ⟨hT_pos, _, hlog_lt_T, _, _⟩ := homogTcPrime_spec hq
  have htc''_lt_T : paretoTcDoublePrime τ q < homogTcPrime q :=
    lt_trans (paretoTcDoublePrime_lt_log hτ hq) hlog_lt_T
  have hK''_pos : 0 < deriv (deriv (annealedK (paretoWeightMeasure τ) q)) (homogTcPrime q) :=
    (deriv_deriv_paretoK_pos_iff hτ hq hT_pos).mpr htc''_lt_T
  have hratio := deriv_paretoK_newton_ratio_at_homogTcPrime hτ hq
  have hK'_pos : 0 < deriv (annealedK (paretoWeightMeasure τ) q) (homogTcPrime q) := by
    have hfac : 0 < homogTcPrime q / (τ - 2) := by
      have : 0 < τ - 2 := by linarith
      positivity
    rw [div_eq_iff hK''_pos.ne'] at hratio
    rw [hratio]
    exact mul_pos hfac hK''_pos
  exact (deriv_paretoK_pos_iff hτ hq hT_pos).mp hK'_pos

end Papers.arxiv_2508_21409
