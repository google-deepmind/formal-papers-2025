module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hong Wang, Hongfei Fu,
   "High-order nonuniform time-stepping and MBP-preserving linear schemes for the time-fractional
   Allen-Cahn equation", arXiv:2508.19965, https://arxiv.org/abs/2508.19965. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CaputoExtremum
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Continuous Maximum-Bound Principle and Phase-Field Potentials

Formalizes the continuous-level maximum-bound principle and phase-field potential foundations for
the time-fractional Allen–Cahn (tFAC) equation on a two-dimensional spatially periodic domain
$\Omega = (0, L)^2$:

- the potential sign condition away from $(-\beta, \beta)$ (`IsPotentialMonotone`), verified for
  the double-well potential (`doubleWellF`, `doubleWellf`, `doubleWell_isPotentialMonotone`,
  `doubleWellf_deriv_bound`, `doubleWellf_deriv_one`) and the logarithmic Flory–Huggins potential
  (`floryHugginsF`, `floryHugginsf`, `existsUnique_floryHuggins_beta`, `floryHugginsBeta`,
  `floryHuggins_isPotentialMonotone`);
- spatial $L$-periodicity (`IsPeriodic2D`), the two-dimensional Laplacian (`laplacian2D`) and its
  extremum sign principles (`laplacian2D_nonneg_of_isMinOn`, `laplacian2D_nonpos_of_isMaxOn`), and
  the continuous maximum-bound principle (`continuous_mbp_tFAC`, `thm_mbp_tFAC_doubleWell`,
  `thm_mbp_tFAC_floryHuggins`).

## Main declarations

- `Papers.arxiv_2508_19965.IsPotentialMonotone`, `Papers.arxiv_2508_19965.doubleWellF`,
  `Papers.arxiv_2508_19965.doubleWellf`, `Papers.arxiv_2508_19965.floryHugginsF`,
  `Papers.arxiv_2508_19965.floryHugginsf`, `Papers.arxiv_2508_19965.floryHugginsBeta`.
- `Papers.arxiv_2508_19965.IsPeriodic2D`, `Papers.arxiv_2508_19965.laplacian2D`,
  `Papers.arxiv_2508_19965.continuous_mbp_tFAC`,
  `Papers.arxiv_2508_19965.thm_mbp_tFAC_doubleWell`,
  `Papers.arxiv_2508_19965.thm_mbp_tFAC_floryHuggins`.

## Source correspondence

* `tFAC_sESAV_MBP.tex` (`arXiv:2508.19965`):
  - Eq. (2.1) (L239–244): `IsPotentialMonotone`.
  - Eq. (2.2) and L811 (L245–249, L811): `doubleWellF`, `doubleWellf`,
    `hasDerivAt_doubleWellF`, `doubleWell_isPotentialMonotone`, `doubleWellf_deriv_bound`,
    `doubleWellf_deriv_one`.
  - Eq. (2.3) (L250–264): `floryHugginsF`, `floryHugginsf`, `hasDerivAt_floryHugginsF`,
    `hasDerivAt_floryHugginsf`, `existsUnique_floryHuggins_beta`, `floryHugginsBeta`,
    `floryHuggins_isPotentialMonotone`.
  - Eq. (1.1) and Theorem 2.1 / Eq. (2.4) (L159–169, L238, L287–312): `IsPeriodic2D`,
    `laplacian2D`, `laplacian2D_nonneg_of_isMinOn`, `laplacian2D_nonpos_of_isMaxOn`,
    `continuous_mbp_tFAC`, `thm_mbp_tFAC_doubleWell`, `thm_mbp_tFAC_floryHuggins`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2508_19965

/-! ### Phase-Field Potential Sign Condition and Typical Potentials -/

/-- Monotone sign condition on a nonlinear reaction term $f = -F'$ with domain $\mathrm{dom}$ and
bound $\beta > 0$: $\pm \beta \in \mathrm{dom}$, $f(\pm \beta) = 0$, $f(u) > 0$ for
$u \in \mathrm{dom}$ with $u < -\beta$, and $f(u) < 0$ for $u \in \mathrm{dom}$ with $u > \beta$. -/
def IsPotentialMonotone (dom : Set ℝ) (f : ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β ∈ dom ∧ -β ∈ dom ∧ f β = 0 ∧ f (-β) = 0 ∧
    (∀ u ∈ dom, u < -β → 0 < f u) ∧ (∀ u ∈ dom, β < u → f u < 0)

/-- Unfolding identity for `IsPotentialMonotone`. -/
lemma isPotentialMonotone_def (dom : Set ℝ) (f : ℝ → ℝ) (β : ℝ) :
    IsPotentialMonotone dom f β =
      (0 < β ∧ β ∈ dom ∧ -β ∈ dom ∧ f β = 0 ∧ f (-β) = 0 ∧
        (∀ u ∈ dom, u < -β → 0 < f u) ∧ (∀ u ∈ dom, β < u → f u < 0)) := (rfl)

/-- Logical characterization of `IsPotentialMonotone`. -/
@[simp, grind =] theorem isPotentialMonotone_iff {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ} :
    IsPotentialMonotone dom f β ↔
      0 < β ∧ β ∈ dom ∧ -β ∈ dom ∧ f β = 0 ∧ f (-β) = 0 ∧
        (∀ u ∈ dom, u < -β → 0 < f u) ∧ (∀ u ∈ dom, β < u → f u < 0) := Iff.rfl

/-- Positivity of the equilibrium bound $\beta$ under `IsPotentialMonotone`. -/
theorem IsPotentialMonotone.beta_pos {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ}
    (h : IsPotentialMonotone dom f β) : 0 < β := h.1

/-- Membership $\beta \in \mathrm{dom}$ under `IsPotentialMonotone`. -/
theorem IsPotentialMonotone.beta_mem {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ}
    (h : IsPotentialMonotone dom f β) : β ∈ dom := h.2.1

/-- Membership $-\beta \in \mathrm{dom}$ under `IsPotentialMonotone`. -/
theorem IsPotentialMonotone.neg_beta_mem {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ}
    (h : IsPotentialMonotone dom f β) : -β ∈ dom := h.2.2.1

/-- Equilibrium root identity $f(\beta) = 0$ under `IsPotentialMonotone`. -/
theorem IsPotentialMonotone.apply_beta {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ}
    (h : IsPotentialMonotone dom f β) : f β = 0 := h.2.2.2.1

/-- Equilibrium root identity $f(-\beta) = 0$ under `IsPotentialMonotone`. -/
theorem IsPotentialMonotone.apply_neg_beta {dom : Set ℝ} {f : ℝ → ℝ} {β : ℝ}
    (h : IsPotentialMonotone dom f β) : f (-β) = 0 := h.2.2.2.2.1

/-- Strict positivity $f(u) > 0$ for $u \in \mathrm{dom}$ with $u < -\beta$. -/
theorem IsPotentialMonotone.pos_of_lt_neg {dom : Set ℝ} {f : ℝ → ℝ} {β u : ℝ}
    (h : IsPotentialMonotone dom f β) (hu : u ∈ dom) (hlt : u < -β) : 0 < f u :=
  h.2.2.2.2.2.1 u hu hlt

/-- Strict negativity $f(u) < 0$ for $u \in \mathrm{dom}$ with $u > \beta$. -/
theorem IsPotentialMonotone.neg_of_gt {dom : Set ℝ} {f : ℝ → ℝ} {β u : ℝ}
    (h : IsPotentialMonotone dom f β) (hu : u ∈ dom) (hgt : β < u) : f u < 0 :=
  h.2.2.2.2.2.2 u hu hgt

/-- Classical Ginzburg–Landau double-well energy density $F(u) = \frac{1}{4}(1 - u^2)^2$. -/
noncomputable def doubleWellF (u : ℝ) : ℝ := (1 - u ^ 2) ^ 2 / 4

/-- Function-level unfolding identity for `doubleWellF`. -/
lemma doubleWellF_def : doubleWellF = fun u ↦ (1 - u ^ 2) ^ 2 / 4 := (rfl)

/-- Pointwise evaluation formula for `doubleWellF`. -/
@[simp, grind =] theorem doubleWellF_apply (u : ℝ) : doubleWellF u = (1 - u ^ 2) ^ 2 / 4 := (rfl)

/-- Double-well reaction function $f(u) = -F'(u) = u - u^3$. -/
noncomputable def doubleWellf (u : ℝ) : ℝ := u - u ^ 3

/-- Function-level unfolding identity for `doubleWellf`. -/
lemma doubleWellf_def : doubleWellf = fun u ↦ u - u ^ 3 := (rfl)

/-- Pointwise evaluation formula for `doubleWellf`. -/
@[simp, grind =] theorem doubleWellf_apply (u : ℝ) : doubleWellf u = u - u ^ 3 := (rfl)

/-- The double-well potential satisfies $F'(u) = -f(u) = -(u - u^3)$ for all $u \in \mathbb{R}$. -/
theorem hasDerivAt_doubleWellF (u : ℝ) : HasDerivAt doubleWellF (-doubleWellf u) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * u)) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2) (2 * (1 - u ^ 2) * -(2 * u)) u := by
    have hc := (hasDerivAt_pow 2 (1 - u ^ 2)).comp u h1
    exact hc.congr_deriv (by ring)
  exact (h2.div_const 4).congr_deriv (by simp [doubleWellf]; ring)

/-- Derivative of the double-well reaction function $f'(u) = 1 - 3 u^2$. -/
theorem hasDerivAt_doubleWellf (u : ℝ) : HasDerivAt doubleWellf (1 - 3 * u ^ 2) u :=
  ((hasDerivAt_id' u).sub (hasDerivAt_pow 3 u)).congr_deriv (by ring)

/-- Closed-form `deriv` of `doubleWellf`. -/
@[simp, grind =] theorem deriv_doubleWellf (u : ℝ) : deriv doubleWellf u = 1 - 3 * u ^ 2 :=
  (hasDerivAt_doubleWellf u).deriv

/-- The double-well reaction function $f(u) = u - u^3$ satisfies `IsPotentialMonotone` on
$\mathbb{R}$ with equilibrium bound $\beta = 1$. -/
theorem doubleWell_isPotentialMonotone : IsPotentialMonotone Set.univ doubleWellf 1 := by
  refine ⟨zero_lt_one, mem_univ _, mem_univ _, by norm_num [doubleWellf],
    by norm_num [doubleWellf], fun u _ hu ↦ ?_, fun u _ hu ↦ ?_⟩ <;> simp only [doubleWellf_apply]
  · have : 0 < (u + 1) * (u - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith
  · have : 0 < (u - 1) * (u + 1) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- On $[-1, 1]$, the derivative of the double-well reaction function satisfies
$|f'(u)| = |1 - 3 u^2| \le 2$. -/
theorem doubleWellf_deriv_bound {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    |deriv doubleWellf u| ≤ 2 := by
  rw [deriv_doubleWellf, abs_le]
  exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [sq_nonneg u]⟩

/-- At the boundary $u = 1$, $|f'(1)| = 2$, so $\sup_{u \in [-1, 1]} |f'(u)| = 2$ is attained. -/
theorem doubleWellf_deriv_one : |deriv doubleWellf 1| = 2 := by
  rw [deriv_doubleWellf]; norm_num

/-- Logarithmic Flory–Huggins free-energy density
$F(u) = \frac{\theta}{2}\bigl((1 + u)\ln(1 + u) + (1 - u)\ln(1 - u)\bigr) - \frac{\theta_c}{2}u^2$
on $(-1, 1)$. -/
noncomputable def floryHugginsF (θ θc u : ℝ) : ℝ :=
  (θ / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) - (θc / 2) * u ^ 2

/-- Function-level unfolding identity for `floryHugginsF`. -/
lemma floryHugginsF_def (θ θc : ℝ) :
    floryHugginsF θ θc = fun u ↦
      (θ / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) - (θc / 2) * u ^ 2 :=
  (rfl)

/-- Pointwise evaluation formula for `floryHugginsF`. -/
@[simp, grind =] theorem floryHugginsF_apply (θ θc u : ℝ) :
    floryHugginsF θ θc u =
      (θ / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) - (θc / 2) * u ^ 2 :=
  (rfl)

/-- Logarithmic Flory–Huggins reaction function
$f(u) = \frac{\theta}{2}\ln\frac{1 - u}{1 + u} + \theta_c u$ on $(-1, 1)$. -/
noncomputable def floryHugginsf (θ θc u : ℝ) : ℝ :=
  (θ / 2) * Real.log ((1 - u) / (1 + u)) + θc * u

/-- Function-level unfolding identity for `floryHugginsf`. -/
lemma floryHugginsf_def (θ θc : ℝ) :
    floryHugginsf θ θc = fun u ↦ (θ / 2) * Real.log ((1 - u) / (1 + u)) + θc * u := (rfl)

/-- Pointwise evaluation formula for `floryHugginsf`. -/
@[simp, grind =] theorem floryHugginsf_apply (θ θc u : ℝ) :
    floryHugginsf θ θc u = (θ / 2) * Real.log ((1 - u) / (1 + u)) + θc * u := (rfl)

/-- The Flory–Huggins reaction function vanishes at the origin $u = 0$. -/
theorem floryHugginsf_zero (θ θc : ℝ) : floryHugginsf θ θc 0 = 0 := by simp [floryHugginsf]

/-- Odd symmetry $f(-u) = -f(u)$ of the Flory–Huggins reaction function. -/
theorem floryHugginsf_neg (θ θc u : ℝ) :
    floryHugginsf θ θc (-u) = -floryHugginsf θ θc u := by
  simp only [floryHugginsf_apply]
  have hdiv : (1 - -u) / (1 + -u) = ((1 - u) / (1 + u))⁻¹ := by rw [inv_div]; ring_nf
  rw [hdiv, Real.log_inv]; ring

/-- On $(-1, 1)$, the Flory–Huggins potential satisfies $F'(u) = -f(u)$. -/
theorem hasDerivAt_floryHugginsF (θ θc : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (floryHugginsF θ θc) (-floryHugginsf θ θc u) u := by
  have h1 : 0 < 1 + u := by linarith [hu.1]
  have h2 : 0 < 1 - u := by linarith [hu.2]
  have hd_add : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u :=
    ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have hd_l1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + u)⁻¹ u :=
    ((Real.hasDerivAt_log h1.ne').comp u hd_add).congr_deriv (mul_one _)
  have hd_l2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - u)⁻¹) u :=
    ((Real.hasDerivAt_log h2.ne').comp u hd_sub).congr_deriv (by ring)
  have hd_t1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + u) + 1) u :=
    (hd_add.mul hd_l1).congr_deriv (by field_simp [h1.ne'])
  have hd_t2 : HasDerivAt (fun x ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - u) - 1) u :=
    (hd_sub.mul hd_l2).congr_deriv (by field_simp [h2.ne']; ring)
  have hd_q : HasDerivAt (fun x : ℝ ↦ (θc / 2) * x ^ 2) (θc * u) u :=
    ((hasDerivAt_pow 2 u).const_mul (θc / 2)).congr_deriv (by ring)
  refine (((hd_t1.add hd_t2).const_mul (θ / 2)).sub hd_q).congr_deriv ?_
  rw [floryHugginsf_apply, Real.log_div h2.ne' h1.ne']; ring

/-- On $(-1, 1)$, the Flory–Huggins reaction function has derivative
$f'(u) = \theta_c - \frac{\theta}{1 - u^2}$. -/
theorem hasDerivAt_floryHugginsf (θ θc : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (floryHugginsf θ θc) (θc - θ / (1 - u ^ 2)) u := by
  have h1 : 0 < 1 + u := by linarith [hu.1]
  have h2 : 0 < 1 - u := by linarith [hu.2]
  have h12 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hd_add : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u :=
    ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).congr_deriv (by ring)
  have hd_sub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have hd_quo : HasDerivAt (fun x : ℝ ↦ (1 - x) / (1 + x)) (-2 / (1 + u) ^ 2) u :=
    (hd_sub.div hd_add h1.ne').congr_deriv (by ring)
  have hd_log : HasDerivAt (fun x ↦ Real.log ((1 - x) / (1 + x))) (-2 / (1 - u ^ 2)) u := by
    refine ((Real.hasDerivAt_log (div_ne_zero h2.ne' h1.ne')).comp u hd_quo).congr_deriv ?_
    rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]; field_simp [h1.ne', h2.ne']
  have hd_lin : HasDerivAt (fun x : ℝ ↦ θc * x) θc u :=
    ((hasDerivAt_id' u).const_mul θc).congr_deriv (mul_one _)
  exact ((hd_log.const_mul (θ / 2)).add hd_lin).congr_deriv (by field_simp [h12]; ring)

/-- Closed-form `deriv` of `floryHugginsf` on $(-1, 1)$. -/
theorem deriv_floryHugginsf (θ θc : ℝ) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv (floryHugginsf θ θc) u = θc - θ / (1 - u ^ 2) :=
  (hasDerivAt_floryHugginsf θ θc hu).deriv

private lemma continuousOn_floryHugginsf (θ θc : ℝ) :
    ContinuousOn (floryHugginsf θ θc) (Ioo (-1 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_floryHugginsf θ θc hu).continuousAt.continuousWithinAt

private lemma floryHugginsf_strictMonoOn_to_crit {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    StrictMonoOn (floryHugginsf θ θc) (Icc 0 (Real.sqrt (1 - θ / θc))) := by
  let ustar := Real.sqrt (1 - θ / θc)
  have hθc_pos : 0 < θc := hθ.trans hθc
  have h1m_pos : 0 < 1 - θ / θc := sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc)
  have hustar_pos : 0 < ustar := Real.sqrt_pos.mpr h1m_pos
  have hustar_lt : ustar < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith [div_pos hθ hθc_pos])
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ustar)
    ((continuousOn_floryHugginsf θ θc).mono fun u hu ↦
      ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hustar_lt⟩) ?_
  rw [interior_Icc]
  intro u hu
  rw [deriv_floryHugginsf θ θc ⟨by linarith [hu.1], hu.2.trans hustar_lt⟩]
  have hsq : u ^ 2 < 1 - θ / θc := by
    have hlt := sq_lt_sq' (by linarith [hu.1, hustar_pos]) hu.2
    rwa [Real.sq_sqrt h1m_pos.le] at hlt
  have h1mu2 : 0 < 1 - u ^ 2 := by linarith [div_pos hθ hθc_pos]
  have hdiv : θ / (1 - u ^ 2) < θc := (div_lt_iff₀ h1mu2).mpr
    (by nlinarith [div_mul_cancel₀ θ hθc_pos.ne'])
  linarith

private lemma floryHugginsf_strictAntiOn_from_crit {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    StrictAntiOn (floryHugginsf θ θc) (Ico (Real.sqrt (1 - θ / θc)) 1) := by
  let ustar := Real.sqrt (1 - θ / θc)
  have hθc_pos : 0 < θc := hθ.trans hθc
  have h1m_pos : 0 < 1 - θ / θc := sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc)
  have hustar_nn : 0 ≤ ustar := Real.sqrt_nonneg _
  intro a ha b hb hab
  refine strictAntiOn_of_deriv_neg (convex_Icc ustar b)
    ((continuousOn_floryHugginsf θ θc).mono fun u hu ↦
      ⟨by linarith [hu.1, hustar_nn], lt_of_le_of_lt hu.2 hb.2⟩) ?_
    ⟨ha.1, hab.le⟩ ⟨ha.1.trans hab.le, le_rfl⟩ hab
  rw [interior_Icc]
  intro u hu
  have hu_Ioo : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1, hustar_nn], hu.2.trans hb.2⟩
  rw [deriv_floryHugginsf θ θc hu_Ioo]
  have hsq : 1 - θ / θc < u ^ 2 := by
    have hlt := sq_lt_sq' (by linarith [hu.1, hustar_nn]) hu.1
    rwa [Real.sq_sqrt h1m_pos.le] at hlt
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu_Ioo.1, hu_Ioo.2]
  have hdiv : θc < θ / (1 - u ^ 2) := (lt_div_iff₀ h1mu2).mpr
    (by nlinarith [div_mul_cancel₀ θ hθc_pos.ne'])
  linarith

/-- For $0 < \theta < \theta_c$, the Flory–Huggins reaction function $f(u)$ admits a unique
positive equilibrium root $\beta \in (0, 1)$. -/
theorem existsUnique_floryHuggins_beta {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    ∃! β : ℝ, β ∈ Ioo (0 : ℝ) 1 ∧ floryHugginsf θ θc β = 0 := by
  let ustar := Real.sqrt (1 - θ / θc)
  have hθc_pos : 0 < θc := hθ.trans hθc
  have h1m_pos : 0 < 1 - θ / θc := sub_pos.mpr ((div_lt_one hθc_pos).mpr hθc)
  have hustar_pos : 0 < ustar := Real.sqrt_pos.mpr h1m_pos
  have hmono := floryHugginsf_strictMonoOn_to_crit hθ hθc
  have hanti := floryHugginsf_strictAntiOn_from_crit hθ hθc
  have hf_ustar_pos : 0 < floryHugginsf θ θc ustar := by
    simpa using hmono ⟨le_rfl, hustar_pos.le⟩ ⟨hustar_pos.le, le_rfl⟩ hustar_pos
  have hustar_lt : ustar < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith [div_pos hθ hθc_pos])
  let δ := min ((1 - ustar) / 2) (Real.exp (-2 * θc / θ))
  have hδ_pos : 0 < δ := lt_min (by linarith) (Real.exp_pos _)
  have hδ_le1 : δ ≤ (1 - ustar) / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ Real.exp (-2 * θc / θ) := min_le_right _ _
  let b := 1 - δ
  have hustar_lt_b : ustar < b := by change ustar < 1 - δ; linarith
  have hb_lt_one : b < 1 := by change 1 - δ < 1; linarith
  have hf_b_neg : floryHugginsf θ θc b < 0 := by
    rw [floryHugginsf_apply]
    have hb_pos : 0 < b := hustar_pos.trans hustar_lt_b
    have h1mb : 1 - b = δ := by change 1 - (1 - δ) = δ; ring
    have hquo_lt : (1 - b) / (1 + b) < Real.exp (-2 * θc / θ) :=
      calc (1 - b) / (1 + b) < 1 - b := div_lt_self (by linarith) (by linarith)
        _ = δ := h1mb
        _ ≤ Real.exp (-2 * θc / θ) := hδ_le2
    have hlog := Real.log_lt_log (div_pos (by linarith) (by linarith)) hquo_lt
    rw [Real.log_exp] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog (half_pos hθ)
    have hsimp : (θ / 2) * (-2 * θc / θ) = -θc := by field_simp [hθ.ne']
    nlinarith
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hustar_lt_b.le
    ((continuousOn_floryHugginsf θ θc).mono fun u hu ↦
      ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hb_lt_one⟩) ⟨hf_b_neg.le, hf_ustar_pos.le⟩
  have hβ_gt : ustar < β := lt_of_le_of_ne hβ_mem.1 fun h ↦ by rw [← h] at hβ_eq; linarith
  have hβ_lt : β < b := lt_of_le_of_ne hβ_mem.2 fun h ↦ by rw [h] at hβ_eq; linarith
  have hβ_Ioo : β ∈ Ioo (0 : ℝ) 1 := ⟨hustar_pos.trans hβ_gt, hβ_lt.trans hb_lt_one⟩
  refine ⟨β, ⟨hβ_Ioo, hβ_eq⟩, fun y ⟨hy_Ioo, hy_eq⟩ ↦ ?_⟩
  rcases le_or_gt y ustar with hy_le | hy_gt
  · have : 0 < floryHugginsf θ θc y := by
      simpa using hmono ⟨le_rfl, hustar_pos.le⟩ ⟨hy_Ioo.1.le, hy_le⟩ hy_Ioo.1
    linarith
  · exact hanti.injOn ⟨hy_gt.le, hy_Ioo.2⟩ ⟨hβ_gt.le, hβ_Ioo.2⟩ (hy_eq.trans hβ_eq.symm)

/-- Unique positive root $\beta \in (0, 1)$ of the Flory–Huggins reaction function
$f(\beta) = 0$ for $0 < \theta < \theta_c$. -/
noncomputable def floryHugginsBeta (θ θc : ℝ) (hθ : 0 < θ) (hθc : θ < θc) : ℝ :=
  (existsUnique_floryHuggins_beta hθ hθc).choose

/-- Specification of `floryHugginsBeta`: membership in $(0, 1)$ and vanishing of `floryHugginsf`. -/
theorem floryHugginsBeta_spec {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsBeta θ θc hθ hθc ∈ Ioo (0 : ℝ) 1 ∧
      floryHugginsf θ θc (floryHugginsBeta θ θc hθ hθc) = 0 :=
  (existsUnique_floryHuggins_beta hθ hθc).choose_spec.1

/-- The Flory–Huggins equilibrium root lies strictly inside $(0, 1)$. -/
theorem floryHugginsBeta_mem {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsBeta θ θc hθ hθc ∈ Ioo (0 : ℝ) 1 :=
  (floryHugginsBeta_spec hθ hθc).1

/-- Positivity of `floryHugginsBeta`. -/
theorem floryHugginsBeta_pos {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    0 < floryHugginsBeta θ θc hθ hθc :=
  (floryHugginsBeta_mem hθ hθc).1

/-- Strict upper bound `floryHugginsBeta < 1`. -/
theorem floryHugginsBeta_lt_one {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsBeta θ θc hθ hθc < 1 :=
  (floryHugginsBeta_mem hθ hθc).2

/-- `floryHugginsBeta` is a zero of `floryHugginsf`. -/
theorem floryHugginsBeta_root {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    floryHugginsf θ θc (floryHugginsBeta θ θc hθ hθc) = 0 :=
  (floryHugginsBeta_spec hθ hθc).2

/-- Uniqueness of `floryHugginsBeta` among roots of `floryHugginsf` in $(0, 1)$. -/
theorem floryHugginsBeta_unique {θ θc y : ℝ} (hθ : 0 < θ) (hθc : θ < θc)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hroot : floryHugginsf θ θc y = 0) :
    y = floryHugginsBeta θ θc hθ hθc :=
  (existsUnique_floryHuggins_beta hθ hθc).choose_spec.2 y ⟨hy, hroot⟩

/-- For $0 < \theta < \theta_c$, the Flory–Huggins reaction function satisfies
`IsPotentialMonotone` on $(-1, 1)$ with equilibrium bound `floryHugginsBeta θ θc hθ hθc`. -/
theorem floryHuggins_isPotentialMonotone {θ θc : ℝ} (hθ : 0 < θ) (hθc : θ < θc) :
    IsPotentialMonotone (Ioo (-1 : ℝ) 1) (floryHugginsf θ θc)
      (floryHugginsBeta θ θc hθ hθc) := by
  let β := floryHugginsBeta θ θc hθ hθc
  have hβ_pos : 0 < β := floryHugginsBeta_pos hθ hθc
  have hβ_lt : β < 1 := floryHugginsBeta_lt_one hθ hθc
  have hβ_root : floryHugginsf θ θc β = 0 := floryHugginsBeta_root hθ hθc
  have hmono := floryHugginsf_strictMonoOn_to_crit hθ hθc
  have hanti := floryHugginsf_strictAntiOn_from_crit hθ hθc
  have hβ_gt_ustar : Real.sqrt (1 - θ / θc) < β := by
    by_contra hle; push Not at hle
    have : 0 < floryHugginsf θ θc β := by
      simpa using hmono ⟨le_rfl, hβ_pos.le.trans hle⟩ ⟨hβ_pos.le, hle⟩ hβ_pos
    linarith
  have hneg_gt : ∀ u ∈ Ioo (-1 : ℝ) 1, β < u → floryHugginsf θ θc u < 0 := fun u hu hgt ↦ by
    have := hanti ⟨hβ_gt_ustar.le, hβ_lt⟩ ⟨(hβ_gt_ustar.trans hgt).le, hu.2⟩ hgt
    linarith
  refine ⟨hβ_pos, ⟨by linarith, hβ_lt⟩, ⟨by linarith, by linarith⟩, hβ_root, ?_, ?_, hneg_gt⟩
  · rw [floryHugginsf_neg, hβ_root, neg_zero]
  · intro u hu hlt
    have hneg := hneg_gt (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith)
    rw [floryHugginsf_neg] at hneg; linarith

/-! ### Spatial Periodicity, Two-Dimensional Laplacian, and Continuous MBP -/

/-- Spatial $L$-periodicity in both coordinates for a time-dependent two-dimensional phase-field
function $\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
def IsPeriodic2D (L : ℝ) (φ : ℝ × ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t, φ (x + L, y) t = φ (x, y) t ∧ φ (x, y + L) t = φ (x, y) t

/-- Unfolding identity for `IsPeriodic2D`. -/
lemma isPeriodic2D_def (L : ℝ) (φ : ℝ × ℝ → ℝ → ℝ) :
    IsPeriodic2D L φ =
      (∀ x y t, φ (x + L, y) t = φ (x, y) t ∧ φ (x, y + L) t = φ (x, y) t) := (rfl)

/-- Logical characterization of `IsPeriodic2D`. -/
@[simp, grind =] theorem isPeriodic2D_iff {L : ℝ} {φ : ℝ × ℝ → ℝ → ℝ} :
    IsPeriodic2D L φ ↔
      ∀ x y t, φ (x + L, y) t = φ (x, y) t ∧ φ (x, y + L) t = φ (x, y) t := Iff.rfl

private lemma IsPeriodic2D.add_int_mul_fst {L : ℝ} {φ : ℝ × ℝ → ℝ → ℝ}
    (hper : IsPeriodic2D L φ) (x y t : ℝ) (k : ℤ) :
    φ (x + (k : ℝ) * L, y) t = φ (x, y) t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : x + (((n : ℤ) + 1 : ℤ) : ℝ) * L = (x + ((n : ℤ) : ℝ) * L) + L := by
      push_cast; ring
    rw [hstep, (hper _ _ _).1, ih]
  | pred n ih =>
    have hstep : (x + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * L) + L = x + ((-((n : ℤ)) : ℤ) : ℝ) * L := by
      push_cast; ring
    rw [← (hper (x + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * L) y t).1, hstep, ih]

private lemma IsPeriodic2D.add_int_mul_snd {L : ℝ} {φ : ℝ × ℝ → ℝ → ℝ}
    (hper : IsPeriodic2D L φ) (x y t : ℝ) (k : ℤ) :
    φ (x, y + (k : ℝ) * L) t = φ (x, y) t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : y + (((n : ℤ) + 1 : ℤ) : ℝ) * L = (y + ((n : ℤ) : ℝ) * L) + L := by
      push_cast; ring
    rw [hstep, (hper _ _ _).2, ih]
  | pred n ih =>
    have hstep : (y + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * L) + L = y + ((-((n : ℤ)) : ℤ) : ℝ) * L := by
      push_cast; ring
    rw [← (hper x (y + ((-((n : ℤ)) - 1 : ℤ) : ℝ) * L) t).2, hstep, ih]

private lemma IsPeriodic2D.exists_mem_box_eq {L : ℝ} {φ : ℝ × ℝ → ℝ → ℝ}
    (hL : 0 < L) (hper : IsPeriodic2D L φ) (p : ℝ × ℝ) (t : ℝ) :
    ∃ q ∈ Icc 0 L ×ˢ Icc 0 L, φ p t = φ q t := by
  let kx : ℤ := ⌊p.1 / L⌋
  let ky : ℤ := ⌊p.2 / L⌋
  let x₀ : ℝ := p.1 - (kx : ℝ) * L
  let y₀ : ℝ := p.2 - (ky : ℝ) * L
  have hx0 : x₀ ∈ Icc 0 L := ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (p.1 / L))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (p.1 / L))]⟩
  have hy0 : y₀ ∈ Icc 0 L := ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (p.2 / L))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (p.2 / L))]⟩
  refine ⟨(x₀, y₀), ⟨hx0, hy0⟩, ?_⟩
  rw [show p = (x₀ + (kx : ℝ) * L, y₀ + (ky : ℝ) * L) by ext <;> dsimp [x₀, y₀] <;> ring,
    hper.add_int_mul_fst, hper.add_int_mul_snd]

/-- Two-dimensional spatial Laplacian $\Delta u(x, y) = \partial_{xx} u + \partial_{yy} u$ defined
via iterated coordinate derivatives on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def laplacian2D (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
    deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2

/-- Unfolding identity for `laplacian2D`. -/
lemma laplacian2D_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p =
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 := (rfl)

/-- Pointwise evaluation formula for `laplacian2D`. -/
@[simp, grind =] theorem laplacian2D_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D u p =
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 := (rfl)

/-- Negation linearity $\Delta(-u)(p) = -\Delta u(p)$ of `laplacian2D`. -/
theorem laplacian2D_neg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    laplacian2D (-u) p = -laplacian2D u p := by
  simp only [laplacian2D_apply, Pi.neg_apply]
  have hx : (fun x ↦ deriv (fun x' ↦ -u (x', p.2)) x) =
      -(fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) :=
    funext fun _ ↦ deriv.neg (f := fun x' ↦ u (x', p.2))
  have hy : (fun y ↦ deriv (fun y' ↦ -u (p.1, y')) y) =
      -(fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) :=
    funext fun _ ↦ deriv.neg (f := fun y' ↦ u (p.1, y'))
  rw [hx, hy, deriv.neg, deriv.neg]; ring

private lemma second_deriv_nonneg_of_isMinOn {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiff ℝ 2 g) (hmin : IsMinOn g Set.univ x₀) :
    0 ≤ deriv (deriv g) x₀ := by
  have hdiff1 : Differentiable ℝ g := (contDiff_one_iff_deriv.mp (hg.of_le (by norm_num))).1
  have hdiff2 : DifferentiableAt ℝ (deriv g) x₀ :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hg).2.2).1 x₀
  have hd0 : deriv g x₀ = 0 := (hmin.isLocalMin univ_mem).deriv_eq_zero
  by_contra hlt; push Not at hlt
  have hev : {y | slope (deriv g) x₀ y < 0} ∈ 𝓝[≠] x₀ :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff2.hasDerivAt).eventually (Iio_mem_nhds hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hanti : StrictAntiOn g (Icc x₀ (x₀ + r / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ (x₀ + r / 2)) hdiff1.continuous.continuousOn ?_
    rw [interior_Icc]
    intro y hy
    have hd : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
    have hsl : slope (deriv g) x₀ y < 0 := hball ⟨hd, ne_of_gt hy.1⟩
    rwa [slope_def_field, hd0, sub_zero, div_lt_iff₀ (sub_pos.mpr hy.1), zero_mul] at hsl
  have hlt_val := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (lt_add_of_pos_right x₀ (half_pos hr))
  have hge_val : g x₀ ≤ g (x₀ + r / 2) := hmin (mem_univ _)
  linarith

/-- Two-dimensional second-derivative minimum principle: if $u : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ is $C^2$ along both coordinate slices through $p$ and attains a global minimum on
$\mathbb{R}^2$ at $p$, then $0 \le \Delta u(p)$. -/
theorem laplacian2D_nonneg_of_isMinOn {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : ContDiff ℝ 2 (fun x ↦ u (x, p.2))) (hy : ContDiff ℝ 2 (fun y ↦ u (p.1, y)))
    (hmin : IsMinOn u Set.univ p) : 0 ≤ laplacian2D u p :=
  add_nonneg (second_deriv_nonneg_of_isMinOn hx fun x _ ↦ hmin (mem_univ (x, p.2)))
    (second_deriv_nonneg_of_isMinOn hy fun y _ ↦ hmin (mem_univ (p.1, y)))

/-- Two-dimensional second-derivative maximum principle: if $u : \mathbb{R} \times \mathbb{R} \to
\mathbb{R}$ is $C^2$ along both coordinate slices through $p$ and attains a global maximum on
$\mathbb{R}^2$ at $p$, then $\Delta u(p) \le 0$. -/
theorem laplacian2D_nonpos_of_isMaxOn {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : ContDiff ℝ 2 (fun x ↦ u (x, p.2))) (hy : ContDiff ℝ 2 (fun y ↦ u (p.1, y)))
    (hmax : IsMaxOn u Set.univ p) : laplacian2D u p ≤ 0 := by
  have hmin : IsMinOn (-u) Set.univ p := fun q hq ↦ show -u p ≤ -u q from neg_le_neg (hmax hq)
  have hnn := laplacian2D_nonneg_of_isMinOn hx.neg hy.neg hmin
  rw [laplacian2D_neg] at hnn; linarith

private lemma differentiableOn_Ioo_and_withinAt_Iic_of_Ioc {v : ℝ → ℝ} {T t : ℝ}
    (hd : DifferentiableOn ℝ v (Ioc 0 T)) (ht : t ∈ Ioc 0 T) :
    DifferentiableOn ℝ v (Ioo 0 t) ∧ DifferentiableWithinAt ℝ v (Iic t) t := by
  refine ⟨hd.mono fun s hs ↦ ⟨hs.1, hs.2.le.trans ht.2⟩, ?_⟩
  have h1 : DifferentiableWithinAt ℝ v (Iic t ∩ Ioi 0) t := by
    rw [show Iic t ∩ Ioi 0 = Ioc 0 t from Set.ext fun _ ↦ and_comm]
    exact (hd t ht).mono (Ioc_subset_Ioc_right ht.2)
  exact (differentiableWithinAt_inter (Ioi_mem_nhds ht.1)).mp h1

private lemma continuousOn_box_sup_abs {L T : ℝ} {φ : ℝ × ℝ → ℝ → ℝ} (hL : 0 < L)
    (hcont : ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun t ↦ sSup ((fun p ↦ |φ p t|) '' (Icc 0 L ×ˢ Icc 0 L))) (Icc 0 T) := by
  let K : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 L
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩
  have hcont_abs : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ |φ q.1 q.2|) (K ×ˢ Icc 0 T) :=
    (continuous_abs.comp_continuousOn hcont).mono (prod_mono (subset_univ K) Subset.rfl)
  have hunif := (hK_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont_abs
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hslice : ∀ u ∈ Icc 0 T, BddAbove ((fun p ↦ |φ p u|) '' K) := fun u hu ↦ by
    have hm : MapsTo (fun p ↦ (p, u)) K (K ×ˢ Icc 0 T) := fun p hp ↦ ⟨hp, hu⟩
    have hc : ContinuousOn (fun p ↦ |φ p u|) K :=
      hcont_abs.comp (continuousOn_id.prodMk continuousOn_const) hm
    exact (hK_comp.image_of_continuousOn hc).bddAbove
  have hpt : ∀ p ∈ K, |(|φ p s| - |φ p t|)| < ε / 2 := fun p hp ↦ by
    have hd_eq : dist (p, s) (p, t) = dist s t := by simp [Prod.dist_eq]
    simpa [Real.dist_eq] using hdist (p, s) ⟨hp, hs⟩ (p, t) ⟨hp, ht⟩ (hd_eq ▸ hst)
  have hle1 : sSup ((fun p ↦ |φ p s|) '' K) ≤ sSup ((fun p ↦ |φ p t|) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image _) fun y hy ↦ ?_
    rcases hy with ⟨p, hp, rfl⟩
    have hmem_t : |φ p t| ∈ (fun q ↦ |φ q t|) '' K := mem_image_of_mem _ hp
    linarith [(le_abs_self _).trans (hpt p hp).le, le_csSup (hslice t ht) hmem_t]
  have hle2 : sSup ((fun p ↦ |φ p t|) '' K) ≤ sSup ((fun p ↦ |φ p s|) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image _) fun y hy ↦ ?_
    rcases hy with ⟨p, hp, rfl⟩
    have hmem_s : |φ p s| ∈ (fun q ↦ |φ q s|) '' K := mem_image_of_mem _ hp
    linarith [(neg_le_abs _).trans (hpt p hp).le, le_csSup (hslice s hs) hmem_s]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **General continuous maximum-bound principle for the spatially periodic tFAC equation**:
for $0 < \alpha < 1$, $L, T, m, \varepsilon > 0$, and any potential $f$ satisfying
`IsPotentialMonotone dom f β`, if a spatially $L$-periodic phase-field solution
$\varphi : \mathbb{R}^2 \times [0, T] \to \mathbb{R}$ is jointly continuous on
$\mathbb{R}^2 \times [0, T]$, coordinatewise $C^2$ in space on $(0, T]$ with values in
$\mathrm{dom}$, differentiable in time on $(0, T]$ with $(1 - \alpha)$-Riemann–Liouville integrable
time derivative, solves ${}_0^C D_t^\alpha \varphi = m (\varepsilon^2 \Delta \varphi + f(\varphi))$
on $\mathbb{R}^2 \times (0, T]$, and satisfies $|\varphi(p, 0)| \le \beta$ for all
$p \in \mathbb{R}^2$, then $|\varphi(p, t)| \le \beta$ for all $p \in \mathbb{R}^2$ and
$t \in [0, T]$. -/
theorem continuous_mbp_tFAC {α L T m ε β : ℝ} {dom : Set ℝ} {f : ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hT : 0 < T) (hm : 0 < m) (hε : 0 < ε)
    (hf : IsPotentialMonotone dom f β) (hper : IsPeriodic2D L φ)
    (hcont : ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Icc 0 T))
    (hspace : ∀ t ∈ Ioc 0 T, ∀ p : ℝ × ℝ,
      ContDiff ℝ 2 (fun x ↦ φ (x, p.2) t) ∧ ContDiff ℝ 2 (fun y ↦ φ (p.1, y) t))
    (hmem : ∀ p, ∀ t ∈ Ioc 0 T, φ p t ∈ dom)
    (htime_diff : ∀ p, DifferentiableOn ℝ (φ p) (Ioc 0 T))
    (htime_int : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv (φ p)) t)
    (hpde : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.caputoDeriv α 0 (φ p) t =
        m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p + f (φ p t)))
    (hinit : ∀ p, |φ p 0| ≤ β) :
    ∀ p, ∀ t ∈ Icc 0 T, |φ p t| ≤ β := by
  by_contra hnot; push Not at hnot
  obtain ⟨p₁, t₁, ht₁, hgt₁⟩ := hnot
  let K : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 L
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩⟩
  let M : ℝ → ℝ := fun t ↦ sSup ((fun p ↦ |φ p t|) '' K)
  have hcont_slice : ∀ t ∈ Icc 0 T, ContinuousOn (fun p ↦ |φ p t|) K := fun t ht ↦ by
    have hm : MapsTo (fun p ↦ (p, t)) K (Set.univ ×ˢ Icc 0 T) := fun p _ ↦ ⟨mem_univ p, ht⟩
    exact (continuous_abs.comp_continuousOn hcont).comp (continuousOn_id.prodMk continuousOn_const)
      hm
  have hle_M : ∀ p, ∀ t ∈ Icc 0 T, |φ p t| ≤ M t := fun p t ht ↦ by
    obtain ⟨q, hqK, hpq⟩ := hper.exists_mem_box_eq hL p t
    have hmem_q : |φ q t| ∈ (fun r ↦ |φ r t|) '' K := mem_image_of_mem _ hqK
    exact hpq ▸ le_csSup (hK_comp.image_of_continuousOn (hcont_slice t ht)).bddAbove hmem_q
  have hex_M : ∀ t ∈ Icc 0 T, ∃ p ∈ K, |φ p t| = M t := fun t ht ↦ by
    obtain ⟨p, hpK, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne (hcont_slice t ht)
    refine ⟨p, hpK, le_antisymm (hle_M p t ht) (csSup_le (hK_ne.image _) fun y hy ↦ ?_)⟩
    rcases hy with ⟨q, hqK, rfl⟩
    exact hpmax hqK
  have hM0 : M 0 ≤ β := by obtain ⟨p₀, _, hp₀⟩ := hex_M 0 ⟨le_rfl, hT.le⟩; exact hp₀ ▸ hinit p₀
  have hMt₁ : β < M t₁ := hgt₁.trans_le (hle_M p₁ t₁ ht₁)
  let δ := (M t₁ - β) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hM_cont : ContinuousOn M (Icc 0 t₁) :=
    (continuousOn_box_sup_abs hL hcont).mono (Icc_subset_Icc_right ht₁.2)
  let S : Set ℝ := {t ∈ Icc 0 t₁ | β + δ ≤ M t}
  have ht₁_S : t₁ ∈ S := ⟨⟨ht₁.1, le_rfl⟩, by dsimp [δ]; linarith⟩
  have hS_ne : S.Nonempty := ⟨t₁, ht₁_S⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tstar := sInf S
  have htstar_nn : 0 ≤ tstar := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have htstar_le : tstar ≤ t₁ := csInf_le hS_bdd ht₁_S
  have htstar_Icc : tstar ∈ Icc 0 T := ⟨htstar_nn, htstar_le.trans ht₁.2⟩
  have hMtstar_ge : β + δ ≤ M tstar := by
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hM_cont tstar ⟨htstar_nn, htstar_le⟩) (β + δ - M tstar) (by linarith)
    have hle_all : ∀ s ∈ S, tstar + r ≤ s := fun s hs ↦ by
      by_contra hlt_r; push Not at hlt_r
      have hd : dist s tstar < r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hs))]; linarith
      have hm := hball hs.1 hd; rw [Real.dist_eq, abs_lt] at hm; linarith [hs.2, hm.2]
    linarith [le_csInf hS_ne hle_all]
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_nn fun h ↦ by
    rw [← h] at hMtstar_ge; linarith
  have hMtstar_le : M tstar ≤ β + δ := by
    by_contra hgt; push Not at hgt
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hM_cont tstar ⟨htstar_nn, htstar_le⟩) (M tstar - (β + δ)) (by linarith)
    let s := max 0 (tstar - r / 2)
    have hs_lt : s < tstar := max_lt htstar_pos (by linarith)
    have hs_Icc : s ∈ Icc 0 t₁ := ⟨le_max_left _ _, hs_lt.le.trans htstar_le⟩
    have hd : dist s tstar < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right 0 (tstar - r / 2)]
    have hm := hball hs_Icc hd; rw [Real.dist_eq, abs_lt] at hm
    linarith [csInf_le hS_bdd ⟨hs_Icc, by linarith [hm.1]⟩]
  have hMtstar_eq : M tstar = β + δ := le_antisymm hMtstar_le hMtstar_ge
  have htstar_Ioc : tstar ∈ Ioc 0 T := ⟨htstar_pos, htstar_Icc.2⟩
  obtain ⟨pstar, _, hpstar_abs⟩ := hex_M tstar htstar_Icc
  rw [hMtstar_eq] at hpstar_abs
  have hbound_time : ∀ s ∈ Icc 0 tstar, |φ pstar s| ≤ β + δ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hpstar_abs.le
    · have hs_not : ¬ β + δ ≤ M s := fun hge ↦
        not_le_of_gt hslt (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans htstar_le⟩, hge⟩)
      exact (hle_M pstar s ⟨hs.1, hslt.le.trans htstar_Icc.2⟩).trans (le_of_not_ge hs_not)
  have hbound_space : ∀ q : ℝ × ℝ, |φ q tstar| ≤ β + δ :=
    fun q ↦ hMtstar_eq ▸ hle_M q tstar htstar_Icc
  have hcont_pstar : ContinuousOn (φ pstar) (Icc 0 tstar) := by
    have hm : MapsTo (fun s ↦ (pstar, s)) (Icc 0 tstar) (Set.univ ×ˢ Icc 0 T) :=
      fun s hs ↦ ⟨mem_univ pstar, hs.1, hs.2.trans htstar_Icc.2⟩
    exact hcont.comp (continuousOn_const.prodMk continuousOn_id) hm
  obtain ⟨hd_ioo, hd_iic⟩ :=
    differentiableOn_Ioo_and_withinAt_Iic_of_Ioc (htime_diff pstar) htstar_Ioc
  have hsp_c2 := hspace tstar htstar_Ioc pstar
  have hpde_at := hpde pstar tstar htstar_Ioc
  rcases (abs_eq (by linarith [hf.beta_pos] : 0 ≤ β + δ)).mp hpstar_abs with hpos_c | hneg_c
  · have hmax_t : IsMaxOn (φ pstar) (Icc 0 tstar) tstar :=
      fun s hs ↦ show φ pstar s ≤ φ pstar tstar from
        (le_abs_self _).trans ((hbound_time s hs).trans hpos_c.symm.le)
    have hmax_x : IsMaxOn (fun q ↦ φ q tstar) Set.univ pstar :=
      fun q _ ↦ show φ q tstar ≤ φ pstar tstar from
        (le_abs_self (φ q tstar)).trans ((hbound_space q).trans hpos_c.symm.le)
    have hcap := PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn' hα0 hα1 htstar_pos
      hcont_pstar hd_ioo hd_iic (htime_int pstar tstar htstar_Ioc) hmax_t
    have hlap := laplacian2D_nonpos_of_isMaxOn hsp_c2.1 hsp_c2.2 hmax_x
    have hf_neg := hf.neg_of_gt (hmem pstar tstar htstar_Ioc) (by linarith [hpos_c])
    have hrhs := mul_neg_of_pos_of_neg hm
      (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_pos_of_pos hε).le hlap) hf_neg)
    linarith
  · have hmin_t : IsMinOn (φ pstar) (Icc 0 tstar) tstar :=
      fun s hs ↦ show φ pstar tstar ≤ φ pstar s from
        hneg_c.le.trans (neg_le_of_abs_le (hbound_time s hs))
    have hmin_x : IsMinOn (fun q ↦ φ q tstar) Set.univ pstar :=
      fun q _ ↦ show φ pstar tstar ≤ φ q tstar from
        hneg_c.le.trans (neg_le_of_abs_le (hbound_space q))
    have hcap := PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn' hα0 hα1 htstar_pos
      hcont_pstar hd_ioo hd_iic (htime_int pstar tstar htstar_Ioc) hmin_t
    have hlap := laplacian2D_nonneg_of_isMinOn hsp_c2.1 hsp_c2.2 hmin_x
    have hf_pos := hf.pos_of_lt_neg (hmem pstar tstar htstar_Ioc) (by linarith [hneg_c])
    have hrhs := mul_pos hm
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_pos_of_pos hε).le hlap) hf_pos)
    linarith

/-- **Continuous maximum-bound principle for the double-well tFAC equation**: if $\varphi$ solves
${}_0^C D_t^\alpha \varphi = m(\varepsilon^2 \Delta \varphi + \varphi - \varphi^3)$ on the
$L$-periodic domain with $|\varphi(p, 0)| \le 1$ for all $p \in \mathbb{R}^2$, then
$|\varphi(p, t)| \le 1$ for all $p \in \mathbb{R}^2$ and $t \in [0, T]$. -/
theorem thm_mbp_tFAC_doubleWell {α L T m ε : ℝ} {φ : ℝ × ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hT : 0 < T) (hm : 0 < m) (hε : 0 < ε)
    (hper : IsPeriodic2D L φ)
    (hcont : ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Icc 0 T))
    (hspace : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun p ↦ φ p t))
    (htime_diff : ∀ p, DifferentiableOn ℝ (φ p) (Ioc 0 T))
    (htime_int : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv (φ p)) t)
    (hpde : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.caputoDeriv α 0 (φ p) t =
        m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p + doubleWellf (φ p t)))
    (hinit : ∀ p, |φ p 0| ≤ 1) :
    ∀ p, ∀ t ∈ Icc 0 T, |φ p t| ≤ 1 :=
  continuous_mbp_tFAC hα0 hα1 hL hT hm hε doubleWell_isPotentialMonotone hper hcont
    (fun t ht _ ↦ ⟨(hspace t ht).comp (contDiff_id.prodMk contDiff_const),
      (hspace t ht).comp (contDiff_const.prodMk contDiff_id)⟩)
    (fun _ _ _ ↦ mem_univ _) htime_diff htime_int hpde hinit

/-- **Continuous maximum-bound principle for the Flory–Huggins tFAC equation**: for
$0 < \theta < \theta_c$, if a $(-1, 1)$-valued spatially $L$-periodic phase-field solution
$\varphi$ solves the tFAC equation with Flory–Huggins reaction term `floryHugginsf θ θc` and
initial bound $|\varphi(p, 0)| \le \beta$ for $\beta =$ `floryHugginsBeta θ θc hθ hθc`,
then $|\varphi(p, t)| \le \beta$ for all $p \in \mathbb{R}^2$ and $t \in [0, T]$. -/
theorem thm_mbp_tFAC_floryHuggins {α L T m ε θ θc : ℝ} {φ : ℝ × ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) (hT : 0 < T) (hm : 0 < m) (hε : 0 < ε)
    (hθ : 0 < θ) (hθc : θ < θc) (hper : IsPeriodic2D L φ)
    (hcont : ContinuousOn (Function.uncurry φ) (Set.univ ×ˢ Icc 0 T))
    (hspace : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun p ↦ φ p t))
    (hmem : ∀ p, ∀ t ∈ Ioc 0 T, φ p t ∈ Ioo (-1 : ℝ) 1)
    (htime_diff : ∀ p, DifferentiableOn ℝ (φ p) (Ioc 0 T))
    (htime_int : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (deriv (φ p)) t)
    (hpde : ∀ p, ∀ t ∈ Ioc 0 T,
      MeasureTheory.caputoDeriv α 0 (φ p) t =
        m * (ε ^ 2 * laplacian2D (fun q ↦ φ q t) p + floryHugginsf θ θc (φ p t)))
    (hinit : ∀ p, |φ p 0| ≤ floryHugginsBeta θ θc hθ hθc) :
    ∀ p, ∀ t ∈ Icc 0 T, |φ p t| ≤ floryHugginsBeta θ θc hθ hθc :=
  continuous_mbp_tFAC hα0 hα1 hL hT hm hε (floryHuggins_isPotentialMonotone hθ hθc) hper hcont
    (fun t ht _ ↦ ⟨(hspace t ht).comp (contDiff_id.prodMk contDiff_const),
      (hspace t ht).comp (contDiff_const.prodMk contDiff_id)⟩)
    hmem htime_diff htime_int hpde hinit

end Papers.arxiv_2508_19965
