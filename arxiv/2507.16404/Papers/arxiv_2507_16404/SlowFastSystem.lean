module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.LeadingOrder

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Slow-Fast Reformulation, Critical Slow Manifold, and Layer Dynamics

Formalization of the slow-fast decomposition in Subsection 3.2 (`\label{sec:TWComp}`, lines 492–560,
including Figure `Slow-fast-dynamics2.png`, `\label{fig:slow-fast-layers}`) of J. Anglada Lloveras,
M. Aguareles, and E. Barrabés, *Analysis of travelling-wave equations in sorption processes*
(`arXiv:2507.16404v3`):

1. **Slow-time system (`\eqref{eq:slow-fast1}`)**: equivalence between the second-order ODE
   `\eqref{eq:ODE2n}` and the first-order slow-time system `y' = z`,
   `ε * z' = (q_e / (q_e + Da)) * z - P(y, ε * z)` with `ε = Pe⁻¹`.
2. **Critical slow manifold (`\eqref{eq:slowset}`)**: setting `ε = 0` yields the curve
   `z = ((q_e + Da) / q_e) * P(y, 0) = q_e ^ (n - 1) * (q_e + Da) * p(y)`, which coincides with
   `leadingOrderRHS` and lies strictly in the fourth quadrant `z < 0` on `y ∈ (0, 1)` when
   `1 ≤ m ≤ n`.
3. **Fast-time system and layer dynamics (`\eqref{eq:slow-fast2}`, `\eqref{eq:slow-fast3}`)**:
   rescaling `ξ = η / ε` gives `ẏ = ε * z`, `ż = (q_e / (q_e + Da)) * z - P(y, ε * z)` with
   equilibria `(0, 0)` and `(1, 0)` for every `ε`; at `ε = 0` the layer system foliates the plane
   into vertical invariant fibers `y = y₀`, with `ż > 0` above and `ż < 0` below the critical
   slow curve and transverse eigenvalue `q_e / (q_e + Da) > 0` (normal hyperbolicity).

## Main declarations

* `Papers.«arxiv-2507.16404».slowFastNonlinearP`, `Papers.«arxiv-2507.16404».IsSlowTimeSystemSol`,
  `Papers.«arxiv-2507.16404».isSecondOrderTravellingWaveSol_iff_isSlowTimeSystemSol`
* `Papers.«arxiv-2507.16404».criticalSlowManifoldZ`,
  `Papers.«arxiv-2507.16404».criticalSlowManifoldZ_eq_leadingOrderRHS`,
  `Papers.«arxiv-2507.16404».criticalSlowManifoldZ_neg_of_mem_Ioo`
* `Papers.«arxiv-2507.16404».IsFastTimeSystemSol`,
  `Papers.«arxiv-2507.16404».isSlowTimeSystemSol_iff_isFastTimeSystemSol`,
  `Papers.«arxiv-2507.16404».fastTimeEquilibrium_zero`,
  `Papers.«arxiv-2507.16404».fastTimeEquilibrium_one`
* `Papers.«arxiv-2507.16404».IsLayerSystemSol`,
  `Papers.«arxiv-2507.16404».layerSystem_y_const`,
  `Papers.«arxiv-2507.16404».layerSystem_z_deriv_sign`,
  `Papers.«arxiv-2507.16404».layerSystem_normallyHyperbolic`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:TWComp}`,
  `\label{eq:slow-fast1}`, `\label{eq:slowset}`, `\label{eq:slow-fast2}`, `\label{eq:slow-fast3}`,
  and Figure `Slow-fast-dynamics2.png` (`\label{fig:slow-fast-layers}`).
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2507_16404

section SlowFastFormulation

/-- Nonlinear reaction term `P(y, ε z) = (1 - α) * (q_e * y - ε * (q_e + Da) * z) ^ n -
α * y ^ m * (1 - q_e * y + ε * (q_e + Da) * z) ^ n` (line 504). -/
def slowFastNonlinearP (Da α q_e : ℝ) (m n : ℕ) (y ez : ℝ) : ℝ :=
  (1 - α) * (q_e * y - ez * (q_e + Da)) ^ n -
    α * y ^ m * (1 - q_e * y + ez * (q_e + Da)) ^ n

theorem slowFastNonlinearP_def (Da α q_e : ℝ) (m n : ℕ) (y ez : ℝ) :
    slowFastNonlinearP Da α q_e m n y ez =
      (1 - α) * (q_e * y - ez * (q_e + Da)) ^ n -
        α * y ^ m * (1 - q_e * y + ez * (q_e + Da)) ^ n :=
  rfl

/-- Slow-time first-order system `\eqref{eq:slow-fast1}` with `ε = PeInv`:
`y' = z` and `ε * z' = (q_e / (q_e + Da)) * z - P(y, ε z)`. -/
def IsSlowTimeSystemSol (Da PeInv α q_e : ℝ) (m n : ℕ) (y z : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,
    HasDerivAt y (z η) η ∧
    HasDerivAt z (deriv z η) η ∧
    PeInv * deriv z η =
      (q_e / (q_e + Da)) * z η - slowFastNonlinearP Da α q_e m n (y η) (PeInv * z η)

/-- Exact equivalence between the second-order ODE `\eqref{eq:ODE2n}` and the slow-time system
`\eqref{eq:slow-fast1}` (`z = F'`). -/
theorem isSecondOrderTravellingWaveSol_iff_isSlowTimeSystemSol {Da PeInv α q_e : ℝ}
    (m n : ℕ) (F : ℝ → ℝ) :
    IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F ↔
      IsSlowTimeSystemSol Da PeInv α q_e m n F (deriv F) := by
  constructor
  · intro h2 η
    obtain ⟨hF1, hF2, heq⟩ := h2 η
    refine ⟨hF1, hF2, ?_⟩
    unfold slowFastNonlinearP
    rw [heq]; ring
  · intro hsf η
    obtain ⟨hF1, hF2, heq⟩ := hsf η
    refine ⟨hF1.deriv ▸ hF1, hF2, ?_⟩
    unfold slowFastNonlinearP at heq
    rw [heq]; ring

/-- Critical slow manifold `\eqref{eq:slowset}` obtained by setting `ε = 0` in
`\eqref{eq:slow-fast1}`:
`z = ((q_e + Da) / q_e) * P(y, 0) = q_e ^ (n - 1) * (q_e + Da) * p(y)`. -/
noncomputable def criticalSlowManifoldZ (Da α q_e : ℝ) (m n : ℕ) (y : ℝ) : ℝ :=
  ((q_e + Da) / q_e) * slowFastNonlinearP Da α q_e m n y 0

theorem criticalSlowManifoldZ_def (Da α q_e : ℝ) (m n : ℕ) (y : ℝ) :
    criticalSlowManifoldZ Da α q_e m n y =
      ((q_e + Da) / q_e) * slowFastNonlinearP Da α q_e m n y 0 :=
  rfl

/-- Identity `\eqref{eq:slowset}`: `criticalSlowManifoldZ` equals `leadingOrderRHS` and
`q_e ^ (n - 1) * (q_e + Da) * p(y)` (`q_e ≠ 0`). -/
theorem criticalSlowManifoldZ_eq_leadingOrderRHS {Da α q_e : ℝ} (hq : q_e ≠ 0)
    (m n : ℕ) (y : ℝ) :
    criticalSlowManifoldZ Da α q_e m n y = leadingOrderRHS Da α q_e m n y := by
  unfold criticalSlowManifoldZ slowFastNonlinearP
  rw [leadingOrderRHS_def, leadingOrderPoly_def]
  simp only [zero_mul, sub_zero, add_zero]
  have hsub : q_e ^ n * (1 / q_e - y) ^ n = (1 - q_e * y) ^ n := by
    rw [← mul_pow]; congr 1; field_simp [hq]
  have hrel : q_e ^ ((1 : ℤ) - (n : ℤ)) * q_e ^ n = q_e := by
    rw [← zpow_natCast q_e n, ← zpow_add₀ hq]
    have hz : (1 : ℤ) - (n : ℤ) + (n : ℤ) = 1 := by ring
    rw [hz, zpow_one]
  apply mul_left_cancel₀ hq
  apply mul_right_cancel₀ (zpow_ne_zero ((1 : ℤ) - (n : ℤ)) hq)
  calc q_e * (((q_e + Da) / q_e) * ((1 - α) * (q_e * y) ^ n - α * y ^ m * (1 - q_e * y) ^ n)) *
          q_e ^ ((1 : ℤ) - (n : ℤ))
      = (q_e + Da) * ((1 - α) * q_e ^ n * y ^ n - α * y ^ m * (q_e ^ n * (1 / q_e - y) ^ n)) *
          q_e ^ ((1 : ℤ) - (n : ℤ)) := by
        rw [hsub]; field_simp [hq]; ring
    _ = (q_e + Da) * ((1 - α) * y ^ n - α * y ^ m * (1 / q_e - y) ^ n) *
          (q_e ^ ((1 : ℤ) - (n : ℤ)) * q_e ^ n) := by ring
    _ = (q_e + Da) * ((1 - α) * y ^ n - α * y ^ m * (1 / q_e - y) ^ n) * q_e := by rw [hrel]
    _ = q_e * ((q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) *
          ((1 - α) * y ^ n - α * y ^ m * (1 / q_e - y) ^ n)) *
          q_e ^ ((1 : ℤ) - (n : ℤ)) := by
        field_simp [zpow_ne_zero ((1 : ℤ) - (n : ℤ)) hq]

/-- For `1 ≤ m ≤ n`, `Da > 0`, and `α, q_e ∈ (0, 1)` satisfying `\eqref{eq:G_inf}`, the critical
slow manifold `\eqref{eq:slowset}` lies strictly in the fourth quadrant `z < 0` on `y ∈ (0, 1)`
(Figure `Slow-fast-dynamics2.png`). -/
theorem criticalSlowManifoldZ_neg_of_mem_Ioo {Da α q_e : ℝ} (hDa : 0 < Da)
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hsips : nonDimSipsRelation α q_e n)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    criticalSlowManifoldZ Da α q_e m n y < 0 := by
  rw [criticalSlowManifoldZ_eq_leadingOrderRHS hq0.ne' m n y, leadingOrderRHS_def]
  exact mul_neg_of_pos_of_neg (leadingOrderRHS_factor_pos hDa hq0 n)
    (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips hy0 hy1)

/-- Fast-time ODE system `\eqref{eq:slow-fast2}` with `ξ = η / ε` (`ε = PeInv`):
`ẏ = ε * z` and `ż = (q_e / (q_e + Da)) * z - P(y, ε * z)`. -/
def IsFastTimeSystemSol (Da PeInv α q_e : ℝ) (m n : ℕ) (Y Z : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ,
    HasDerivAt Y (PeInv * Z ξ) ξ ∧
    HasDerivAt Z
      ((q_e / (q_e + Da)) * Z ξ - slowFastNonlinearP Da α q_e m n (Y ξ) (PeInv * Z ξ)) ξ

/-- Equivalence between `\eqref{eq:slow-fast1}` and the fast-time system `\eqref{eq:slow-fast2}`
under `Y(ξ) = y(ε * ξ)`, `Z(ξ) = z(ε * ξ)` for `ε = PeInv > 0`. -/
theorem isSlowTimeSystemSol_iff_isFastTimeSystemSol {Da PeInv α q_e : ℝ} (hPe : 0 < PeInv)
    (m n : ℕ) (y z : ℝ → ℝ) :
    IsSlowTimeSystemSol Da PeInv α q_e m n y z ↔
      IsFastTimeSystemSol Da PeInv α q_e m n (fun ξ ↦ y (PeInv * ξ)) (fun ξ ↦ z (PeInv * ξ)) := by
  constructor
  · intro hsf ξ
    obtain ⟨hy, hz, heq⟩ := hsf (PeInv * ξ)
    have hlin : HasDerivAt (fun s : ℝ ↦ PeInv * s) PeInv ξ := by
      simpa using (hasDerivAt_id ξ).const_mul PeInv
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def, mul_comm] using hy.comp ξ hlin
    · have hzc : HasDerivAt (fun s : ℝ ↦ z (PeInv * s)) (deriv z (PeInv * ξ) * PeInv) ξ := by
        simpa [Function.comp_def] using hz.comp ξ hlin
      convert hzc using 1
      linarith
  · intro hft η
    have hξ := hft (PeInv⁻¹ * η)
    dsimp only at hξ
    have hmul : PeInv * (PeInv⁻¹ * η) = η := mul_inv_cancel_left₀ hPe.ne' η
    rw [hmul] at hξ
    obtain ⟨hY, hZ⟩ := hξ
    have hlin : HasDerivAt (fun s : ℝ ↦ PeInv⁻¹ * s) PeInv⁻¹ η := by
      simpa using (hasDerivAt_id η).const_mul PeInv⁻¹
    have hy : HasDerivAt y (z η) η := by
      have hc := hY.comp η hlin
      have hfn : (fun s : ℝ ↦ y (PeInv * s)) ∘ (fun s : ℝ ↦ PeInv⁻¹ * s) = y := by
        ext s; simp [mul_inv_cancel_left₀ hPe.ne']
      rw [hfn] at hc
      convert hc using 1
      field_simp [hPe.ne']
    have hz : HasDerivAt z
        (PeInv⁻¹ * ((q_e / (q_e + Da)) * z η - slowFastNonlinearP Da α q_e m n (y η) (PeInv * z η)))
        η := by
      have hc := hZ.comp η hlin
      have hfn : (fun s : ℝ ↦ z (PeInv * s)) ∘ (fun s : ℝ ↦ PeInv⁻¹ * s) = z := by
        ext s; simp [mul_inv_cancel_left₀ hPe.ne']
      rw [hfn] at hc
      convert hc using 1
      ring
    refine ⟨hy, hz.deriv ▸ hz, ?_⟩
    rw [hz.deriv]
    field_simp [hPe.ne']

/-- `(0, 0)` is an equilibrium of the fast-time system `\eqref{eq:slow-fast2}` for all `ε = PeInv`
when `1 ≤ m` and `1 ≤ n` (line 539). -/
theorem fastTimeEquilibrium_zero (Da PeInv α q_e : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsFastTimeSystemSol Da PeInv α q_e m n (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro ξ
  refine ⟨by simpa using hasDerivAt_const ξ (0 : ℝ), ?_⟩
  unfold slowFastNonlinearP
  simp only [mul_zero, zero_pow (by omega : m ≠ 0), zero_pow (by omega : n ≠ 0),
    zero_mul, sub_zero]
  exact hasDerivAt_const ξ (0 : ℝ)

/-- `(1, 0)` is an equilibrium of the fast-time system `\eqref{eq:slow-fast2}` for all `ε = PeInv`
when `\eqref{eq:G_inf}` holds (line 539). -/
theorem fastTimeEquilibrium_one {Da PeInv α q_e : ℝ} (hα1 : 1 - α ≠ 0) (hq1 : 1 - q_e ≠ 0)
    (m n : ℕ) (hsips : nonDimSipsRelation α q_e n) :
    IsFastTimeSystemSol Da PeInv α q_e m n (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro ξ
  refine ⟨by simpa using hasDerivAt_const ξ (1 : ℝ), ?_⟩
  unfold slowFastNonlinearP
  rw [nonDimSipsRelation_iff] at hsips
  rw [div_pow, div_eq_div_iff hα1 (pow_ne_zero n hq1)] at hsips
  simp only [mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one, zero_sub]
  have hzero : (1 - α) * q_e ^ n - α * (1 - q_e) ^ n = 0 := by linarith
  rw [hzero, neg_zero]
  exact hasDerivAt_const ξ (0 : ℝ)

/-- Layer ODE system `\eqref{eq:slow-fast3}` obtained by setting `ε = 0` in `\eqref{eq:slow-fast2}`:
`Ẏ = 0` and `Ż = (q_e / (q_e + Da)) * Z - P(Y, 0)`. -/
def IsLayerSystemSol (Da α q_e : ℝ) (m n : ℕ) (Y Z : ℝ → ℝ) : Prop :=
  ∀ ξ : ℝ,
    HasDerivAt Y 0 ξ ∧
    HasDerivAt Z ((q_e / (q_e + Da)) * Z ξ - slowFastNonlinearP Da α q_e m n (Y ξ) 0) ξ

/-- Along every solution of the layer system `\eqref{eq:slow-fast3}`, the slow coordinate `Y` is
constant (`Y(ξ) = Y(0)`), foliating the phase plane into invariant vertical lines `y = y₀`
(line 551, Figure `Slow-fast-dynamics2.png`). -/
theorem layerSystem_y_const {Da α q_e : ℝ} {m n : ℕ} {Y Z : ℝ → ℝ}
    (hL : IsLayerSystemSol Da α q_e m n Y Z) (ξ : ℝ) :
    Y ξ = Y 0 := by
  have hlt : ∀ a b : ℝ, a < b → Y a = Y b := by
    intro a b hab
    obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope Y hab
      (fun x _ ↦ (hL x).1.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hL x).1.differentiableAt.differentiableWithinAt)
    rw [(hL c).1.deriv, eq_comm, div_eq_zero_iff] at hs
    rcases hs with hsub | hsub <;> linarith
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · exact hlt ξ 0 h
  · rfl
  · exact (hlt 0 ξ h).symm

/-- Layer dynamics sign law (line 552, Figure `Slow-fast-dynamics2.png`): for `q_e > 0` and
`Da > 0`, along any vertical layer `y = y₀`:
- above the critical slow set (`z > criticalSlowManifoldZ Da α q_e m n y₀`), `ż > 0`;
- on the critical slow set (`z = criticalSlowManifoldZ Da α q_e m n y₀`), `ż = 0`;
- below the critical slow set (`z < criticalSlowManifoldZ Da α q_e m n y₀`), `ż < 0`. -/
theorem layerSystem_z_deriv_sign {Da α q_e : ℝ} (hDa : 0 < Da) (hq : 0 < q_e)
    (m n : ℕ) (y₀ z₀ : ℝ) :
    (criticalSlowManifoldZ Da α q_e m n y₀ < z₀ ↔
      0 < (q_e / (q_e + Da)) * z₀ - slowFastNonlinearP Da α q_e m n y₀ 0) ∧
    (z₀ = criticalSlowManifoldZ Da α q_e m n y₀ ↔
      (q_e / (q_e + Da)) * z₀ - slowFastNonlinearP Da α q_e m n y₀ 0 = 0) ∧
    (z₀ < criticalSlowManifoldZ Da α q_e m n y₀ ↔
      (q_e / (q_e + Da)) * z₀ - slowFastNonlinearP Da α q_e m n y₀ 0 < 0) := by
  have hqDa : 0 < q_e + Da := by linarith
  have hfac : 0 < q_e / (q_e + Da) := div_pos hq hqDa
  unfold criticalSlowManifoldZ
  have hident : (q_e / (q_e + Da)) * z₀ - slowFastNonlinearP Da α q_e m n y₀ 0 =
      (q_e / (q_e + Da)) * (z₀ - ((q_e + Da) / q_e) * slowFastNonlinearP Da α q_e m n y₀ 0) := by
    field_simp [hq.ne', hqDa.ne']
  rw [hident]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; exact mul_pos hfac (sub_pos.mpr h)
    · intro h; exact sub_pos.mp ((mul_pos_iff_of_pos_left hfac).mp h)
  · constructor
    · intro h; rw [h, sub_self, mul_zero]
    · intro h
      have h0 := (mul_eq_zero.mp h).resolve_left hfac.ne'
      linarith
  · constructor
    · intro h; exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr h)
    · intro h
      have hneg : z₀ - (q_e + Da) / q_e * slowFastNonlinearP Da α q_e m n y₀ 0 < 0 := by
        by_contra hge
        exact (mul_nonneg hfac.le (not_lt.mp hge)).not_gt h
      linarith

/-- Normal hyperbolicity of the critical slow manifold `\eqref{eq:slowset}` (line 551): the
transverse linearization eigenvalue of the layer vector field with respect to `z` is strictly
positive (`q_e / (q_e + Da) > 0`). -/
theorem layerSystem_normallyHyperbolic {Da α q_e : ℝ} (hDa : 0 < Da) (hq : 0 < q_e)
    (m n : ℕ) (y₀ z₀ : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (q_e / (q_e + Da)) * z - slowFastNonlinearP Da α q_e m n y₀ 0)
      (q_e / (q_e + Da)) z₀ ∧
    0 < q_e / (q_e + Da) := by
  refine ⟨?_, div_pos hq (by linarith)⟩
  simpa using ((hasDerivAt_id z₀).const_mul (q_e / (q_e + Da))).sub_const
    (slowFastNonlinearP Da α q_e m n y₀ 0)

end SlowFastFormulation

end Papers.arxiv_2507_16404
