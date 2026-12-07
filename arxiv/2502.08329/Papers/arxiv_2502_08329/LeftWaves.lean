module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.Defs
public import PaperLib.Analysis.ConservationLaw.BarotropicWave
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Left-Hand Sided Waves for the Shallow-Water Dam-Break Problem

Bridges between the shallow-water wave definitions of `Papers.arxiv_2502_08329.Defs` and the
general barotropic conservation-law wave primitives of `PaperLib.Analysis.PDE.ShallowWater` and
`PaperLib.Analysis.ConservationLaw.BarotropicWave`, followed by the exact classification of
admissible negative-speed wave patterns on $x < 0$ for non-negative inflow $u_l \ge 0$.

## Main declarations

* Bridges to `PDE.ShallowWater` and `ConservationLaw.BarotropicWave`:
  `swEigenvalues_eq_charSpeed`, `froudeSq_eq_froudeNumber_sq`,
  `oneShockVelocity_eq_backShockVelocity`, `oneShockSpeed_eq_backShockSpeed`,
  `twoShockSpeed_eq_frontShockSpeed`, `frontShockVelocity_twoShockVelocity`,
  `rarefactionIntegral_shallowWater`, `oneRarefactionVelocity_eq_rarefactionIntegral`,
  `twoRarefactionVelocity_eq_rarefactionIntegral`, `isOneShock_rankineHugoniot`.
* Negative-speed wave exclusions for $u_l \ge 0$: `IsNegTwoShock`, `IsNegOneShockTwoShock`,
  `IsNegOneRarefactionTwoShock`, `twoShockSpeed_pos`, `not_isNegTwoShock`,
  `not_isNegTwoRarefaction`, `not_isNegOneRarefactionTwoRarefaction`,
  `not_isNegOneRarefactionTwoShock`, `isNegOneShockTwoShock_neg_vel`.
* Exact characterizations of $S_1$, $S_1 + R_2$, and $R_1$ on $x < 0$:
  `oneShockSpeed_lt_zero_iff`, `isNegOneShock_iff_threshold`, `isNegOneShockTwoRarefaction_iff`,
  `isNegOneRarefaction_iff_threshold`, `not_isNegOneRarefaction_of_supercritical`.
* Classification theorems and counterexamples:
  `left_waves_classification_supercritical`, `left_waves_threshold_supercritical`,
  `left_waves_classification_general`, `left_waves_threshold_general`,
  `left_waves_classification_of_nonneg_right`,
  `counterexample_lemma2_subcritical_R1`, `counterexample_lemma2_S1S2`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 3.1 (lines 610–684): characteristic speeds $\lambda_{1,2} = u \pm \sqrt{g h}$, shock
  curves $S_{1,2}$, shock speeds, and rarefaction curves $R_{1,2}$.
* Section 4 (Eq. (13)–(16), Lemma 4.1; `shallow_variable_2.tex:685-901`):
  exclusion of $S_2$, $R_2$, $R_1 + R_2$, and $R_1 + S_2$; inclusion of the composite shock
  pattern $S_1 + S_2$ omitted in the preprint (`counterexample_lemma2_S1S2`); exact threshold
  characterization of $S_1$ and $S_1 + R_2$; and the sharp $R_1$ existence condition correcting
  Case 4 of Lemma 4.1 in the subcritical regime $0 \le u_l < \sqrt{g h_l}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater ConservationLaw MeasureTheory Set

/-! ### 1. Bridges to `PDE.ShallowWater` and `ConservationLaw.BarotropicWave` -/

section Bridges

/-- The shallow-water eigenvalues $\lambda_{1,2} = u \mp \sqrt{g h}$ agree with the barotropic
characteristic speeds $\lambda_{1,3}$ for the quadratic pressure law $p(h) = \frac{g}{2} h^2$
($p'(h) = g h$). -/
theorem swEigenvalues_eq_charSpeed (g h u : ℝ) :
    swEigenvalues g ![h, u] 0 = charSpeedOne (fun s ↦ g * s) h u ∧
      swEigenvalues g ![h, u] 1 = charSpeedThree (fun s ↦ g * s) h u :=
  ⟨rfl, rfl⟩

/-- The squared Froude number `froudeSq g (V 0) (V 1)` equals the square of the canonical
`PDE.ShallowWater.froudeNumber g V` for all $g \ge 0$ and $V_0 \ge 0$. -/
theorem froudeSq_eq_froudeNumber_sq {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ V 0) :
    froudeSq g (V 0) (V 1) = froudeNumber g V ^ 2 := by
  rw [froudeSq_def, froudeNumber_def, div_pow, sq_abs, waveSpeed_sq hg hh]

/-- The $1$-shock post-shock velocity agrees with `ConservationLaw.backShockVelocity` for
$p(h) = \frac{g}{2} h^2$ when $g > 0$, $h_l > 0$, and $h > h_l$. -/
theorem oneShockVelocity_eq_backShockVelocity {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : hₗ < h) :
    oneShockVelocity g hₗ uₗ h =
      backShockVelocity (fun s ↦ g / 2 * s ^ 2) hₗ uₗ h := by
  have hh_pos : 0 < h := hhₗ.trans hh
  have hsub : 0 ≤ h - hₗ := sub_nonneg.2 hh.le
  rw [oneShockVelocity_def, backShockVelocity_def, shockJumpFactor_def]
  congr 1
  rw [← Real.sqrt_sq hsub, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The $1$-shock propagation speed agrees with `ConservationLaw.backShockSpeed` for
$p(h) = \frac{g}{2} h^2$ when $h_l > 0$ and $h > h_l$. -/
theorem oneShockSpeed_eq_backShockSpeed {g hₗ uₗ h : ℝ}
    (hhₗ : 0 < hₗ) (hh : hₗ < h) :
    oneShockSpeed g hₗ uₗ h =
      backShockSpeed (fun s ↦ g / 2 * s ^ 2) hₗ uₗ h := by
  have hsub : h - hₗ ≠ 0 := (sub_pos.2 hh).ne'
  rw [oneShockSpeed_def, backShockSpeed_def]
  congr 2
  field_simp
  ring

/-- The $2$-shock propagation speed from left state $(h_l, u_l)$ to right depth $h < h_l$ agrees
with `ConservationLaw.frontShockSpeed` for $p(h) = \frac{g}{2} h^2$. -/
theorem twoShockSpeed_eq_frontShockSpeed {g hₗ uₗ h : ℝ}
    (hhₗ : 0 < hₗ) (hh : h < hₗ) :
    twoShockSpeed g hₗ uₗ h =
      frontShockSpeed (fun s ↦ g / 2 * s ^ 2) hₗ uₗ h := by
  have hsub : hₗ - h ≠ 0 := (sub_pos.2 hh).ne'
  rw [twoShockSpeed_def, frontShockSpeed_def]
  congr 2
  field_simp
  ring

/-- Along a $2$-shock connecting left state $(h_l, u_l)$ to right state
$(h, \mathrm{twoShockVelocity}(g, h_l, u_l, h))$ with $0 < h < h_l$, the left velocity $u_l$ equals
`ConservationLaw.frontShockVelocity` evaluated from the right state $(h, u)$. -/
theorem frontShockVelocity_twoShockVelocity {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hhₗ : h < hₗ) :
    frontShockVelocity (fun s ↦ g / 2 * s ^ 2) h (twoShockVelocity g hₗ uₗ h) hₗ = uₗ := by
  have hhₗ_pos : 0 < hₗ := hh.trans hhₗ
  have hsub : 0 ≤ hₗ - h := sub_nonneg.2 hhₗ.le
  rw [frontShockVelocity_def, twoShockVelocity_def, shockJumpFactor_def]
  have hsq : Real.sqrt (g / 2 * (1 / h + 1 / hₗ)) * (hₗ - h) =
      Real.sqrt ((g / 2 * h ^ 2 - g / 2 * hₗ ^ 2) * (1 / hₗ - 1 / h)) := by
    rw [← Real.sqrt_sq hsub, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  linarith

private lemma hasDerivAt_two_sqrt_mul {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    HasDerivAt (fun x ↦ 2 * Real.sqrt (g * x)) (Real.sqrt (g * s) / s) s := by
  have hgs : 0 < g * s := mul_pos hg hs
  have hd : HasDerivAt (fun x ↦ g * x) g s := by
    simpa using (hasDerivAt_id s).const_mul g
  have hsq : HasDerivAt (fun x ↦ 2 * Real.sqrt (g * x))
      (2 * (g / (2 * Real.sqrt (g * s)))) s :=
    (hd.sqrt hgs.ne').const_mul 2
  refine hsq.congr_deriv ?_
  have hsqrt_pos : 0 < Real.sqrt (g * s) := Real.sqrt_pos.2 hgs
  have hsq_eq : Real.sqrt (g * s) ^ 2 = g * s := Real.sq_sqrt hgs.le
  field_simp
  linarith

private lemma intervalIntegrable_rarefaction_sw {g a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s ↦ Real.sqrt (g * s) / s) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hcont : ContinuousOn (fun s ↦ Real.sqrt (g * s) / s) (Ioi 0) :=
    (continuous_const.mul continuous_id).sqrt.continuousOn.div continuousOn_id
      (fun _ hx ↦ (mem_Ioi.1 hx).ne')
  refine hcont.mono ?_
  intro s hs
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hs; exact ha.trans_le hs.1
  · rw [uIcc_of_ge hab] at hs; exact hb.trans_le hs.1

/-- Closed-form evaluation of `ConservationLaw.rarefactionIntegral` for the shallow-water sound
speed $c(s) = \sqrt{g s}$: $\int_a^b \frac{\sqrt{g s}}{s}\,ds = 2\sqrt{g b} - 2\sqrt{g a}$. -/
theorem rarefactionIntegral_shallowWater {g a b : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    rarefactionIntegral (fun s ↦ g * s) a b =
      2 * Real.sqrt (g * b) - 2 * Real.sqrt (g * a) := by
  rw [rarefactionIntegral_def]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ 2 * Real.sqrt (g * x)) (fun s hs ↦ ?_)
    (intervalIntegrable_rarefaction_sw ha hb)
  have hs_pos : 0 < s := by
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab] at hs; exact ha.trans_le hs.1
    · rw [uIcc_of_ge hab] at hs; exact hb.trans_le hs.1
  exact hasDerivAt_two_sqrt_mul hg hs_pos

/-- The $1$-rarefaction curve velocity equals $u_l - \int_{h_l}^{h} \frac{\sqrt{g s}}{s}\,ds$. -/
theorem oneRarefactionVelocity_eq_rarefactionIntegral {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    oneRarefactionVelocity g hₗ uₗ h =
      uₗ - rarefactionIntegral (fun s ↦ g * s) hₗ h := by
  rw [oneRarefactionVelocity_def, rarefactionIntegral_shallowWater hg hhₗ hh]
  ring

/-- The $2$-rarefaction curve velocity equals $u_l + \int_{h_l}^{h} \frac{\sqrt{g s}}{s}\,ds$. -/
theorem twoRarefactionVelocity_eq_rarefactionIntegral {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) :
    twoRarefactionVelocity g hₗ uₗ h =
      uₗ + rarefactionIntegral (fun s ↦ g * s) hₗ h := by
  rw [twoRarefactionVelocity_def, rarefactionIntegral_shallowWater hg hhₗ hh]
  ring

private lemma strictConvexOn_shallowWater_pressure_inv {g : ℝ} (hg : 0 < g) :
    StrictConvexOn ℝ (Ioi 0) (fun τ ↦ (fun s ↦ g / 2 * s ^ 2) τ⁻¹) := by
  refine strictConvexOn_comp_inv
    (P := fun s ↦ g / 2 * s ^ 2) (P' := fun s ↦ g * s) (P'' := fun _ ↦ g)
    (fun r _ ↦ ?_) (fun r _ ↦ ?_) (fun r hr ↦ ?_)
  · convert (hasDerivAt_pow 2 r).const_mul (g / 2) using 1
    ring
  · simpa using (hasDerivAt_id r).const_mul g
  · nlinarith

/-- Any admissible $1$-shock `IsOneShock g Vₗ Vᵣ` with $g > 0$ satisfies the conservative
shallow-water Rankine–Hugoniot jump condition and the strict Lax $1$-shock entropy inequality
$\lambda_1(V_r) < \sigma < \lambda_1(V_l)$. -/
theorem isOneShock_rankineHugoniot {g : ℝ} {Vₗ Vᵣ : Fin 2 → ℝ}
    (hg : 0 < g) (hS : IsOneShock g Vₗ Vᵣ) :
    let σ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vᵣ 0);
    -σ • (primToCons Vᵣ - primToCons Vₗ) +
        (swFlux g (primToCons Vᵣ) - swFlux g (primToCons Vₗ)) = 0 ∧
      swEigenvalues g Vᵣ 0 < σ ∧ σ < swEigenvalues g Vₗ 0 := by
  obtain ⟨hhₗ, hh, huᵣ⟩ := hS
  have hhᵣ : 0 < Vᵣ 0 := hhₗ.trans hh
  have hP_le : g / 2 * Vₗ 0 ^ 2 ≤ g / 2 * Vᵣ 0 ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hh.le) (by positivity)
  have hσ_eq : oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vᵣ 0) =
      backShockSpeed (fun s ↦ g / 2 * s ^ 2) (Vₗ 0) (Vₗ 1) (Vᵣ 0) :=
    oneShockSpeed_eq_backShockSpeed hhₗ hh
  have hu_eq : Vᵣ 1 = backShockVelocity (fun s ↦ g / 2 * s ^ 2) (Vₗ 0) (Vₗ 1) (Vᵣ 0) :=
    huᵣ.trans (oneShockVelocity_eq_backShockVelocity hg hhₗ hh)
  refine ⟨?_, ?_⟩
  · have hRH := (isCargoLeRouxRH_iff (fun s ↦ g / 2 * s ^ 2)
      (backShockSpeed (fun s ↦ g / 2 * s ^ 2) (Vₗ 0) (Vₗ 1) (Vᵣ 0))
      (Vₗ 0) 0 (Vₗ 1) (Vᵣ 0) 0
      (backShockVelocity (fun s ↦ g / 2 * s ^ 2) (Vₗ 0) (Vₗ 1) (Vᵣ 0))).1
      (isCargoLeRouxRH_backShock (q := 0) (uₗ := Vₗ 1) hhₗ hh hP_le)
    obtain ⟨hmass, _, hmom⟩ := hRH
    rw [← hσ_eq, ← hu_eq] at hmass hmom
    rw [swFlux_primToCons g hhₗ.ne', swFlux_primToCons g hhᵣ.ne']
    ext i
    fin_cases i
    · simpa [primToCons_zero] using hmass
    · simpa [primToCons_one] using hmom
  · have hLax := backShock_laxEntropy (P' := fun s ↦ g * s) (uₗ := Vₗ 1)
      (strictConvexOn_shallowWater_pressure_inv hg)
      (fun r _ ↦ by
        convert (hasDerivAt_pow 2 r).const_mul (g / 2) using 1
        ring)
      hhₗ hh (by positivity)
    rw [← hσ_eq, ← hu_eq] at hLax
    simpa only [swEigenvalues_zero, waveSpeed_def, charSpeedOne_def, soundSpeed_def] using hLax

end Bridges

/-! ### 2. Exclusion of impossible negative-speed left-hand waves when $u_l \ge 0$ -/

section Exclusions

/-- Single negative-speed $2$-shock on $x < 0$ (excluded when $u_l \ge 0$). -/
@[expose] def IsNegTwoShock (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0

theorem isNegTwoShock_def (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) :
    IsNegTwoShock g Vₗ V₀ =
      (IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0) := rfl

theorem isNegTwoShock_iff (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) :
    IsNegTwoShock g Vₗ V₀ ↔
      IsTwoShock g Vₗ V₀ ∧ twoShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) < 0 := Iff.rfl

/-- For $g > 0$, $h_l > 0$, $h > 0$, and $u_l \ge 0$, the $2$-shock propagation speed is strictly
positive. -/
theorem twoShockSpeed_pos {g hₗ uₗ h : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (hh : 0 < h) (huₗ : 0 ≤ uₗ) :
    0 < twoShockSpeed g hₗ uₗ h := by
  rw [twoShockSpeed_def]
  have hsqrt : 0 < Real.sqrt (g * (h + hₗ) * h / (2 * hₗ)) :=
    Real.sqrt_pos.2 (by positivity)
  linarith

/-- No single negative-speed $2$-shock can propagate into $x < 0$ when $u_l \ge 0$. -/
theorem not_isNegTwoShock {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ IsNegTwoShock g Vₗ V₀ := by
  rintro ⟨⟨hh₀, hh, _⟩, hneg⟩
  linarith [twoShockSpeed_pos hg (hh₀.trans hh) hh₀ huₗ]

/-- No single negative-speed $2$-rarefaction wave $R_2$ can propagate into $x < 0$ when
$u_l \ge 0$, since $u_0 > u_l \ge 0$ forces $\lambda_2(h_0, u_0) > 0$. -/
theorem not_isNegTwoRarefaction {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ IsNegTwoRarefaction g Vₗ V₀ := by
  rintro ⟨⟨hhₗ, hh, hu₀⟩, hchar₂⟩
  rw [twoRarefactionVelocity_def] at hu₀
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hh₀ : 0 < V₀ 0 := hhₗ.trans hh
  have hsqrt_lt : Real.sqrt (g * Vₗ 0) < Real.sqrt (g * V₀ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  linarith

/-- No composite wave $R_1 + R_2$ with negative speeds can propagate into $x < 0$ when
$u_l \ge 0$, since $u_0 > u_l \ge 0$ contradicts $\lambda_2(h_0, u_0) < 0$. -/
theorem not_isNegOneRarefactionTwoRarefaction {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ IsNegOneRarefactionTwoRarefaction g Vₗ V₀ := by
  rintro ⟨Vm, ⟨⟨hhm_pos, hhm_lt_l, hum⟩, _⟩, ⟨⟨_, hhm_lt_0, hu₀⟩, hchar₂⟩, _⟩
  rw [oneRarefactionVelocity_def] at hum
  rw [twoRarefactionVelocity_def] at hu₀
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hh₀ : 0 < V₀ 0 := hhm_pos.trans hhm_lt_0
  have hlt₁ : Real.sqrt (g * Vm 0) < Real.sqrt (g * Vₗ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hlt₂ : Real.sqrt (g * Vm 0) < Real.sqrt (g * V₀ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  linarith

/-- Composite negative-speed wave pattern $S_1 + S_2$ on $x < 0$ via intermediate state
$V_*$. -/
@[expose] def IsNegOneShockTwoShock (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  ∃ Vm : Fin 2 → ℝ,
    IsNegOneShock g Vₗ Vm ∧
    IsNegTwoShock g Vm V₀ ∧
    oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0)

theorem isNegOneShockTwoShock_iff (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) :
    IsNegOneShockTwoShock g Vₗ V₀ ↔
      ∃ Vm : Fin 2 → ℝ,
        IsNegOneShock g Vₗ Vm ∧
        IsNegTwoShock g Vm V₀ ∧
        oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) := Iff.rfl

/-- Composite negative-speed wave pattern $R_1 + S_2$ on $x < 0$ via intermediate state $V_*$
(excluded when $u_l \ge 0$). -/
@[expose] def IsNegOneRarefactionTwoShock (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) : Prop :=
  ∃ Vm : Fin 2 → ℝ,
    IsNegOneRarefaction g Vₗ Vm ∧
    IsNegTwoShock g Vm V₀ ∧
    swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0)

theorem isNegOneRarefactionTwoShock_iff (g : ℝ) (Vₗ V₀ : Fin 2 → ℝ) :
    IsNegOneRarefactionTwoShock g Vₗ V₀ ↔
      ∃ Vm : Fin 2 → ℝ,
        IsNegOneRarefaction g Vₗ Vm ∧
        IsNegTwoShock g Vm V₀ ∧
        swEigenvalues g Vm 0 ≤ twoShockSpeed g (Vm 0) (Vm 1) (V₀ 0) := Iff.rfl

/-- No composite wave $R_1 + S_2$ with negative speeds can propagate into $x < 0$ when
$u_l \ge 0$, since the $1$-rarefaction raises the velocity $u_* > u_l \ge 0$, forcing the
subsequent $2$-shock speed to be strictly positive. -/
theorem not_isNegOneRarefactionTwoShock {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    ¬ IsNegOneRarefactionTwoShock g Vₗ V₀ := by
  rintro ⟨Vm, ⟨⟨hhm_pos, hhm_lt_l, hum⟩, _⟩, ⟨⟨hh0_pos, hhm_gt_0, _⟩, hc2_neg⟩, _⟩
  rw [oneRarefactionVelocity_def] at hum
  have hlt : Real.sqrt (g * Vm 0) < Real.sqrt (g * Vₗ 0) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hum_nonneg : 0 ≤ Vm 1 := by linarith
  linarith [twoShockSpeed_pos hg (hh0_pos.trans hhm_gt_0) hh0_pos hum_nonneg]

/-- Any negative-speed composite shock $S_1 + S_2$ satisfies $u_0 < -\sqrt{g h_0} < 0$. -/
theorem isNegOneShockTwoShock_neg_vel {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hSS : IsNegOneShockTwoShock g Vₗ V₀) :
    V₀ 1 < -Real.sqrt (g * V₀ 0) := by
  rcases hSS with ⟨Vm, _, ⟨⟨hh0_pos, hh0_lt_m, hu0_eq⟩, hc2_neg⟩, _⟩
  have hhm_pos : 0 < Vm 0 := hh0_pos.trans hh0_lt_m
  rw [twoShockVelocity_def] at hu0_eq
  rw [twoShockSpeed_def] at hc2_neg
  have hfac1 : Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) =
      Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * (Vm 0 - V₀ 0) := by
    congr 2; field_simp [hh0_pos.ne', hhm_pos.ne']; ring
  have hfac2 : Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0)) =
      Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 := by
    calc Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0))
        = Real.sqrt ((g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 ^ 2) := by
          congr 1; field_simp [hh0_pos.ne', hhm_pos.ne']
      _ = Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * V₀ 0 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh0_pos.le]
  have hsum : Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) +
      Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0)) =
      Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
    calc Real.sqrt (g / 2 * (1 / V₀ 0 + 1 / Vm 0)) * (Vm 0 - V₀ 0) +
          Real.sqrt (g * (V₀ 0 + Vm 0) * V₀ 0 / (2 * Vm 0))
        = Real.sqrt (g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * Vm 0 := by
          rw [hfac1, hfac2]; ring
      _ = Real.sqrt ((g * (V₀ 0 + Vm 0) / (2 * V₀ 0 * Vm 0)) * Vm 0 ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hhm_pos.le]
      _ = Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
          congr 1; field_simp [hh0_pos.ne', hhm_pos.ne']
  have hcmp : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0)) := by
    refine Real.sqrt_lt_sqrt (mul_pos hg hh0_pos).le ?_
    have hsub : g * Vm 0 * (V₀ 0 + Vm 0) / (2 * V₀ 0) - g * V₀ 0 =
        g * ((Vm 0 - V₀ 0) * (Vm 0 + 2 * V₀ 0)) / (2 * V₀ 0) := by
      field_simp [hh0_pos.ne']; ring
    have hpos : 0 < g * ((Vm 0 - V₀ 0) * (Vm 0 + 2 * V₀ 0)) / (2 * V₀ 0) :=
      div_pos (mul_pos hg (mul_pos (sub_pos.mpr hh0_lt_m) (by linarith))) (by linarith)
    linarith
  linarith

end Exclusions

/-! ### 3. Exact characterizations of $S_1$, $S_1 + R_2$, and $R_1$ on $x < 0$ -/

section Thresholds

/-- For $g > 0$, $h_l > 0$, $u_l \ge 0$, and $h_0 > h_l$, the $1$-shock speed is negative if and
only if $h_0 > \frac{h_l}{2}(\sqrt{1 + 8 z} - 1)$, where $z = u_l^2 / (g h_l)$. -/
theorem oneShockSpeed_lt_zero_iff {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ) (hh₀ : hₗ < h₀) :
    oneShockSpeed g hₗ uₗ h₀ < 0 ↔
      (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) < h₀ := by
  have hh₀_pos : 0 < h₀ := hhₗ.trans hh₀
  have harg_nonneg : 0 ≤ g * (h₀ + hₗ) * h₀ / (2 * hₗ) := by positivity
  have hz_nonneg : 0 ≤ 1 + 8 * froudeSq g hₗ uₗ := by
    rw [froudeSq_def]; positivity
  have hpos_rhs : 0 < 2 * (h₀ / hₗ) + 1 := by positivity
  rw [oneShockSpeed_def, sub_lt_zero]
  constructor
  · intro hlt
    have hsq : uₗ ^ 2 < g * (h₀ + hₗ) * h₀ / (2 * hₗ) := by
      nlinarith [Real.sq_sqrt harg_nonneg, Real.sqrt_nonneg (g * (h₀ + hₗ) * h₀ / (2 * hₗ))]
    have hquad : 1 + 8 * froudeSq g hₗ uₗ < (2 * (h₀ / hₗ) + 1) ^ 2 := by
      rw [froudeSq_def]
      have hmul : 2 * hₗ * uₗ ^ 2 < g * (h₀ + hₗ) * h₀ := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * hₗ)).1 hsq
        linarith
      have hdiv : (2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2) < (g * (h₀ + hₗ) * h₀) / (g * hₗ ^ 2) :=
        div_lt_div_of_pos_right hmul (by positivity)
      have hlhs : 1 + 8 * (uₗ ^ 2 / (g * hₗ)) =
          1 + 4 * ((2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2)) := by
        field_simp; ring
      have hrhs : (2 * (h₀ / hₗ) + 1) ^ 2 =
          1 + 4 * ((g * (h₀ + hₗ) * h₀) / (g * hₗ ^ 2)) := by
        field_simp; ring
      linarith
    have hsqrt_lt : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) < 2 * (h₀ / hₗ) + 1 := by
      have h1 : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) <
          Real.sqrt ((2 * (h₀ / hₗ) + 1) ^ 2) :=
        Real.sqrt_lt_sqrt hz_nonneg hquad
      rwa [Real.sqrt_sq hpos_rhs.le] at h1
    have hmul2 : hₗ * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) <
        hₗ * (2 * (h₀ / hₗ)) :=
      mul_lt_mul_of_pos_left (by linarith) hhₗ
    have hrhs2 : hₗ * (2 * (h₀ / hₗ)) = 2 * h₀ := by field_simp
    linarith
  · intro hgt
    have hmul2 : hₗ * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1) < 2 * h₀ := by linarith
    have hdiv2 : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1 < 2 * (h₀ / hₗ) := by
      have := (lt_div_iff₀' hhₗ).2 hmul2
      convert this using 1
      field_simp
    have hsqrt_lt : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) < 2 * (h₀ / hₗ) + 1 := by linarith
    have hquad : 1 + 8 * froudeSq g hₗ uₗ < (2 * (h₀ / hₗ) + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hz_nonneg, Real.sqrt_nonneg (1 + 8 * froudeSq g hₗ uₗ)]
    rw [froudeSq_def] at hquad
    have hlhs : 1 + 8 * (uₗ ^ 2 / (g * hₗ)) =
        1 + 4 * ((2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2)) := by
      field_simp; ring
    have hrhs : (2 * (h₀ / hₗ) + 1) ^ 2 =
        1 + 4 * ((g * (h₀ + hₗ) * h₀) / (g * hₗ ^ 2)) := by
      field_simp; ring
    have hdiv : (2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2) < (g * (h₀ + hₗ) * h₀) / (g * hₗ ^ 2) := by
      linarith
    have hmul : 2 * hₗ * uₗ ^ 2 < g * (h₀ + hₗ) * h₀ :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < g * hₗ ^ 2)).1 hdiv
    have hsq : uₗ ^ 2 < g * (h₀ + hₗ) * h₀ / (2 * hₗ) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * hₗ)]
      linarith
    have h1 : Real.sqrt (uₗ ^ 2) < Real.sqrt (g * (h₀ + hₗ) * h₀ / (2 * hₗ)) :=
      Real.sqrt_lt_sqrt (sq_nonneg uₗ) hsq
    rwa [Real.sqrt_sq huₗ] at h1

/-- Threshold and Hugoniot-velocity characterization of a single negative-speed $1$-shock
`IsNegOneShock g Vₗ V₀`. -/
theorem isNegOneShock_iff_threshold {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) :
    IsNegOneShock g Vₗ V₀ ↔
      max (Vₗ 0) ((Vₗ 0 / 2) * (Real.sqrt (1 + 8 * froudeSq g (Vₗ 0) (Vₗ 1)) - 1)) < V₀ 0 ∧
        V₀ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) := by
  rw [isNegOneShock_iff, isOneShock_iff, max_lt_iff]
  constructor
  · rintro ⟨⟨_, hh, hu⟩, hspd⟩
    exact ⟨⟨hh, (oneShockSpeed_lt_zero_iff hg hhₗ huₗ hh).1 hspd⟩, hu⟩
  · rintro ⟨⟨hh, hthr⟩, hu⟩
    exact ⟨⟨hhₗ, hh, hu⟩, (oneShockSpeed_lt_zero_iff hg hhₗ huₗ hh).2 hthr⟩

private lemma shockJump_radicand_eq {g hₗ s : ℝ} (hhₗ : 0 < hₗ) (hs : 0 < s) :
    g / 2 * (1 / s + 1 / hₗ) * (s - hₗ) ^ 2 =
      g / (2 * hₗ) * (s ^ 2 - hₗ * s - hₗ ^ 2 + hₗ ^ 3 / s) := by
  field_simp
  ring

private lemma strictMonoOn_oneShockDrop {g hₗ : ℝ} (hg : 0 < g) (hhₗ : 0 < hₗ) :
    StrictMonoOn
      (fun s ↦ Real.sqrt (g / 2 * (1 / s + 1 / hₗ)) * (s - hₗ))
      (Ici hₗ) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  dsimp only
  have hs₁_le : hₗ ≤ s₁ := hs₁
  have hs₁_pos : 0 < s₁ := hhₗ.trans_le hs₁_le
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hlt
  have hsub₁ : 0 ≤ s₁ - hₗ := sub_nonneg.2 hs₁_le
  have hsub₂ : 0 ≤ s₂ - hₗ := sub_nonneg.2 (hs₁_le.trans hlt.le)
  have heq₁ : Real.sqrt (g / 2 * (1 / s₁ + 1 / hₗ)) * (s₁ - hₗ) =
      Real.sqrt (g / (2 * hₗ) * (s₁ ^ 2 - hₗ * s₁ - hₗ ^ 2 + hₗ ^ 3 / s₁)) := by
    rw [← Real.sqrt_sq hsub₁, ← Real.sqrt_mul (by positivity), shockJump_radicand_eq hhₗ hs₁_pos]
  have heq₂ : Real.sqrt (g / 2 * (1 / s₂ + 1 / hₗ)) * (s₂ - hₗ) =
      Real.sqrt (g / (2 * hₗ) * (s₂ ^ 2 - hₗ * s₂ - hₗ ^ 2 + hₗ ^ 3 / s₂)) := by
    rw [← Real.sqrt_sq hsub₂, ← Real.sqrt_mul (by positivity), shockJump_radicand_eq hhₗ hs₂_pos]
  rw [heq₁, heq₂]
  refine Real.sqrt_lt_sqrt (by rw [← shockJump_radicand_eq hhₗ hs₁_pos]; positivity) ?_
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hpoly :
      (s₂ ^ 2 - hₗ * s₂ - hₗ ^ 2 + hₗ ^ 3 / s₂) -
        (s₁ ^ 2 - hₗ * s₁ - hₗ ^ 2 + hₗ ^ 3 / s₁) =
      (s₂ - s₁) * (s₂ + s₁ - hₗ - hₗ ^ 3 / (s₁ * s₂)) := by
    field_simp
    ring
  have hsq_lt : hₗ ^ 2 < s₁ * s₂ := by nlinarith
  have hdiv_lt : hₗ ^ 3 / (s₁ * s₂) < hₗ := by
    rw [div_lt_iff₀ (mul_pos hs₁_pos hs₂_pos)]
    calc
      hₗ ^ 3 = hₗ * hₗ ^ 2 := by ring
      _ < hₗ * (s₁ * s₂) := mul_lt_mul_of_pos_left hsq_lt hhₗ
  have hfac_pos : 0 < s₂ + s₁ - hₗ - hₗ ^ 3 / (s₁ * s₂) := by linarith
  have hdiff_pos : 0 < (s₂ - s₁) * (s₂ + s₁ - hₗ - hₗ ^ 3 / (s₁ * s₂)) :=
    mul_pos (sub_pos.2 hlt) hfac_pos
  linarith

private lemma strictAntiOn_compositeMidVelocity {g hₗ uₗ h₀ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) :
    StrictAntiOn
      (fun s ↦ oneShockVelocity g hₗ uₗ s - 2 * Real.sqrt (g * s) + 2 * Real.sqrt (g * h₀))
      (Ici hₗ) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs₁_pos : 0 < s₁ := hhₗ.trans_le hs₁
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hlt
  have hdrop := strictMonoOn_oneShockDrop hg hhₗ hs₁ hs₂ hlt
  have hsqrt_lt : Real.sqrt (g * s₁) < Real.sqrt (g * s₂) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  simp only [oneShockVelocity_def]
  linarith

private lemma oneShockVelocity_at_critical_pos {g hₗ uₗ : ℝ}
    (hg : 0 < g) (hhₗ : 0 < hₗ) (huₗ : 0 ≤ uₗ)
    (hcrit : hₗ < (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1)) :
    0 < oneShockVelocity g hₗ uₗ ((hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1)) := by
  set htilde := (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1)
  have htilde_pos : 0 < htilde := hhₗ.trans hcrit
  have hz_nonneg : 0 ≤ 1 + 8 * froudeSq g hₗ uₗ := by
    rw [froudeSq_def]; positivity
  have hsqrt_eq : Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) = 2 * (htilde / hₗ) + 1 := by
    dsimp [htilde]
    field_simp
    ring
  have hsq_eq : 1 + 8 * froudeSq g hₗ uₗ = (2 * (htilde / hₗ) + 1) ^ 2 := by
    rw [← hsqrt_eq, Real.sq_sqrt hz_nonneg]
  rw [froudeSq_def] at hsq_eq
  have hlhs : 1 + 8 * (uₗ ^ 2 / (g * hₗ)) =
      1 + 4 * ((2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2)) := by
    field_simp; ring
  have hrhs : (2 * (htilde / hₗ) + 1) ^ 2 =
      1 + 4 * ((g * (htilde + hₗ) * htilde) / (g * hₗ ^ 2)) := by
    field_simp; ring
  have hdiv_eq : (2 * hₗ * uₗ ^ 2) / (g * hₗ ^ 2) =
      (g * (htilde + hₗ) * htilde) / (g * hₗ ^ 2) := by
    linarith
  have hmul_eq : 2 * hₗ * uₗ ^ 2 = g * (htilde + hₗ) * htilde :=
    (div_left_inj₀ (by positivity : (g * hₗ ^ 2) ≠ 0)).1 hdiv_eq
  have hu_sq : uₗ ^ 2 = (g / 2 * (1 / htilde + 1 / hₗ)) * htilde ^ 2 := by
    field_simp at hmul_eq ⊢
    linarith
  have hfac_nonneg : 0 ≤ g / 2 * (1 / htilde + 1 / hₗ) := by positivity
  have hfac_pos : 0 < Real.sqrt (g / 2 * (1 / htilde + 1 / hₗ)) :=
    Real.sqrt_pos.2 (by positivity)
  have hu_eq : uₗ = Real.sqrt (g / 2 * (1 / htilde + 1 / hₗ)) * htilde := by
    refine (sq_eq_sq₀ huₗ (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hfac_nonneg]
    exact hu_sq
  rw [oneShockVelocity_def, hu_eq]
  nlinarith

/-- Depth-velocity threshold characterization of the composite negative-speed wave pattern
$S_1 + R_2$ (`IsNegOneShockTwoRarefaction g Vₗ V₀`). -/
theorem isNegOneShockTwoRarefaction_iff {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) :
    IsNegOneShockTwoRarefaction g Vₗ V₀ ↔
      max (Vₗ 0) ((Vₗ 0 / 2) * (Real.sqrt (1 + 8 * froudeSq g (Vₗ 0) (Vₗ 1)) - 1)) < V₀ 0 ∧
        oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) < V₀ 1 ∧
        V₀ 1 < -Real.sqrt (g * V₀ 0) := by
  set hₗ := Vₗ 0
  set uₗ := Vₗ 1
  set h₀ := V₀ 0
  set u₀ := V₀ 1
  set hthr := (hₗ / 2) * (Real.sqrt (1 + 8 * froudeSq g hₗ uₗ) - 1)
  constructor
  · rintro ⟨Vm, hS₁, ⟨⟨hhm_pos, hhm_lt_0, hu₀⟩, hchar₂⟩, _⟩
    obtain ⟨hmax_m, hum⟩ := (isNegOneShock_iff_threshold hg hhₗ huₗ).1 hS₁
    rw [max_lt_iff] at hmax_m
    obtain ⟨hhl_lt_m, hthr_lt_m⟩ := hmax_m
    have hmax : max hₗ hthr < h₀ := max_lt_iff.2 ⟨hhl_lt_m.trans hhm_lt_0, hthr_lt_m.trans hhm_lt_0⟩
    rw [swEigenvalues_one, waveSpeed_def] at hchar₂
    have hu_hi : u₀ < -Real.sqrt (g * h₀) := by linarith
    rw [twoRarefactionVelocity_def, hum] at hu₀
    have hanti := strictAntiOn_compositeMidVelocity (uₗ := uₗ) (h₀ := h₀) hg hhₗ
      (show Vm 0 ∈ Ici hₗ from hhl_lt_m.le)
      (show h₀ ∈ Ici hₗ from (hhl_lt_m.trans hhm_lt_0).le) hhm_lt_0
    dsimp only at hanti
    have hu_lo : oneShockVelocity g hₗ uₗ h₀ < u₀ := by linarith
    exact ⟨hmax, hu_lo, hu_hi⟩
  · rintro ⟨hmax, hu_lo, hu_hi⟩
    set htilde := max hₗ hthr
    have hhl_le_tilde : hₗ ≤ htilde := le_max_left hₗ hthr
    have hthr_le_tilde : hthr ≤ htilde := le_max_right hₗ hthr
    have htilde_lt_h₀ : htilde < h₀ := hmax
    have htilde_pos : 0 < htilde := hhₗ.trans_le hhl_le_tilde
    have hh₀_pos : 0 < h₀ := htilde_pos.trans htilde_lt_h₀
    let F : ℝ → ℝ := fun s ↦
      oneShockVelocity g hₗ uₗ s - 2 * Real.sqrt (g * s) + 2 * Real.sqrt (g * h₀)
    have hF_tilde_pos : 0 < F htilde := by
      dsimp [F]
      have hsqrt_diff : 0 < 2 * Real.sqrt (g * h₀) - 2 * Real.sqrt (g * htilde) := by
        have := Real.sqrt_lt_sqrt (by positivity) (by nlinarith : g * htilde < g * h₀)
        linarith
      rcases le_or_gt hthr hₗ with hle | hgt
      · have htilde_eq : htilde = hₗ := max_eq_left hle
        rw [htilde_eq] at hsqrt_diff ⊢
        rw [oneShockVelocity_def, sub_self, mul_zero, sub_zero]
        linarith
      · have htilde_eq : htilde = hthr := max_eq_right hgt.le
        rw [htilde_eq] at hsqrt_diff ⊢
        linarith [oneShockVelocity_at_critical_pos hg hhₗ huₗ hgt]
    have hu₀_lt_Ftilde : u₀ < F htilde := by
      have hsqrt_pos : 0 < Real.sqrt (g * h₀) := Real.sqrt_pos.2 (by positivity)
      linarith
    have hF_h₀ : F h₀ < u₀ := by
      dsimp [F]; linarith
    have hF_cont : ContinuousOn F (Icc htilde h₀) := by
      refine ContinuousOn.add ?_ continuousOn_const
      refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.sub continuousOn_const ?_
        refine ContinuousOn.mul ?_ (continuous_id.sub continuous_const).continuousOn
        refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.add ?_ continuousOn_const
        exact continuousOn_const.div continuousOn_id
          (fun s hs ↦ (htilde_pos.trans_le hs.1).ne')
      · exact continuousOn_const.mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul continuousOn_id))
    obtain ⟨hm, hm_mem, hF_hm⟩ :=
      intermediate_value_Icc' htilde_lt_h₀.le hF_cont ⟨hF_h₀.le, hu₀_lt_Ftilde.le⟩
    have htilde_lt_hm : htilde < hm := by
      refine lt_of_le_of_ne hm_mem.1 ?_
      intro heq
      rw [← heq] at hF_hm
      linarith
    have hm_lt_h₀ : hm < h₀ := by
      refine lt_of_le_of_ne hm_mem.2 ?_
      intro heq
      rw [heq] at hF_hm
      linarith
    refine ⟨![hm, oneShockVelocity g hₗ uₗ hm], ?_, ?_, ?_⟩
    · refine (isNegOneShock_iff_threshold hg hhₗ huₗ).2 ⟨?_, rfl⟩
      exact max_lt_iff.2 ⟨hhl_le_tilde.trans_lt htilde_lt_hm, hthr_le_tilde.trans_lt htilde_lt_hm⟩
    · rw [isNegTwoRarefaction_iff, isTwoRarefaction_iff, swEigenvalues_one, waveSpeed_def]
      refine ⟨⟨htilde_pos.trans htilde_lt_hm, hm_lt_h₀, ?_⟩, ?_⟩
      · rw [twoRarefactionVelocity_def]
        exact hF_hm.symm
      · linarith
    · simp only [swEigenvalues_one, waveSpeed_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsqrt_le : Real.sqrt (g * hm) ≤ Real.sqrt (g * h₀) :=
        Real.sqrt_le_sqrt (by nlinarith)
      dsimp [F] at hF_hm
      linarith

/-- Sharp characterization of a single negative-speed $1$-rarefaction wave
`IsNegOneRarefaction g Vₗ V₀` on $x < 0$ for $g > 0$, $h_l > 0$, and $u_l \ge 0$:
$\frac{1}{9}(u_l / \sqrt{g} + 2\sqrt{h_l})^2 < h_0 < h_l$ and
$u_0 = u_l + 2\sqrt{g h_l} - 2\sqrt{g h_0}$. -/
theorem isNegOneRarefaction_iff_threshold {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) :
    IsNegOneRarefaction g Vₗ V₀ ↔
      (1 / 9 : ℝ) * (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) ^ 2 < V₀ 0 ∧
        V₀ 0 < Vₗ 0 ∧
        V₀ 1 = oneRarefactionVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) := by
  rw [isNegOneRarefaction_iff, isOneRarefaction_iff, swEigenvalues_zero, waveSpeed_def]
  have hsqrtg_pos : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  constructor
  · rintro ⟨⟨hh₀, hh_lt, hu₀⟩, hchar₁⟩
    rw [oneRarefactionVelocity_def] at hu₀
    have h1 : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) < 3 * Real.sqrt (g * V₀ 0) := by linarith
    rw [Real.sqrt_mul hg.le, Real.sqrt_mul hg.le] at h1
    have h2 : (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3 < Real.sqrt (V₀ 0) := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), div_add', div_lt_iff₀ hsqrtg_pos]
      · linarith
      · exact hsqrtg_pos.ne'
    have hnonneg : 0 ≤ (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3 := by positivity
    have hsq : ((Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3) ^ 2 < V₀ 0 := by
      nlinarith [Real.sq_sqrt hh₀.le, Real.sqrt_nonneg (V₀ 0)]
    refine ⟨?_, hh_lt, hu₀⟩
    linarith [show ((Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3) ^ 2 =
      (1 / 9 : ℝ) * (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) ^ 2 by ring]
  · rintro ⟨hlo, hh_lt, hu₀⟩
    have hnonneg_base : 0 ≤ Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0) := by positivity
    have hh₀ : 0 < V₀ 0 := lt_of_le_of_lt (by positivity) hlo
    have hsq : ((Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3) ^ 2 < Real.sqrt (V₀ 0) ^ 2 := by
      rw [Real.sq_sqrt hh₀.le]
      linarith [show ((Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3) ^ 2 =
        (1 / 9 : ℝ) * (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) ^ 2 by ring]
    have h2 : (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) / 3 < Real.sqrt (V₀ 0) := by
      nlinarith [Real.sqrt_nonneg (V₀ 0)]
    have h1 : Vₗ 1 + 2 * Real.sqrt g * Real.sqrt (Vₗ 0) <
        3 * (Real.sqrt g * Real.sqrt (V₀ 0)) := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), div_add', div_lt_iff₀ hsqrtg_pos] at h2
      · linarith
      · exact hsqrtg_pos.ne'
    rw [mul_assoc 2 (Real.sqrt g) (Real.sqrt (Vₗ 0)),
      ← Real.sqrt_mul hg.le, ← Real.sqrt_mul hg.le] at h1
    refine ⟨⟨hh₀, hh_lt, hu₀⟩, ?_⟩
    rw [hu₀, oneRarefactionVelocity_def]
    linarith

/-- In the supercritical left-inflow regime $\sqrt{g h_l} \le u_l$ ($z \ge 1$), no single
negative-speed $1$-rarefaction wave $R_1$ can exist on $x < 0$. -/
theorem not_isNegOneRarefaction_of_supercritical {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) :
    ¬ IsNegOneRarefaction g Vₗ V₀ := by
  have huₗ : 0 ≤ Vₗ 1 := (Real.sqrt_nonneg _).trans hsup
  rw [isNegOneRarefaction_iff_threshold hg hhₗ huₗ]
  rintro ⟨hlo, hh_lt, _⟩
  have hsqrtg_pos : 0 < Real.sqrt g := Real.sqrt_pos.2 hg
  have hdiv : Real.sqrt (Vₗ 0) ≤ Vₗ 1 / Real.sqrt g := by
    rw [le_div_iff₀ hsqrtg_pos, mul_comm (Real.sqrt (Vₗ 0)) (Real.sqrt g),
      ← Real.sqrt_mul hg.le]
    exact hsup
  have hsum : 3 * Real.sqrt (Vₗ 0) ≤ Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0) := by linarith
  have hsq : 9 * Vₗ 0 ≤ (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum 2
    nlinarith [Real.sq_sqrt hhₗ.le]
  linarith

end Thresholds

/-! ### 4. Classification of negative-speed left-hand waves -/

section Classification

/-- Complete classification of negative-speed left-hand wave patterns on $x < 0$ in the
supercritical inflow regime $\sqrt{g h_l} \le u_l$: the possible patterns are a single $1$-shock
$S_1$, $S_1 + R_2$, and (with negative post-shock velocity $u_0 < -\sqrt{g h_0}$) the composite
shock pattern $S_1 + S_2$ omitted in the preprint (`counterexample_lemma2_S1S2`). -/
theorem left_waves_classification_supercritical {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) :
    (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
        IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        IsNegOneRarefactionTwoShock g Vₗ V₀) ↔
      (IsNegOneShock g Vₗ V₀ ∨ IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀) := by
  have huₗ : 0 ≤ Vₗ 1 := (Real.sqrt_nonneg _).trans hsup
  constructor
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact absurd h (not_isNegTwoShock hg huₗ)
    · exact absurd h (not_isNegOneRarefaction_of_supercritical hg hhₗ hsup)
    · exact absurd h (not_isNegTwoRarefaction hg huₗ)
    · exact Or.inr (Or.inl h)
    · exact absurd h (not_isNegOneRarefactionTwoRarefaction hg huₗ)
    · exact Or.inr (Or.inr h)
    · exact absurd h (not_isNegOneRarefactionTwoShock hg huₗ)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Explicit depth-velocity characterization of all admissible negative-speed left-hand wave
patterns in the supercritical regime $\sqrt{g h_l} \le u_l$, including the $S_1 + S_2$ branch. -/
theorem left_waves_threshold_supercritical {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) :
    (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
        IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        IsNegOneRarefactionTwoShock g Vₗ V₀) ↔
      (max (Vₗ 0) ((Vₗ 0 / 2) * (Real.sqrt (1 + 8 * froudeSq g (Vₗ 0) (Vₗ 1)) - 1)) < V₀ 0 ∧
          (V₀ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) ∨
            (oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) < V₀ 1 ∧
              V₀ 1 < -Real.sqrt (g * V₀ 0)))) ∨
        IsNegOneShockTwoShock g Vₗ V₀ := by
  have huₗ : 0 ≤ Vₗ 1 := (Real.sqrt_nonneg _).trans hsup
  rw [left_waves_classification_supercritical hg hhₗ hsup,
    isNegOneShock_iff_threshold hg hhₗ huₗ,
    isNegOneShockTwoRarefaction_iff hg hhₗ huₗ]
  tauto

/-- Complete classification of negative-speed left-hand wave patterns on $x < 0$ for all
non-negative inflow velocities $u_l \ge 0$: the admissible patterns are $S_1$, $S_1 + R_2$,
$S_1 + S_2$, and (in the subcritical regime $u_l < \sqrt{g h_l}$) a single $1$-rarefaction $R_1$. -/
theorem left_waves_classification_general {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (huₗ : 0 ≤ Vₗ 1) :
    (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
        IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        IsNegOneRarefactionTwoShock g Vₗ V₀) ↔
      (IsNegOneShock g Vₗ V₀ ∨ IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨ IsNegOneRarefaction g Vₗ V₀) := by
  constructor
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact absurd h (not_isNegTwoShock hg huₗ)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h (not_isNegTwoRarefaction hg huₗ)
    · exact Or.inr (Or.inl h)
    · exact absurd h (not_isNegOneRarefactionTwoRarefaction hg huₗ)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact absurd h (not_isNegOneRarefactionTwoShock hg huₗ)
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inl h))

/-- Explicit depth-velocity characterization of all admissible negative-speed left-hand wave
patterns for any $u_l \ge 0$, including the $S_1 + S_2$ branch. -/
theorem left_waves_threshold_general {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (huₗ : 0 ≤ Vₗ 1) :
    (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
        IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        IsNegOneRarefactionTwoShock g Vₗ V₀) ↔
      (max (Vₗ 0) ((Vₗ 0 / 2) * (Real.sqrt (1 + 8 * froudeSq g (Vₗ 0) (Vₗ 1)) - 1)) < V₀ 0 ∧
          (V₀ 1 = oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) ∨
            (oneShockVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0) < V₀ 1 ∧
              V₀ 1 < -Real.sqrt (g * V₀ 0)))) ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        ((1 / 9 : ℝ) * (Vₗ 1 / Real.sqrt g + 2 * Real.sqrt (Vₗ 0)) ^ 2 < V₀ 0 ∧
          V₀ 0 < Vₗ 0 ∧
          V₀ 1 = oneRarefactionVelocity g (Vₗ 0) (Vₗ 1) (V₀ 0)) := by
  rw [left_waves_classification_general hg huₗ,
    isNegOneShock_iff_threshold hg hhₗ huₗ,
    isNegOneShockTwoRarefaction_iff hg hhₗ huₗ,
    isNegOneRarefaction_iff_threshold hg hhₗ huₗ]
  tauto

/-- When the right-edge state has non-negative velocity $u_0 \ge 0$ (as required across a
dam-break shadow wave), both $S_1 + R_2$ and $S_1 + S_2$ are excluded; under supercritical inflow
$\sqrt{g h_l} \le u_l$, only a single $1$-shock $S_1$ remains. -/
theorem left_waves_classification_of_nonneg_right {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hhₗ : 0 < Vₗ 0) (hsup : Real.sqrt (g * Vₗ 0) ≤ Vₗ 1) (hu₀ : 0 ≤ V₀ 1) :
    (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
        IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
        IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
        IsNegOneShockTwoShock g Vₗ V₀ ∨
        IsNegOneRarefactionTwoShock g Vₗ V₀) ↔
      IsNegOneShock g Vₗ V₀ := by
  rw [left_waves_classification_supercritical hg hhₗ hsup]
  constructor
  · rintro (h | h | h)
    · exact h
    · exfalso
      obtain ⟨_, _, hu⟩ :=
        (isNegOneShockTwoRarefaction_iff hg hhₗ ((Real.sqrt_nonneg _).trans hsup)).1 h
      have : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
      linarith
    · exfalso
      have := isNegOneShockTwoShock_neg_vel hg h
      have : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
      linarith
  · exact Or.inl

/-- Subcritical counterexample to the unrestricted single-$R_1$ exclusion: with $g = 1$,
$V_l = (9, 1)$ ($0 \le u_l < \sqrt{g h_l} = 3$), and $V_0 = (25 / 4, 2)$, the state $V_0$ is
connected to $V_l$ by an admissible negative-speed $1$-rarefaction wave $R_1$ with
$\lambda_1(V_0) = -1 / 2 < 0$, and cannot be reached via $S_1$, $S_1 + R_2$, or $S_1 + S_2$. -/
theorem counterexample_lemma2_subcritical_R1 :
    let g : ℝ := 1
    let Vₗ : Fin 2 → ℝ := ![9, 1]
    let V₀ : Fin 2 → ℝ := ![25 / 4, 2]
    0 < g ∧ 0 < Vₗ 0 ∧ 0 ≤ Vₗ 1 ∧
      IsNegOneRarefaction g Vₗ V₀ ∧
      ¬ (IsNegOneShock g Vₗ V₀ ∨ IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
          IsNegOneShockTwoShock g Vₗ V₀) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [isNegOneRarefaction_iff_threshold (by norm_num) (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      oneRarefactionVelocity_def, Real.sqrt_one, one_mul]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h25 : Real.sqrt (25 / 4) = 5 / 2 := by
      rw [show (25 / 4 : ℝ) = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨?_, by norm_num, ?_⟩
    · rw [h9]; norm_num
    · rw [h9, h25]; norm_num
  · rintro (hS | hSR | hSS)
    · obtain ⟨hmax, _⟩ :=
        (isNegOneShock_iff_threshold (by norm_num) (by norm_num) (by norm_num)).1 hS
      have hlt : (9 : ℝ) < 25 / 4 := (max_lt_iff.1 hmax).1
      norm_num at hlt
    · obtain ⟨hmax, _⟩ :=
        (isNegOneShockTwoRarefaction_iff (by norm_num) (by norm_num) (by norm_num)).1 hSR
      have hlt : (9 : ℝ) < 25 / 4 := (max_lt_iff.1 hmax).1
      norm_num at hlt
    · have hneg := isNegOneShockTwoShock_neg_vel (by norm_num) hSS
      have : (0 : ℝ) ≤ Real.sqrt (1 * (25 / 4 : ℝ)) := Real.sqrt_nonneg _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hneg
      linarith

/-- Supercritical counterexample to the preprint's exclusion of $S_2$ from left-hand wave
patterns (`shallow_variable_2.tex:699-712` and Lemma 4.1): for $g = 1$ and supercritical inflow
$V_l = (1, 2)$ ($\sqrt{g h_l} = 1 \le 2 = u_l$), the composite shock $S_1 + S_2$ via $h_* = 100$
reaches $V_0 = (1, u_0)$ with $c_1 < c_2 < 0$ and $u_0 < -\sqrt{g h_0}$, and is missed by all six
wave patterns `{S₁, S₂, R₁, R₂, S₁ + R₂, R₁ + R₂}` (as well as `R₁ + S₂`). -/
theorem counterexample_lemma2_S1S2 :
    let g : ℝ := 1
    let Vₗ : Fin 2 → ℝ := ![1, 2]
    let Vm : Fin 2 → ℝ := ![100, oneShockVelocity 1 1 2 100]
    let V₀ : Fin 2 → ℝ := ![1, twoShockVelocity 1 100 (Vm 1) 1]
    0 < g ∧ 0 < Vₗ 0 ∧ Real.sqrt (g * Vₗ 0) ≤ Vₗ 1 ∧
      IsNegOneShockTwoShock g Vₗ V₀ ∧
      V₀ 0 = Vₗ 0 ∧ V₀ 1 < -Real.sqrt (g * V₀ 0) ∧
      ¬ (IsNegOneShock g Vₗ V₀ ∨ IsNegTwoShock g Vₗ V₀ ∨
          IsNegOneRarefaction g Vₗ V₀ ∨ IsNegTwoRarefaction g Vₗ V₀ ∨
          IsNegOneShockTwoRarefaction g Vₗ V₀ ∨
          IsNegOneRarefactionTwoRarefaction g Vₗ V₀ ∨
          IsNegOneRarefactionTwoShock g Vₗ V₀) := by
  dsimp only
  set Vm : Fin 2 → ℝ := ![100, oneShockVelocity 1 1 2 100]
  set V₀ : Fin 2 → ℝ := ![1, twoShockVelocity 1 100 (Vm 1) 1]
  have hVm0 : Vm 0 = 100 := rfl
  have hV00 : V₀ 0 = 1 := rfl
  have hsq_rad : Real.sqrt (101 / 200 : ℝ) > 7 / 10 := by
    have : (7 / 10 : ℝ) ^ 2 < 101 / 200 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) this
  have hrad_c1 : (1 : ℝ) * (100 + 1) * 100 / (2 * 1) = 100 ^ 2 * (101 / 200) := by norm_num
  have hrad_s1 : (1 : ℝ) / 2 * (1 / 100 + 1 / 1) = 101 / 200 := by norm_num
  have hrad_c2 : (1 : ℝ) * (1 + 100) * 1 / (2 * 100) = 101 / 200 := by norm_num
  have hc1_eq : oneShockSpeed 1 1 2 100 = 2 - 100 * Real.sqrt (101 / 200) := by
    rw [oneShockSpeed_def, hrad_c1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hum_eq : Vm 1 = 2 - 99 * Real.sqrt (101 / 200) := by
    simp only [Vm, Matrix.cons_val_one, Matrix.cons_val_fin_one, oneShockVelocity_def, hrad_s1]
    ring
  have hc2_eq : twoShockSpeed 1 100 (Vm 1) 1 = 2 - 98 * Real.sqrt (101 / 200) := by
    rw [twoShockSpeed_def, hrad_c2, hum_eq]; ring
  have hSS : IsNegOneShockTwoShock 1 ![1, 2] V₀ := by
    refine ⟨Vm, ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hVm0]; norm_num
    · simp [Vm, oneShockVelocity_def]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hVm0]
      rw [hc1_eq]; linarith
    · rw [hV00]; norm_num
    · rw [hV00, hVm0]; norm_num
    · simp [V₀, Vm, twoShockVelocity_def]
    · simp only [hVm0, hV00]
      change twoShockSpeed 1 100 (Vm 1) 1 < 0
      rw [hc2_eq]; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hVm0, hV00]
      change oneShockSpeed 1 1 2 100 ≤ twoShockSpeed 1 100 (Vm 1) 1
      rw [hc1_eq, hc2_eq]; linarith [Real.sqrt_nonneg (101 / 200 : ℝ)]
  refine ⟨by norm_num, by norm_num, by simp, hSS, rfl, ?_, ?_⟩
  · exact isNegOneShockTwoShock_neg_vel (by norm_num) hSS
  · rintro (hS1 | hS2 | hR1 | hR2 | hSR | hRR | hRS)
    · have := hS1.1.2.1; rw [hV00] at this; norm_num at this
    · exact absurd hS2 (not_isNegTwoShock (by norm_num) (by norm_num))
    · have := hR1.1.2.1; rw [hV00] at this; norm_num at this
    · exact absurd hR2 (not_isNegTwoRarefaction (by norm_num) (by norm_num))
    · obtain ⟨hmax, _⟩ :=
        (isNegOneShockTwoRarefaction_iff (by norm_num) (by norm_num) (by norm_num)).1 hSR
      have hlt : (1 : ℝ) < 1 := by simpa [V₀] using (max_lt_iff.1 hmax).1
      norm_num at hlt
    · exact absurd hRR (not_isNegOneRarefactionTwoRarefaction (by norm_num) (by norm_num))
    · exact absurd hRS (not_isNegOneRarefactionTwoShock (by norm_num) (by norm_num))

end Classification

end Papers.arxiv_2502_08329
