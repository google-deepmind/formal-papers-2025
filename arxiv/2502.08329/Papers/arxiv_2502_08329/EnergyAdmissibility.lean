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

public import Papers.arxiv_2502_08329.DamBreakOptimal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Energy Balance, Wave-Fan Rates, and Dafermos Admissibility

Formalization of the smooth energy balance relation, shock and rarefaction
energy-rate formulas, full self-similar Riemann wave profiles
`damWaveProfile`, and Dafermos maximal-dissipation energy admissibility (`IsEnergyAdmissibleOn`)
for the dam-break problem in Dalal Daw, Marko Nedeljkov, and Sanja Ružičić, *Maximal dissipation
and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`).

## Main declarations

* Physical energy & smooth balance laws:
  `swPhysEnergy`, `swPhysEnergy_smooth_conservation`, `swEnergy_smooth_balance_residual`.
* Shock and $1$-rarefaction fan energy rates:
  `shockCurveProfile`, `shockWaveProfile`, `hasDerivAt_intervalTotalEnergy_shockCurve`,
  `hasDerivAt_intervalTotalEnergy_shockWave`, `rarefactionOneFan`,
  `rarefactionOneFan_satisfies_pde`, `rarefactionVacuumProfile`,
  `intervalTotalEnergy_rarefactionVacuum_nonneg`,
  `intervalTotalEnergy_phys_rarefactionVacuum_nonneg`,
  `hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum`,
  `hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum`.
* Full dam-break Riemann solutions & wave-fan energy derivatives:
  `damWaveProfile`, `damWaveProfile_scale`, `damWaveProfile_const_outside`,
  `damLeftRarefactionProfile`, `damLeftRarefactionProfile_scale`,
  `IsDamRiemannSolution`, `selfSimilar_eq_of_eq_lt`,
  `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit`,
  `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys`,
  `hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_lit`,
  `hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_phys`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329v2`).
* Section 1 & Section 3 (Eq. (1), `shallow_variable_2.tex:57-64,362-379`):
  `swPhysEnergy`, `swPhysEnergy_smooth_conservation`, `swEnergy_smooth_balance_residual`.
* Section 3 (Definition 3.1, `shallow_variable_2.tex:442-483`):
  `shockCurveProfile`, `shockWaveProfile`, `hasDerivAt_intervalTotalEnergy_shockCurve`,
  `hasDerivAt_intervalTotalEnergy_shockWave`, `rarefactionOneFan`,
  `rarefactionOneFan_satisfies_pde`, `rarefactionVacuumProfile`,
  `hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum`.
* Section 5 (Eq. (18), Theorem 5.1; `shallow_variable_2.tex:980-1227`):
  `damWaveProfile`, `damWaveProfile_const_outside`, `damLeftRarefactionProfile`,
  `IsDamRiemannSolution`, `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit`,
  `hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys`,
  `hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_lit`,
  `hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_phys`
  (Dafermos admissibility theorems and counterexamples sit in `DamBreakAdmissibility.lean`).

## Formalization Notes

See `README.md#formalization-notes`. In lines 62, 366, 375, 386, 524, 1001, and 1085 of
`shallow_variable_2.tex`, the gravitational potential term in $\eta$ is written as $b h$ rather than
$g b h$, whereas $Q = g u h (h + b) + h u^3 / 2$ carries $g b$. Lemma
`swPhysEnergy_smooth_conservation` proves exact smooth conservation for `swPhysEnergy g b V =
swEnergy g (g * b) V`, whereas `swEnergy_smooth_balance_residual` isolates the residual
`(1 - g) * b * ∂_t h` for literal `swEnergy`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Physical shallow-water energy and smooth conservation balance -/

section SmoothEnergyBalance

/-- Physical shallow-water total energy
$\eta_{\mathrm{phys}}(h, u) = h \frac{u^2}{2} + \frac{g}{2} h^2 + g b h$,
equal to `swEnergy g (g * b) V`. -/
@[expose] def swPhysEnergy (g b : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  swEnergy g (g * b) V

theorem swPhysEnergy_def (g b : ℝ) (V : Fin 2 → ℝ) :
    swPhysEnergy g b V = swEnergy g (g * b) V := rfl

@[simp, grind =] theorem swPhysEnergy_eq_swEnergy (g b : ℝ) (V : Fin 2 → ℝ) :
    swPhysEnergy g b V = swEnergy g (g * b) V := rfl

@[simp, grind =] theorem swPhysEnergy_pair (g b h u : ℝ) :
    swPhysEnergy g b ![h, u] = h * (u ^ 2 / 2) + g / 2 * h ^ 2 + g * b * h := rfl

private lemma hasDerivAt_swEnergy_comp {g b : ℝ} {h u : ℝ → ℝ} {t dh du : ℝ}
    (hh : HasDerivAt h dh t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun s ↦ swEnergy g b ![h s, u s])
      (dh * (u t ^ 2 / 2 + g * h t + b) + h t * u t * du) t := by
  have h1 : HasDerivAt (fun s ↦ h s * (u s ^ 2 / 2))
      (dh * (u t ^ 2 / 2) + h t * ((2 * u t * du) / 2)) t :=
    hh.fun_mul (((hu.fun_pow 2).div_const 2).congr_deriv (by simp))
  have h2 : HasDerivAt (fun s ↦ g / 2 * h s ^ 2) (g / 2 * (2 * h t * dh)) t :=
    ((hh.fun_pow 2).const_mul (g / 2)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun s ↦ b * h s) (b * dh) t := hh.const_mul b
  refine ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swEnergy_pair]

private lemma hasDerivAt_swEnergyFlux_comp {g b : ℝ} {h u : ℝ → ℝ} {x dh du : ℝ}
    (hh : HasDerivAt h dh x) (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ swEnergyFlux g b ![h y, u y])
      ((2 * g * h x * u x + g * b * u x + u x ^ 3 / 2) * dh +
        (3 / 2 * h x * u x ^ 2 + g * h x * (h x + b)) * du) x := by
  have h1 : HasDerivAt (fun y ↦ g * u y * h y * (h y + b))
      (((0 * u x + g * du) * h x + g * u x * dh) * (h x + b) +
        g * u x * h x * (dh + 0)) x :=
    (((hasDerivAt_const x g).fun_mul hu).fun_mul hh).fun_mul
      (hh.fun_add (hasDerivAt_const x b))
  have h2 : HasDerivAt (fun y ↦ h y * (u y ^ 3 / 2))
      (dh * (u x ^ 3 / 2) + h x * ((3 * u x ^ 2 * du) / 2)) x :=
    hh.fun_mul (((hu.fun_pow 3).div_const 2).congr_deriv (by simp))
  refine (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    |>.congr_deriv (by ring)
  simp [swEnergyFlux_pair]

/-- Smooth solutions of mass conservation $\partial_t h + \partial_x (h u) = 0$ and momentum
conservation $\partial_t (h u) + \partial_x (h u^2 + \frac{g}{2} h^2) = 0$ over a flat bed $b$
satisfy exact physical energy conservation
$\partial_t \eta_{\mathrm{phys}} + \partial_x Q = 0$. -/
theorem swPhysEnergy_smooth_conservation {g b x t ht hx ut ux : ℝ} {h u : ℝ → ℝ → ℝ}
    (hht : HasDerivAt (fun s ↦ h x s) ht t)
    (hhx : HasDerivAt (fun y ↦ h y t) hx x)
    (hut : HasDerivAt (fun s ↦ u x s) ut t)
    (hux : HasDerivAt (fun y ↦ u y t) ux x)
    (hmass : ht + (hx * u x t + h x t * ux) = 0)
    (hmom : ht * u x t + h x t * ut +
      (hx * u x t ^ 2 + 2 * h x t * u x t * ux + g * h x t * hx) = 0) :
    ∃ ηt Qx : ℝ,
      HasDerivAt (fun s ↦ swPhysEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = 0 := by
  refine ⟨ht * (u x t ^ 2 / 2 + g * h x t + g * b) + h x t * u x t * ut,
    (2 * g * h x t * u x t + g * b * u x t + u x t ^ 3 / 2) * hx +
      (3 / 2 * h x t * u x t ^ 2 + g * h x t * (h x t + b)) * ux,
    ?_, ?_, ?_⟩
  · simpa only [swPhysEnergy_eq_swEnergy] using hasDerivAt_swEnergy_comp hht hut
  · exact hasDerivAt_swEnergyFlux_comp hhx hux
  · linear_combination u x t * hmom + (g * h x t + g * b - u x t ^ 2 / 2) * hmass

/-- For literal `swEnergy` (missing $g$ on $b h$), smooth solutions of mass and momentum
balance over a constant bed $b$ satisfy
$\partial_t \eta + \partial_x Q = (1 - g) b \, \partial_t h$. -/
theorem swEnergy_smooth_balance_residual {g b x t ht hx ut ux : ℝ} {h u : ℝ → ℝ → ℝ}
    (hht : HasDerivAt (fun s ↦ h x s) ht t)
    (hhx : HasDerivAt (fun y ↦ h y t) hx x)
    (hut : HasDerivAt (fun s ↦ u x s) ut t)
    (hux : HasDerivAt (fun y ↦ u y t) ux x)
    (hmass : ht + (hx * u x t + h x t * ux) = 0)
    (hmom : ht * u x t + h x t * ut +
      (hx * u x t ^ 2 + 2 * h x t * u x t * ux + g * h x t * hx) = 0) :
    ∃ ηt Qx : ℝ,
      HasDerivAt (fun s ↦ swEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = (1 - g) * b * ht := by
  refine ⟨ht * (u x t ^ 2 / 2 + g * h x t + b) + h x t * u x t * ut,
    (2 * g * h x t * u x t + g * b * u x t + u x t ^ 3 / 2) * hx +
      (3 / 2 * h x t * u x t ^ 2 + g * h x t * (h x t + b)) * ux,
    hasDerivAt_swEnergy_comp hht hut, hasDerivAt_swEnergyFlux_comp hhx hux, ?_⟩
  linear_combination u x t * hmom + (g * h x t + g * b - u x t ^ 2 / 2) * hmass

end SmoothEnergyBalance

/-! ### 2. Shock-wave and 1-rarefaction fan interval energy rates -/

section ShockAndRarefactionRates

/-- Piecewise-constant shock profile taking state `V₀` for $x < c(t)$ and `V₁` for $x \ge c(t)$. -/
@[expose] def shockCurveProfile (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  if x < c t then V₀ else V₁

/-- Linear-speed shock profile along $x = c' t$. -/
@[expose] def shockWaveProfile (V₀ V₁ : Fin 2 → ℝ) (c' x t : ℝ) : Fin 2 → ℝ :=
  shockCurveProfile V₀ V₁ (fun s ↦ c' * s) x t

theorem shockCurveProfile_def (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ) (x t : ℝ) :
    shockCurveProfile V₀ V₁ c x t = if x < c t then V₀ else V₁ := rfl

@[simp, grind =] theorem shockCurveProfile_of_lt {V₀ V₁ : Fin 2 → ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hx : x < c t) : shockCurveProfile V₀ V₁ c x t = V₀ := by
  simp [shockCurveProfile_def, hx]

@[simp, grind =] theorem shockCurveProfile_of_not_lt {V₀ V₁ : Fin 2 → ℝ} {c : ℝ → ℝ} {x t : ℝ}
    (hx : ¬ x < c t) : shockCurveProfile V₀ V₁ c x t = V₁ := by
  simp [shockCurveProfile_def, hx]

theorem shockWaveProfile_def (V₀ V₁ : Fin 2 → ℝ) (c' x t : ℝ) :
    shockWaveProfile V₀ V₁ c' x t = shockCurveProfile V₀ V₁ (fun s ↦ c' * s) x t := rfl

private lemma ae_ne_real (c : ℝ) : ∀ᵐ x ∂ (volume : Measure ℝ), x ≠ c :=
  ae_iff.mpr (by simp)

private lemma integral_ite_lt (a c d A B : ℝ) (hac : a ≤ c) (hcd : c ≤ d) :
    ∫ x in a..d, (if x < c then A else B) = (c - a) * A + (d - c) * B := by
  have heq₁ : ∀ᵐ x ∂ volume, x ∈ uIoc a c → (if x < c then A else B) = A := by
    rw [uIoc_of_le hac]
    filter_upwards [ae_ne_real c] with x hx_ne hx_mem
    simp [lt_of_le_of_ne hx_mem.2 hx_ne]
  have heq₂ : ∀ᵐ x ∂ volume, x ∈ uIoc c d → (if x < c then A else B) = B := by
    rw [uIoc_of_le hcd]
    filter_upwards with x hx_mem
    simp [not_lt_of_gt hx_mem.1]
  have hi₁ : IntervalIntegrable (fun x ↦ if x < c then A else B) volume a c :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr heq₁).mono fun _ h ↦ h.symm)
  have hi₂ : IntervalIntegrable (fun x ↦ if x < c then A else B) volume c d :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr heq₂).mono fun _ h ↦ h.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    intervalIntegral.integral_congr_ae heq₁, intervalIntegral.integral_congr_ae heq₂,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]

private lemma intervalTotalEnergy_shockCurve (g b : ℝ) (V₀ V₁ : Fin 2 → ℝ) (c : ℝ → ℝ)
    {L t : ℝ} (hlo : -L ≤ c t) (hhi : c t ≤ L) :
    intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t =
      (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁ := by
  rw [intervalTotalEnergy_def]
  have hfun : (fun x ↦ swEnergy g b (shockCurveProfile V₀ V₁ c x t)) =
      fun x ↦ if x < c t then swEnergy g b V₀ else swEnergy g b V₁ := by
    ext x; by_cases hx : x < c t <;> simp [hx]
  simp_rw [hfun]
  rw [integral_ite_lt (-L) (c t) L (swEnergy g b V₀) (swEnergy g b V₁) hlo hhi]
  ring

/-- Time derivative of the total energy on $[-L, L]$ for a shock curve $x = c(t)$ separating
constant states `V₀` and `V₁` on a flat bed `b`. -/
theorem hasDerivAt_intervalTotalEnergy_shockCurve {g b L τ dc : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    {c : ℝ → ℝ} (hc : HasDerivAt c dc τ) (hlo : -L < c τ) (hhi : c τ < L) :
    HasDerivAt
      (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t)
      (shockEnergyProduction g b b dc V₀ V₁ + swEnergyFlux g b V₀ - swEnergyFlux g b V₁)
      τ := by
  have hcont : ContinuousAt c τ := hc.continuousAt
  have hev : (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockCurveProfile V₀ V₁ c) L t) =ᶠ[𝓝 τ]
      fun t ↦ (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁ := by
    filter_upwards [hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩)] with t ht
    exact intervalTotalEnergy_shockCurve g b V₀ V₁ c ht.1.le ht.2.le
  have hderiv : HasDerivAt
      (fun t ↦ (c t + L) * swEnergy g b V₀ + (L - c t) * swEnergy g b V₁)
      (dc * swEnergy g b V₀ + (-dc) * swEnergy g b V₁) τ :=
    (((hc.add_const L).mul_const _).fun_add
      (((hasDerivAt_const τ L).fun_sub hc).mul_const _)).congr_deriv (by ring)
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [shockEnergyProduction_def]
  ring

/-- Linear-speed shock energy derivative specialization along $x = c' t$. -/
theorem hasDerivAt_intervalTotalEnergy_shockWave {g b L τ c' : ℝ} {V₀ V₁ : Fin 2 → ℝ}
    (hlo : -L < c' * τ) (hhi : c' * τ < L) :
    HasDerivAt
      (fun t ↦ intervalTotalEnergy g (fun _ ↦ b) (shockWaveProfile V₀ V₁ c') L t)
      (shockEnergyProduction g b b c' V₀ V₁ + swEnergyFlux g b V₀ - swEnergyFlux g b V₁)
      τ := by
  have hc : HasDerivAt (fun t : ℝ ↦ c' * t) c' τ := by
    simpa using (hasDerivAt_id τ).const_mul c'
  exact hasDerivAt_intervalTotalEnergy_shockCurve hc hlo hhi

/-- Self-similar $1$-rarefaction fan state $(h(\xi), u(\xi))$ along similarity ray $\xi = x / t$
emanating from $(h_1, u_1)$ to vacuum $(0, u_1 + 2\sqrt{g h_1})$. -/
@[expose] def rarefactionOneFan (g h₁ u₁ ξ : ℝ) : Fin 2 → ℝ :=
  let um := u₁ + 2 * Real.sqrt (g * h₁)
  ![(um - ξ) ^ 2 / (9 * g), (um + 2 * ξ) / 3]

theorem rarefactionOneFan_def (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ =
      let um := u₁ + 2 * Real.sqrt (g * h₁)
      ![(um - ξ) ^ 2 / (9 * g), (um + 2 * ξ) / 3] := rfl

@[simp, grind =] theorem rarefactionOneFan_zero (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ 0 = (u₁ + 2 * Real.sqrt (g * h₁) - ξ) ^ 2 / (9 * g) := rfl

@[simp, grind =] theorem rarefactionOneFan_one (g h₁ u₁ ξ : ℝ) :
    rarefactionOneFan g h₁ u₁ ξ 1 = (u₁ + 2 * Real.sqrt (g * h₁) + 2 * ξ) / 3 := rfl

/-- Matching of `rarefactionOneFan` at the left fan edge $\xi = u_1 - \sqrt{g h_1}$. -/
theorem rarefactionOneFan_left_eq {g h₁ u₁ : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ h₁) :
    rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) = ![h₁, u₁] := by
  have hsq : Real.sqrt (g * h₁) ^ 2 = g * h₁ := Real.sq_sqrt (mul_nonneg hg.le hh₁)
  ext i; fin_cases i
  · change rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) 0 = ![h₁, u₁] 0
    simp only [Matrix.cons_val_zero, rarefactionOneFan_zero]
    have hexp : (u₁ + 2 * Real.sqrt (g * h₁) - (u₁ - Real.sqrt (g * h₁))) ^ 2 =
        9 * (g * h₁) := by
      calc (u₁ + 2 * Real.sqrt (g * h₁) - (u₁ - Real.sqrt (g * h₁))) ^ 2
          = 9 * Real.sqrt (g * h₁) ^ 2 := by ring
        _ = 9 * (g * h₁) := by rw [hsq]
    rw [hexp]
    field_simp [hg.ne']
  · change rarefactionOneFan g h₁ u₁ (u₁ - Real.sqrt (g * h₁)) 1 = ![h₁, u₁] 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, rarefactionOneFan_one]
    ring

/-- Matching of `rarefactionOneFan` at the dry vacuum tip $\xi = u_1 + 2\sqrt{g h_1}$. -/
theorem rarefactionOneFan_right_eq (g h₁ u₁ : ℝ) :
    rarefactionOneFan g h₁ u₁ (u₁ + 2 * Real.sqrt (g * h₁)) =
      ![0, u₁ + 2 * Real.sqrt (g * h₁)] := by
  ext i; fin_cases i
  · simp
  · simp; ring

/-- Exact characteristic identity $\lambda_1(\mathrm{fan}(\xi)) = \xi$ inside the $1$-rarefaction
fan $\xi \le u_1 + 2\sqrt{g h_1}$ for $g > 0$. -/
theorem rarefactionOneFan_eigenvalue_eq {g h₁ u₁ ξ : ℝ} (hg : 0 < g)
    (hξ : ξ ≤ u₁ + 2 * Real.sqrt (g * h₁)) :
    PDE.ShallowWater.swEigenvalues g (rarefactionOneFan g h₁ u₁ ξ) 0 = ξ := by
  rw [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def]
  simp only [rarefactionOneFan_zero, rarefactionOneFan_one]
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hsqrt : Real.sqrt (g * ((um - ξ) ^ 2 / (9 * g))) = (um - ξ) / 3 := by
    have hmul : g * ((um - ξ) ^ 2 / (9 * g)) = ((um - ξ) / 3) ^ 2 := by
      field_simp [hg.ne']; ring
    rw [hmul, Real.sqrt_sq (by linarith)]
  rw [hsqrt]
  ring

/-- Inside the $1$-rarefaction fan ($t > 0$, $g > 0$),
$(h(x, t), u(x, t)) := \mathrm{rarefactionOneFan}\ g\ h_1\ u_1\ (x / t)$ satisfies exact smooth
mass conservation, momentum conservation, and physical energy conservation
$\partial_t \eta_{\mathrm{phys}} + \partial_x Q = 0$ over any flat bed $b$. -/
theorem rarefactionOneFan_satisfies_pde {g b h₁ u₁ x t : ℝ} (hg : 0 < g) (ht : 0 < t) :
    let h : ℝ → ℝ → ℝ := fun y s ↦ rarefactionOneFan g h₁ u₁ (y / s) 0
    let u : ℝ → ℝ → ℝ := fun y s ↦ rarefactionOneFan g h₁ u₁ (y / s) 1
    ∃ ht' hx' ut' ux' ηt Qx : ℝ,
      HasDerivAt (fun s ↦ h x s) ht' t ∧
      HasDerivAt (fun y ↦ h y t) hx' x ∧
      HasDerivAt (fun s ↦ u x s) ut' t ∧
      HasDerivAt (fun y ↦ u y t) ux' x ∧
      ht' + (hx' * u x t + h x t * ux') = 0 ∧
      ht' * u x t + h x t * ut' +
        (hx' * u x t ^ 2 + 2 * h x t * u x t * ux' + g * h x t * hx') = 0 ∧
      HasDerivAt (fun s ↦ swPhysEnergy g b ![h x s, u x s]) ηt t ∧
      HasDerivAt (fun y ↦ swEnergyFlux g b ![h y t, u y t]) Qx x ∧
      ηt + Qx = 0 := by
  intro h u
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have hs_div : HasDerivAt (fun s ↦ x / s) (-x / t ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    refine ((hinv.const_mul x).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · field_simp [ht.ne']
  have hx_div : HasDerivAt (fun y ↦ y / t) (1 / t) x := (hasDerivAt_id x).div_const t
  have hht : HasDerivAt (fun s ↦ h x s)
      ((-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2)) t := by
    have hsub := ((hasDerivAt_const t A).fun_sub hs_div).congr_deriv (by ring :
      0 - -x / t ^ 2 = x / t ^ 2)
    have hsq := (hsub.fun_pow 2).div_const (9 * g)
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hg.ne', ht.ne']
  have hhx : HasDerivAt (fun y ↦ h y t)
      ((-2 * (A - x / t) / (9 * g)) * (1 / t)) x := by
    have hsub := ((hasDerivAt_const x A).fun_sub hx_div).congr_deriv (by ring :
      0 - 1 / t = -1 / t)
    have hsq := (hsub.fun_pow 2).div_const (9 * g)
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hg.ne', ht.ne']
  have hut : HasDerivAt (fun s ↦ u x s) ((2 / 3) * (-x / t ^ 2)) t :=
    (((hasDerivAt_const t A).fun_add (hs_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  have hux : HasDerivAt (fun y ↦ u y t) ((2 / 3) * (1 / t)) x :=
    (((hasDerivAt_const x A).fun_add (hx_div.const_mul 2)).div_const 3).congr_deriv (by ring)
  have hmass : (-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2) +
      (((-2 * (A - x / t) / (9 * g)) * (1 / t)) * u x t +
        h x t * ((2 / 3) * (1 / t))) = 0 := by
    simp only [h, u, rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne', ht.ne']
    ring
  have hmom : (-2 * (A - x / t) / (9 * g)) * (-x / t ^ 2) * u x t +
      h x t * ((2 / 3) * (-x / t ^ 2)) +
      (((-2 * (A - x / t) / (9 * g)) * (1 / t)) * u x t ^ 2 +
        2 * h x t * u x t * ((2 / 3) * (1 / t)) +
        g * h x t * ((-2 * (A - x / t) / (9 * g)) * (1 / t))) = 0 := by
    simp only [h, u, rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne', ht.ne']
    ring
  obtain ⟨ηt, Qx, hηt, hQx, hcons⟩ := swPhysEnergy_smooth_conservation hht hhx hut hux hmass hmom
  exact ⟨_, _, _, _, ηt, Qx, hht, hhx, hut, hux, hmass, hmom, hηt, hQx, hcons⟩

/-- Right-hand $1$-rarefaction-to-vacuum self-similar wave profile on $x \ge 0$. -/
@[expose] def rarefactionVacuumProfile (g h₁ u₁ x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then ![0, 0]
  else
    let l := u₁ - Real.sqrt (g * h₁)
    let um := u₁ + 2 * Real.sqrt (g * h₁)
    if x < l * t then ![h₁, u₁]
    else if x < um * t then rarefactionOneFan g h₁ u₁ (x / t)
    else ![0, 0]

theorem rarefactionVacuumProfile_def (g h₁ u₁ x t : ℝ) :
    rarefactionVacuumProfile g h₁ u₁ x t =
      if t ≤ 0 then ![0, 0]
      else
        let l := u₁ - Real.sqrt (g * h₁)
        let um := u₁ + 2 * Real.sqrt (g * h₁)
        if x < l * t then ![h₁, u₁]
        else if x < um * t then rarefactionOneFan g h₁ u₁ (x / t)
        else ![0, 0] := rfl

theorem rarefactionVacuumProfile_scale {g h₁ u₁ x t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    rarefactionVacuumProfile g h₁ u₁ x t =
      rarefactionVacuumProfile g h₁ u₁ (x * (s / t)) s := by
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hs_not : ¬ s ≤ 0 := not_le_of_gt hs
  have hsdiv : s / t > 0 := div_pos hs ht
  have h1 : ∀ a : ℝ, x * (s / t) < a * s ↔ x < a * t := by
    intro a
    have hmul : a * s = (a * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  have hxt : x * (s / t) / s = x / t := by field_simp [ht.ne', hs.ne']
  rw [rarefactionVacuumProfile_def, rarefactionVacuumProfile_def]
  simp only [ht_not, hs_not, ↓reduceIte, h1, hxt]

private def rarefactionAntideriv (g b₁ h₁ u₁ ξ : ℝ) : ℝ :=
  let V := rarefactionOneFan g h₁ u₁ ξ
  ξ * swEnergy g b₁ V - (swEnergyFlux g b₁ V + (1 - g) * b₁ * V 0 * V 1)

private lemma hasDerivAt_rarefactionAntideriv {g b₁ h₁ u₁ ξ : ℝ} (hg : 0 < g) :
    HasDerivAt (rarefactionAntideriv g b₁ h₁ u₁)
      (swEnergy g b₁ (rarefactionOneFan g h₁ u₁ ξ)) ξ := by
  set A := u₁ + 2 * Real.sqrt (g * h₁)
  have hH : HasDerivAt (fun x ↦ (A - x) ^ 2 / (9 * g)) (-2 * (A - ξ) / (9 * g)) ξ := by
    have hsub : HasDerivAt (fun x : ℝ ↦ A - x) (-1) ξ := by
      simpa using (hasDerivAt_const ξ A).fun_sub (hasDerivAt_id ξ)
    exact ((hsub.fun_pow 2).div_const (9 * g)).congr_deriv (by simp)
  have hU : HasDerivAt (fun x ↦ (A + 2 * x) / 3) (2 / 3) ξ := by
    have hadd : HasDerivAt (fun x : ℝ ↦ A + 2 * x) 2 ξ := by
      simpa using (hasDerivAt_const ξ A).fun_add ((hasDerivAt_id ξ).const_mul 2)
    exact hadd.div_const 3
  have hη := hasDerivAt_swEnergy_comp (g := g) (b := b₁) hH hU
  have hQ := hasDerivAt_swEnergyFlux_comp (g := g) (b := b₁) hH hU
  have hcorr : HasDerivAt
      (fun x ↦ (1 - g) * b₁ * ((A - x) ^ 2 / (9 * g)) * ((A + 2 * x) / 3))
      ((1 - g) * b₁ * ((-2 * (A - ξ) / (9 * g)) * ((A + 2 * ξ) / 3) +
        ((A - ξ) ^ 2 / (9 * g)) * (2 / 3))) ξ := by
    have hmul := (hH.fun_mul hU).const_mul ((1 - g) * b₁)
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
    ring
  have hterm1 : HasDerivAt
      (fun x ↦ x * swEnergy g b₁ ![((A - x) ^ 2 / (9 * g)), ((A + 2 * x) / 3)])
      (1 * swEnergy g b₁ ![((A - ξ) ^ 2 / (9 * g)), ((A + 2 * ξ) / 3)] +
        ξ * ((-2 * (A - ξ) / (9 * g)) *
          (((A + 2 * ξ) / 3) ^ 2 / 2 + g * ((A - ξ) ^ 2 / (9 * g)) + b₁) +
          ((A - ξ) ^ 2 / (9 * g)) * ((A + 2 * ξ) / 3) * (2 / 3))) ξ :=
    (hasDerivAt_id ξ).fun_mul hη
  have hdiff := hterm1.fun_sub (hQ.fun_add hcorr)
  refine (hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · simp [rarefactionAntideriv, rarefactionOneFan_def, A]
  · simp only [swEnergy_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      rarefactionOneFan_zero, rarefactionOneFan_one]
    dsimp only [A]
    field_simp [hg.ne']
    ring

private lemma rarefactionAntideriv_right_eq_zero (g b₁ h₁ u₁ : ℝ) :
    rarefactionAntideriv g b₁ h₁ u₁ (u₁ + 2 * Real.sqrt (g * h₁)) = 0 := by
  simp [rarefactionAntideriv, rarefactionOneFan_right_eq, swEnergy_pair, swEnergyFlux_pair]

private lemma rarefactionAntideriv_left_eq {g b₁ h₁ u₁ : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ h₁) :
    rarefactionAntideriv g b₁ h₁ u₁ (u₁ - Real.sqrt (g * h₁)) =
      (u₁ - Real.sqrt (g * h₁)) * swEnergy g b₁ ![h₁, u₁] -
        (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
  simp only [rarefactionAntideriv, rarefactionOneFan_left_eq hg hh₁, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private lemma intervalIntegrable_rarefactionVacuum {g b₁ h₁ u₁ t L : ℝ}
    (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 L := by
  set l := u₁ - Real.sqrt (g * h₁)
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hlt_le : 0 ≤ l * t := mul_nonneg hlam ht.le
  have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * h₁)]
  have hlt_hum : l * t ≤ um * t := mul_le_mul_of_nonneg_right hl_um ht.le
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hpiece1 : ∀ᵐ x ∂ volume.restrict (uIoc 0 (l * t)),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = swEnergy g b₁ ![h₁, u₁] := by
    rw [uIoc_of_le hlt_le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_real (l * t)] with x hx_ne hx_mem
    have hlt : x < l * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, hlt]
  have hpiece2 : ∀ᵐ x ∂ volume.restrict (uIoc (l * t) (um * t)),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
        swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) := by
    rw [uIoc_of_le hlt_hum, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_ne_real (um * t)] with x hx_ne hx_mem
    have h1 : ¬ x < l * t := not_lt_of_gt hx_mem.1
    have h2 : x < um * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2]
  have hpiece3 : ∀ᵐ x ∂ volume.restrict (uIoc (um * t) L),
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = 0 := by
    rw [uIoc_of_le hL, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx_mem
    have h2 : ¬ x < um * t := not_lt_of_gt hx_mem.1
    have h1 : ¬ x < l * t := by linarith [hx_mem.1, hlt_hum]
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2, swEnergy_pair]
  have hcont_fan : Continuous (fun x ↦ swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t))) := by
    simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
    fun_prop
  have hi1 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 (l * t) :=
    intervalIntegrable_const.congr_ae (hpiece1.mono fun _ h ↦ h.symm)
  have hi2 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (l * t) (um * t) :=
    (hcont_fan.intervalIntegrable (l * t) (um * t)).congr_ae (hpiece2.mono fun _ h ↦ h.symm)
  have hi3 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (um * t) L :=
    intervalIntegrable_const.congr_ae (hpiece3.mono fun _ h ↦ h.symm)
  exact (hi1.trans hi2).trans hi3

/-- Exact energy integral of the right-hand $1$-rarefaction-to-vacuum profile on $[0, L]$ for
literal `swEnergy`, picking up the residual `(1 - g) * b₁ * h₁ * u₁` whenever $g \neq 1$. -/
theorem intervalTotalEnergy_rarefactionVacuum_nonneg {g b₁ h₁ u₁ t L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
      t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
  set l := u₁ - Real.sqrt (g * h₁)
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hlt_le : 0 ≤ l * t := mul_nonneg hlam ht.le
  have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * h₁)]
  have hlt_hum : l * t ≤ um * t := mul_le_mul_of_nonneg_right hl_um ht.le
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hpiece1 : ∀ᵐ x ∂ volume, x ∈ uIoc 0 (l * t) →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = swEnergy g b₁ ![h₁, u₁] := by
    rw [uIoc_of_le hlt_le]
    filter_upwards [ae_ne_real (l * t)] with x hx_ne hx_mem
    have hlt : x < l * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, hlt]
  have hpiece2 : ∀ᵐ x ∂ volume, x ∈ uIoc (l * t) (um * t) →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
        swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) := by
    rw [uIoc_of_le hlt_hum]
    filter_upwards [ae_ne_real (um * t)] with x hx_ne hx_mem
    have h1 : ¬ x < l * t := not_lt_of_gt hx_mem.1
    have h2 : x < um * t := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2]
  have hpiece3 : ∀ᵐ x ∂ volume, x ∈ uIoc (um * t) L →
      swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) = 0 := by
    rw [uIoc_of_le hL]
    filter_upwards with x hx_mem
    have h2 : ¬ x < um * t := not_lt_of_gt hx_mem.1
    have h1 : ¬ x < l * t := by linarith [hx_mem.1, hlt_hum]
    simp [rarefactionVacuumProfile_def, ht_not, l, um, h1, h2, swEnergy_pair]
  have hcont_fan : Continuous (fun x ↦ swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t))) := by
    simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
    fun_prop
  have hi1 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume 0 (l * t) :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece1).mono fun _ h ↦ h.symm)
  have hi2 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (l * t) (um * t) :=
    (hcont_fan.intervalIntegrable (l * t) (um * t)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece2).mono fun _ h ↦ h.symm)
  have hi3 : IntervalIntegrable
      (fun x ↦ swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t)) volume (um * t) L :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hpiece3).mono fun _ h ↦ h.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hpiece1,
    intervalIntegral.integral_congr_ae hpiece2,
    intervalIntegral.integral_congr_ae hpiece3,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  have hftc_raw : ∫ x in (l * t)..(um * t),
      swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) =
      t * rarefactionAntideriv g b₁ h₁ u₁ (um * t / t) -
        t * rarefactionAntideriv g b₁ h₁ u₁ (l * t / t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ t * rarefactionAntideriv g b₁ h₁ u₁ (x / t)) ?_
      (hcont_fan.intervalIntegrable _ _)
    intro x _
    have hd := (hasDerivAt_rarefactionAntideriv (b₁ := b₁) (h₁ := h₁) (u₁ := u₁)
      (ξ := x / t) hg).comp x ((hasDerivAt_id x).div_const t)
    have hmul := hd.const_mul t
    refine hmul.congr_deriv ?_
    field_simp [ht.ne']
  have hftc : ∫ x in (l * t)..(um * t),
      swEnergy g b₁ (rarefactionOneFan g h₁ u₁ (x / t)) =
      t * rarefactionAntideriv g b₁ h₁ u₁ um - t * rarefactionAntideriv g b₁ h₁ u₁ l := by
    rw [hftc_raw, mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne']
  rw [hftc, rarefactionAntideriv_right_eq_zero, rarefactionAntideriv_left_eq hg hh₁]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  dsimp [l]
  ring

/-- Exact physical energy integral of the right-hand $1$-rarefaction-to-vacuum profile on $[0, L]$:
$\int_0^L \eta_{\mathrm{phys}} \, dx = t \, Q_{b_1}(h_1, u_1)$. -/
theorem intervalTotalEnergy_phys_rarefactionVacuum_nonneg {g b₁ h₁ u₁ t L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁))
    (ht : 0 < t) (hL : (u₁ + 2 * Real.sqrt (g * h₁)) * t ≤ L) :
    ∫ x in (0 : ℝ)..L, swPhysEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t) =
      t * swEnergyFlux g b₁ ![h₁, u₁] := by
  simp_rw [swPhysEnergy_eq_swEnergy]
  rw [intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht hL]
  have hflux : swEnergyFlux g (g * b₁) ![h₁, u₁] + (1 - g) * (g * b₁) * h₁ * u₁ =
      swEnergyFlux g b₁ ![h₁, u₁] := by
    simp only [swEnergyFlux_pair]
    ring
  rw [hflux]

/-- Forward energy derivative at $t = 0$ on $[0, L]$ for the right-hand rarefaction-to-vacuum
profile using literal `swEnergy`. -/
theorem hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum {g b₁ h₁ u₁ L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) (Ici 0) 0 := by
  set um := u₁ + 2 * Real.sqrt (g * h₁)
  have hum_nonneg : 0 ≤ um := by dsimp [um]; linarith [Real.sqrt_nonneg (g * h₁)]
  set δ := L / (um + 1)
  have hδ : 0 < δ := div_pos hL (by linarith)
  have hev : (fun t ↦ ∫ x in (0 : ℝ)..L, swEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      =ᶠ[𝓝[≥] 0]
      fun t ↦ t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · simp [rarefactionVacuumProfile_def, swEnergy_pair]
    · have hLt : um * t ≤ L := by
        have h1 : um * t ≤ (um + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
        have h2 : (um + 1) * t ≤ (um + 1) * δ :=
          mul_le_mul_of_nonneg_left ht_lt.le (by linarith)
        have h3 : (um + 1) * δ = L := mul_div_cancel₀ L (by linarith)
        linarith
      exact intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht_pos hLt
  have hlin : HasDerivWithinAt
      (fun t ↦ t * (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁))
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁) (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (swEnergyFlux g b₁ ![h₁, u₁] + (1 - g) * b₁ * h₁ * u₁)).hasDerivWithinAt
  exact hlin.congr_of_eventuallyEq hev (by simp [rarefactionVacuumProfile_def, swEnergy_pair])

/-- Forward physical energy derivative at $t = 0$ on $[0, L]$ for the right-hand
rarefaction-to-vacuum profile. -/
theorem hasDerivWithinAt_intervalTotalEnergy_phys_rarefactionVacuum {g b₁ h₁ u₁ L : ℝ}
    (hg : 0 < g) (hh₁ : 0 ≤ h₁) (hlam : 0 ≤ u₁ - Real.sqrt (g * h₁)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ ∫ x in (0 : ℝ)..L, swPhysEnergy g b₁ (rarefactionVacuumProfile g h₁ u₁ x t))
      (swEnergyFlux g b₁ ![h₁, u₁]) (Ici 0) 0 := by
  simp_rw [swPhysEnergy_eq_swEnergy]
  have h := hasDerivWithinAt_intervalTotalEnergy_rarefactionVacuum (b₁ := g * b₁)
    hg hh₁ hlam hL
  have hflux : swEnergyFlux g (g * b₁) ![h₁, u₁] + (1 - g) * (g * b₁) * h₁ * u₁ =
      swEnergyFlux g b₁ ![h₁, u₁] := by
    simp only [swEnergyFlux_pair]
    ring
  rwa [hflux] at h

end ShockAndRarefactionRates

/-! ### 3. Full dam-break Riemann solutions and Dafermos energy admissibility -/

section DamWaveAdmissibility

/-- Full self-similar weak-solution wave profile built from a dam-break connection `(V₀, V₁)`:
initial Riemann data `if x < 0 then Vₗ else ![0, 0]` for $t \le 0$; on $x < 0$ for $t > 0$, the
$1$-shock separating `Vₗ` and `V₀` at speed $c_1$; on $x \ge 0$ for $t > 0$, the right-going
$1$-rarefaction-to-vacuum profile from `V₁`. -/
@[expose] def damWaveProfile (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
  else if x < 0 then
    let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
    if x < c₁ * t then Vₗ else V₀
  else
    rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t

theorem damWaveProfile_def (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) :
    damWaveProfile g Vₗ V₀ V₁ x t =
      if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
      else if x < 0 then
        let c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
        if x < c₁ * t then Vₗ else V₀
      else
        rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := rfl

@[simp] theorem damWaveProfile_of_le_zero (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t : ℝ} (ht : t ≤ 0) :
    damWaveProfile g Vₗ V₀ V₁ x t = if x < 0 then Vₗ else ![0, 0] := by
  simp [damWaveProfile_def, ht]

theorem damWaveProfile_scale {g : ℝ} (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ (x * (s / t)) s := by
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hs_not : ¬ s ≤ 0 := not_le_of_gt hs
  have hsdiv : 0 < s / t := div_pos hs ht
  have hx0 : x * (s / t) < 0 ↔ x < 0 := by
    have hmul : (0 : ℝ) = 0 * (s / t) := by ring
    conv_lhs => rw [hmul]
    exact mul_lt_mul_iff_left₀ hsdiv
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have hxc : x * (s / t) < c₁ * s ↔ x < c₁ * t := by
    have hmul : c₁ * s = (c₁ * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  rw [damWaveProfile_def, damWaveProfile_def]
  simp only [ht_not, hs_not, ↓reduceIte, hx0]
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte, c₁, hxc]
  · simp only [hx, ↓reduceIte]
    exact rarefactionVacuumProfile_scale (g := g) ht hs

/-- For any horizon $T$ and any cutoff $L > \max(-c_1 T, (u_1 + 2\sqrt{g h_1}) T)$, the wave
profile `damWaveProfile` is constant outside $[-L, L]$ for all $t \in (0, T]$ (equal to `Vₗ` at
$x = -L$ and `![0, 0]` at $x = L$), witnessing that `IsEnergyAdmissibleOn`'s tail-constancy
hypothesis is always inhabited for sufficiently large $L$. -/
theorem damWaveProfile_const_outside {g T L : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ} (hL : 0 < L)
    (hL_bound : max (-(oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)) * T)
      ((V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * T) < L) :
    ∀ t ∈ Ioc 0 T,
      damWaveProfile g Vₗ V₀ V₁ (-L) t = Vₗ ∧
      damWaveProfile g Vₗ V₀ V₁ L t = ![0, 0] ∧
      ∀ x, L < |x| →
        damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ (-L) t ∨
        damWaveProfile g Vₗ V₀ V₁ x t = damWaveProfile g Vₗ V₀ V₁ L t := by
  rintro t ⟨ht_pos, ht_le⟩
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  set um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
  set l := V₁ 1 - Real.sqrt (g * V₁ 0)
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht_pos
  have hc₁_lt_negL : -L < c₁ * t := by
    rcases le_or_gt c₁ 0 with hc | hc
    · have h1 : -c₁ * t ≤ -c₁ * T := mul_le_mul_of_nonneg_left ht_le (neg_nonneg.mpr hc)
      have h2 : -c₁ * T ≤ max (-c₁ * T) (um * T) := le_max_left _ _
      linarith
    · have h1 : 0 < c₁ * t := mul_pos hc ht_pos
      linarith
  have hum_lt_L : um * t < L := by
    rcases le_or_gt 0 um with hu | hu
    · have h1 : um * t ≤ um * T := mul_le_mul_of_nonneg_left ht_le hu
      have h2 : um * T ≤ max (-c₁ * T) (um * T) := le_max_right _ _
      linarith
    · have h1 : um * t < 0 := mul_neg_of_neg_of_pos hu ht_pos
      linarith
  have hl_le_um : l * t ≤ um * t := by
    have hl_um : l ≤ um := by dsimp [l, um]; linarith [Real.sqrt_nonneg (g * V₁ 0)]
    exact mul_le_mul_of_nonneg_right hl_um ht_pos.le
  have hnegL : damWaveProfile g Vₗ V₀ V₁ (-L) t = Vₗ := by
    rw [damWaveProfile_def]
    simp only [ht_not, ↓reduceIte, neg_lt_zero.mpr hL, c₁, hc₁_lt_negL]
  have hposL : damWaveProfile g Vₗ V₀ V₁ L t = ![0, 0] := by
    rw [damWaveProfile_def, rarefactionVacuumProfile_def]
    simp only [ht_not, ↓reduceIte, not_lt_of_gt hL, not_lt_of_gt hum_lt_L,
      not_lt_of_gt (hl_le_um.trans_lt hum_lt_L), l, um]
  refine ⟨hnegL, hposL, fun x hx ↦ ?_⟩
  rcases lt_or_ge x 0 with hx0 | hx0
  · left
    have hx_negL : x < -L := by
      have h1 : |x| = -x := abs_of_neg hx0
      linarith
    have hx_c : x < c₁ * t := hx_negL.trans hc₁_lt_negL
    rw [hnegL, damWaveProfile_def]
    simp only [ht_not, ↓reduceIte, hx0, c₁, hx_c]
  · right
    have hx_posL : L < x := by
      have h1 : |x| = x := abs_of_nonneg hx0
      linarith
    have hx_not : ¬ x < 0 := not_lt_of_ge hx0
    have hx_um : ¬ x < um * t := not_lt_of_gt (hum_lt_L.trans hx_posL)
    have hx_l : ¬ x < l * t := not_lt_of_gt ((hl_le_um.trans_lt hum_lt_L).trans hx_posL)
    rw [hposL, damWaveProfile_def, rarefactionVacuumProfile_def]
    simp only [ht_not, ↓reduceIte, hx_not, hx_um, hx_l, l, um]

/-- Self-similar weak-solution wave profile for a subcritical dam-break connection `(V₀, V₁)`
whose left wave on $x < 0$ is a $1$-rarefaction fan $R_1$ connecting `Vₗ` to `V₀`: initial Riemann
data `if x < 0 then Vₗ else ![0, 0]` for $t \le 0$; on $x < 0$ for $t > 0$, `Vₗ` for
$x < \lambda_1(V_l) t$, the $1$-rarefaction fan `rarefactionOneFan` for
$\lambda_1(V_l) t \le x < \lambda_1(V_0) t$, and `V₀` for $\lambda_1(V_0) t \le x < 0$; on
$x \ge 0$ for $t > 0$, the right-going $1$-rarefaction-to-vacuum profile from `V₁`. -/
@[expose] def damLeftRarefactionProfile (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
  else if x < 0 then
    let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
    let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
    if x < l₁ * t then Vₗ
    else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
    else V₀
  else
    rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t

theorem damLeftRarefactionProfile_def (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) (x t : ℝ) :
    damLeftRarefactionProfile g Vₗ V₀ V₁ x t =
      if t ≤ 0 then if x < 0 then Vₗ else ![0, 0]
      else if x < 0 then
        let l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
        let r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
        if x < l₁ * t then Vₗ
        else if x < r₁ * t then rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)
        else V₀
      else
        rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t := rfl

@[simp] theorem damLeftRarefactionProfile_of_le_zero (g : ℝ) (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t : ℝ}
    (ht : t ≤ 0) :
    damLeftRarefactionProfile g Vₗ V₀ V₁ x t = if x < 0 then Vₗ else ![0, 0] := by
  simp [damLeftRarefactionProfile_def, ht]

theorem damLeftRarefactionProfile_scale {g : ℝ} (Vₗ V₀ V₁ : Fin 2 → ℝ) {x t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    damLeftRarefactionProfile g Vₗ V₀ V₁ x t =
      damLeftRarefactionProfile g Vₗ V₀ V₁ (x * (s / t)) s := by
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hs_not : ¬ s ≤ 0 := not_le_of_gt hs
  have hsdiv : 0 < s / t := div_pos hs ht
  have hx0 : x * (s / t) < 0 ↔ x < 0 := by
    have hmul : (0 : ℝ) = 0 * (s / t) := by ring
    conv_lhs => rw [hmul]
    exact mul_lt_mul_iff_left₀ hsdiv
  set l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
  set r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
  have hxl : x * (s / t) < l₁ * s ↔ x < l₁ * t := by
    have hmul : l₁ * s = (l₁ * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  have hxr : x * (s / t) < r₁ * s ↔ x < r₁ * t := by
    have hmul : r₁ * s = (r₁ * t) * (s / t) := by field_simp [ht.ne']
    rw [hmul, mul_lt_mul_iff_left₀ hsdiv]
  have hdiv : x * (s / t) / s = x / t := by field_simp [ht.ne', hs.ne']
  rw [damLeftRarefactionProfile_def, damLeftRarefactionProfile_def]
  simp only [ht_not, hs_not, ↓reduceIte, hx0]
  by_cases hx : x < 0
  · simp only [hx, ↓reduceIte, l₁, r₁, hxl, hxr, hdiv]
  · simp only [hx, ↓reduceIte]
    exact rarefactionVacuumProfile_scale (g := g) ht hs

/-- Predicates characterizing weak self-similar Riemann solutions of the dam-break problem built
from an admissible dam-break connection `(V₀, V₁)`: `damWaveProfile` when the left wave is
constant or a $1$-shock $S_1$, and `damLeftRarefactionProfile` when the left wave is a
$1$-rarefaction $R_1$. -/
@[expose] def IsDamRiemannSolution (g b₀ b₁ : ℝ) (Vₗ : Fin 2 → ℝ)
    (W : ℝ → ℝ → Fin 2 → ℝ) : Prop :=
  ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧
    (((V₀ = Vₗ ∨ IsOneShock g Vₗ V₀) ∧ W = damWaveProfile g Vₗ V₀ V₁) ∨
      (IsOneRarefaction g Vₗ V₀ ∧ W = damLeftRarefactionProfile g Vₗ V₀ V₁))

theorem isDamRiemannSolution_iff (g b₀ b₁ : ℝ) (Vₗ : Fin 2 → ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    IsDamRiemannSolution g b₀ b₁ Vₗ W ↔
      ∃ V₀ V₁ : Fin 2 → ℝ, IsDamConnection g b₀ b₁ Vₗ V₀ V₁ ∧
        (((V₀ = Vₗ ∨ IsOneShock g Vₗ V₀) ∧ W = damWaveProfile g Vₗ V₀ V₁) ∨
          (IsOneRarefaction g Vₗ V₀ ∧ W = damLeftRarefactionProfile g Vₗ V₀ V₁)) :=
  Iff.rfl

/-- Two self-similar wave profiles agreeing for $t < \tau$ ($\tau > 0$) are identical everywhere. -/
theorem selfSimilar_eq_of_eq_lt {W₁ W₂ : ℝ → ℝ → Fin 2 → ℝ}
    {Vₗ : Fin 2 → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hinit₁ : ∀ x, ∀ t ≤ 0, W₁ x t = if x < 0 then Vₗ else ![0, 0])
    (hinit₂ : ∀ x, ∀ t ≤ 0, W₂ x t = if x < 0 then Vₗ else ![0, 0])
    (hscale₁ : ∀ x t s, 0 < t → 0 < s → W₁ x t = W₁ (x * (s / t)) s)
    (hscale₂ : ∀ x t s, 0 < t → 0 < s → W₂ x t = W₂ (x * (s / t)) s)
    (hagree : ∀ t < τ, ∀ x, W₁ x t = W₂ x t) :
    W₁ = W₂ := by
  ext x t i
  by_cases ht : t ≤ 0
  · rw [hinit₁ x t ht, hinit₂ x t ht]
  · push Not at ht
    have hhalf_pos : 0 < τ / 2 := half_pos hτ
    have hhalf_lt : τ / 2 < τ := half_lt_self hτ
    rw [hscale₁ x t (τ / 2) ht hhalf_pos, hscale₂ x t (τ / 2) ht hhalf_pos,
      hagree (τ / 2) hhalf_lt (x * (τ / 2 / t))]

private lemma damWaveProfile_intervalTotalEnergy_step {g b_lo b_hi : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    {L t : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0)
    (ht : 0 < t)
    (hL_neg : -L ≤ oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t)
    (hL_pos : (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L t =
      L * swEnergy g b_lo Vₗ +
        t * (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
          (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1)) := by
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hc_t_le : c₁ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_nonpos ht.le
  have hL_nonneg : 0 ≤ L := by linarith
  have hleft_ae : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t) =
        if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀ := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    simp only [damWaveProfile_def, ht_not, ↓reduceIte, hx_neg, bedStep_of_lt]
    by_cases hxc : x < c₁ * t
    · have hxc' : x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t := hxc
      simp [hxc, hxc']
    · have hxc' : ¬ x < oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * t := hxc
      simp [hxc, hxc']
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_hi (rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t) := by
    rw [uIoc_of_le hL_nonneg]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damWaveProfile_def, ht_not, hx_not]
  have hi_left_rhs : IntervalIntegrable
      (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
      volume (-L) 0 := by
    have ha : IntervalIntegrable
        (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
        volume (-L) (c₁ * t) := by
      refine (intervalIntegrable_const (c := swEnergy g b_lo Vₗ)).congr_ae ?_
      rw [uIoc_of_le hL_neg, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_ne_real (c₁ * t)] with x hx_ne hx_mem
      have hlt : x < c₁ * t := lt_of_le_of_ne hx_mem.2 hx_ne
      simp [hlt]
    have hb : IntervalIntegrable
        (fun x ↦ if x < c₁ * t then swEnergy g b_lo Vₗ else swEnergy g b_lo V₀)
        volume (c₁ * t) 0 := by
      refine (intervalIntegrable_const (c := swEnergy g b_lo V₀)).congr_ae ?_
      rw [uIoc_of_le hc_t_le, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with x hx_mem
      have hnot : ¬ x < c₁ * t := not_lt_of_gt hx_mem.1
      simp [hnot]
    exact ha.trans hb
  have hi_left : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t))
      volume (-L) 0 :=
    hi_left_rhs.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x t))
      volume 0 L :=
    (intervalIntegrable_rarefactionVacuum (b₁ := b_hi) hlam ht hL_pos).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae,
    integral_ite_lt (-L) (c₁ * t) 0 (swEnergy g b_lo Vₗ) (swEnergy g b_lo V₀) hL_neg hc_t_le,
    intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam ht hL_pos]
  have hV₁_pair : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
  rw [hV₁_pair]
  ring

private lemma damWaveProfile_intervalTotalEnergy_zero (g b_lo b_hi : ℝ)
    (Vₗ V₀ V₁ : Fin 2 → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L 0 =
      L * swEnergy g b_lo Vₗ := by
  have hleft_ae : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0) = swEnergy g b_lo Vₗ := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [damWaveProfile_of_le_zero, hx_neg]
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0) = 0 := by
    rw [uIoc_of_le hL]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damWaveProfile_of_le_zero, hx_not, swEnergy_pair]
  have hi_left : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0)) volume (-L) 0 :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damWaveProfile g Vₗ V₀ V₁ x 0)) volume 0 L :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

private lemma hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step {g b_lo b_hi : ℝ}
    {Vₗ V₀ V₁ : Fin 2 → ℝ} {L : ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) ≤ 0) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi) (damWaveProfile g Vₗ V₀ V₁) L t)
      (-oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0) * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
        (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1))
      (Ici 0) 0 := by
  set c₁ := oneShockSpeed g (Vₗ 0) (Vₗ 1) (V₀ 0)
  set um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
  set rate := -c₁ * (swEnergy g b_lo V₀ - swEnergy g b_lo Vₗ) +
    (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1)
  have hc_abs : 0 ≤ -c₁ := neg_nonneg.mpr hc_nonpos
  have hum_nonneg : 0 ≤ um := by
    dsimp [um]
    have hsqrt : Real.sqrt (g * V₁ 0) ≥ 0 := Real.sqrt_nonneg _
    linarith
  set M := max (-c₁) um + 1
  have hM : 0 < M := by positivity
  set δ := L / M
  have hδ : 0 < δ := div_pos hL hM
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b_lo b_hi)
      (damWaveProfile g Vₗ V₀ V₁) L t) =ᶠ[𝓝[≥] 0]
      fun t ↦ L * swEnergy g b_lo Vₗ + t * rate := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · rw [damWaveProfile_intervalTotalEnergy_zero g b_lo b_hi Vₗ V₀ V₁ hL.le]
      ring
    · have hMt : M * t ≤ L := by
        have h1 : M * t ≤ M * δ := mul_le_mul_of_nonneg_left ht_lt.le hM.le
        have h2 : M * δ = L := mul_div_cancel₀ L hM.ne'
        linarith
      have hL_neg : -L ≤ c₁ * t := by
        have h1 : (-c₁) * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) ht_pos.le
        linarith
      have hL_pos : um * t ≤ L := by
        have h1 : um * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) ht_pos.le
        linarith
      exact damWaveProfile_intervalTotalEnergy_step hg hh₁ hlam hc_nonpos ht_pos hL_neg hL_pos
  have hlin : HasDerivWithinAt (fun t ↦ L * swEnergy g b_lo Vₗ + t * rate) rate (Ici 0) 0 :=
    (((hasDerivAt_const (0 : ℝ) (L * swEnergy g b_lo Vₗ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const rate)).hasDerivWithinAt).congr_deriv (by simp)
  refine hlin.congr_of_eventuallyEq hev ?_
  rw [damWaveProfile_intervalTotalEnergy_zero g b_lo b_hi Vₗ V₀ V₁ hL.le]
  ring

/-- Forward derivative of total literal `swEnergy` on $[-L, L]$ at $t = 0$ for `damWaveProfile`. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_lit {g b₀ b₁ hₗ uₗ L : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g hₗ uₗ (V₀ 0) ≤ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁)
        (damWaveProfile g ![hₗ, uₗ] V₀ V₁) L t)
      (leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ +
        (1 - g) * b₁ * V₁ 0 * V₁ 1)
      (Ici 0) 0 := by
  have h := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step (g := g) (b_lo := b₀)
    (b_hi := b₁) (Vₗ := ![hₗ, uₗ]) (V₀ := V₀) (V₁ := V₁) hg hh₁ hlam hc_nonpos hL
  have hV₀_eq : V₀ = ![V₀ 0, oneShockVelocity g hₗ uₗ (V₀ 0)] := by
    ext i; fin_cases i <;> simp [hu₀_eq]
  have hrate : -oneShockSpeed g hₗ uₗ (V₀ 0) *
      (swEnergy g b₀ V₀ - swEnergy g b₀ ![hₗ, uₗ]) +
      (swEnergyFlux g b₁ V₁ + (1 - g) * b₁ * V₁ 0 * V₁ 1) =
      leftShockEnergyProd g b₀ hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ +
        (1 - g) * b₁ * V₁ 0 * V₁ 1 := by
    rw [leftShockEnergyProd_def, hV₀_eq]
    simp only [Matrix.cons_val_zero]
    ring
  exact h.congr_deriv hrate

/-- Forward derivative of total physical energy `swPhysEnergy` on $[-L, L]$ at $t = 0$ for
`damWaveProfile`, equal to $\tilde{H}_{g b_0}(h_0) + Q_{b_1}(V_1)$. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_phys {g b₀ b₁ hₗ uₗ L : ℝ}
    {V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g) (hh₁ : 0 ≤ V₁ 0)
    (hlam : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (hc_nonpos : oneShockSpeed g hₗ uₗ (V₀ 0) ≤ 0)
    (hu₀_eq : V₀ 1 = oneShockVelocity g hₗ uₗ (V₀ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x)
        (damWaveProfile g ![hₗ, uₗ] V₀ V₁) L t)
      (leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁)
      (Ici 0) 0 := by
  have hb_eq : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) := by
    ext x; by_cases hx : x < 0 <;> simp [hx]
  rw [hb_eq]
  have h := hasDerivWithinAt_intervalTotalEnergy_damWaveProfile_step (g := g) (b_lo := g * b₀)
    (b_hi := g * b₁) (Vₗ := ![hₗ, uₗ]) (V₀ := V₀) (V₁ := V₁) hg hh₁ hlam hc_nonpos hL
  have hV₀_eq : V₀ = ![V₀ 0, oneShockVelocity g hₗ uₗ (V₀ 0)] := by
    ext i; fin_cases i <;> simp [hu₀_eq]
  have hrate : -oneShockSpeed g hₗ uₗ (V₀ 0) *
      (swEnergy g (g * b₀) V₀ - swEnergy g (g * b₀) ![hₗ, uₗ]) +
      (swEnergyFlux g (g * b₁) V₁ + (1 - g) * (g * b₁) * V₁ 0 * V₁ 1) =
      leftShockEnergyProd g (g * b₀) hₗ uₗ (V₀ 0) + swEnergyFlux g b₁ V₁ := by
    rw [leftShockEnergyProd_def, hV₀_eq]
    simp only [Matrix.cons_val_zero, swEnergyFlux_def]
    ring
  exact h.congr_deriv hrate

private lemma rarefactionOneFan_right_of_oneRarefaction {g : ℝ} {Vₗ V₀ : Fin 2 → ℝ}
    (hg : 0 < g) (hR1 : IsOneRarefaction g Vₗ V₀) :
    rarefactionOneFan g (Vₗ 0) (Vₗ 1) (V₀ 1 - Real.sqrt (g * V₀ 0)) = V₀ := by
  rcases hR1 with ⟨hh₀, _, hu₀⟩
  rw [oneRarefactionVelocity_def] at hu₀
  have hs₀ : 0 ≤ Real.sqrt (g * V₀ 0) := Real.sqrt_nonneg _
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [rarefactionOneFan_zero]
    have hdiff : Vₗ 1 + 2 * Real.sqrt (g * Vₗ 0) - (V₀ 1 - Real.sqrt (g * V₀ 0)) =
        3 * Real.sqrt (g * V₀ 0) := by linarith
    rw [hdiff]
    have hsq : (3 * Real.sqrt (g * V₀ 0)) ^ 2 = 9 * (g * V₀ 0) := by
      calc (3 * Real.sqrt (g * V₀ 0)) ^ 2 = 9 * Real.sqrt (g * V₀ 0) ^ 2 := by ring
        _ = 9 * (g * V₀ 0) := by rw [Real.sq_sqrt (by positivity)]
    rw [hsq]
    field_simp [hg.ne']
  · rw [rarefactionOneFan_one]
    linarith

private lemma damLeftRarefactionProfile_intervalTotalEnergy_step {g b_lo b_hi : ℝ}
    {Vₗ V₀ V₁ : Fin 2 → ℝ} {L t : ℝ} (hg : 0 < g)
    (hR1 : IsOneRarefaction g Vₗ V₀) (hlam₀ : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0)
    (hh₁ : 0 ≤ V₁ 0) (hlam₁ : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0))
    (ht : 0 < t)
    (hL_neg : -L ≤ (Vₗ 1 - Real.sqrt (g * Vₗ 0)) * t)
    (hL_pos : (V₁ 1 + 2 * Real.sqrt (g * V₁ 0)) * t ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damLeftRarefactionProfile g Vₗ V₀ V₁) L t =
      L * swEnergy g b_lo Vₗ +
        t * ((swEnergyFlux g b_lo Vₗ - swEnergyFlux g b_lo V₀ +
            (1 - g) * b_lo * (Vₗ 0 * Vₗ 1 - V₀ 0 * V₀ 1)) +
          (swEnergyFlux g b_hi V₁ + (1 - g) * b_hi * V₁ 0 * V₁ 1)) := by
  set l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
  set r₁ := V₀ 1 - Real.sqrt (g * V₀ 0)
  have ht_not : ¬ t ≤ 0 := not_le_of_gt ht
  have hl_lt_r : l₁ < r₁ := by
    have h0 := hR1.1
    have hlt := hR1.2.1
    have hu := hR1.2.2
    rw [oneRarefactionVelocity_def] at hu
    have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    dsimp [l₁, r₁]
    linarith
  have hlt_le_rt : l₁ * t ≤ r₁ * t := mul_le_mul_of_nonneg_right hl_lt_r.le ht.le
  have hrt_le_0 : r₁ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam₀ ht.le
  have hL_nonneg : 0 ≤ L := by linarith
  have hleft_p1 : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) (l₁ * t) →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_lo Vₗ := by
    rw [uIoc_of_le hL_neg]
    filter_upwards [ae_ne_real (l₁ * t)] with x hx_ne hx_mem
    have hxl : x < l₁ * t := lt_of_le_of_ne hx_mem.2 hx_ne
    have hx0 : x < 0 := hxl.trans_le (hlt_le_rt.trans hrt_le_0)
    simp [damLeftRarefactionProfile_def, ht_not, hx0, bedStep_of_lt, l₁, hxl]
  have hleft_p2 : ∀ᵐ x ∂ volume, x ∈ uIoc (l₁ * t) (r₁ * t) →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_lo (rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)) := by
    rw [uIoc_of_le hlt_le_rt]
    filter_upwards [ae_ne_real (r₁ * t)] with x hx_ne hx_mem
    have hx1 : ¬ x < l₁ * t := not_lt_of_gt hx_mem.1
    have hx2 : x < r₁ * t := lt_of_le_of_ne hx_mem.2 hx_ne
    have hx0 : x < 0 := hx2.trans_le hrt_le_0
    simp [damLeftRarefactionProfile_def, ht_not, hx0, bedStep_of_lt, l₁, r₁, hx1, hx2]
  have hleft_p3 : ∀ᵐ x ∂ volume, x ∈ uIoc (r₁ * t) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_lo V₀ := by
    rw [uIoc_of_le hrt_le_0]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx0 : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    have hx2 : ¬ x < r₁ * t := not_lt_of_gt hx_mem.1
    have hx1 : ¬ x < l₁ * t := not_lt_of_gt (hlt_le_rt.trans_lt hx_mem.1)
    simp [damLeftRarefactionProfile_def, ht_not, hx0, bedStep_of_lt, l₁, r₁, hx1, hx2]
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t) =
        swEnergy g b_hi (rarefactionVacuumProfile g (V₁ 0) (V₁ 1) x t) := by
    rw [uIoc_of_le hL_nonneg]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damLeftRarefactionProfile_def, ht_not, hx_not]
  have hcont_fan : Continuous
      (fun x ↦ swEnergy g b_lo (rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t))) := by
    simp only [swEnergy_def, rarefactionOneFan_zero, rarefactionOneFan_one]
    fun_prop
  have hi1 : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t))
      volume (-L) (l₁ * t) :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_p1).mono fun _ h ↦ h.symm)
  have hi2 : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t))
      volume (l₁ * t) (r₁ * t) :=
    (hcont_fan.intervalIntegrable (l₁ * t) (r₁ * t)).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_p2).mono fun _ h ↦ h.symm)
  have hi3 : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t))
      volume (r₁ * t) 0 :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_p3).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x t))
      volume 0 L :=
    (intervalIntegrable_rarefactionVacuum (b₁ := b_hi) hlam₁ ht hL_pos).congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def,
    ← intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi_right,
    ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hleft_p1,
    intervalIntegral.integral_congr_ae hleft_p2,
    intervalIntegral.integral_congr_ae hleft_p3,
    intervalIntegral.integral_congr_ae hright_ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalTotalEnergy_rarefactionVacuum_nonneg hg hh₁ hlam₁ ht hL_pos]
  have hftc_raw : ∫ x in (l₁ * t)..(r₁ * t),
      swEnergy g b_lo (rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)) =
      t * rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) (r₁ * t / t) -
        t * rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) (l₁ * t / t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ t * rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) (x / t)) ?_
      (hcont_fan.intervalIntegrable _ _)
    intro x _
    have hd := (hasDerivAt_rarefactionAntideriv (b₁ := b_lo) (h₁ := Vₗ 0) (u₁ := Vₗ 1)
      (ξ := x / t) hg).comp x ((hasDerivAt_id x).div_const t)
    have hmul := hd.const_mul t
    refine hmul.congr_deriv ?_
    field_simp [ht.ne']
  have hftc : ∫ x in (l₁ * t)..(r₁ * t),
      swEnergy g b_lo (rarefactionOneFan g (Vₗ 0) (Vₗ 1) (x / t)) =
      t * rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) r₁ -
        t * rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) l₁ := by
    rw [hftc_raw, mul_div_cancel_right₀ _ ht.ne', mul_div_cancel_right₀ _ ht.ne']
  have hfan_l := rarefactionOneFan_left_eq hg (hR1.1.trans hR1.2.1).le (u₁ := Vₗ 1)
  have hfan_r := rarefactionOneFan_right_of_oneRarefaction hg hR1
  have hVl_pair : ![Vₗ 0, Vₗ 1] = Vₗ := by ext i; fin_cases i <;> rfl
  have hV1_pair : ![V₁ 0, V₁ 1] = V₁ := by ext i; fin_cases i <;> rfl
  have hAnti_l : rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) l₁ =
      l₁ * swEnergy g b_lo Vₗ - (swEnergyFlux g b_lo Vₗ + (1 - g) * b_lo * Vₗ 0 * Vₗ 1) := by
    simp only [rarefactionAntideriv, l₁, hfan_l, hVl_pair]
  have hAnti_r : rarefactionAntideriv g b_lo (Vₗ 0) (Vₗ 1) r₁ =
      r₁ * swEnergy g b_lo V₀ - (swEnergyFlux g b_lo V₀ + (1 - g) * b_lo * V₀ 0 * V₀ 1) := by
    simp only [rarefactionAntideriv, r₁, hfan_r]
  rw [hftc, hAnti_l, hAnti_r, hV1_pair]
  simp only [smul_eq_mul]
  ring

private lemma damLeftRarefactionProfile_intervalTotalEnergy_zero (g b_lo b_hi : ℝ)
    (Vₗ V₀ V₁ : Fin 2 → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    intervalTotalEnergy g (bedStep b_lo b_hi) (damLeftRarefactionProfile g Vₗ V₀ V₁) L 0 =
      L * swEnergy g b_lo Vₗ := by
  have hleft_ae : ∀ᵐ x ∂ volume, x ∈ uIoc (-L) 0 →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x 0) =
        swEnergy g b_lo Vₗ := by
    rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_ne_real 0] with x hx_ne hx_mem
    have hx_neg : x < 0 := lt_of_le_of_ne hx_mem.2 hx_ne
    simp [damLeftRarefactionProfile_of_le_zero, hx_neg]
  have hright_ae : ∀ᵐ x ∂ volume, x ∈ uIoc 0 L →
      swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x 0) = 0 := by
    rw [uIoc_of_le hL]
    filter_upwards with x hx_mem
    have hx_not : ¬ x < 0 := not_lt_of_gt hx_mem.1
    simp [damLeftRarefactionProfile_of_le_zero, hx_not, swEnergy_pair]
  have hi_left : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x 0))
      volume (-L) 0 :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hleft_ae).mono fun _ h ↦ h.symm)
  have hi_right : IntervalIntegrable
      (fun x ↦ swEnergy g (bedStep b_lo b_hi x) (damLeftRarefactionProfile g Vₗ V₀ V₁ x 0))
      volume 0 L :=
    intervalIntegrable_const.congr_ae
      (((ae_restrict_iff' measurableSet_uIoc).mpr hright_ae).mono fun _ h ↦ h.symm)
  rw [intervalTotalEnergy_def, ← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right,
    intervalIntegral.integral_congr_ae hleft_ae, intervalIntegral.integral_congr_ae hright_ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Forward derivative of total literal `swEnergy` on $[-L, L]$ at $t = 0$ for
`damLeftRarefactionProfile`. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_lit {g b₀ b₁ L : ℝ}
    {Vₗ V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g)
    (hR1 : IsOneRarefaction g Vₗ V₀) (hlam₀ : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0)
    (hh₁ : 0 ≤ V₁ 0) (hlam₁ : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁)
        (damLeftRarefactionProfile g Vₗ V₀ V₁) L t)
      ((swEnergyFlux g b₀ Vₗ - swEnergyFlux g b₀ V₀ +
          (1 - g) * b₀ * (Vₗ 0 * Vₗ 1 - V₀ 0 * V₀ 1)) +
        (swEnergyFlux g b₁ V₁ + (1 - g) * b₁ * V₁ 0 * V₁ 1))
      (Ici 0) 0 := by
  set l₁ := Vₗ 1 - Real.sqrt (g * Vₗ 0)
  set um := V₁ 1 + 2 * Real.sqrt (g * V₁ 0)
  set rate := (swEnergyFlux g b₀ Vₗ - swEnergyFlux g b₀ V₀ +
      (1 - g) * b₀ * (Vₗ 0 * Vₗ 1 - V₀ 0 * V₀ 1)) +
    (swEnergyFlux g b₁ V₁ + (1 - g) * b₁ * V₁ 0 * V₁ 1)
  have hl_neg : l₁ < 0 := by
    have hlt := hR1.2.1
    have hu := hR1.2.2
    rw [oneRarefactionVelocity_def] at hu
    have hsq : Real.sqrt (g * V₀ 0) < Real.sqrt (g * Vₗ 0) :=
      Real.sqrt_lt_sqrt (mul_nonneg hg.le hR1.1.le) (by nlinarith [hR1.1])
    dsimp [l₁]
    linarith
  have hum_nonneg : 0 ≤ um := by
    dsimp [um]
    linarith [Real.sqrt_nonneg (g * V₁ 0)]
  set M := max (-l₁) um + 1
  have hM : 0 < M := by positivity
  set δ := L / M
  have hδ : 0 < δ := div_pos hL hM
  have hev : (fun t ↦ intervalTotalEnergy g (bedStep b₀ b₁)
      (damLeftRarefactionProfile g Vₗ V₀ V₁) L t) =ᶠ[𝓝[≥] 0]
      fun t ↦ L * swEnergy g b₀ Vₗ + t * rate := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hδ] with t ht_lt ht_nonneg
    rcases eq_or_lt_of_le (mem_Ici.mp ht_nonneg) with rfl | ht_pos
    · rw [damLeftRarefactionProfile_intervalTotalEnergy_zero g b₀ b₁ Vₗ V₀ V₁ hL.le]
      ring
    · have hMt : M * t ≤ L := by
        have h1 : M * t ≤ M * δ := mul_le_mul_of_nonneg_left ht_lt.le hM.le
        have h2 : M * δ = L := mul_div_cancel₀ L hM.ne'
        linarith
      have hL_neg : -L ≤ l₁ * t := by
        have h1 : (-l₁) * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) ht_pos.le
        linarith
      have hL_pos : um * t ≤ L := by
        have h1 : um * t ≤ M * t :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) ht_pos.le
        linarith
      exact damLeftRarefactionProfile_intervalTotalEnergy_step hg hR1 hlam₀ hh₁ hlam₁ ht_pos
        hL_neg hL_pos
  have hlin : HasDerivWithinAt (fun t ↦ L * swEnergy g b₀ Vₗ + t * rate) rate (Ici 0) 0 :=
    (((hasDerivAt_const (0 : ℝ) (L * swEnergy g b₀ Vₗ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const rate)).hasDerivWithinAt).congr_deriv (by simp)
  refine hlin.congr_of_eventuallyEq hev ?_
  rw [damLeftRarefactionProfile_intervalTotalEnergy_zero g b₀ b₁ Vₗ V₀ V₁ hL.le]
  ring

/-- Forward derivative of total physical energy `swPhysEnergy` on $[-L, L]$ at $t = 0$ for
`damLeftRarefactionProfile`, equal to $Q_{b_0}(V_l) - Q_{b_0}(V_0) + Q_{b_1}(V_1)$. -/
theorem hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_phys {g b₀ b₁ L : ℝ}
    {Vₗ V₀ V₁ : Fin 2 → ℝ} (hg : 0 < g)
    (hR1 : IsOneRarefaction g Vₗ V₀) (hlam₀ : V₀ 1 - Real.sqrt (g * V₀ 0) ≤ 0)
    (hh₁ : 0 ≤ V₁ 0) (hlam₁ : 0 ≤ V₁ 1 - Real.sqrt (g * V₁ 0)) (hL : 0 < L) :
    HasDerivWithinAt
      (fun t ↦ intervalTotalEnergy g (fun x ↦ g * bedStep b₀ b₁ x)
        (damLeftRarefactionProfile g Vₗ V₀ V₁) L t)
      (swEnergyFlux g b₀ Vₗ - swEnergyFlux g b₀ V₀ + swEnergyFlux g b₁ V₁)
      (Ici 0) 0 := by
  have hb_eq : (fun x ↦ g * bedStep b₀ b₁ x) = bedStep (g * b₀) (g * b₁) := by
    ext x; by_cases hx : x < 0 <;> simp [hx]
  rw [hb_eq]
  have h := hasDerivWithinAt_intervalTotalEnergy_damLeftRarefactionProfile_lit
    (b₀ := g * b₀) (b₁ := g * b₁) hg hR1 hlam₀ hh₁ hlam₁ hL
  refine h.congr_deriv ?_
  simp only [swEnergyFlux_def]
  ring

end DamWaveAdmissibility

end Papers.arxiv_2502_08329
