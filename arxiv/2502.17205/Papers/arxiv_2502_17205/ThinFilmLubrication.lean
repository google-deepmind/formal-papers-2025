module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_17205.ThinFilmProfiles
public import Papers.arxiv_2502_17205.ThinFilmIntegrals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_17205.ThinFilmKinematics

/-!
# Two-Layer Thin Film Bulk Solute Evolution and Asymptotic Limits

Formalization of the second half of Section 2 (`sec:2`, `main.tex:774–843`) and Section 3.1
(`subsec:reduction`, `main.tex:850–906`) of Rahul Barthwal and Christian Rohde, *A hyperbolic model
for two-layer thin film flow with a perfectly soluble anti-surfactant* (`arXiv:2502.17205v2`,
DOI `10.1137/25m1736992`), proved under standard Lean axioms.

This module publicly re-exports `Papers.arxiv_2502_17205.ThinFilmProfiles` and
`Papers.arxiv_2502_17205.ThinFilmIntegrals` (alongside the kinematic evolution equations in
`Papers.arxiv_2502_17205.ThinFilmKinematics`),
which define the constitutive laws, unit normal/tangent frames, lubrication pressures and parabolic
velocity profiles, capillarity and volumetric fluxes, Fundamental Theorem of Calculus depth
integrals, and Leibniz-rule kinematic evolution equations (`eq: 2.14main`–`eq: 2.24second`,
Appendix A).

## Main results

* `bulkConcentration1_evolution`, `bulkConcentration1_evolution_full`,
  `bulkConcentration2_evolution`, `bulkConcentration2_evolution_full`,
  `bulkConcentration_evolution_nonvacuous_witness`: depth-integrated bulk solute evolution
  equations (`eq: 2.34main`–`eq: 2.35main`, `eq:main`).
* `capillarityFlux1_singleLayer_limit`, `capillarityFlux2_singleLayer_limit`,
  `volumetricFlux1_singleLayer_limit`, `volumetricFlux2_singleLayer_limit`: single-layer reduction
  (Remark 2.3, `main.tex:839–842`).
* `volumetricFlux1_hyperbolic_limit`, `volumetricFlux2_hyperbolic_limit`: large-scale hyperbolic
  flux limits as $(\mathrm{Ca}_1, \mathrm{Ca}_2) \to (\infty, \infty)$ (`eq:maind`, `eq: 2.9`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### 5. Bulk solute evolution equations and asymptotic limits -/

private lemma depth_integral_transport {a b dt dx dxx invP Q dz0 dzf : ℝ}
    {u dz dzz : ℝ → ℝ}
    (hu_cont : Continuous u) (hflux : (∫ z in a..b, u z) = Q)
    (hderiv : ∀ z ∈ Set.uIcc a b, HasDerivAt dz (dzz z) z)
    (hint_zz : IntervalIntegrable dzz MeasureTheory.volume a b)
    (hpde : ∀ z ∈ Set.uIcc a b, dt + u z * dx = invP * (dxx + dzz z))
    (hbca : dz a = dz0) (hbcb : dz b = dzf) :
    (b - a) * dt + Q * dx - invP * ((b - a) * dxx + (dzf - dz0)) = 0 := by
  have hlhs : (∫ z in a..b, (dt + u z * dx)) = (b - a) * dt + Q * dx := by
    have hadd : (∫ z in a..b, (dt + u z * dx)) =
        (∫ _ in a..b, dt) + (∫ z in a..b, u z * dx) :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((hu_cont.mul continuous_const).intervalIntegrable a b)
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hflux]
    simp [smul_eq_mul]
  have hrhs : (∫ z in a..b, invP * (dxx + dzz z)) =
      invP * ((b - a) * dxx + (dz b - dz a)) := by
    have hadd : (∫ z in a..b, (dxx + dzz z)) =
        (∫ _ in a..b, dxx) + (∫ z in a..b, dzz z) :=
      intervalIntegral.integral_add intervalIntegrable_const hint_zz
    rw [intervalIntegral.integral_const_mul, hadd, intervalIntegral.integral_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_zz]
    simp [smul_eq_mul]
  have heq : (∫ z in a..b, (dt + u z * dx)) = (∫ z in a..b, invP * (dxx + dzz z)) :=
    intervalIntegral.integral_congr hpde
  rw [hlhs, hrhs, hbca, hbcb] at heq
  linarith

/-- Lower-layer bulk concentration evolution equation
$f \partial_t c_1^0 + Q_{1,\mathrm{tot}} \partial_x c_1^0 =
\mathrm{P}_{b_1}^{-1}(f \partial_x^2 c_1^0 + \partial_x c_1^0 \partial_x f)$
(`eq: 2.34main`, `main.tex:750–753, 786–790`), derived by depth-integrating `eq: 2.3e_new` over
$z \in [0, f]$ with substrate BC `eq: 2.4i` ($\partial_z c_1^1|_{z=0} = 0$) and interface BC
`eq: 2.4j` ($\partial_z c_1^1|_{z=f} = \partial_x c_1^0 \partial_x f$). -/
theorem bulkConcentration1_evolution
    (f fx Pb1 Q1_tot c10t c10x c10xx : ℝ) (u1 dc11_z dc11_zz : ℝ → ℝ)
    (hu_cont : Continuous u1) (hflux : (∫ z in (0 : ℝ)..f, u1 z) = Q1_tot)
    (hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) f, HasDerivAt dc11_z (dc11_zz z) z)
    (hint_zz : IntervalIntegrable dc11_zz MeasureTheory.volume 0 f)
    (hpde : ∀ z ∈ Set.uIcc (0 : ℝ) f, c10t + u1 z * c10x = (1 / Pb1) * (c10xx + dc11_zz z))
    (hbc0 : dc11_z 0 = 0) (hbcf : dc11_z f = c10x * fx) :
    f * c10t + Q1_tot * c10x = (1 / Pb1) * (f * c10xx + c10x * fx) := by
  have h := depth_integral_transport hu_cont hflux hderiv hint_zz hpde hbc0 hbcf
  linarith

/-- Full lower-layer bulk concentration evolution equation matching both lines of `eq: 2.34main`
(`main.tex:788–789`) verbatim, obtained by substituting the leading-order lubrication profile
`lubricationVel1 ... (c2z := 0)` and the product rule for $\partial_x(f \partial_x c_1^0)$. -/
theorem bulkConcentration1_evolution_full
    (mu Ca1 Ca2 Ma1 Ma2 Pb1 x₀ g fx gx fxxx gxxx c10t c10xx c20x : ℝ)
    (fFn c10xFn dc11_z dc11_zz : ℝ → ℝ)
    (hf : HasDerivAt fFn fx x₀)
    (hc10x : HasDerivAt c10xFn c10xx x₀)
    (hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) (fFn x₀), HasDerivAt dc11_z (dc11_zz z) z)
    (hint_zz : IntervalIntegrable dc11_zz MeasureTheory.volume 0 (fFn x₀))
    (hpde : ∀ z ∈ Set.uIcc (0 : ℝ) (fFn x₀),
      c10t +
        lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 (fFn x₀) g fx gx fxxx gxxx
          (c10xFn x₀) c20x 0 z * c10xFn x₀ =
        (1 / Pb1) * (c10xx + dc11_zz z))
    (hbc0 : dc11_z 0 = 0)
    (hbcf : dc11_z (fFn x₀) = c10xFn x₀ * fx) :
    let f := fFn x₀
    let c10x := c10xFn x₀
    let Q1 := capillarityFlux1 mu Ca1 Ca2 f g fxxx gxxx
    (f * c10t + (f ^ 2 * c10x / 2) * (Ma1 * c10x + mu * Ma2 * c20x) =
        (1 / Pb1) * (f * c10xx + c10x * fx) + Q1 * c10x) ∧
      (f * c10t + (f ^ 2 * c10x / 2) * (Ma1 * c10x + mu * Ma2 * c20x) =
        (1 / Pb1) * deriv (fun x ↦ fFn x * c10xFn x) x₀ + Q1 * c10x) := by
  have hu_cont : Continuous
      (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 (fFn x₀) g fx gx fxxx gxxx (c10xFn x₀) c20x 0) :=
    continuous_lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 (fFn x₀) g fx gx fxxx gxxx (c10xFn x₀) c20x 0
  have hflux := integral_lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 (fFn x₀) g fx gx fxxx gxxx
    (c10xFn x₀) c20x 0
  have hevol := bulkConcentration1_evolution (fFn x₀) fx Pb1 _ c10t (c10xFn x₀) c10xx _
    dc11_z dc11_zz hu_cont hflux hderiv hint_zz hpde hbc0 hbcf
  have hdecomp := volumetricFlux1_eq_sub_capillarityFlux1 mu Ca1 Ca2 Ma1 Ma2 (fFn x₀) g fx gx
    fxxx gxxx (c10xFn x₀) c20x 0
  have hprod : deriv (fun x ↦ fFn x * c10xFn x) x₀ = fFn x₀ * c10xx + c10xFn x₀ * fx := by
    rw [(hf.fun_mul hc10x).deriv]
    ring
  rw [hdecomp] at hevol
  have hline1 : fFn x₀ * c10t +
      ((fFn x₀) ^ 2 * c10xFn x₀ / 2) * (Ma1 * c10xFn x₀ + mu * Ma2 * c20x) =
      (1 / Pb1) * (fFn x₀ * c10xx + c10xFn x₀ * fx) +
        capillarityFlux1 mu Ca1 Ca2 (fFn x₀) g fxxx gxxx * c10xFn x₀ := by
    linarith [show (fFn x₀ ^ 2 * (Ma1 * c10xFn x₀ + mu * Ma2 * (c20x + 0 * (fx + gx))) / 2 -
        capillarityFlux1 mu Ca1 Ca2 (fFn x₀) g fxxx gxxx) * c10xFn x₀ =
        ((fFn x₀) ^ 2 * c10xFn x₀ / 2) * (Ma1 * c10xFn x₀ + mu * Ma2 * c20x) -
          capillarityFlux1 mu Ca1 Ca2 (fFn x₀) g fxxx gxxx * c10xFn x₀ by ring]
  exact ⟨hline1, by rwa [hprod]⟩

/-- Upper-layer bulk concentration evolution equation
$g \partial_t c_2^0 + Q_{2,\mathrm{tot}} \partial_x c_2^0 =
\mathrm{P}_{b_2}^{-1}(g \partial_x^2 c_2^0 + \partial_x g \partial_x c_2^0)$
(`eq: 2.35main`, `main.tex:754–757, 793–796`), derived by depth-integrating `eq: 2.3e_new` over
$z \in [f, f + g]$ with interface BC `eq: 2.4k1` ($\partial_z c_2^1|_{z=f} = \partial_x c_2^0
\partial_x f$) and free-surface BC `eq: 2.4k2`
($\partial_z c_2^1|_{z=f+g} = \partial_x(f + g)\partial_x c_2^0$). -/
theorem bulkConcentration2_evolution
    (f g fx gx Pb2 Q2_tot c20t c20x c20xx : ℝ) (u2 dc21_z dc21_zz : ℝ → ℝ)
    (hu_cont : Continuous u2) (hflux : (∫ z in f..(f + g), u2 z) = Q2_tot)
    (hderiv : ∀ z ∈ Set.uIcc f (f + g), HasDerivAt dc21_z (dc21_zz z) z)
    (hint_zz : IntervalIntegrable dc21_zz MeasureTheory.volume f (f + g))
    (hpde : ∀ z ∈ Set.uIcc f (f + g), c20t + u2 z * c20x = (1 / Pb2) * (c20xx + dc21_zz z))
    (hbcf : dc21_z f = c20x * fx)
    (hbcfg : dc21_z (f + g) = (fx + gx) * c20x) :
    g * c20t + Q2_tot * c20x = (1 / Pb2) * (g * c20xx + gx * c20x) := by
  have h := depth_integral_transport hu_cont hflux hderiv hint_zz hpde hbcf hbcfg
  linarith [show (f + g - f) * c20t + Q2_tot * c20x -
      (1 / Pb2) * ((f + g - f) * c20xx + ((fx + gx) * c20x - c20x * fx)) =
      g * c20t + Q2_tot * c20x - (1 / Pb2) * (g * c20xx + gx * c20x) by ring]

/-- Full upper-layer bulk concentration evolution equation matching `eq: 2.35main`
(`main.tex:795`) verbatim, obtained by substituting the leading-order lubrication profile
`lubricationVel2 ... (c2z := 0)` and the product rule for $\partial_x(g \partial_x c_2^0)$. -/
theorem bulkConcentration2_evolution_full
    (mu Ca1 Ca2 Ma1 Ma2 Pb2 x₀ f fx gx fxxx gxxx c10x c20t c20xx : ℝ)
    (gFn c20xFn dc21_z dc21_zz : ℝ → ℝ)
    (hg : HasDerivAt gFn gx x₀)
    (hc20x : HasDerivAt c20xFn c20xx x₀)
    (hderiv : ∀ z ∈ Set.uIcc f (f + gFn x₀), HasDerivAt dc21_z (dc21_zz z) z)
    (hint_zz : IntervalIntegrable dc21_zz MeasureTheory.volume f (f + gFn x₀))
    (hpde : ∀ z ∈ Set.uIcc f (f + gFn x₀),
      c20t +
        lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f (gFn x₀) fx gx fxxx gxxx
          c10x (c20xFn x₀) 0 z * c20xFn x₀ =
        (1 / Pb2) * (c20xx + dc21_zz z))
    (hbcf : dc21_z f = c20xFn x₀ * fx)
    (hbcfg : dc21_z (f + gFn x₀) = (fx + gx) * c20xFn x₀) :
    let g := gFn x₀
    let c20x := c20xFn x₀
    let Q2 := capillarityFlux2 mu Ca1 Ca2 f g fxxx gxxx
    (g * c20t + (Ma1 * c10x * f * g + Ma2 * c20x * (g * (mu * f + g / 2))) * c20x =
        (1 / Pb2) * (g * c20xx + gx * c20x) + Q2 * c20x) ∧
      (g * c20t + (Ma1 * c10x * f * g + Ma2 * c20x * (g * (mu * f + g / 2))) * c20x =
        (1 / Pb2) * deriv (fun x ↦ gFn x * c20xFn x) x₀ + Q2 * c20x) := by
  have hu_cont : Continuous
      (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f (gFn x₀) fx gx fxxx gxxx c10x (c20xFn x₀) 0) :=
    continuous_lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f (gFn x₀) fx gx fxxx gxxx c10x (c20xFn x₀) 0
  have hflux := integral_lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f (gFn x₀) fx gx fxxx gxxx
    c10x (c20xFn x₀) 0
  have hevol := bulkConcentration2_evolution f (gFn x₀) fx gx Pb2 _ c20t (c20xFn x₀) c20xx _
    dc21_z dc21_zz hu_cont hflux hderiv hint_zz hpde hbcf hbcfg
  have hdecomp := volumetricFlux2_eq_sub_capillarityFlux2 mu Ca1 Ca2 Ma1 Ma2 f (gFn x₀) fx gx
    fxxx gxxx c10x (c20xFn x₀) 0
  have hprod : deriv (fun x ↦ gFn x * c20xFn x) x₀ = gFn x₀ * c20xx + gx * c20xFn x₀ := by
    rw [(hg.fun_mul hc20x).deriv]
    ring
  rw [hdecomp] at hevol
  have hline1 : gFn x₀ * c20t +
      (Ma1 * c10x * f * gFn x₀ + Ma2 * c20xFn x₀ * (gFn x₀ * (mu * f + gFn x₀ / 2))) *
        c20xFn x₀ =
      (1 / Pb2) * (gFn x₀ * c20xx + gx * c20xFn x₀) +
        capillarityFlux2 mu Ca1 Ca2 f (gFn x₀) fxxx gxxx * c20xFn x₀ := by
    linarith [show (f * gFn x₀ * Ma1 * c10x +
        Ma2 * (c20xFn x₀ + 0 * (fx + gx)) * (gFn x₀ * (mu * f + gFn x₀ / 2)) -
        capillarityFlux2 mu Ca1 Ca2 f (gFn x₀) fxxx gxxx) * c20xFn x₀ =
        (Ma1 * c10x * f * gFn x₀ + Ma2 * c20xFn x₀ * (gFn x₀ * (mu * f + gFn x₀ / 2))) *
          c20xFn x₀ -
          capillarityFlux2 mu Ca1 Ca2 f (gFn x₀) fxxx gxxx * c20xFn x₀ by ring]
  exact ⟨hline1, by rwa [hprod]⟩

/-- Joint non-vacuity witness for `bulkConcentration1_evolution` and `bulkConcentration2_evolution`
with non-degenerate parameters $f = 2 \ne 1$, $g = 3 \ne 1$, $f_x = 1 \ne 2 = g_x$,
$\mathrm{P}_{b_1} = \mathrm{P}_{b_2} = 2$, $c_{1,x}^0 = 2 \ne 0$, $c_{2,x}^0 = 3 \ne 0$, and smooth
velocity profiles $u_1(z) = z$, $u_2(z) = 2z$. -/
theorem bulkConcentration_evolution_nonvacuous_witness :
    ∃ (f g fx gx Pb1 Pb2 Q1_tot Q2_tot c10t c10x c10xx c20t c20x c20xx : ℝ),
      f ≠ 1 ∧ g ≠ 1 ∧ fx ≠ gx ∧ c10x ≠ 0 ∧ c20x ≠ 0 ∧
      f * c10t + Q1_tot * c10x = (1 / Pb1) * (f * c10xx + c10x * fx) ∧
      g * c20t + Q2_tot * c20x = (1 / Pb2) * (g * c20xx + gx * c20x) := by
  let u1 : ℝ → ℝ := fun z ↦ z
  let dc11_z : ℝ → ℝ := fun z ↦ -3 * z + 2 * z ^ 2
  let dc11_zz : ℝ → ℝ := fun z ↦ -3 + 4 * z
  let u2 : ℝ → ℝ := fun z ↦ 2 * z
  let dc21_z : ℝ → ℝ := fun z ↦ 6 * z ^ 2 - 40 * z + 59
  let dc21_zz : ℝ → ℝ := fun z ↦ 12 * z - 40
  have hQ1 : (∫ z in (0 : ℝ)..2, u1 z) = 2 := by
    have hd : ∀ z ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (u1 z) z := by
      intro z _
      exact (((hasDerivAt_id z).pow 2).div_const 2).congr_deriv (by simp [u1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    norm_num
  have hdc11 : ∀ z ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt dc11_z (dc11_zz z) z := by
    intro z _
    have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
    have h := (hz.const_mul (-3 : ℝ)).fun_add ((hz.pow 2).const_mul (2 : ℝ))
    exact h.congr_deriv (by simp only [dc11_zz]; ring)
  have h1 := bulkConcentration1_evolution 2 1 2 2 (-1) 2 1 u1 dc11_z dc11_zz
    continuous_id hQ1 hdc11
    ((by dsimp [dc11_zz]; fun_prop : Continuous dc11_zz).intervalIntegrable _ _)
    (fun z _ ↦ by simp only [u1, dc11_zz]; ring)
    (by norm_num [dc11_z]) (by norm_num [dc11_z])
  have hQ2 : (∫ z in (2 : ℝ)..(2 + 3), u2 z) = 21 := by
    have hd : ∀ z ∈ Set.uIcc (2 : ℝ) (2 + 3), HasDerivAt (fun t : ℝ ↦ t ^ 2) (u2 z) z := by
      intro z _
      exact ((hasDerivAt_id z).pow 2).congr_deriv (by simp [u2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by dsimp [u2]; fun_prop : Continuous u2).intervalIntegrable _ _)]
    norm_num
  have hdc21 : ∀ z ∈ Set.uIcc (2 : ℝ) (2 + 3), HasDerivAt dc21_z (dc21_zz z) z := by
    intro z _
    have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
    have h := (((hz.pow 2).const_mul (6 : ℝ)).fun_sub (hz.const_mul (40 : ℝ))).fun_add
      (hasDerivAt_const z (59 : ℝ))
    exact h.congr_deriv (by simp only [dc21_zz]; ring)
  have h2 := bulkConcentration2_evolution 2 3 1 2 2 21 (-19) 3 2 u2 dc21_z dc21_zz
    (by dsimp [u2]; fun_prop) hQ2 hdc21
    ((by dsimp [dc21_zz]; fun_prop : Continuous dc21_zz).intervalIntegrable _ _)
    (fun z _ ↦ by simp only [u2, dc21_zz]; ring)
    (by norm_num [dc21_z]) (by norm_num [dc21_z])
  exact ⟨2, 3, 1, 2, 2, 2, 2, 21, -1, 2, 1, -19, 3, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h1, h2⟩

/-- Single-layer reduction (Remark 2.3, `main.tex:839–842`): setting $f = 0$ ($f_{xxx} = 0$) drives
the lower-layer capillarity flux $Q_1$ to $0$. -/
theorem capillarityFlux1_singleLayer_limit (mu Ca1 Ca2 g gxxx : ℝ) :
    capillarityFlux1 mu Ca1 Ca2 0 g 0 gxxx = 0 := by
  rw [capillarityFlux1_def]
  ring

/-- Single-layer reduction (Remark 2.3, `main.tex:839–842`): setting $f = 0$ ($f_{xxx} = 0$) reduces
the upper-layer capillarity flux $Q_2$ to $-\frac{1}{\mathrm{Ca}_2} g_{xxx} \frac{g^3}{3}$
(independent of $\mu$ and $\mathrm{Ca}_1$). -/
theorem capillarityFlux2_singleLayer_limit (mu Ca1 Ca2 g gxxx : ℝ) :
    capillarityFlux2 mu Ca1 Ca2 0 g 0 gxxx = -((1 / Ca2) * gxxx * (g ^ 3 / 3)) := by
  rw [capillarityFlux2_def]
  ring

/-- Single-layer reduction (Remark 2.3, `main.tex:839–842`): setting $f = 0$ and $c_1 = 0$ drives
the lower-layer volumetric flux to $0$. -/
theorem volumetricFlux1_singleLayer_limit (mu Ca1 Ca2 Ma1 Ma2 g gx gxxx c2x : ℝ) :
    volumetricFlux1 mu Ca1 Ca2 Ma1 Ma2 0 g 0 gx 0 gxxx 0 c2x 0 = 0 := by
  rw [volumetricFlux1_def]
  ring

/-- Single-layer reduction (Remark 2.3, `main.tex:839–842`): setting $f = 0$ and $c_1 = 0$ reduces
the upper-layer volumetric flux to the single-layer film flux
$\frac{1}{\mathrm{Ca}_2} g_{xxx} \frac{g^3}{3} + \mathrm{Ma}_2 c_{2,x} \frac{g^2}{2}$
of Conn et al. (independent of $\mu$, $\mathrm{Ca}_1$, and $\mathrm{Ma}_1$). -/
theorem volumetricFlux2_singleLayer_limit (mu Ca1 Ca2 Ma1 Ma2 g gx gxxx c2x : ℝ) :
    volumetricFlux2 mu Ca1 Ca2 Ma1 Ma2 0 g 0 gx 0 gxxx 0 c2x 0 =
      (1 / Ca2) * gxxx * (g ^ 3 / 3) + Ma2 * c2x * (g ^ 2 / 2) := by
  rw [volumetricFlux2_def]
  ring

/-- Large-scale hyperbolic limit (`eq:maind`, `eq: 2.9`, Section 3.1, `main.tex:852–906`): setting
$\mu = 0$, $\mathrm{Ma}_1 = \mathrm{Ma}_2 = 1$, and $\partial_z c_2^0 = 0$ and sending
$(\mathrm{Ca}_1, \mathrm{Ca}_2) \to (\infty, \infty)$ drives `volumetricFlux1` to
$\frac{1}{2} f^2 \partial_x c_1$. -/
theorem volumetricFlux1_hyperbolic_limit (f g fx gx fxxx gxxx c1x c2x : ℝ) :
    Filter.Tendsto
      (fun Ca : ℝ × ℝ ↦ volumetricFlux1 0 Ca.1 Ca.2 1 1 f g fx gx fxxx gxxx c1x c2x 0)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds ((1 / 2 : ℝ) * f ^ 2 * c1x)) := by
  have heq :
      (fun Ca : ℝ × ℝ ↦ volumetricFlux1 0 Ca.1 Ca.2 1 1 f g fx gx fxxx gxxx c1x c2x 0) =
        fun Ca : ℝ × ℝ ↦ Ca.1⁻¹ * (fxxx * (f ^ 3 / 3)) + (1 / 2 : ℝ) * f ^ 2 * c1x := by
    ext Ca
    rw [volumetricFlux1_def]
    ring
  have hlim : Filter.Tendsto
      (fun Ca : ℝ × ℝ ↦ Ca.1⁻¹ * (fxxx * (f ^ 3 / 3)) + (1 / 2 : ℝ) * f ^ 2 * c1x)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (0 * (fxxx * (f ^ 3 / 3)) + (1 / 2 : ℝ) * f ^ 2 * c1x)) :=
    ((tendsto_inv_atTop_zero.comp Filter.tendsto_fst).mul_const _).add_const _
  rw [zero_mul, zero_add] at hlim
  exact heq ▸ hlim

/-- Large-scale hyperbolic limit (`eq:maind`, `eq: 2.9`, Section 3.1, `main.tex:852–906`): under
the same regime, sending $(\mathrm{Ca}_1, \mathrm{Ca}_2) \to (\infty, \infty)$ drives
`volumetricFlux2` to $\frac{1}{2} g^2 \partial_x c_2 + f g \partial_x c_1$. -/
theorem volumetricFlux2_hyperbolic_limit (f g fx gx fxxx gxxx c1x c2x : ℝ) :
    Filter.Tendsto
      (fun Ca : ℝ × ℝ ↦ volumetricFlux2 0 Ca.1 Ca.2 1 1 f g fx gx fxxx gxxx c1x c2x 0)
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds ((1 / 2 : ℝ) * g ^ 2 * c2x + f * g * c1x)) := by
  let A : ℝ := (fxxx + gxxx) *
    (f * g * (f / 2 + g) * (0 - 1) + (f + g) ^ 3 / 3 - f ^ 2 / 2 * (2 * f / 3 + g))
  let B : ℝ := fxxx * (f ^ 2 * g / 2)
  have heq :
      (fun Ca : ℝ × ℝ ↦ volumetricFlux2 0 Ca.1 Ca.2 1 1 f g fx gx fxxx gxxx c1x c2x 0) =
        fun Ca : ℝ × ℝ ↦
          Ca.2⁻¹ * A + Ca.1⁻¹ * B + ((1 / 2 : ℝ) * g ^ 2 * c2x + f * g * c1x) := by
    ext Ca
    rw [volumetricFlux2_def]
    simp only [A, B]
    ring
  have hlim : Filter.Tendsto
      (fun Ca : ℝ × ℝ ↦ Ca.2⁻¹ * A + Ca.1⁻¹ * B + ((1 / 2 : ℝ) * g ^ 2 * c2x + f * g * c1x))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (0 * A + 0 * B + ((1 / 2 : ℝ) * g ^ 2 * c2x + f * g * c1x))) :=
    (((tendsto_inv_atTop_zero.comp Filter.tendsto_snd).mul_const A).add
      ((tendsto_inv_atTop_zero.comp Filter.tendsto_fst).mul_const B)).add_const _
  rw [zero_mul, zero_mul, zero_add, zero_add] at hlim
  exact heq ▸ hlim

end Papers.arxiv_2502_17205
