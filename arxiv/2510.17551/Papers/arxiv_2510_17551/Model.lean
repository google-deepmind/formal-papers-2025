module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import PaperLib.Analysis.ODE.Compartmental

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Decompression Model, Feasibility, and Well-Posedness

Section 3 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `DecompressionModel`: environment, breathing gases, `ppO_2`/`END` feasibility, compartments,
  affine ceilings, oversaturation penalties, terminal risk, and kinematic parameters.
* `tissueCoord`, `DecompressionModel.tissuePath`: Carathéodory compartment ODE solution and
  uniqueness/monotonicity API.
* `DecompressionModel.surfaceTailPsi`: fixed post-surface observation tail functional.
* `DepthTrajectory`, `PureProfile`, `RelaxedProfile`, `BidirectionalProfile`, `IsScalarOptimal`,
  `IsCappedOptimal`, `IsRelaxedScalarOptimal`, `IsRelaxedCappedOptimal`: admissible profiles and
  scalarized/capped problems.
* `exists_measurable_gas_argmin`, `exists_measurable_gas_selection`: measurable gas selection.

## Source correspondence

* `main.tex`: Section 3 (`ass:env`, `ass:feas`, `ass:comp`,
  `ass:phi`, `ass:terminal`, `ass:kin`, `prop:surface-tail`, `prob:def`,
  `lem:measurable-selection`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Model Assumptions and Primitives -/

/-- Environment, gases, feasibility windows, compartments, ceilings, penalties, terminal risk,
and kinematic parameters of the decompression model. -/
structure DecompressionModel (G : Type*) where
  /-- Surface ambient pressure `P_surf > 0` (bar). -/
  pSurf : ℝ
  hpSurf : 0 < pSurf
  /-- Hydrostatic pressure gradient `γ > 0` (bar/m). -/
  gamma : ℝ
  hgamma : 0 < gamma
  /-- Alveolar water vapour pressure offset `w ∈ (0, P_surf)` (bar). -/
  w : ℝ
  hw_pos : 0 < w
  hw_lt : w < pSurf
  /-- Maximum admissible depth `Z_max ≥ 0` (m). -/
  zMax : ℝ
  hzMax : 0 ≤ zMax
  /-- Oxygen fraction `F_{O_2}(g)` of breathing gas `g`. -/
  fO2 : G → ℝ
  /-- Nitrogen fraction `F_{N_2}(g)` of breathing gas `g`. -/
  fN2 : G → ℝ
  /-- Helium fraction `F_{He}(g)` of breathing gas `g`. -/
  fHe : G → ℝ
  hfO2_nonneg : ∀ g, 0 ≤ fO2 g
  hfN2_nonneg : ∀ g, 0 ≤ fN2 g
  hfHe_nonneg : ∀ g, 0 ≤ fHe g
  hfrac_sum : ∀ g, fO2 g + fN2 g + fHe g = 1
  /-- Minimum admissible alveolar oxygen partial pressure `p_min > 0` (bar). -/
  pMin : ℝ
  /-- Maximum admissible alveolar oxygen partial pressure `p_max ≥ p_min` (bar). -/
  pMax : ℝ
  hpMin : 0 < pMin
  hpMin_le : pMin ≤ pMax
  /-- Narcotic weight `η ∈ [0, 1]` assigned to oxygen in `END`. -/
  eta : ℝ
  heta : eta ∈ Set.Icc 0 1
  /-- Maximum admissible equivalent narcotic depth `END_max ∈ [0, Z_max]` (m). -/
  endMax : ℝ
  hendMax : endMax ∈ Set.Icc 0 zMax
  hfeasible_nonempty : ∀ z ∈ Set.Icc 0 zMax, ∃ g : G,
    pMin ≤ fO2 g * (pSurf + gamma * z - w) ∧ fO2 g * (pSurf + gamma * z - w) ≤ pMax ∧
    ((fN2 g + eta * fO2 g) / (79 / 100 : ℝ) * (pSurf + gamma * z - w) + w - pSurf) / gamma ≤
      endMax
  /-- Number of tissue compartments `n`. -/
  n : ℕ
  /-- Compartment half-times `τ_i > 0` (min). -/
  tau : Fin n → ℝ
  htau_pos : ∀ i, 0 < tau i
  /-- Compartment ceiling intercepts `a_i > 0` (bar). -/
  a : Fin n → ℝ
  /-- Compartment ceiling slopes `b_i ∈ (0, 1]`. -/
  b : Fin n → ℝ
  ha_pos : ∀ i, 0 < a i
  hb_pos : ∀ i, 0 < b i
  hb_le : ∀ i, b i ≤ 1
  /-- Initial tissue inert gas tension vector `P(0) ∈ ℝ_+^n` (bar). -/
  pInit : EuclideanSpace ℝ (Fin n)
  hpInit_nonneg : ∀ i, 0 ≤ pInit i
  /-- Initial ascent depth `z_start ∈ [0, Z_max]` (m). -/
  zStart : ℝ
  hzStart : zStart ∈ Set.Icc 0 zMax
  /-- Terminal transit threshold depth `z_exit ∈ (0, Z_max]` (m). -/
  zExit : ℝ
  hzExit_pos : 0 < zExit
  hzExit_le : zExit ≤ zMax
  /-- Maximum vertical ascent rate magnitude `ż_max > 0` (m/min). -/
  zDotMax : ℝ
  hzDotMax : 0 < zDotMax
  /-- Instantaneous convex oversaturation penalty rate `φ_i : ℝ_+ → ℝ_+` for compartment `i`. -/
  phi : Fin n → ℝ → ℝ
  hphi_nonneg : ∀ i s, 0 ≤ s → 0 ≤ phi i s
  hphi_convex : ∀ i, ConvexOn ℝ (Set.Ici 0) (phi i)
  hphi_mono : ∀ i, MonotoneOn (phi i) (Set.Ici 0)
  hphi_lip : ∀ i, LocallyLipschitzOn (Set.Ici 0) (phi i)
  hphi_zero : ∀ i, phi i 0 = 0
  /-- Terminal or post-surface risk functional `Ψ : ℝ_+^n → ℝ_+`. -/
  psi : EuclideanSpace ℝ (Fin n) → ℝ
  hpsi_nonneg : ∀ P ∈ ODE.nonnegOrthant (Fin n), 0 ≤ psi P
  hpsi_cont : ContinuousOn psi (ODE.nonnegOrthant (Fin n))
  hpsi_lip : LocallyLipschitzOn (ODE.nonnegOrthant (Fin n)) psi
  hpsi_mono : ∀ P Q, P ∈ ODE.nonnegOrthant (Fin n) → (∀ i, P i ≤ Q i) → psi P ≤ psi Q

namespace DecompressionModel
variable {G : Type*} (m : DecompressionModel G)

/-- Ambient hydrostatic pressure `P_a(z) = P_surf + γ * z`. -/
@[expose] def ambientPressure (z : ℝ) : ℝ := m.pSurf + m.gamma * z
/-- Total inert gas fraction `F_I(g) = F_{N_2}(g) + F_{He}(g)`. -/
@[expose] def inertFrac (g : G) : ℝ := m.fN2 g + m.fHe g
/-- Inspired inert gas partial pressure `P_∞(g, z) = F_I(g) * (P_a(z) - w)`. -/
@[expose] def inspiredInert (g : G) (z : ℝ) : ℝ := m.inertFrac g * (m.ambientPressure z - m.w)
/-- Alveolar oxygen partial pressure `ppO_2(g, z) = F_{O_2}(g) * (P_a(z) - w)`. -/
@[expose] def ppO2 (g : G) (z : ℝ) : ℝ := m.fO2 g * (m.ambientPressure z - m.w)
/-- Narcotic fraction `F_nar(g) = F_{N_2}(g) + η * F_{O_2}(g)`. -/
@[expose] def narFrac (g : G) : ℝ := m.fN2 g + m.eta * m.fO2 g
/-- Equivalent narcotic depth `END(g, z)`. -/
@[expose] noncomputable def endDepth (g : G) (z : ℝ) : ℝ :=
  (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma
/-- Feasibility of gas `g` at depth `z` under the `ppO_2` and `END` constraints. -/
@[expose] def IsFeasibleGas (z : ℝ) (g : G) : Prop :=
  m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax
/-- Compartment rate constant `k_i = log 2 / τ_i`. -/
@[expose] noncomputable def rateConst (i : Fin m.n) : ℝ := Real.log 2 / m.tau i
/-- Affine tissue ceiling `M_i(z) = a_i + b_i * P_a(z)`. -/
@[expose] def ceiling (i : Fin m.n) (z : ℝ) : ℝ := m.a i + m.b i * m.ambientPressure z
/-- Normalized oversaturation `S_i(z, p) = max 0 ((p - M_i(z)) / M_i(z))`. -/
@[expose] noncomputable def normOversat (i : Fin m.n) (z p : ℝ) : ℝ :=
  max 0 ((p - m.ceiling i z) / m.ceiling i z)
/-- Total instantaneous oversaturation penalty `∑ i, φ_i(S_i(z, P_i))`. -/
@[expose] noncomputable def runningPenalty (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  ∑ i : Fin m.n, m.phi i (m.normOversat i z (P i))

theorem nonempty_of_model (m : DecompressionModel G) : Nonempty G :=
  let ⟨g, _⟩ := m.hfeasible_nonempty 0 ⟨le_rfl, m.hzMax⟩; ⟨g⟩
theorem exists_feasibleGas {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) : ∃ g : G, m.IsFeasibleGas z g :=
  m.hfeasible_nonempty z hz
theorem ambientPressure_pos {z : ℝ} (hz : 0 ≤ z) : 0 < m.ambientPressure z := by
  rw [ambientPressure]; nlinarith [m.hpSurf, m.hgamma]
theorem ambientPressure_sub_w_pos {z : ℝ} (hz : 0 ≤ z) : 0 < m.ambientPressure z - m.w := by
  rw [ambientPressure]; nlinarith [m.hw_lt, m.hgamma]
theorem ambientPressure_mono {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    m.ambientPressure z₁ ≤ m.ambientPressure z₂ :=
  add_le_add_right (mul_le_mul_of_nonneg_left hz m.hgamma.le) _
theorem inertFrac_nonneg (g) : 0 ≤ m.inertFrac g := add_nonneg (m.hfN2_nonneg g) (m.hfHe_nonneg g)
theorem inertFrac_eq_one_sub (g : G) : m.inertFrac g = 1 - m.fO2 g := by
  rw [inertFrac]; linarith [m.hfrac_sum g]
theorem inertFrac_le_one (g : G) : m.inertFrac g ≤ 1 := by
  rw [m.inertFrac_eq_one_sub]; linarith [m.hfO2_nonneg g]
theorem inspiredInert_nonneg (g : G) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ m.inspiredInert g z :=
  mul_nonneg (m.inertFrac_nonneg g) (m.ambientPressure_sub_w_pos hz).le
theorem inspiredInert_le {g : G} {z : ℝ} (hz : 0 ≤ z) (hzM : z ≤ m.zMax) :
    m.inspiredInert g z ≤ m.ambientPressure m.zMax - m.w := by
  simpa only [inspiredInert, one_mul] using mul_le_mul (m.inertFrac_le_one g) (sub_le_sub_right
    (m.ambientPressure_mono hzM) m.w) (m.ambientPressure_sub_w_pos hz).le zero_le_one
theorem rateConst_pos (i) : 0 < m.rateConst i := div_pos (Real.log_pos one_lt_two) (m.htau_pos i)
theorem a_le_ceiling (i : Fin m.n) {z : ℝ} (hz : 0 ≤ z) : m.a i ≤ m.ceiling i z := by
  rw [ceiling]; linarith [mul_nonneg (m.hb_pos i).le (m.ambientPressure_pos hz).le]
theorem ceiling_pos (i : Fin m.n) {z : ℝ} (hz : 0 ≤ z) : 0 < m.ceiling i z :=
  lt_of_lt_of_le (m.ha_pos i) (m.a_le_ceiling i hz)
theorem ceiling_mono (i : Fin m.n) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    m.ceiling i z₁ ≤ m.ceiling i z₂ :=
  add_le_add_right (mul_le_mul_of_nonneg_left (m.ambientPressure_mono hz) (m.hb_pos i).le) _
theorem normOversat_nonneg (i : Fin m.n) (z p : ℝ) : 0 ≤ m.normOversat i z p := le_max_left _ _
theorem normOversat_mono_pressure (i : Fin m.n) {z p₁ p₂ : ℝ} (hz : 0 ≤ z) (hp : p₁ ≤ p₂) :
    m.normOversat i z p₁ ≤ m.normOversat i z p₂ :=
  max_le_max_left 0 (div_le_div_of_nonneg_right (sub_le_sub_right hp _) (m.ceiling_pos i hz).le)
theorem normOversat_antitone_depth (i : Fin m.n) {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (p : ℝ) : m.normOversat i z₂ p ≤ m.normOversat i z₁ p := by
  rw [normOversat, normOversat]
  have h1 := m.ceiling_pos i hz₁; have h2 := m.ceiling_pos i (hz₁.trans hz)
  rcases le_total p 0 with hp0 | hp0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)]; exact le_max_left _ _
  · refine max_le_max_left 0 ?_; rw [sub_div, sub_div, div_self h2.ne', div_self h1.ne']
    exact sub_le_sub_right (div_le_div_of_nonneg_left hp0 h1 (m.ceiling_mono i hz)) 1
theorem normOversat_convexOn (i : Fin m.n) (z : ℝ) :
    ConvexOn ℝ Set.univ (fun p => m.normOversat i z p) :=
  (convexOn_const 0 convex_univ).sup ⟨convex_univ, fun p₁ _ p₂ _ a b _ _ hab => by
    simp only [smul_eq_mul]
    rw [show a * p₁ + b * p₂ - m.ceiling i z = a * (p₁ - m.ceiling i z) +
      b * (p₂ - m.ceiling i z) from by linear_combination m.ceiling i z * hab]; ring_nf; rfl⟩
theorem runningPenalty_nonneg (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) : 0 ≤ m.runningPenalty z P :=
  Finset.sum_nonneg fun i _ => m.hphi_nonneg i _ (m.normOversat_nonneg i z (P i))
theorem runningPenalty_mono_pressure {z : ℝ} (hz : 0 ≤ z) {P Q : EuclideanSpace ℝ (Fin m.n)}
    (hPQ : ∀ i, P i ≤ Q i) : m.runningPenalty z P ≤ m.runningPenalty z Q :=
  Finset.sum_le_sum fun i _ => m.hphi_mono i (m.normOversat_nonneg i z (P i))
    (m.normOversat_nonneg i z (Q i)) (m.normOversat_mono_pressure i hz (hPQ i))
theorem runningPenalty_antitone_depth {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (P : EuclideanSpace ℝ (Fin m.n)) : m.runningPenalty z₂ P ≤ m.runningPenalty z₁ P :=
  Finset.sum_le_sum fun i _ => m.hphi_mono i (m.normOversat_nonneg i z₂ (P i))
    (m.normOversat_nonneg i z₁ (P i)) (m.normOversat_antitone_depth i hz₁ hz (P i))
theorem runningPenalty_continuousOn : ContinuousOn
    (fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) => m.runningPenalty zp.1 zp.2)
    (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
  continuousOn_finsetSum Finset.univ fun i _ =>
    let hc : ContinuousOn (fun zp : ℝ × EuclideanSpace ℝ (Fin m.n) => m.ceiling i zp.1)
        (Set.Ici 0 ×ˢ Set.univ) := continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul continuous_fst.continuousOn)))
    ((m.hphi_lip i).continuousOn).comp (continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (((((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn.sub hc).div
        hc fun _ h => (m.ceiling_pos i h.1).ne')))) fun _ _ => m.normOversat_nonneg i _ _
end DecompressionModel

/-! ## Tissue Carathéodory ODE and Variation of Constants -/

/-- Variation-of-constants solution `P(t)` for rate `k`, initial tension `p0`, and input `q`. -/
@[expose] noncomputable def tissueCoord (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s
@[simp] theorem tissueCoord_zero (k p0 : ℝ) (q : ℝ → ℝ) : tissueCoord k p0 q 0 = p0 := by
  simp [tissueCoord]
theorem tissueCoord_eq_exp_mul (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * (p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (k * s) * q s) := by
  rw [tissueCoord, show (fun s => Real.exp (-k * (t - s)) * q s) = fun s => Real.exp (-k * t) *
    (Real.exp (k * s) * q s) from funext fun s => by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring, intervalIntegral.integral_const_mul]; ring
private lemma ac_exp_mul (c T : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (c * t)) 0 T :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    |>.absolutelyContinuousOnInterval
private lemma int_exp_mul {k a b : ℝ} {q : ℝ → ℝ} (hq : IntervalIntegrable q volume a b) :
    IntervalIntegrable (fun s => Real.exp (k * s) * q s) volume a b :=
  hq.continuousOn_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
private lemma tissueCoord_hasDerivAt_of_integral {k p0 t : ℝ} {q : ℝ → ℝ}
    (hI : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, Real.exp (k * s) * q s)
      (Real.exp (k * t) * q t) t) :
    HasDerivAt (tissueCoord k p0 q) (k * (q t - tissueCoord k p0 q t)) t := by
  convert ((((hasDerivAt_id' t).const_mul (-k)).exp).mul ((hI.const_mul k).const_add p0))
    |>.congr_of_eventuallyEq (Eventually.of_forall (tissueCoord_eq_exp_mul k p0 q)) using 1
  rw [tissueCoord_eq_exp_mul]; linear_combination -k * q t * (by rw [← Real.exp_add]; simp :
    Real.exp (-k * t) * Real.exp (k * t) = 1)
theorem absolutelyContinuousOnInterval_tissueCoord {k p0 T : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) :
    AbsolutelyContinuousOnInterval (tissueCoord k p0 q) 0 T :=
  ((ac_exp_mul (-k) T).mul ((LipschitzWith.const p0).lipschitzOnWith
    |>.absolutelyContinuousOnInterval.add (((int_exp_mul (k := k) hq)
      |>.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul k))).congr
    fun t _ => (tissueCoord_eq_exp_mul k p0 q t).symm
theorem continuousOn_tissueCoord {k p0 T : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) : ContinuousOn (tissueCoord k p0 q) (Set.uIcc 0 T) :=
  (absolutelyContinuousOnInterval_tissueCoord hq).continuousOn
theorem ae_hasDerivAt_tissueCoord {k p0 T : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) : ∀ᵐ t, t ∈ Set.uIcc 0 T →
    HasDerivAt (tissueCoord k p0 q) (k * (q t - tissueCoord k p0 q t)) t :=
  (int_exp_mul (k := k) hq).ae_hasDerivAt_integral.mono fun _ ht hm =>
    tissueCoord_hasDerivAt_of_integral (ht hm 0 left_mem_uIcc)
theorem ae_hasDerivAt_tissueCoord_restrict {k p0 T : ℝ} (hT : 0 ≤ T) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
    HasDerivAt (tissueCoord k p0 q) (k * (q t - tissueCoord k p0 q t)) t :=
  (ae_restrict_iff' measurableSet_Icc).mpr <| (ae_hasDerivAt_tissueCoord hq).mono fun _ ht hm =>
    ht (Set.uIcc_of_le hT ▸ hm)
theorem hasDerivAt_tissueCoord_of_continuousAt {k p0 t : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 t) (hm : StronglyMeasurableAtFilter q (𝓝 t))
    (hc : ContinuousAt q t) :
    HasDerivAt (tissueCoord k p0 q) (k * (q t - tissueCoord k p0 q t)) t :=
  let ⟨s, hs, hqs⟩ := hm
  let he := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  tissueCoord_hasDerivAt_of_integral (intervalIntegral.integral_hasDerivAt_right (int_exp_mul hq)
    ⟨s, hs, he.aestronglyMeasurable.mul hqs⟩ (he.continuousAt.mul hc))
theorem tissueCoord_eq_integral_ode {k p0 T : ℝ} {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) :
    tissueCoord k p0 q t = p0 + ∫ s in (0 : ℝ)..t, k * (q s - tissueCoord k p0 q s) := by
  have hftc := ((absolutelyContinuousOnInterval_tissueCoord (k := k) (p0 := p0) hq).mono
    (Set.uIcc_subset_uIcc left_mem_uIcc ht)).integral_eq_sub_of_ae_hasDerivAt
    ((ae_hasDerivAt_tissueCoord hq).mono fun _ hs hm =>
      hs (Set.uIcc_subset_uIcc left_mem_uIcc ht (Set.uIoc_subset_uIcc hm)))
  linarith [tissueCoord_zero k p0 q]
theorem eqOn_tissueCoord_of_ae_hasDerivAt {k p0 T : ℝ} {q u : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) (hu_ac : AbsolutelyContinuousOnInterval u 0 T)
    (hu0 : u 0 = p0) (hu_d : ∀ᵐ t, t ∈ Set.uIcc 0 T → HasDerivAt u (k * (q t - u t)) t) :
    Set.EqOn u (tissueCoord k p0 q) (Set.uIcc 0 T) := by
  have hw : ∀ᵐ t, t ∈ Set.uIcc 0 T →
      HasDerivAt (fun t => Real.exp (k * t) * (u t - tissueCoord k p0 q t)) 0 t := by
    filter_upwards [hu_d, ae_hasDerivAt_tissueCoord (k := k) (p0 := p0) hq] with t h1 h2 hm
    convert (((hasDerivAt_id' t).const_mul k).exp).mul ((h1 hm).sub (h2 hm)) using 1
    simp only [Pi.sub_apply]; ring
  obtain ⟨C, hC⟩ := ((ac_exp_mul k T).mul
    (hu_ac.sub (absolutelyContinuousOnInterval_tissueCoord hq))).const_of_ae_hasDerivAt_zero hw
  intro t ht; have h0 : 0 = C := by simpa [hu0] using hC 0 left_mem_uIcc
  simpa [(Real.exp_pos (k * t)).ne', sub_eq_zero] using (hC t ht).trans h0.symm
theorem eqOn_tissueCoord_of_integral_eq {k p0 T : ℝ} {q u : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 T) (hu_int : IntervalIntegrable u volume 0 T)
    (hu_eq : ∀ t ∈ Set.uIcc 0 T, u t = p0 + ∫ s in (0 : ℝ)..t, k * (q s - u s)) :
    Set.EqOn u (tissueCoord k p0 q) (Set.uIcc 0 T) := by
  have hf := (hq.sub hu_int).const_mul k
  refine eqOn_tissueCoord_of_ae_hasDerivAt hq (((LipschitzWith.const p0).lipschitzOnWith
    |>.absolutelyContinuousOnInterval.add (hf.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc)).congr fun t ht => (hu_eq t ht).symm)
    (by simpa using hu_eq 0 left_mem_uIcc) ?_
  have hne (c : ℝ) : ∀ᵐ t : ℝ, t ≠ c := by simp [ae_iff, measure_singleton]
  filter_upwards [hf.ae_hasDerivAt_integral, hne (min 0 T), hne (max 0 T)] with t ht h1 h2 hm
  refine ((ht hm 0 left_mem_uIcc).const_add p0).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hm.1 h1.symm) (lt_of_le_of_ne hm.2 h2)]
    with s hs; exact hu_eq s hs
theorem tissueCoord_nonneg {k p0 t : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (hp0 : 0 ≤ p0)
    {q : ℝ → ℝ} (hq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s) : 0 ≤ tissueCoord k p0 q t :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le hp0) (mul_nonneg hk
    (intervalIntegral.integral_nonneg_of_ae_restrict ht
      (hq.mono fun _ hs => mul_nonneg (Real.exp_pos _).le hs)))
theorem tissueCoord_mono {k p0₁ p0₂ t : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    {q₁ q₂ : ℝ → ℝ} (hq₁ : IntervalIntegrable q₁ volume 0 t)
    (hq₂ : IntervalIntegrable q₂ volume 0 t) (hp : p0₁ ≤ p0₂)
    (hq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), q₁ s ≤ q₂ s) :
    tissueCoord k p0₁ q₁ t ≤ tissueCoord k p0₂ q₂ t :=
  have he := Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  add_le_add (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_ae_restrict ht (hq₁.continuousOn_mul he.continuousOn)
      (hq₂.continuousOn_mul he.continuousOn)
      (hq.mono fun _ hs => mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)) hk)
theorem tissueCoord_const (k p0 q0 t : ℝ) :
    tissueCoord k p0 (fun _ => q0) t = q0 + (p0 - q0) * Real.exp (-k * t) :=
  (eqOn_tissueCoord_of_ae_hasDerivAt intervalIntegrable_const ((LipschitzWith.const q0
    |>.lipschitzOnWith.absolutelyContinuousOnInterval).add ((ac_exp_mul (-k) t).const_mul
      (p0 - q0))) (by simp) (Eventually.of_forall fun s _ => by
    convert (((((hasDerivAt_id' s).const_mul (-k)).exp).const_mul (p0 - q0)).const_add q0)
      using 1; simp only [Pi.add_apply]; ring) right_mem_uIcc).symm

namespace DecompressionModel
variable {G : Type*} (m : DecompressionModel G)
/-- Vector-valued tissue trajectory `P(t) ∈ ℝ^n` driven by inspired inert pressure `q`. -/
@[expose] noncomputable def tissuePath (q : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i => tissueCoord (m.rateConst i) (m.pInit i) q t)
@[simp, grind =] theorem tissuePath_apply (q : ℝ → ℝ) (t : ℝ) (i : Fin m.n) :
    m.tissuePath q t i = tissueCoord (m.rateConst i) (m.pInit i) q t := rfl
@[simp] theorem tissuePath_zero (q : ℝ → ℝ) : m.tissuePath q 0 = m.pInit := by ext i; simp
theorem tissuePath_mem_nonnegOrthant {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s) :
    m.tissuePath q t ∈ ODE.nonnegOrthant (Fin m.n) := fun i =>
  tissueCoord_nonneg ht (m.rateConst_pos i).le (m.hpInit_nonneg i) hq
theorem tissuePath_continuousOn {q : ℝ → ℝ} {T : ℝ} (hq : IntervalIntegrable q volume 0 T) :
    ContinuousOn (m.tissuePath q) (Set.uIcc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp (continuous_pi
    fun _ => continuousOn_iff_continuous_domRestrict.mp (continuousOn_tissueCoord hq))
theorem tissuePath_absolutelyContinuousOnInterval {q : ℝ → ℝ} {T : ℝ}
    (hq : IntervalIntegrable q volume 0 T) :
    AbsolutelyContinuousOnInterval (m.tissuePath q) 0 T := by
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_) (by
    simpa only [Finset.sum_const_zero, tissuePath_apply] using tendsto_finsetSum Finset.univ
      fun i _ => absolutelyContinuousOnInterval_tissueCoord (k := m.rateConst i)
        (p0 := m.pInit i) hq)
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ => ?_
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => dist_nonneg),
    EuclideanSpace.real_norm_sq_eq]
  simpa only [PiLp.sub_apply, Real.dist_eq, sq_abs, tissuePath_apply] using
    Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i => dist (m.tissuePath q (E.2 k).1 i)
      (m.tissuePath q (E.2 k).2 i)) fun _ _ => dist_nonneg

/-! ## Post-Surface Observation Tail Functional -/

/-- Single-compartment post-surface relaxation `P_i^{surf}(s; P_i)` under surface gas `gSurf`. -/
@[expose] noncomputable def surfaceTailCoord (gSurf : G) (i : Fin m.n) (s p : ℝ) : ℝ :=
  m.inspiredInert gSurf 0 + (p - m.inspiredInert gSurf 0) * Real.exp (-m.rateConst i * s)
/-- Post-surface tissue state vector `P^{surf}(s; P)` under surface gas `gSurf`. -/
@[expose] noncomputable def surfaceTailState (gSurf : G) (s : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    EuclideanSpace ℝ (Fin m.n) := WithLp.toLp 2 (fun i => m.surfaceTailCoord gSurf i s (P i))
@[simp, grind =] theorem surfaceTailState_apply (gSurf : G) (s : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    m.surfaceTailState gSurf s P i = m.surfaceTailCoord gSurf i s (P i) := rfl
/-- Fixed-horizon post-surface tail risk functional `Ψ_{H_surf}(P)`. -/
@[expose] noncomputable def surfaceTailPsi (gSurf : G) (hSurf : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  ∑ i : Fin m.n, ∫ s in (0 : ℝ)..hSurf, m.phi i (m.normOversat i 0 (m.surfaceTailState gSurf s P i))
private lemma continuous_surfaceTailIntegrand (gSurf : G) (i : Fin m.n) (p : ℝ) :
    Continuous (fun s => m.phi i (m.normOversat i 0 (m.surfaceTailCoord gSurf i s p))) :=
  ((m.hphi_lip i).continuousOn).comp_continuous (continuous_const.max (((continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub
    continuous_const).div_const _)) fun _ => m.normOversat_nonneg i 0 _
theorem surfaceTailPsi_nonneg (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf)
    (P : EuclideanSpace ℝ (Fin m.n)) : 0 ≤ m.surfaceTailPsi gSurf hSurf P :=
  Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg hhSurf fun _ _ =>
    m.hphi_nonneg i _ (m.normOversat_nonneg i 0 _)
theorem surfaceTailPsi_mono (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf)
    {P Q : EuclideanSpace ℝ (Fin m.n)} (hPQ : ∀ i, P i ≤ Q i) :
    m.surfaceTailPsi gSurf hSurf P ≤ m.surfaceTailPsi gSurf hSurf Q :=
  Finset.sum_le_sum fun i _ => intervalIntegral.integral_mono hhSurf
    ((m.continuous_surfaceTailIntegrand gSurf i (P i)).intervalIntegrable 0 hSurf)
    ((m.continuous_surfaceTailIntegrand gSurf i (Q i)).intervalIntegrable 0 hSurf) fun _ =>
    m.hphi_mono i (m.normOversat_nonneg i 0 _) (m.normOversat_nonneg i 0 _)
      (m.normOversat_mono_pressure i le_rfl (add_le_add_right (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (hPQ i) _) (Real.exp_pos _).le) _))
theorem surfaceTailPsi_convexOn_univ (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf) :
    ConvexOn ℝ Set.univ (m.surfaceTailPsi gSurf hSurf) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab => ?_⟩
  simp only [surfaceTailPsi, surfaceTailState_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hint (p) :=
    (m.continuous_surfaceTailIntegrand gSurf i p).intervalIntegrable (μ := volume) 0 hSurf
  rw [← intervalIntegral.integral_const_mul a, ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add ((hint _).const_mul a) ((hint _).const_mul b)]
  refine intervalIntegral.integral_mono hhSurf (hint _) (((hint _).const_mul a).add
    ((hint _).const_mul b)) fun s => ?_
  have haff : m.surfaceTailCoord gSurf i s ((a • P + b • Q) i) =
      a * m.surfaceTailCoord gSurf i s (P i) + b * m.surfaceTailCoord gSurf i s (Q i) := by
    simp only [surfaceTailCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(1 - Real.exp (-m.rateConst i * s)) * m.inspiredInert gSurf 0 * hab
  exact (m.hphi_mono i (m.normOversat_nonneg i 0 _) (add_nonneg (mul_nonneg ha
    (m.normOversat_nonneg i 0 _)) (mul_nonneg hb (m.normOversat_nonneg i 0 _))) (haff ▸
    (m.normOversat_convexOn i 0).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)).trans
    ((m.hphi_convex i).2 (m.normOversat_nonneg i 0 _) (m.normOversat_nonneg i 0 _) ha hb hab)
theorem surfaceTailPsi_convexOn (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf) :
    ConvexOn ℝ (ODE.nonnegOrthant (Fin m.n)) (m.surfaceTailPsi gSurf hSurf) :=
  (m.surfaceTailPsi_convexOn_univ gSurf hhSurf).subset (Set.subset_univ _)
    (ODE.convex_nonnegOrthant _)
theorem surfaceTailPsi_locallyLipschitzOn (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf) :
    LocallyLipschitzOn (ODE.nonnegOrthant (Fin m.n)) (m.surfaceTailPsi gSurf hSurf) :=
  (m.surfaceTailPsi_convexOn_univ gSurf hhSurf).locallyLipschitz.locallyLipschitzOn
theorem surfaceTailPsi_continuousOn (gSurf : G) {hSurf : ℝ} (hhSurf : 0 ≤ hSurf) :
    ContinuousOn (m.surfaceTailPsi gSurf hSurf) (ODE.nonnegOrthant (Fin m.n)) :=
  (m.surfaceTailPsi_locallyLipschitzOn gSurf hhSurf).continuousOn
end DecompressionModel

/-! ## Profiles and Optimization Problems -/

/-- Shared depth trajectory kinematics across monotone and bidirectional decompression profiles. -/
structure DepthTrajectory {G : Type*} (m : DecompressionModel G) (upperRate : ℝ) where
  /-- Total decompression duration `T ≥ 0` (min). -/
  horizon : ℝ
  hhorizon : 0 ≤ horizon
  /-- Depth trajectory `z(t)` (m) parameterized by elapsed time `t`. -/
  z : ℝ → ℝ
  hz_ac : AbsolutelyContinuousOnInterval z 0 horizon
  hz_range : ∀ t ∈ Set.Icc 0 horizon, z t ∈ Set.Icc 0 m.zMax
  hz_start : z 0 = m.zStart
  hz_end : z horizon = 0
  hz_first_hit : ∀ t ∈ Set.Ico 0 horizon, 0 < z t
  hz_rate : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon),
    HasDerivAt z (deriv z t) t ∧ deriv z t ∈ Set.Icc (-m.zDotMax) upperRate
  hz_exit : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon),
    0 < z t → z t < m.zExit → deriv z t = -m.zDotMax
/-- Admissible pure-gas monotone decompression profile `π = (z(·), g(·), T)`. -/
structure PureProfile {G : Type*} (m : DecompressionModel G) [MeasurableSpace G]
    extends DepthTrajectory m 0 where
  /-- Measurable breathing gas control `g(t) ∈ G`. -/
  g : ℝ → G
  hg_meas : Measurable g
  hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon), m.IsFeasibleGas (z t) (g t)
/-- Admissible relaxed-gas monotone decompression profile `π = (z(·), α(·), T)`. -/
structure RelaxedProfile {G : Type*} (m : DecompressionModel G) [Fintype G]
    extends DepthTrajectory m 0 where
  /-- Measurable relaxed simplex gas weight `α(t, g)`. -/
  alpha : ℝ → G → ℝ
  halpha_meas : ∀ g, Measurable (fun t => alpha t g)
  halpha_nonneg : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon), ∀ g, 0 ≤ alpha t g
  halpha_sum : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon), ∑ g, alpha t g = 1
  halpha_supp : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon),
    ∀ g, ¬m.IsFeasibleGas (z t) g → alpha t g = 0
/-- Admissible bidirectional pure-gas profile with `|ż| ≤ ż_max` above `z_exit`. -/
structure BidirectionalProfile {G : Type*} (m : DecompressionModel G) [MeasurableSpace G]
    extends DepthTrajectory m m.zDotMax where
  /-- Measurable breathing gas control `g(t) ∈ G`. -/
  g : ℝ → G
  hg_meas : Measurable g
  hg_feas : ∀ᵐ t ∂volume.restrict (Set.Icc 0 horizon), m.IsFeasibleGas (z t) (g t)

section
variable {G : Type*} {m : DecompressionModel G}
section
variable [MeasurableSpace G]
/-- Inspired inert gas partial pressure along pure profile `p` at time `t`. -/
@[expose] def PureProfile.drivingInput (p : PureProfile m) (t : ℝ) : ℝ :=
  m.inspiredInert (p.g t) (p.z t)
/-- Tissue inert gas pressure vector along pure profile `p` at time `t`. -/
@[expose] noncomputable def PureProfile.tissueState (p : PureProfile m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n) := m.tissuePath p.drivingInput t
/-- Total accumulated and terminal risk `R(p)` of a pure profile `p`. -/
@[expose] noncomputable def PureProfile.totalRisk (p : PureProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
    m.psi (p.tissueState p.horizon)
/-- Scalarized cost `J_λ(p) = T(p) + λ R(p)` of a pure profile `p`. -/
@[expose] noncomputable def PureProfile.scalarCost (p : PureProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * p.totalRisk
/-- Embedding of a monotone pure profile into bidirectional profiles. -/
@[expose] def PureProfile.toBidirectional (p : PureProfile m) : BidirectionalProfile m :=
  ⟨⟨p.horizon, p.hhorizon, p.z, p.hz_ac, p.hz_range, p.hz_start, p.hz_end, p.hz_first_hit,
    p.hz_rate.mono fun _ ht => ⟨ht.1, ht.2.1, ht.2.2.trans m.hzDotMax.le⟩, p.hz_exit⟩,
    p.g, p.hg_meas, p.hg_feas⟩
@[simp] theorem PureProfile.toBidirectional_horizon (p : PureProfile m) :
    p.toBidirectional.horizon = p.horizon := rfl
@[simp] theorem PureProfile.toBidirectional_z (p : PureProfile m) :
    p.toBidirectional.z = p.z := rfl
@[simp] theorem PureProfile.toBidirectional_g (p : PureProfile m) :
    p.toBidirectional.g = p.g := rfl
/-- Optimality of a pure profile for `(P_λ)`. -/
@[expose] def IsScalarOptimal (lam : ℝ) (p : PureProfile m) : Prop :=
  ∀ q : PureProfile m, p.scalarCost lam ≤ q.scalarCost lam
/-- Optimality of a pure profile for `(P_cap)`. -/
@[expose] def IsCappedOptimal (rho : ℝ) (p : PureProfile m) : Prop :=
  p.totalRisk ≤ rho ∧ ∀ q : PureProfile m, q.totalRisk ≤ rho → p.horizon ≤ q.horizon
end

section
variable [Fintype G]
/-- Relaxed inspired inert gas partial pressure along relaxed profile `p` at time `t`. -/
@[expose] def RelaxedProfile.drivingInput (p : RelaxedProfile m) (t : ℝ) : ℝ :=
  ∑ g : G, p.alpha t g * m.inspiredInert g (p.z t)
/-- Tissue inert gas pressure vector along relaxed profile `p` at time `t`. -/
@[expose] noncomputable def RelaxedProfile.tissueState (p : RelaxedProfile m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m.n) := m.tissuePath p.drivingInput t
/-- Total accumulated and terminal risk `R(p)` of a relaxed profile `p`. -/
@[expose] noncomputable def RelaxedProfile.totalRisk (p : RelaxedProfile m) : ℝ :=
  (∫ t in (0 : ℝ)..p.horizon, m.runningPenalty (p.z t) (p.tissueState t)) +
    m.psi (p.tissueState p.horizon)
/-- Scalarized cost `J_λ(p) = T(p) + λ R(p)` of a relaxed profile `p`. -/
@[expose] noncomputable def RelaxedProfile.scalarCost (p : RelaxedProfile m) (lam : ℝ) : ℝ :=
  p.horizon + lam * p.totalRisk
/-- Optimality of a relaxed profile for `(P_λ)`. -/
@[expose] def IsRelaxedScalarOptimal (lam : ℝ) (p : RelaxedProfile m) : Prop :=
  ∀ q : RelaxedProfile m, p.scalarCost lam ≤ q.scalarCost lam
/-- Optimality of a relaxed profile for `(P_cap)`. -/
@[expose] def IsRelaxedCappedOptimal (rho : ℝ) (p : RelaxedProfile m) : Prop :=
  p.totalRisk ≤ rho ∧ ∀ q : RelaxedProfile m, q.totalRisk ≤ rho → p.horizon ≤ q.horizon
end

section
variable [MeasurableSpace G] [Fintype G] [DecidableEq G] [MeasurableSingletonClass G]
/-- Embedding of a pure profile into relaxed profiles as a Dirac mixture. -/
@[expose] noncomputable def PureProfile.toRelaxed (p : PureProfile m) : RelaxedProfile m where
  toDepthTrajectory := p.toDepthTrajectory
  alpha := fun t g => if p.g t = g then 1 else 0
  halpha_meas := fun g => Measurable.ite (p.hg_meas (measurableSet_singleton g))
    measurable_const measurable_const
  halpha_nonneg := Eventually.of_forall fun _ _ => by split_ifs <;> norm_num
  halpha_sum := Eventually.of_forall fun _ => by simp
  halpha_supp := p.hg_feas.mono fun _ ht g hg => ite_eq_right_iff.mpr fun h => absurd (h ▸ ht) hg
@[simp] theorem PureProfile.toRelaxed_toDepthTrajectory (p : PureProfile m) :
    p.toRelaxed.toDepthTrajectory = p.toDepthTrajectory := rfl
theorem PureProfile.toRelaxed_horizon (p : PureProfile m) :
    p.toRelaxed.horizon = p.horizon := rfl
theorem PureProfile.toRelaxed_z (p : PureProfile m) :
    p.toRelaxed.z = p.z := rfl
@[simp] theorem PureProfile.toRelaxed_alpha (p : PureProfile m) (t : ℝ) (g : G) :
    p.toRelaxed.alpha t g = if p.g t = g then 1 else 0 := rfl
@[simp] theorem PureProfile.toRelaxed_drivingInput (p : PureProfile m) (t : ℝ) :
    p.toRelaxed.drivingInput t = p.drivingInput t :=
  by simp [RelaxedProfile.drivingInput, PureProfile.drivingInput, PureProfile.toRelaxed]
@[simp] theorem PureProfile.toRelaxed_tissueState (p : PureProfile m) (t : ℝ) :
    p.toRelaxed.tissueState t = p.tissueState t :=
  by rw [RelaxedProfile.tissueState, PureProfile.tissueState, funext p.toRelaxed_drivingInput]
@[simp] theorem PureProfile.toRelaxed_totalRisk (p : PureProfile m) :
    p.toRelaxed.totalRisk = p.totalRisk := by
  simp only [RelaxedProfile.totalRisk, PureProfile.totalRisk, p.toRelaxed_tissueState]
  rfl
@[simp] theorem PureProfile.toRelaxed_scalarCost (p : PureProfile m) (lam : ℝ) :
    p.toRelaxed.scalarCost lam = p.scalarCost lam := by
  simp only [RelaxedProfile.scalarCost, PureProfile.scalarCost, p.toRelaxed_totalRisk]
  rfl
end

private lemma DepthTrajectory.integral_deriv_eq {u : ℝ} (p : DepthTrajectory m u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc 0 p.horizon) (ht₂ : t₂ ∈ Set.Icc 0 p.horizon) (ht : t₁ ≤ t₂) :
    ∫ s in t₁..t₂, deriv p.z s = p.z t₂ - p.z t₁ :=
  (p.hz_ac.mono (by rw [Set.uIcc_of_le ht, Set.uIcc_of_le p.hhorizon]
                    exact Set.Icc_subset_Icc ht₁.1 ht₂.2)).integral_eq_sub_of_ae_hasDerivAt
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with s hs hm
        exact (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hm))).1)
theorem DepthTrajectory.horizon_eq_zero_iff {u : ℝ} (p : DepthTrajectory m u) :
    p.horizon = 0 ↔ m.zStart = 0 :=
  ⟨fun h => p.hz_start.symm.trans (h ▸ p.hz_end), fun hzS => by_contra fun hne => by
    linarith [p.hz_first_hit 0 ⟨le_rfl, lt_of_le_of_ne p.hhorizon (Ne.symm hne)⟩, p.hz_start]⟩
theorem DepthTrajectory.z_continuousOn {u : ℝ} (p : DepthTrajectory m u) :
    ContinuousOn p.z (Set.Icc 0 p.horizon) := Set.uIcc_of_le p.hhorizon ▸ p.hz_ac.continuousOn
theorem DepthTrajectory.z_antitoneOn (p : DepthTrajectory m 0) :
    AntitoneOn p.z (Set.Icc 0 p.horizon) := fun t₁ ht₁ t₂ ht₂ ht => by
  have hnp : 0 ≤ ∫ s in t₁..t₂, -deriv p.z s := intervalIntegral.integral_nonneg_of_ae_restrict
    ht ((ae_restrict_iff' measurableSet_Icc).mpr (((ae_restrict_iff' measurableSet_Icc).mp
      p.hz_rate).mono fun _ hs hm => neg_nonneg.mpr (hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 hm)).2.2))
  rw [intervalIntegral.integral_neg] at hnp; linarith [p.integral_deriv_eq ht₁ ht₂ ht]
theorem DepthTrajectory.z_lipschitzOnWith {u : ℝ} (hu : u ≤ m.zDotMax)
    (p : DepthTrajectory m u) : LipschitzOnWith m.zDotMax.toNNReal p.z (Set.Icc 0 p.horizon) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
  wlog ht : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge ht)
  rw [Real.dist_eq, abs_sub_comm, ← p.integral_deriv_eq ht₁ ht₂ ht, ← Real.norm_eq_abs,
    Real.dist_eq, abs_sub_comm, Real.coe_toNNReal _ m.hzDotMax.le]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hz_rate] with s hs hm
  have hs' := hs (Set.Icc_subset_Icc ht₁.1 ht₂.2 (Set.Ioc_subset_Icc_self (Set.uIoc_of_le ht ▸ hm)))
  exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨hs'.2.1, hs'.2.2.trans hu⟩
theorem DepthTrajectory.horizon_ge_transit {u : ℝ} (hu : u ≤ m.zDotMax)
    (p : DepthTrajectory m u) : m.zStart / m.zDotMax ≤ p.horizon :=
  (div_le_iff₀' m.hzDotMax).mpr <| by
    simpa [Real.dist_eq, p.hz_start, p.hz_end, abs_of_nonneg m.hzStart.1,
      abs_of_nonneg p.hhorizon, m.hzDotMax.le] using (p.z_lipschitzOnWith hu).dist_le_mul
      0 (Set.left_mem_Icc.mpr p.hhorizon) p.horizon (Set.right_mem_Icc.mpr p.hhorizon)
private lemma intervalIntegrable_Ioc_of_bound {T C : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), ‖f t‖ ≤ C) : IntervalIntegrable f volume 0 T :=
  intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT ▸
    MeasureTheory.Integrable.mono' (integrableOn_const (by simp)) hf hb
private lemma DepthTrajectory.aestronglyMeasurable_ambientSubW {u : ℝ} (p : DepthTrajectory m u) :
    AEStronglyMeasurable (fun t => m.ambientPressure (p.z t) - m.w)
      (volume.restrict (Set.Ioc 0 p.horizon)) :=
  (((continuousOn_const.add (continuousOn_const.mul p.z_continuousOn)).sub
    continuousOn_const).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
private lemma runningPenalty_term_integrable {u : ℝ} (p : DepthTrajectory m u) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 p.horizon) (i : Fin m.n) :
    IntervalIntegrable (fun t => m.phi i (m.normOversat i (p.z t) (m.tissuePath q t i)))
      volume 0 p.horizon :=
  let hc := continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add
    (continuousOn_const.mul (Set.uIcc_of_le p.hhorizon ▸ p.z_continuousOn))))
  (((m.hphi_lip i).continuousOn).comp (continuous_max.comp_continuousOn
    (continuousOn_const.prodMk (((((EuclideanSpace.proj i).continuous.comp_continuousOn
      (m.tissuePath_continuousOn hq)).sub hc).div hc) fun t ht =>
      (m.ceiling_pos i (p.hz_range t (Set.uIcc_of_le p.hhorizon ▸ ht)).1).ne')))
    fun _ _ => m.normOversat_nonneg i _ _).intervalIntegrable

section
variable [MeasurableSpace G]
theorem PureProfile.z_lipschitzOnWith (p : PureProfile m) :
    LipschitzOnWith m.zDotMax.toNNReal p.z (Set.Icc 0 p.horizon) :=
  p.toDepthTrajectory.z_lipschitzOnWith m.hzDotMax.le
theorem PureProfile.horizon_ge_transit (p : PureProfile m) :
    m.zStart / m.zDotMax ≤ p.horizon := p.toDepthTrajectory.horizon_ge_transit m.hzDotMax.le
theorem PureProfile.drivingInput_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (p : PureProfile m) : IntervalIntegrable p.drivingInput volume 0 p.horizon := by
  refine intervalIntegrable_Ioc_of_bound (C := m.ambientPressure m.zMax - m.w) p.hhorizon
    (((Measurable.of_discrete : Measurable m.inertFrac).comp p.hg_meas).aestronglyMeasurable.mul
      p.aestronglyMeasurable_ambientSubW) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  have hm := Set.Ioc_subset_Icc_self ht
  simpa only [PureProfile.drivingInput, Real.norm_of_nonneg (m.inspiredInert_nonneg (p.g t)
    (p.hz_range t hm).1)] using m.inspiredInert_le (p.hz_range t hm).1 (p.hz_range t hm).2
theorem PureProfile.tissueState_mem_nonnegOrthant (p : PureProfile m) {t : ℝ}
    (ht : t ∈ Set.Icc 0 p.horizon) : p.tissueState t ∈ ODE.nonnegOrthant (Fin m.n) :=
  m.tissuePath_mem_nonnegOrthant ht.1 ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    m.inspiredInert_nonneg (p.g s) (p.hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1)
theorem PureProfile.runningPenalty_intervalIntegrable [Finite G] [MeasurableSingletonClass G]
    (p : PureProfile m) : IntervalIntegrable
    (fun t => m.runningPenalty (p.z t) (p.tissueState t)) volume 0 p.horizon := by
  convert IntervalIntegrable.sum Finset.univ fun i _ => runningPenalty_term_integrable
    p.toDepthTrajectory p.drivingInput_intervalIntegrable i using 1
  ext t; simp [DecompressionModel.runningPenalty, PureProfile.tissueState]
theorem PureProfile.totalRisk_nonneg (p : PureProfile m) : 0 ≤ p.totalRisk :=
  add_nonneg (intervalIntegral.integral_nonneg p.hhorizon fun t _ =>
    m.runningPenalty_nonneg (p.z t) (p.tissueState t))
    (m.hpsi_nonneg _ (p.tissueState_mem_nonnegOrthant (Set.right_mem_Icc.mpr p.hhorizon)))
theorem PureProfile.horizon_le_scalarCost (p : PureProfile m) {lam : ℝ} (hlam : 0 ≤ lam) :
    p.horizon ≤ p.scalarCost lam := le_add_of_nonneg_right (mul_nonneg hlam p.totalRisk_nonneg)
theorem PureProfile.totalRisk_eq_sum_integral [Finite G] [MeasurableSingletonClass G]
    (p : PureProfile m) : p.totalRisk = (∑ i : Fin m.n, ∫ t in (0 : ℝ)..p.horizon,
      m.phi i (m.normOversat i (p.z t) (p.tissueState t i))) + m.psi (p.tissueState p.horizon) := by
  simp only [PureProfile.totalRisk, DecompressionModel.runningPenalty, PureProfile.tissueState]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    runningPenalty_term_integrable p.toDepthTrajectory p.drivingInput_intervalIntegrable i]
end

theorem RelaxedProfile.drivingInput_intervalIntegrable [Fintype G] (p : RelaxedProfile m) :
    IntervalIntegrable p.drivingInput volume 0 p.horizon := by
  refine intervalIntegrable_Ioc_of_bound (C := m.ambientPressure m.zMax - m.w) p.hhorizon
    (by convert Finset.aestronglyMeasurable_sum Finset.univ fun g _ =>
          (p.halpha_meas g).aestronglyMeasurable.mul ((aestronglyMeasurable_const :
            AEStronglyMeasurable (fun _ => m.inertFrac g) _).mul p.aestronglyMeasurable_ambientSubW)
        ext t; simp [RelaxedProfile.drivingInput, DecompressionModel.inspiredInert])
    ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg,
    (ae_restrict_iff' measurableSet_Icc).mp p.halpha_sum] with t hnn hs ht
  have hm := Set.Ioc_subset_Icc_self ht; dsimp only [RelaxedProfile.drivingInput]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun g _ =>
    mul_nonneg (hnn hm g) (m.inspiredInert_nonneg g (p.hz_range t hm).1))]
  exact (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (m.inspiredInert_le
    (p.hz_range t hm).1 (p.hz_range t hm).2) (hnn hm g)).trans_eq
    (by rw [← Finset.sum_mul, hs hm, one_mul])
theorem RelaxedProfile.tissueState_mem_nonnegOrthant [Fintype G] (p : RelaxedProfile m)
    {t : ℝ} (ht : t ∈ Set.Icc 0 p.horizon) : p.tissueState t ∈ ODE.nonnegOrthant (Fin m.n) := by
  refine m.tissuePath_mem_nonnegOrthant ht.1 ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.halpha_nonneg] with s hnn hs
  exact Finset.sum_nonneg fun g _ => mul_nonneg (hnn ⟨hs.1, hs.2.trans ht.2⟩ g)
    (m.inspiredInert_nonneg g (p.hz_range s ⟨hs.1, hs.2.trans ht.2⟩).1)
end

/-! ## Measurable Gas Selection -/

/-- Measurable pointwise feasible minimizer selector (`lem:measurable-selection`). -/
theorem exists_measurable_gas_argmin {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) {T : ℝ} {z : ℝ → ℝ} (hz_meas : Measurable z)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax)
    {h : ℝ → G → ℝ} (hh_meas : ∀ g, Measurable (fun t => h t g)) :
    ∃ gStar : ℝ → G, Measurable gStar ∧ ∀ t ∈ Set.Icc 0 T,
      m.IsFeasibleGas (z t) (gStar t) ∧ ∀ g, m.IsFeasibleGas (z t) g → h t (gStar t) ≤ h t g := by
  classical
  have := Fintype.ofFinite G
  let P : ℝ → G → Prop := fun t g =>
    m.IsFeasibleGas (z t) g ∧ ∀ g' : G, m.IsFeasibleGas (z t) g' → h t g ≤ h t g'
  have hz : Measurable (fun t => m.ambientPressure (z t) - m.w) :=
    (measurable_const.add (measurable_const.mul hz_meas)).sub measurable_const
  have hfeas : ∀ g : G, MeasurableSet {t : ℝ | m.IsFeasibleGas (z t) g} := fun g =>
    let hpp : Measurable fun t => m.ppO2 g (z t) := measurable_const.mul hz
    let hend : Measurable fun t => m.endDepth g (z t) :=
      (((measurable_const.mul hz).add measurable_const).sub measurable_const).div_const _
    (measurableSet_le measurable_const hpp).inter ((measurableSet_le hpp measurable_const).inter
      (measurableSet_le hend measurable_const))
  have hP : ∀ g : G, MeasurableSet {t : ℝ | P t g} := fun g => by
    convert (hfeas g).inter (MeasurableSet.iInter fun g' =>
      (hfeas g').compl.union (measurableSet_le (hh_meas g) (hh_meas g'))) using 1
    ext t; simp [P, imp_iff_not_or]
  have hfin : ∀ s : Finset G, ∃ f : ℝ → G, Measurable f ∧ ∀ t, (∃ g ∈ s, P t g) → P t (f t) :=
    fun s => Finset.induction_on s ⟨fun _ => (m.exists_feasibleGas ⟨le_rfl, m.hzMax⟩).choose,
      measurable_const, by simp⟩ fun {a s} _ ⟨f, hfm, hf⟩ =>
      ⟨fun t => if P t a then a else f t, Measurable.ite (hP a) measurable_const hfm,
        fun t ⟨g, hg, hPg⟩ => if hPa : P t a then by simp [hPa] else by
          rcases Finset.mem_insert.mp hg with rfl | hgs
          exacts [absurd hPg hPa, by simpa [hPa] using hf t ⟨g, hgs, hPg⟩]⟩
  obtain ⟨gStar, hgStar_meas, hgStar⟩ := hfin Finset.univ
  refine ⟨gStar, hgStar_meas, fun t ht => hgStar t ?_⟩
  obtain ⟨gB, hgBm, hgBmin⟩ := (Finset.univ.filter fun g =>
    m.IsFeasibleGas (z t) g).exists_min_image (h t) ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (m.exists_feasibleGas (hz_range t ht)).choose_spec⟩⟩
  exact ⟨gB, Finset.mem_univ gB, (Finset.mem_filter.mp hgBm).2,
    fun g' hg' => hgBmin g' (Finset.mem_filter.mpr ⟨Finset.mem_univ g', hg'⟩)⟩

/-- Existence of a measurable feasible gas selector along any measurable depth trajectory. -/
theorem exists_measurable_gas_selection {G : Type*} [Finite G] [MeasurableSpace G]
    (m : DecompressionModel G) {T : ℝ} {z : ℝ → ℝ} (hz_meas : Measurable z)
    (hz_range : ∀ t ∈ Set.Icc 0 T, z t ∈ Set.Icc 0 m.zMax) :
    ∃ g : ℝ → G, Measurable g ∧ ∀ t ∈ Set.Icc 0 T, m.IsFeasibleGas (z t) (g t) :=
  let ⟨g, hg_meas, hg_prop⟩ := exists_measurable_gas_argmin m hz_meas hz_range
    (h := fun _ _ => (0 : ℝ)) fun _ => measurable_const
  ⟨g, hg_meas, fun t ht => (hg_prop t ht).1⟩
end Papers.arxiv_2510_17551
end
