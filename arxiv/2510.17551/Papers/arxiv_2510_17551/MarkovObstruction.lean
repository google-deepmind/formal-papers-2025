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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2510_17551.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State Representation and Monotone Enclosure Certificates

Section 5 (Subsections 5.1–5.2) of Benjamin Marsh, *The Algorithmic Geometry of Decompression
Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `sum_lt_succ`: finite-prefix splitting identity over `Fin M`.
* `DecompressionModel.normTension`, `DecompressionModel.clippedLoad`,
  `DecompressionModel.normTensionEquiv`, `DecompressionModel.continuationFlow`,
  `DecompressionModel.continuationRunningRisk`, `DecompressionModel.continuationTotalRisk`,
  `DecompressionModel.holdFlow`, `DecompressionModel.holdRunningRisk`,
  `DecompressionModel.transitDuration`, `DecompressionModel.transitFlow`,
  `DecompressionModel.transitRunningRisk`, `DecompressionModel.state_obstruction`,
  `DecompressionModel.totalRisk_mono_init`: normalized tension equivalence, Markov sufficiency of
  `P`, clipped-load non-Markovian obstruction, and safe componentwise dominance.
* `tissueCoord_add`, `continuous_transitInert`: semigroup identity and transit continuity.
* `upwardRiskBin`, `exactSeq`, `enclosedSeq`, `exactSeq_succ`, `enclosedSeq_succ`,
  `exactPathRisk`, `enclosedPathRisk`, `cap_enclosure_certificate`, `decompression_cap_enclosure`:
  upward risk binning and one-sided monotone enclosure certificates.

## Source correspondence

* `main.tex`: Sections 5.1–5.2 (`thm:state-obstruction`,
  `thm:cap-enclosure`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-- Split a prefix sum `∑ j < k + 1` into `∑ j < k` plus the `k`-th term. -/
theorem sum_lt_succ {M : ℕ} (f : Fin M → ℝ) {k : ℕ} (hk : k < M) :
    (∑ j : Fin M, if j.1 < k + 1 then f j else 0) =
      (∑ j : Fin M, if j.1 < k then f j else 0) + f ⟨k, hk⟩ := by
  have hsp (j : Fin M) : (if j.1 < k + 1 then f j else 0) =
      (if j.1 < k then f j else 0) + (if j = ⟨k, hk⟩ then f j else 0) := by
    by_cases h1 : j.1 < k
    · have hne : j ≠ ⟨k, hk⟩ := fun h => by subst h; exact Nat.lt_irrefl _ h1
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : j = ⟨k, hk⟩
      · subst h2; simp
      · have h3 : ¬ j.1 < k + 1 := fun hlt => h2 (Fin.ext (show j.1 = k by omega))
        simp [h1, h2, h3]
  simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ## State Obstruction, Markov Sufficiency, and Safe Dominance -/

section StateObstruction

variable {G : Type*} (m : DecompressionModel G)

/-- Normalized compartment tension `θ_i = P_i / M_i(z)` at depth `z`. -/
noncomputable def DecompressionModel.normTension (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) : ℝ := P i / m.ceiling i z

/-- Clipped oversaturation load `σ_i = max 0 (θ_i - 1)` at depth `z`. -/
noncomputable def DecompressionModel.clippedLoad (z : ℝ) (P : EuclideanSpace ℝ (Fin m.n))
    (i : Fin m.n) : ℝ := max 0 (m.normTension z P i - 1)

/-- Clipped load coincides with `normOversat` at every nonnegative depth `z ≥ 0`. -/
theorem DecompressionModel.clippedLoad_eq_normOversat {z : ℝ} (hz : 0 ≤ z)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    m.clippedLoad z P i = m.normOversat i z (P i) := by
  have hno : m.normOversat i z (P i) = max 0 ((P i - m.ceiling i z) / m.ceiling i z) := rfl
  have hcl : m.clippedLoad z P i = max 0 (P i / m.ceiling i z - 1) := rfl
  rw [hcl, hno, sub_div, div_self (m.ceiling_pos i hz).ne']

/-- Correspondence between full tissue vectors `P` and normalized tensions `θ` at depth `z ≥ 0`. -/
noncomputable def DecompressionModel.normTensionEquiv {z : ℝ} (hz : 0 ≤ z) :
    EuclideanSpace ℝ (Fin m.n) ≃ (Fin m.n → ℝ) where
  toFun P i := m.normTension z P i
  invFun theta := WithLp.toLp 2 (fun i => theta i * m.ceiling i z)
  left_inv P := by ext i; exact div_mul_cancel₀ _ (m.ceiling_pos i hz).ne'
  right_inv theta := by ext i; exact mul_div_cancel_right₀ _ (m.ceiling_pos i hz).ne'

/-- Bijectivity of `P ↦ θ(z, P)` at fixed depth `z ≥ 0`. -/
theorem DecompressionModel.normTension_bijective {z : ℝ} (hz : 0 ≤ z) :
    Function.Bijective (fun P : EuclideanSpace ℝ (Fin m.n) => fun i => m.normTension z P i) :=
  (m.normTensionEquiv hz).bijective

/-- Exact tissue state evolution over duration `t` under inspired inert pressure `q` from `P`. -/
@[expose] noncomputable def DecompressionModel.continuationFlow (q : ℝ → ℝ) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  WithLp.toLp 2 (fun i => tissueCoord (m.rateConst i) (P i) q t)

/-- Coordinate evaluation of `continuationFlow`. -/
@[simp, grind =]
theorem DecompressionModel.continuationFlow_apply (q : ℝ → ℝ) (t : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    m.continuationFlow q t P i = tissueCoord (m.rateConst i) (P i) q t := rfl

/-- Exact running oversaturation risk along continuation `(z, q)` on `[0, T]` from `P`. -/
@[expose] noncomputable def DecompressionModel.continuationRunningRisk (z q : ℝ → ℝ) (T : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  ∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (m.continuationFlow q t P)

/-- Definitional equality for `DecompressionModel.continuationRunningRisk`. -/
theorem DecompressionModel.continuationRunningRisk_def (z q : ℝ → ℝ) (T : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.continuationRunningRisk z q T P =
      ∫ t in (0 : ℝ)..T, m.runningPenalty (z t) (m.continuationFlow q t P) := rfl

/-- Exact total risk (running plus terminal) along continuation `(z, q)` on `[0, T]` from `P`. -/
@[expose] noncomputable def DecompressionModel.continuationTotalRisk (z q : ℝ → ℝ) (T : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  m.continuationRunningRisk z q T P + m.psi (m.continuationFlow q T P)

/-- Exact constant-depth hold tissue flow at depth `z`, breathing gas `g`, and dwell `tau`. -/
@[expose] noncomputable def DecompressionModel.holdFlow (z : ℝ) (g : G) (tau : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  m.continuationFlow (fun _ => m.inspiredInert g z) tau P

/-- Closed-form exponential relaxation formula for `holdFlow`. -/
theorem DecompressionModel.holdFlow_apply (z : ℝ) (g : G) (tau : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) (i : Fin m.n) :
    m.holdFlow z g tau P i =
      m.inspiredInert g z + (P i - m.inspiredInert g z) * Real.exp (-m.rateConst i * tau) :=
  tissueCoord_const (m.rateConst i) (P i) (m.inspiredInert g z) tau

/-- Exact running risk incurred during a hold at depth `z` on gas `g` for duration `tau`. -/
@[expose] noncomputable def DecompressionModel.holdRunningRisk (z : ℝ) (g : G) (tau : ℝ)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  m.continuationRunningRisk (fun _ => z) (fun _ => m.inspiredInert g z) tau P

/-- Maximum-rate ascent transit duration from `z₁` down to `z₂`. -/
@[expose] noncomputable def DecompressionModel.transitDuration (z₁ z₂ : ℝ) : ℝ :=
  (z₁ - z₂) / m.zDotMax

/-- Definitional equality for `DecompressionModel.transitDuration`. -/
theorem DecompressionModel.transitDuration_def (z₁ z₂ : ℝ) :
    m.transitDuration z₁ z₂ = (z₁ - z₂) / m.zDotMax := rfl

/-- Exact tissue flow along a maximum-rate ascent arc `z₁ → z₂` on breathing gas `g`. -/
@[expose] noncomputable def DecompressionModel.transitFlow (z₁ z₂ : ℝ) (g : G)
    (P : EuclideanSpace ℝ (Fin m.n)) : EuclideanSpace ℝ (Fin m.n) :=
  m.continuationFlow (fun s => m.inspiredInert g (z₁ - m.zDotMax * s))
    (m.transitDuration z₁ z₂) P

/-- Definitional equality for `DecompressionModel.transitFlow`. -/
theorem DecompressionModel.transitFlow_def (z₁ z₂ : ℝ) (g : G)
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.transitFlow z₁ z₂ g P =
      m.continuationFlow (fun s => m.inspiredInert g (z₁ - m.zDotMax * s))
        (m.transitDuration z₁ z₂) P := rfl

/-- Exact running risk incurred along a maximum-rate ascent arc `z₁ → z₂` on breathing gas `g`. -/
@[expose] noncomputable def DecompressionModel.transitRunningRisk (z₁ z₂ : ℝ) (g : G)
    (P : EuclideanSpace ℝ (Fin m.n)) : ℝ :=
  m.continuationRunningRisk (fun s => z₁ - m.zDotMax * s)
    (fun s => m.inspiredInert g (z₁ - m.zDotMax * s)) (m.transitDuration z₁ z₂) P

/-- Semigroup (Markov) identity for `tissueCoord` under concatenation of time intervals. -/
theorem tissueCoord_add (k p0 : ℝ) {q : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hq₁ : IntervalIntegrable q volume 0 t₁) (hq₂ : IntervalIntegrable q volume t₁ (t₁ + t₂)) :
    tissueCoord k p0 q (t₁ + t₂) =
      tissueCoord k (tissueCoord k p0 q t₁) (fun s => q (t₁ + s)) t₂ := by
  have hI1 : IntervalIntegrable (fun s => Real.exp (-k * (t₁ + t₂ - s)) * q s) volume 0 t₁ :=
    hq₁.continuousOn_mul (by fun_prop)
  have hI2 : IntervalIntegrable
      (fun s => Real.exp (-k * (t₁ + t₂ - s)) * q s) volume t₁ (t₁ + t₂) :=
    hq₂.continuousOn_mul (by fun_prop)
  have hS1 : ∫ s in (0 : ℝ)..t₁, Real.exp (-k * (t₁ + t₂ - s)) * q s =
      Real.exp (-k * t₂) * ∫ s in (0 : ℝ)..t₁, Real.exp (-k * (t₁ - s)) * q s := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hS2 : ∫ s in t₁..(t₁ + t₂), Real.exp (-k * (t₁ + t₂ - s)) * q s =
      ∫ u in (0 : ℝ)..t₂, Real.exp (-k * (t₂ - u)) * q (t₁ + u) := by
    have h := intervalIntegral.integral_comp_add_left
      (fun s => Real.exp (-k * (t₁ + t₂ - s)) * q s) t₁ (a := (0 : ℝ)) (b := t₂)
    simp only [add_zero] at h; rw [← h]; congr 1; ext u; ring_nf
  have htc (p r : ℝ) (f : ℝ → ℝ) : tissueCoord k p f r =
      Real.exp (-k * r) * p + k * ∫ s in (0 : ℝ)..r, Real.exp (-k * (r - s)) * f s := rfl
  rw [htc, htc, htc, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2, hS1, hS2,
    show Real.exp (-k * (t₁ + t₂)) = Real.exp (-k * t₂) * Real.exp (-k * t₁) by
      rw [← Real.exp_add]; congr 1; ring]
  ring

/-- Semigroup (Markov) identity for `continuationFlow`. -/
theorem DecompressionModel.continuationFlow_add {q : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hq₁ : IntervalIntegrable q volume 0 t₁) (hq₂ : IntervalIntegrable q volume t₁ (t₁ + t₂))
    (P : EuclideanSpace ℝ (Fin m.n)) :
    m.continuationFlow q (t₁ + t₂) P =
      m.continuationFlow (fun s => q (t₁ + s)) t₂ (m.continuationFlow q t₁ P) := by
  ext i; exact tissueCoord_add (m.rateConst i) (P i) hq₁ hq₂

/-- Normalized tension `θ` determines `holdFlow` uniquely at fixed depth `z ≥ 0`. -/
theorem DecompressionModel.holdFlow_eq_of_normTension_eq {z : ℝ} (hz : 0 ≤ z) (g : G) (tau : ℝ)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (h : ∀ i, m.normTension z P i = m.normTension z P' i) :
    m.holdFlow z g tau P = m.holdFlow z g tau P' := by
  rw [(m.normTensionEquiv hz).injective (funext h)]

/-- Normalized tension `θ` at `z₁ ≥ 0` determines `transitFlow` uniquely. -/
theorem DecompressionModel.transitFlow_eq_of_normTension_eq {z₁ : ℝ} (hz₁ : 0 ≤ z₁) (z₂ : ℝ)
    (g : G) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (h : ∀ i, m.normTension z₁ P i = m.normTension z₁ P' i) :
    m.transitFlow z₁ z₂ g P = m.transitFlow z₁ z₂ g P' := by
  rw [(m.normTensionEquiv hz₁).injective (funext h)]

/-- `continuationFlow` preserves `ODE.nonnegOrthant` under nonnegative driving input. -/
theorem DecompressionModel.continuationFlow_mem_nonnegOrthant {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ q s)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    m.continuationFlow q t P ∈ ODE.nonnegOrthant (Fin m.n) := fun i =>
  tissueCoord_nonneg ht (m.rateConst_pos i).le (hP i) hq

/-- `holdFlow` preserves `ODE.nonnegOrthant` for `z ≥ 0` and `tau ≥ 0`. -/
theorem DecompressionModel.holdFlow_mem_nonnegOrthant {z : ℝ} (hz : 0 ≤ z) (g : G)
    {tau : ℝ} (htau : 0 ≤ tau) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    m.holdFlow z g tau P ∈ ODE.nonnegOrthant (Fin m.n) :=
  m.continuationFlow_mem_nonnegOrthant htau
    (Eventually.of_forall fun _ => m.inspiredInert_nonneg g hz) hP

/-- `transitFlow` preserves `ODE.nonnegOrthant` when `0 ≤ z₂ ≤ z₁`. -/
theorem DecompressionModel.transitFlow_mem_nonnegOrthant {z₁ z₂ : ℝ} (hz₂ : 0 ≤ z₂)
    (hz : z₂ ≤ z₁) (g : G) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.nonnegOrthant (Fin m.n)) :
    m.transitFlow z₁ z₂ g P ∈ ODE.nonnegOrthant (Fin m.n) := by
  refine m.continuationFlow_mem_nonnegOrthant (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => m.inspiredInert_nonneg g ?_) hP
  linarith [(le_div_iff₀' m.hzDotMax).mp hs.2]

/-- Componentwise monotonicity of `continuationFlow` in the initial tissue state `P`. -/
theorem DecompressionModel.continuationFlow_mono_init {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hq : IntervalIntegrable q volume 0 t) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hPP' : ∀ i, P i ≤ P' i) :
    ∀ i, m.continuationFlow q t P i ≤ m.continuationFlow q t P' i := fun i =>
  tissueCoord_mono ht (m.rateConst_pos i).le hq hq (hPP' i) (Eventually.of_forall fun _ => le_rfl)

private lemma intervalIntegrable_runningPenalty_continuation {z q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hz_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hq : IntervalIntegrable q volume 0 T) (P : EuclideanSpace ℝ (Fin m.n)) :
    IntervalIntegrable (fun t => m.runningPenalty (z t) (m.continuationFlow q t P))
      volume 0 T := by
  have hrp (t : ℝ) : m.runningPenalty (z t) (m.continuationFlow q t P) =
      ∑ i : Fin m.n, m.phi i (max 0 ((m.continuationFlow q t P i - m.ceiling i (z t)) /
        m.ceiling i (z t))) := rfl
  convert IntervalIntegrable.sum Finset.univ
    (f := fun i t => m.phi i (max 0 ((m.continuationFlow q t P i - m.ceiling i (z t)) /
      m.ceiling i (z t)))) (fun i _ => ?_) using 1
  · ext t; rw [Finset.sum_apply]; exact hrp t
  · have hc : ContinuousOn (fun t => m.ceiling i (z t)) (Set.Icc 0 T) := by
      have hcd : (fun t => m.ceiling i (z t)) =
          fun t => m.a i + m.b i * (m.pSurf + m.gamma * z t) := rfl
      rw [hcd]; fun_prop
    have hp : ContinuousOn (fun t => m.continuationFlow q t P i) (Set.Icc 0 T) :=
      Set.uIcc_of_le hT ▸ continuousOn_tissueCoord hq
    have hcont : ContinuousOn (fun t => m.phi i (max 0 ((m.continuationFlow q t P i -
        m.ceiling i (z t)) / m.ceiling i (z t)))) (Set.Icc 0 T) :=
      ((m.hphi_lip i).continuousOn).comp (continuous_max.comp_continuousOn
        (continuousOn_const.prodMk ((hp.sub hc).div hc fun t ht =>
          (m.ceiling_pos i (hz_nonneg t ht)).ne'))) fun _ _ => le_max_left _ _
    exact (hcont.mono (Set.uIcc_of_le hT).le).intervalIntegrable

/-- Safe componentwise dominance for running risk along any common continuation `(z, q)`. -/
theorem DecompressionModel.continuationRunningRisk_mono_init {z q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hz_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hq : IntervalIntegrable q volume 0 T) {P P' : EuclideanSpace ℝ (Fin m.n)}
    (hPP' : ∀ i, P i ≤ P' i) :
    m.continuationRunningRisk z q T P ≤ m.continuationRunningRisk z q T P' :=
  intervalIntegral.integral_mono_ae_restrict hT
    (intervalIntegrable_runningPenalty_continuation m hT hz_cont hz_nonneg hq P)
    (intervalIntegrable_runningPenalty_continuation m hT hz_cont hz_nonneg hq P')
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => m.runningPenalty_mono_pressure
      (hz_nonneg t ht) (m.continuationFlow_mono_init ht.1 (hq.mono_set (Set.uIcc_subset_uIcc
        left_mem_uIcc (Set.uIcc_of_le hT ▸ ht))) hPP'))

/-- Safe componentwise dominance for total risk (`thm:state-obstruction`, dominance half). -/
theorem DecompressionModel.totalRisk_mono_init {z q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hz_cont : ContinuousOn z (Set.Icc 0 T)) (hz_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hq : IntervalIntegrable q volume 0 T)
    (hq_nonneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 ≤ q s)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.nonnegOrthant (Fin m.n))
    (hPP' : ∀ i, P i ≤ P' i) :
    m.continuationTotalRisk z q T P ≤ m.continuationTotalRisk z q T P' :=
  add_le_add (m.continuationRunningRisk_mono_init hT hz_cont hz_nonneg hq hPP')
    (m.hpsi_mono _ _ (m.continuationFlow_mem_nonnegOrthant hT hq_nonneg hP)
      (m.continuationFlow_mono_init hT hq hPP'))

/-- Componentwise monotonicity of `holdFlow`. -/
theorem DecompressionModel.holdFlow_mono (z : ℝ) (g : G) {tau : ℝ} (htau : 0 ≤ tau)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    ∀ i, m.holdFlow z g tau P i ≤ m.holdFlow z g tau P' i :=
  m.continuationFlow_mono_init htau intervalIntegrable_const hPP'

/-- Componentwise monotonicity of `holdRunningRisk`. -/
theorem DecompressionModel.holdRunningRisk_mono {z : ℝ} (hz : 0 ≤ z) (g : G) {tau : ℝ}
    (htau : 0 ≤ tau) {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    m.holdRunningRisk z g tau P ≤ m.holdRunningRisk z g tau P' :=
  m.continuationRunningRisk_mono_init htau continuousOn_const (fun _ _ => hz)
    intervalIntegrable_const hPP'

/-- Continuity of inspired inert pressure along a maximum-rate ascent arc. -/
theorem continuous_transitInert (g : G) (z₁ : ℝ) :
    Continuous (fun s => m.inspiredInert g (z₁ - m.zDotMax * s)) := by
  have heq : (fun s => m.inspiredInert g (z₁ - m.zDotMax * s)) = fun s =>
      m.inertFrac g * (m.pSurf + m.gamma * (z₁ - m.zDotMax * s) - m.w) := rfl
  rw [heq]; fun_prop

/-- Componentwise monotonicity of `transitFlow`. -/
theorem DecompressionModel.transitFlow_mono {z₁ z₂ : ℝ} (hz : z₂ ≤ z₁) (g : G)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    ∀ i, m.transitFlow z₁ z₂ g P i ≤ m.transitFlow z₁ z₂ g P' i :=
  m.continuationFlow_mono_init (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le)
    ((continuous_transitInert m g z₁).intervalIntegrable _ _) hPP'

/-- Componentwise monotonicity of `transitRunningRisk`. -/
theorem DecompressionModel.transitRunningRisk_mono {z₁ z₂ : ℝ} (hz₂ : 0 ≤ z₂) (hz : z₂ ≤ z₁)
    (g : G) {P P' : EuclideanSpace ℝ (Fin m.n)} (hPP' : ∀ i, P i ≤ P' i) :
    m.transitRunningRisk z₁ z₂ g P ≤ m.transitRunningRisk z₁ z₂ g P' :=
  m.continuationRunningRisk_mono_init (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le)
    (by fun_prop) (fun s hs => by linarith [(le_div_iff₀' m.hzDotMax).mp hs.2])
    ((continuous_transitInert m g z₁).intervalIntegrable _ _) hPP'

private lemma continuous_holdCoordPenalty (z : ℝ) (g : G) (P : EuclideanSpace ℝ (Fin m.n))
    (j : Fin m.n) :
    Continuous (fun s => m.phi j (m.normOversat j z (m.holdFlow z g s P j))) := by
  have hfn : (fun s => m.phi j (m.normOversat j z (m.holdFlow z g s P j))) = fun s => m.phi j
      (max 0 ((m.inspiredInert g z + (P j - m.inspiredInert g z) * Real.exp (-m.rateConst j * s)
        - m.ceiling j z) / m.ceiling j z)) :=
    funext fun s => by rw [m.holdFlow_apply]; rfl
  rw [hfn]
  exact ((m.hphi_lip j).continuousOn).comp_continuous (by fun_prop) fun _ => le_max_left _ _

private lemma holdRunningRisk_eq_sum (z : ℝ) (g : G) (tau : ℝ) (P : EuclideanSpace ℝ (Fin m.n)) :
    m.holdRunningRisk z g tau P = ∑ j : Fin m.n, ∫ s in (0 : ℝ)..tau,
      m.phi j (m.normOversat j z (m.holdFlow z g s P j)) := by
  have hrp (s : ℝ) : m.runningPenalty z (m.holdFlow z g s P) =
      ∑ j : Fin m.n, m.phi j (m.normOversat j z (m.holdFlow z g s P j)) := rfl
  have hd (s : ℝ) : m.continuationFlow (fun _ => m.inspiredInert g z) s P =
      m.holdFlow z g s P := rfl
  dsimp only [DecompressionModel.holdRunningRisk, DecompressionModel.continuationRunningRisk]
  simp_rw [hd, hrp]
  exact intervalIntegral.integral_finsetSum fun j _ =>
    (continuous_holdCoordPenalty m z g P j).intervalIntegrable 0 tau

/-- **State obstruction (`thm:state-obstruction`)**: clipped load `σ` is not a sufficient Markov
state even when `σ = 0`. For compartment `i`, depth `z ∈ [0, Z_max]`, feasible `g` with
`q := P_∞(g, z) > M := M_i(z)`, and `0 < τ < k_i⁻¹ log(q / (q - M))`, there exist nonnegative
states `P_minus, P_plus` with `P_minus i = 0 < P_plus i < M`, equal off `i`, and `σ = 0` for both,
such that after holding on `g` for `τ`, `holdFlow P_minus i < M` (zero clipped load and zero
compartment-`i` risk) while `holdFlow P_plus i > M` (positive clipped load and strictly higher
running risk whenever `φ_i > 0` on `(0, ∞)`). -/
theorem DecompressionModel.state_obstruction (i : Fin m.n) {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax)
    (g : G) (_hg : m.IsFeasibleGas z g) (hq : m.ceiling i z < m.inspiredInert g z)
    {tau : ℝ} (htau_pos : 0 < tau)
    (htau_lt : tau < (1 / m.rateConst i) *
      Real.log (m.inspiredInert g z / (m.inspiredInert g z - m.ceiling i z))) :
    ∃ P_minus P_plus : EuclideanSpace ℝ (Fin m.n),
      P_minus ∈ ODE.nonnegOrthant (Fin m.n) ∧ P_plus ∈ ODE.nonnegOrthant (Fin m.n) ∧
      P_minus i = 0 ∧ 0 < P_plus i ∧ P_plus i < m.ceiling i z ∧
      (∀ j, j ≠ i → P_minus j = P_plus j) ∧
      (∀ j, m.clippedLoad z P_minus j = 0) ∧ (∀ j, m.clippedLoad z P_plus j = 0) ∧
      m.holdFlow z g tau P_minus i < m.ceiling i z ∧
      m.ceiling i z < m.holdFlow z g tau P_plus i ∧
      m.clippedLoad z (m.holdFlow z g tau P_minus) i = 0 ∧
      0 < m.clippedLoad z (m.holdFlow z g tau P_plus) i ∧
      (∫ s in (0 : ℝ)..tau, m.phi i (m.normOversat i z (m.holdFlow z g s P_minus i))) = 0 ∧
      ((∀ s, 0 < s → 0 < m.phi i s) →
        0 < (∫ s in (0 : ℝ)..tau, m.phi i (m.normOversat i z (m.holdFlow z g s P_plus i))) ∧
        m.holdRunningRisk z g tau P_minus < m.holdRunningRisk z g tau P_plus) := by
  set q := m.inspiredInert g z; set M := m.ceiling i z; set k := m.rateConst i
  have hM_pos : 0 < M := m.ceiling_pos i hz.1
  have hqM_pos : 0 < q - M := sub_pos.mpr hq
  have hk_pos : 0 < k := m.rateConst_pos i
  have hexp_lt : Real.exp (k * tau) < q / (q - M) := by
    have hkt : k * tau < Real.log (q / (q - M)) := calc
      k * tau < k * ((1 / k) * Real.log (q / (q - M))) := mul_lt_mul_of_pos_left htau_lt hk_pos
      _ = Real.log (q / (q - M)) := by field_simp
    simpa only [Real.exp_log (div_pos (hM_pos.trans hq) hqM_pos)] using Real.exp_lt_exp.mpr hkt
  set L_tau := q + (M - q) * Real.exp (k * tau)
  have hL_pos : 0 < L_tau := by
    have := (lt_div_iff₀' hqM_pos).mp hexp_lt; dsimp only [L_tau]; linarith
  have hL_lt : L_tau < M := by
    have h1 := mul_lt_mul_of_neg_left (Real.one_lt_exp_iff.mpr (mul_pos hk_pos htau_pos))
      (sub_neg.mpr hq)
    dsimp only [L_tau]; linarith
  let P_minus : EuclideanSpace ℝ (Fin m.n) := 0
  let P_plus : EuclideanSpace ℝ (Fin m.n) :=
    WithLp.toLp 2 (fun j => if j = i then (L_tau + M) / 2 else 0)
  have hPp_i : P_plus i = (L_tau + M) / 2 := by simp [P_plus]
  have hPp_pos : 0 < P_plus i := by rw [hPp_i]; linarith
  have hPp_lt : P_plus i < M := by rw [hPp_i]; linarith
  have hPm_hold_le : ∀ s ∈ Set.Icc 0 tau, m.holdFlow z g s P_minus i < M := fun s hs => by
    rw [m.holdFlow_apply, show P_minus i = 0 from rfl]
    have hexp_mul : Real.exp (k * s) * Real.exp (-k * s) = 1 := by rw [← Real.exp_add]; simp
    have hmul : (q - M) * Real.exp (k * s) < q := (lt_div_iff₀' hqM_pos).mp
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hk_pos.le)).trans_lt hexp_lt)
    nlinarith [Real.exp_pos (k * s)]
  have hPp_hold : M < m.holdFlow z g tau P_plus i := by
    rw [m.holdFlow_apply]
    have hexp : Real.exp (k * tau) * Real.exp (-k * tau) = 1 := by rw [← Real.exp_add]; simp
    have hM_eq : M = q + (L_tau - q) * Real.exp (-k * tau) := by
      calc M = q + (M - q) * (Real.exp (k * tau) * Real.exp (-k * tau)) := by rw [hexp]; ring
        _ = q + (L_tau - q) * Real.exp (-k * tau) := by dsimp only [L_tau]; ring
    have hsub : L_tau - q < P_plus i - q := by dsimp only [L_tau]; rw [hPp_i]; linarith
    linarith [mul_lt_mul_of_pos_right hsub (Real.exp_pos (-k * tau))]
  have hPm_int :
      (∫ s in (0 : ℝ)..tau, m.phi i (m.normOversat i z (m.holdFlow z g s P_minus i))) = 0 := by
    suffices h : (∫ s in (0 : ℝ)..tau,
        m.phi i (m.normOversat i z (m.holdFlow z g s P_minus i))) =
        ∫ _ in (0 : ℝ)..tau, (0 : ℝ) from h.trans intervalIntegral.integral_zero
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le htau_pos.le] at hs
    have hno : m.normOversat i z (m.holdFlow z g s P_minus i) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hPm_hold_le s hs).le) hM_pos.le)
    rw [hno, m.hphi_zero i]
  refine ⟨P_minus, P_plus, fun _ => le_rfl, fun j => by
    by_cases hji : j = i
    · subst hji; exact hPp_pos.le
    · simp [P_plus, hji],
    rfl, hPp_pos, hPp_lt, fun j hj => by simp [P_minus, P_plus, hj], fun j => by
    rw [m.clippedLoad_eq_normOversat hz.1]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (m.ceiling_pos j hz.1).le) (m.ceiling_pos j hz.1).le), fun j => by
    rw [m.clippedLoad_eq_normOversat hz.1]
    by_cases hji : j = i
    · subst hji
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hPp_lt.le) hM_pos.le)
    · have h0 : P_plus j = 0 := by simp [P_plus, hji]
      rw [h0]; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (m.ceiling_pos j hz.1).le) (m.ceiling_pos j hz.1).le),
    hPm_hold_le tau ⟨htau_pos.le, le_rfl⟩, hPp_hold, by
    rw [m.clippedLoad_eq_normOversat hz.1]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hPm_hold_le tau ⟨htau_pos.le, le_rfl⟩).le) hM_pos.le), by
    rw [m.clippedLoad_eq_normOversat hz.1]
    exact lt_max_of_lt_right (div_pos (sub_pos.mpr hPp_hold) hM_pos), hPm_int, fun hphi_pos => ?_⟩
  let f : ℝ → ℝ := fun s => m.phi i (m.normOversat i z (m.holdFlow z g s P_plus i))
  have hf_cont : Continuous f := continuous_holdCoordPenalty m z g P_plus i
  have hftau : 0 < f tau := hphi_pos _ (lt_max_of_lt_right (div_pos (sub_pos.mpr hPp_hold) hM_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := tau))
    (f tau / 2) (half_pos hftau)
  set δ' := min (tau / 2) (δ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos htau_pos) (half_pos hδ_pos)
  have hsplit : ∫ s in (0 : ℝ)..tau, f s =
      (∫ s in (0 : ℝ)..(tau - δ'), f s) + ∫ s in (tau - δ')..tau, f s :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 (tau - δ'))
      (hf_cont.intervalIntegrable (tau - δ') tau)).symm
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(tau - δ'), f s := intervalIntegral.integral_nonneg
    (by linarith [min_le_left (tau / 2) (δ / 2)]) fun s _ =>
      m.hphi_nonneg i _ (m.normOversat_nonneg i z _)
  have h2 : δ' * (f tau / 2) ≤ ∫ s in (tau - δ')..tau, f s := by
    have hconst : ∫ _ in (tau - δ')..tau, (f tau / 2) = δ' * (f tau / 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_ae_restrict (by linarith [hδ'_pos])
      intervalIntegrable_const (hf_cont.intervalIntegrable (tau - δ') tau)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
    have hdist : dist s tau < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs.2, hδ_pos], by linarith [hs.1, min_le_right (tau / 2) (δ / 2)]⟩
    linarith [abs_lt.mp (by simpa [Real.dist_eq] using hδ hdist)]
  have hpos_int : 0 < ∫ s in (0 : ℝ)..tau, f s := by
    have : 0 < δ' * (f tau / 2) := mul_pos hδ'_pos (half_pos hftau)
    linarith [hsplit, h1, h2]
  refine ⟨hpos_int, ?_⟩
  rw [holdRunningRisk_eq_sum, holdRunningRisk_eq_sum]
  refine Finset.sum_lt_sum (fun j _ => ?_)
    ⟨i, Finset.mem_univ i, by simpa [f, hPm_int] using hpos_int⟩
  by_cases hji : j = i
  · subst hji; linarith
  · have hfeq : ∀ s, m.holdFlow z g s P_minus j = m.holdFlow z g s P_plus j := fun s => by
      rw [m.holdFlow_apply, m.holdFlow_apply,
        show P_minus j = P_plus j by simp [P_minus, P_plus, hji]]
    simp_rw [hfeq]; exact le_rfl

end StateObstruction

/-! ## One-Sided Monotone Enclosure Certificate -/

section EnclosureCertificate

/-- Upward risk binning `U_{Δr}(x) = Δr * ⌈x / Δr⌉`. -/
@[expose] noncomputable def upwardRiskBin (dr x : ℝ) : ℝ := dr * ↑(Int.ceil (x / dr))

/-- Definitional equality for `upwardRiskBin`. -/
theorem upwardRiskBin_def (dr x : ℝ) : upwardRiskBin dr x = dr * ↑(Int.ceil (x / dr)) := rfl

/-- `x ≤ U_{Δr}(x)` for `Δr > 0`. -/
theorem le_upwardRiskBin {dr : ℝ} (hdr : 0 < dr) (x : ℝ) : x ≤ upwardRiskBin dr x := by
  rw [upwardRiskBin, ← div_le_iff₀' hdr]; exact Int.le_ceil _

/-- `U_{Δr}(x) < x + Δr` for `Δr > 0`. -/
theorem upwardRiskBin_lt_add {dr : ℝ} (hdr : 0 < dr) (x : ℝ) : upwardRiskBin dr x < x + dr := by
  rw [upwardRiskBin]
  have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (x / dr)) hdr
  rwa [mul_add, mul_div_cancel₀ _ hdr.ne', mul_one] at h

/-- Monotonicity of `upwardRiskBin dr` for `0 ≤ dr`. -/
theorem upwardRiskBin_mono {dr : ℝ} (hdr : 0 ≤ dr) {x y : ℝ} (hxy : x ≤ y) :
    upwardRiskBin dr x ≤ upwardRiskBin dr y := by
  refine mul_le_mul_of_nonneg_left ?_ hdr
  exact_mod_cast Int.ceil_mono (div_le_div_of_nonneg_right hxy hdr)

/-- Nonnegativity of `upwardRiskBin dr x` for `dr > 0` and `0 ≤ x`. -/
theorem upwardRiskBin_nonneg {dr x : ℝ} (hdr : 0 < dr) (hx : 0 ≤ x) :
    0 ≤ upwardRiskBin dr x := hx.trans (le_upwardRiskBin hdr x)

/-- Exact unrounded tissue sequence `P_0, P_1, ..., P_m` generated by arc maps `F_j`. -/
@[expose] noncomputable def exactSeq {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => P0
  | k + 1 => if h : k < mSteps then F ⟨k, h⟩ (exactSeq F P0 k) else exactSeq F P0 k

/-- One-step recurrence for `exactSeq` at index `k < mSteps`. -/
theorem exactSeq_succ {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < mSteps) :
    exactSeq F P0 (k + 1) = F ⟨k, hk⟩ (exactSeq F P0 k) := by
  dsimp only [exactSeq]; split_ifs; rfl

/-- Upward-projected tissue sequence `P_hat_0 = Q_0(P^0)`, `P_hat_{j+1} = Q_{j+1}(F_j(P_hat_j))`. -/
@[expose] noncomputable def enclosedSeq {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : Fin (mSteps + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => Q 0 P0
  | k + 1 =>
      if h : k < mSteps then Q ⟨k + 1, Nat.succ_lt_succ h⟩ (F ⟨k, h⟩ (enclosedSeq F Q P0 k))
      else enclosedSeq F Q P0 k

/-- One-step recurrence for `enclosedSeq` at index `k < mSteps`. -/
theorem enclosedSeq_succ {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Q : Fin (mSteps + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k < mSteps) :
    enclosedSeq F Q P0 (k + 1) =
      Q ⟨k + 1, Nat.succ_lt_succ hk⟩ (F ⟨k, hk⟩ (enclosedSeq F Q P0 k)) := by
  dsimp only [enclosedSeq]; split_ifs; rfl

/-- Exact unrounded path risk `∑ j, r_j(P_j) + Ψ(P_m)`. -/
@[expose] noncomputable def exactPathRisk {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin mSteps → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ) (P0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin mSteps, r j (exactSeq F P0 j.1)) + psi (exactSeq F P0 mSteps)

/-- Definitional equality for `exactPathRisk`. -/
theorem exactPathRisk_def {n mSteps : ℕ}
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin mSteps → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ) (P0 : EuclideanSpace ℝ (Fin n)) :
    exactPathRisk F r psi P0 =
      (∑ j : Fin mSteps, r j (exactSeq F P0 j.1)) + psi (exactSeq F P0 mSteps) := rfl

/-- Upward-rounded path risk `∑ j, U_{Δr}(r_j(P_hat_j)) + U_{Δr}(Ψ(P_hat_m))`. -/
@[expose] noncomputable def enclosedPathRisk {n mSteps : ℕ} (dr : ℝ)
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin mSteps → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Fin (mSteps + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin mSteps, upwardRiskBin dr (r j (enclosedSeq F Q P0 j.1))) +
    upwardRiskBin dr (psi (enclosedSeq F Q P0 mSteps))

/-- Definitional equality for `enclosedPathRisk`. -/
theorem enclosedPathRisk_def {n mSteps : ℕ} (dr : ℝ)
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin mSteps → EuclideanSpace ℝ (Fin n) → ℝ)
    (psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Fin (mSteps + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) :
    enclosedPathRisk dr F r psi Q P0 =
      (∑ j : Fin mSteps, upwardRiskBin dr (r j (enclosedSeq F Q P0 j.1))) +
        upwardRiskBin dr (psi (enclosedSeq F Q P0 mSteps)) := rfl

/-- **Monotone enclosure certificate (`thm:cap-enclosure`)**: upward tissue projections and
upward risk rounding preserve `P_j ≤ P_hat_j` and `R ≤ R_hat`, so `R_hat ≤ ρ` certifies `R ≤ ρ`. -/
theorem cap_enclosure_certificate {n mSteps : ℕ} {dr : ℝ} (hdr : 0 < dr)
    (R_set : Set (EuclideanSpace ℝ (Fin n)))
    (F : Fin mSteps → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (r : Fin mSteps → EuclideanSpace ℝ (Fin n) → ℝ) (psi : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Fin (mSteps + 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P0 : EuclideanSpace ℝ (Fin n)) (hP0 : P0 ∈ R_set)
    (hQ_up : ∀ j P, P ∈ R_set → ∀ i, P i ≤ Q j P i)
    (hQ_mem : ∀ j P, P ∈ R_set → Q j P ∈ R_set)
    (hF_mem : ∀ j P, P ∈ R_set → F j P ∈ R_set)
    (hF_mono : ∀ j P P', P ∈ R_set → P' ∈ R_set → (∀ i, P i ≤ P' i) → ∀ i, F j P i ≤ F j P' i)
    (hr_mono : ∀ j P P', P ∈ R_set → P' ∈ R_set → (∀ i, P i ≤ P' i) → r j P ≤ r j P')
    (hpsi_mono : ∀ P P', P ∈ R_set → P' ∈ R_set → (∀ i, P i ≤ P' i) → psi P ≤ psi P') :
    (∀ k : Fin (mSteps + 1), exactSeq F P0 k.1 ∈ R_set ∧ enclosedSeq F Q P0 k.1 ∈ R_set ∧
      ∀ i, exactSeq F P0 k.1 i ≤ enclosedSeq F Q P0 k.1 i) ∧
    exactPathRisk F r psi P0 ≤ enclosedPathRisk dr F r psi Q P0 ∧
    (∀ rho : ℝ, enclosedPathRisk dr F r psi Q P0 ≤ rho → exactPathRisk F r psi P0 ≤ rho) := by
  have hseq : ∀ k : ℕ, k ≤ mSteps → exactSeq F P0 k ∈ R_set ∧ enclosedSeq F Q P0 k ∈ R_set ∧
      ∀ i, exactSeq F P0 k i ≤ enclosedSeq F Q P0 k i := by
    intro k; induction k with
    | zero => intro _; exact ⟨hP0, hQ_mem 0 P0 hP0, hQ_up 0 P0 hP0⟩
    | succ k ih =>
      intro hk; have hk_lt : k < mSteps := hk
      obtain ⟨hx_mem, hh_mem, hle⟩ := ih hk_lt.le
      refine ⟨?_, ?_, fun i => ?_⟩
      · simpa [exactSeq_succ F P0 hk_lt] using hF_mem ⟨k, hk_lt⟩ _ hx_mem
      · simpa [enclosedSeq_succ F Q P0 hk_lt] using
          hQ_mem ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ _ (hF_mem ⟨k, hk_lt⟩ _ hh_mem)
      · rw [exactSeq_succ F P0 hk_lt, enclosedSeq_succ F Q P0 hk_lt]
        exact (hF_mono ⟨k, hk_lt⟩ _ _ hx_mem hh_mem hle i).trans
          (hQ_up ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ _ (hF_mem ⟨k, hk_lt⟩ _ hh_mem) i)
  have hrisk : exactPathRisk F r psi P0 ≤ enclosedPathRisk dr F r psi Q P0 := by
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · obtain ⟨hx, hh, hle⟩ := hseq j.1 j.2.le
      exact (hr_mono j _ _ hx hh hle).trans (le_upwardRiskBin hdr _)
    · obtain ⟨hx, hh, hle⟩ := hseq mSteps le_rfl
      exact (hpsi_mono _ _ hx hh hle).trans (le_upwardRiskBin hdr _)
  exact ⟨fun k => hseq k.1 (Nat.lt_succ_iff.mp k.2), hrisk, fun _ hcap => hrisk.trans hcap⟩

/-- Instantiation of `cap_enclosure_certificate` to decompression hold-and-transit arcs. -/
theorem decompression_cap_enclosure {G : Type*} (m : DecompressionModel G) {mDepths : ℕ} {dr : ℝ}
    (hdr : 0 < dr) (z : Fin (mDepths + 1) → ℝ) (hz_nonneg : ∀ j, 0 ≤ z j)
    (hz_anti : ∀ j : Fin mDepths, z j.succ ≤ z j.castSucc)
    (gHold gTransit : Fin mDepths → G) (dwell : Fin mDepths → ℝ)
    (hdwell_nonneg : ∀ j, 0 ≤ dwell j)
    (Q : Fin (mDepths + 1) → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n))
    (hQ_up : ∀ j P, P ∈ ODE.nonnegOrthant (Fin m.n) → ∀ i, P i ≤ Q j P i)
    (hQ_mem : ∀ j P, P ∈ ODE.nonnegOrthant (Fin m.n) → Q j P ∈ ODE.nonnegOrthant (Fin m.n)) :
    let F : Fin mDepths → EuclideanSpace ℝ (Fin m.n) → EuclideanSpace ℝ (Fin m.n) :=
      fun j P => m.transitFlow (z j.castSucc) (z j.succ) (gTransit j)
        (m.holdFlow (z j.castSucc) (gHold j) (dwell j) P)
    let r : Fin mDepths → EuclideanSpace ℝ (Fin m.n) → ℝ :=
      fun j P => m.holdRunningRisk (z j.castSucc) (gHold j) (dwell j) P +
        m.transitRunningRisk (z j.castSucc) (z j.succ) (gTransit j)
          (m.holdFlow (z j.castSucc) (gHold j) (dwell j) P)
    exactPathRisk F r m.psi m.pInit ≤ enclosedPathRisk dr F r m.psi Q m.pInit := by
  intro F r
  refine (cap_enclosure_certificate hdr (ODE.nonnegOrthant (Fin m.n)) F r m.psi Q m.pInit
    m.hpInit_nonneg hQ_up hQ_mem (fun j P hP => m.transitFlow_mem_nonnegOrthant
      (hz_nonneg j.succ) (hz_anti j) (gTransit j) (m.holdFlow_mem_nonnegOrthant
        (hz_nonneg j.castSucc) (gHold j) (hdwell_nonneg j) hP))
    (fun j P P' _ _ hle i => m.transitFlow_mono (hz_anti j) (gTransit j)
      (m.holdFlow_mono (z j.castSucc) (gHold j) (hdwell_nonneg j) hle) i)
    (fun j P P' _ _ hle => add_le_add (m.holdRunningRisk_mono (hz_nonneg j.castSucc) (gHold j)
      (hdwell_nonneg j) hle) (m.transitRunningRisk_mono (hz_nonneg j.succ) (hz_anti j)
      (gTransit j) (m.holdFlow_mono (z j.castSucc) (gHold j) (hdwell_nonneg j) hle)))
    (fun P P' hP _ hle => m.hpsi_mono P P' hP hle)).2.1

end EnclosureCertificate

end Papers.arxiv_2510_17551
end
