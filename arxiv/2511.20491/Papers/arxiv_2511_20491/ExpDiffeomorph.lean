module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Covering.ProperHomeomorph
public import Papers.arxiv_2511_20491.ConjugatePoints
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Diffeomorphism Property of the Riemannian Exponential Map

Formalization of Section 5 (Proposition 2, lines 205–285) of Yu. Sachkov,
*"Family of Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`): smooth manifold
carriers `ExpDomainN` and `openTargetD`, **Proposition 2(1)** (`expTauRaw_mem_expTargetSet`,
`expTauRaw_sq_add_sq`), loop formula at `τ = π` (`expTauRaw_pi`), monotonicity and solvability of
`heisenbergProfile`, **Proposition 2(2)** (`expNDiffeomorph`), and slab injectivity/image.

## Main declarations

- `ExpDomainN`, `openTargetD`, `expTauRaw`, `expMapND`, `expTauRaw_mem_expTargetSet`.
- `heisenbergProfile`, `existsUnique_heisenbergProfile_eq`, `expNDiffeomorph`,
  `existsUnique_mem_N_expEpsCircle_eq`, `isProperMap_expMapND`, `isCoveringMap_expMapND`.

## Source correspondence

- `riem_heis.tex`, Section 5 (Proposition 2 / *Предложение 2*).
-/

public section

open Filter Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-- Period positivity `0 < 2π` equipping `AddCircle (2 * Real.pi)` with its smooth manifold
structure from `TauCeti.Geometry.Manifold.Instances.AddCircle`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma one_sub_cos_eq (w : ℝ) : 1 - Real.cos w = 2 * Real.sin (w / 2) ^ 2 := by
  have h := Real.cos_two_mul' (w / 2); rw [show 2 * (w / 2) = w by ring] at h
  linarith [Real.cos_sq_add_sin_sq (w / 2)]

private lemma sin_eq_two_mul_half (w : ℝ) :
    Real.sin w = 2 * Real.sin (w / 2) * Real.cos (w / 2) := by
  have h := Real.sin_two_mul (w / 2); rwa [show 2 * (w / 2) = w by ring] at h

/-! ### 1. Domain `N`, Target `D`, and Polar Coordinates -/

/-- Open polar-angle interval `(0, π/2) ⊆ ℝ` as an open submanifold. -/
@[nolint defsWithUnderscore]
def openThetaInterval : Opens ℝ := ⟨Ioo 0 (Real.pi / 2), isOpen_Ioo⟩
theorem openThetaInterval_def : openThetaInterval = ⟨Ioo 0 (Real.pi / 2), isOpen_Ioo⟩ := by rfl
@[simp] theorem coe_openThetaInterval : (openThetaInterval : Set ℝ) = Ioo 0 (Real.pi / 2) := by rfl
@[simp] theorem mem_openThetaInterval_iff {θ : ℝ} :
    θ ∈ openThetaInterval ↔ θ ∈ Ioo 0 (Real.pi / 2) := by rfl

/-- Open rescaled-time interval `(0, 2π) ⊆ ℝ` as an open submanifold. -/
@[nolint defsWithUnderscore]
def openTauInterval : Opens ℝ := ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩
theorem openTauInterval_def : openTauInterval = ⟨Ioo 0 (2 * Real.pi), isOpen_Ioo⟩ := by rfl
@[simp] theorem coe_openTauInterval : (openTauInterval : Set ℝ) = Ioo 0 (2 * Real.pi) := by rfl
@[simp] theorem mem_openTauInterval_iff {τ : ℝ} :
    τ ∈ openTauInterval ↔ τ ∈ Ioo 0 (2 * Real.pi) := by rfl

/-- Smooth preimage manifold `N = (0, π/2) × ℝ/(2πℤ) × (0, 2π)`. -/
@[nolint defsWithUnderscore]
abbrev ExpDomainN : Type := openThetaInterval × AddCircle (2 * Real.pi) × openTauInterval

/-- Target set `D = {(x, y, z) ∈ ℝ³ | x² + y² > 0 ∧ z > 0}`. -/
@[nolint defsWithUnderscore]
def expTargetSet : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2.1 ^ 2 ∧ 0 < q.2.2}
theorem expTargetSet_def :
    expTargetSet = {q : ℝ × ℝ × ℝ | 0 < q.1 ^ 2 + q.2.1 ^ 2 ∧ 0 < q.2.2} := by rfl
@[simp] theorem mem_expTargetSet_iff {q : ℝ × ℝ × ℝ} :
    q ∈ expTargetSet ↔ 0 < q.1 ^ 2 + q.2.1 ^ 2 ∧ 0 < q.2.2 := by rfl

/-- Openness of `expTargetSet ⊆ ℝ³`. -/
theorem isOpen_expTargetSet : IsOpen expTargetSet :=
  (isOpen_lt continuous_const
    ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

/-- Smooth open target submanifold `D ⊆ ℝ³`. -/
@[nolint defsWithUnderscore]
def openTargetD : Opens (ℝ × ℝ × ℝ) := ⟨expTargetSet, isOpen_expTargetSet⟩
theorem openTargetD_def : openTargetD = ⟨expTargetSet, isOpen_expTargetSet⟩ := by rfl
@[simp] theorem coe_openTargetD : (openTargetD : Set (ℝ × ℝ × ℝ)) = expTargetSet := by rfl
@[simp] theorem mem_openTargetD_iff {q : ℝ × ℝ × ℝ} : q ∈ openTargetD ↔ q ∈ expTargetSet := by rfl

/-- Exponential map in `(θ, φ, τ)` coordinates with `t = ε τ / sin θ`. -/
@[nolint defsWithUnderscore]
def expTauRaw (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (τ : ℝ) : ℝ × ℝ × ℝ :=
  expEpsCircle ε θ φ (ε * τ / Real.sin θ)
theorem expTauRaw_def (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (τ : ℝ) :
    expTauRaw ε θ φ τ = expEpsCircle ε θ φ (ε * τ / Real.sin θ) := by rfl

/-- Explicit half-angle polar coordinate representation of `expTauRaw` for `ε ≠ 0`, `sin θ ≠ 0`. -/
theorem expTauRaw_coe_eq_polar {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ τ : ℝ) :
    expTauRaw ε θ (φ : AddCircle (2 * Real.pi)) τ =
      (2 * ε * (Real.cos θ / Real.sin θ) * Real.sin (τ / 2) * Real.cos (φ + τ / 2),
        2 * ε * (Real.cos θ / Real.sin θ) * Real.sin (τ / 2) * Real.sin (φ + τ / 2),
        ε ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 * (τ - Real.sin τ) / 2 + ε ^ 2 * τ) := by
  rw [expTauRaw_def, expEpsCircle_coe, expEps_of_sin_ne_zero hε hsin]
  have htau : Real.sin θ / ε * (ε * τ / Real.sin θ) = τ := by field_simp [hε, hsin]
  have hc : Real.cos τ - 1 = -2 * Real.sin (τ / 2) ^ 2 := by linarith [one_sub_cos_eq τ]
  have h1 : 1 - ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.cos θ ^ 2 := by
    rw [show ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.sin θ ^ 2 by field_simp [hε]]
    linarith [Real.cos_sq_add_sin_sq θ]
  rw [htau, sin_eq_two_mul_half τ, hc, h1, Real.cos_add, Real.sin_add]
  ext <;> dsimp only <;> field_simp [hε, hsin] <;> ring

/-- Evaluation of `expTauRaw` at half-period `τ = π` (`ε ≠ 0`, `sin θ ≠ 0`). -/
theorem expTauRaw_pi {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    expTauRaw ε θ (φ : AddCircle (2 * Real.pi)) Real.pi =
      (-2 * ε * (Real.cos θ / Real.sin θ) * Real.sin φ,
        2 * ε * (Real.cos θ / Real.sin θ) * Real.cos φ,
        Real.pi * ε ^ 2 * (1 + Real.sin θ ^ 2) / (2 * Real.sin θ ^ 2)) := by
  rw [expTauRaw_coe_eq_polar hε hsin, Real.sin_pi_div_two, Real.sin_pi, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
  rw [div_pow, Real.cos_sq']; field_simp [hsin]; ring

/-- Horizontal squared radius formula `(expTauRaw ε θ φ τ)_x² + (expTauRaw ε θ φ τ)_y² =
2 ε² (cos θ / sin θ)² (1 - cos τ)`. -/
theorem expTauRaw_sq_add_sq {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) (τ : ℝ) :
    (expTauRaw ε θ φ τ).1 ^ 2 + (expTauRaw ε θ φ τ).2.1 ^ 2 =
      2 * ε ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 * (1 - Real.cos τ) := by
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    rw [expTauRaw_coe_eq_polar hε hsin]; dsimp only; rw [one_sub_cos_eq]
    linear_combination 4 * ε ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 * Real.sin (τ / 2) ^ 2 *
      Real.cos_sq_add_sin_sq (φ₀ + τ / 2)

/-- Image containment `expTauRaw ε θ φ τ ∈ expTargetSet` for `ε > 0`, `θ ∈ (0, π/2)`,
`τ ∈ (0, 2π)`. -/
theorem expTauRaw_mem_expTargetSet {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (φ : AddCircle (2 * Real.pi)) {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    expTauRaw ε θ φ τ ∈ expTargetSet := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsh : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
  refine mem_expTargetSet_iff.mpr ⟨?_, ?_⟩
  · rw [expTauRaw_sq_add_sq hε.ne' hsin.ne' φ τ, one_sub_cos_eq]; positivity
  · induction φ using QuotientAddGroup.induction_on with
    | H φ₀ =>
      rw [expTauRaw_coe_eq_polar hε.ne' hsin.ne']; dsimp only
      exact add_pos (div_pos (mul_pos (mul_pos (sq_pos_of_pos hε)
        (sq_pos_of_pos (div_pos hcos hsin))) (sub_pos.mpr (Real.sin_lt hτ.1))) zero_lt_two)
        (mul_pos (sq_pos_of_pos hε) hτ.1)

/-- Restricted exponential map `Exp : N → D` between `ExpDomainN` and `openTargetD`. -/
@[nolint defsWithUnderscore]
def expMapND (ε : ℝ) (hε : 0 < ε) (p : ExpDomainN) : openTargetD :=
  ⟨expTauRaw ε p.1.1 p.2.1 p.2.2.1, mem_openTargetD_iff.mpr
    (expTauRaw_mem_expTargetSet hε (mem_openThetaInterval_iff.mp p.1.2) p.2.1
      (mem_openTauInterval_iff.mp p.2.2.2))⟩

theorem expMapND_def (ε : ℝ) (hε : 0 < ε) (p : ExpDomainN) :
    expMapND ε hε p = ⟨expTauRaw ε p.1.1 p.2.1 p.2.2.1, mem_openTargetD_iff.mpr
      (expTauRaw_mem_expTargetSet hε (mem_openThetaInterval_iff.mp p.1.2) p.2.1
        (mem_openTauInterval_iff.mp p.2.2.2))⟩ := by rfl

@[simp] theorem coe_expMapND (ε : ℝ) (hε : 0 < ε) (p : ExpDomainN) :
    (expMapND ε hε p : ℝ × ℝ × ℝ) = expTauRaw ε p.1.1 p.2.1 p.2.2.1 := by rfl

/-! ### 2. Heisenberg Vertical Profile Function `heisenbergProfile` -/

/-- Vertical profile `heisenbergProfile τ = (τ - sin τ) / (8 sin²(τ / 2))`. -/
@[nolint defsWithUnderscore]
def heisenbergProfile (τ : ℝ) : ℝ := (τ - Real.sin τ) / (8 * Real.sin (τ / 2) ^ 2)

theorem heisenbergProfile_def (τ : ℝ) :
    heisenbergProfile τ = (τ - Real.sin τ) / (8 * Real.sin (τ / 2) ^ 2) := by rfl

@[simp] theorem heisenbergProfile_zero : heisenbergProfile 0 = 0 := by simp [heisenbergProfile_def]

@[simp] theorem heisenbergProfile_neg (τ : ℝ) :
    heisenbergProfile (-τ) = -heisenbergProfile τ := by
  rw [heisenbergProfile_def, heisenbergProfile_def, show -τ / 2 = -(τ / 2) by ring, Real.sin_neg,
    Real.sin_neg]; ring

/-- Positivity `0 < heisenbergProfile τ` on `(0, 2π)`. -/
theorem heisenbergProfile_pos {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    0 < heisenbergProfile τ := by
  have hs : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
  rw [heisenbergProfile_def]; exact div_pos (sub_pos.mpr (Real.sin_lt hτ.1)) (by positivity)

/-- Global analytic quotient representation `heisenbergProfile τ = subSinDivSq τ / (2 sinc(τ/2)²)`
removing the coordinate singularity at `τ = 0`. -/
theorem heisenbergProfile_eq_subSinDivSq_div_sinc (τ : ℝ) :
    heisenbergProfile τ = subSinDivSq τ / (2 * Real.sinc (τ / 2) ^ 2) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  · rw [heisenbergProfile_def, subSinDivSq_of_ne_zero hτ,
      Real.sinc_of_ne_zero (div_ne_zero hτ two_ne_zero)]
    rcases eq_or_ne (Real.sin (τ / 2)) 0 with hs0 | hs0
    · simp [hs0]
    · field_simp [hτ, hs0]; ring

private lemma sinc_half_pos_of_abs_lt {τ : ℝ} (hτ : |τ| < 2 * Real.pi) :
    0 < Real.sinc (τ / 2) := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hp : 0 < (-τ) / 2 := by linarith
    rw [show τ / 2 = -((-τ) / 2) by ring, Real.sinc_neg, Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.mp hτ).1])) hp
  · simp
  · have hp : 0 < τ / 2 := by linarith
    rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [(abs_lt.mp hτ).2])) hp

/-- Continuity of `heisenbergProfile` on `(-2π, 2π)`. -/
theorem continuousOn_heisenbergProfile :
    ContinuousOn heisenbergProfile (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := by
  refine ContinuousOn.congr ?_ fun τ _ ↦ heisenbergProfile_eq_subSinDivSq_div_sinc τ
  refine ContinuousOn.div contDiff_subSinDivSq.continuous.continuousOn
    (continuous_const.continuousOn.mul
      ((contDiff_sinc.continuous.comp (by fun_prop)).pow 2).continuousOn) fun τ hτ ↦ ?_
  have hs := sinc_half_pos_of_abs_lt (abs_lt.mpr hτ); positivity

/-- Right-hand limit `heisenbergProfile τ → 0` as `τ → 0⁺`. -/
theorem tendsto_heisenbergProfile_zero : Tendsto heisenbergProfile (𝓝[>] 0) (𝓝 0) := by
  have hmem : (0 : ℝ) ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  simpa only [heisenbergProfile_zero] using
    (continuousOn_heisenbergProfile.continuousAt (isOpen_Ioo.mem_nhds hmem)).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Strict monotonicity of `heisenbergProfile` on `(0, 2π)`. -/
theorem strictMonoOn_heisenbergProfile : StrictMonoOn heisenbergProfile (Ioo 0 (2 * Real.pi)) := by
  let k : ℝ → ℝ := fun s ↦ (s - Real.sin s * Real.cos s) / (4 * Real.sin s ^ 2)
  have hk_eq : ∀ τ, heisenbergProfile τ = k (τ / 2) := fun τ ↦ by
    dsimp [k]; rw [heisenbergProfile_def, sin_eq_two_mul_half]; ring
  have hk_mono : StrictMonoOn k (Ioo 0 Real.pi) := by
    have hk_cont : ContinuousOn k (Ioo 0 Real.pi) := ContinuousOn.div (by fun_prop) (by fun_prop)
      fun s hs ↦ mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne')
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) hk_cont fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have hnum : HasDerivAt (fun u : ℝ ↦ u - Real.sin u * Real.cos u)
        (1 - (Real.cos s * Real.cos s + Real.sin s * (-Real.sin s))) s :=
      (hasDerivAt_id s).sub ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s))
    have hden : HasDerivAt (fun u : ℝ ↦ 4 * Real.sin u ^ 2) (8 * Real.sin s * Real.cos s) s :=
      (((Real.hasDerivAt_sin s).pow 2).const_mul 4).congr_deriv (by simp; ring)
    have hd : HasDerivAt k _ s := hnum.div hden (by positivity)
    rw [hd.deriv, show (1 - (Real.cos s * Real.cos s + Real.sin s * -Real.sin s)) *
      (4 * Real.sin s ^ 2) - (s - Real.sin s * Real.cos s) * (8 * Real.sin s * Real.cos s) =
      8 * Real.sin s * (Real.sin s - s * Real.cos s) by
        linear_combination 4 * Real.sin s ^ 2 * Real.cos_sq_add_sin_sq s]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr (mul_cos_lt_sin_of_mem_Ioo hs)))
      (by positivity)
  intro a ha b hb hab; rw [hk_eq a, hk_eq b]
  exact hk_mono ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩
    (by linarith)

/-- Strict monotonicity of `heisenbergProfile` on `(-2π, 2π)`. -/
theorem strictMonoOn_heisenbergProfile_symm :
    StrictMonoOn heisenbergProfile (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := by
  intro a ha b hb hab
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hna : -a ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith [ha.1]⟩
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hnb : -b ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith, by linarith [hb.1]⟩
      have hlt := strictMonoOn_heisenbergProfile hnb hna (by linarith)
      rw [heisenbergProfile_neg, heisenbergProfile_neg] at hlt; linarith
    · have hp := heisenbergProfile_pos hna; rw [heisenbergProfile_neg] at hp; simpa using hp
    · have hp := heisenbergProfile_pos hna; rw [heisenbergProfile_neg] at hp
      linarith [heisenbergProfile_pos ⟨hb_pos, hb.2⟩]
  · rw [heisenbergProfile_zero]; exact heisenbergProfile_pos ⟨hab, hb.2⟩
  · exact strictMonoOn_heisenbergProfile ⟨ha_pos, ha.2⟩ ⟨ha_pos.trans hab, hb.2⟩ hab

/-- Left-hand limit `heisenbergProfile τ → +∞` as `τ → (2π)⁻`. -/
theorem tendsto_heisenbergProfile_two_pi :
    Tendsto heisenbergProfile (𝓝[<] (2 * Real.pi)) atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  set M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hden_lim : Tendsto (fun τ : ℝ ↦ 8 * Real.sin (τ / 2) ^ 2) (𝓝[<] (2 * Real.pi)) (𝓝 0) := by
    have h0 : 8 * Real.sin (2 * Real.pi / 2) ^ 2 = 0 := by
      rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]; ring
    have hc : Continuous fun τ : ℝ ↦ 8 * Real.sin (τ / 2) ^ 2 := by fun_prop
    exact h0 ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hden_lim.eventually (gt_mem_nhds (div_pos Real.pi_pos hM)),
    Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi)] with τ hsmall hτ
  have hs : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hτ.1]) (by linarith [hτ.2])
  have hsin_neg : Real.sin τ < 0 := by
    rw [show τ = (τ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    linarith [Real.sin_pos_of_pos_of_lt_pi (x := τ - Real.pi) (by linarith [hτ.1])
      (by linarith [hτ.2])]
  have hlt : M * (8 * Real.sin (τ / 2) ^ 2) < τ - Real.sin τ :=
    (mul_lt_mul_of_pos_left hsmall hM).trans (by rw [mul_div_cancel₀ _ hM.ne']; linarith [hτ.1])
  rw [heisenbergProfile_def]
  exact (le_max_left B 1).trans ((le_div_iff₀ (by positivity)).mpr hlt.le)

/-- Unique solvability of `R² * heisenbergProfile τ + ε² * τ = z` on `(0, 2π)` for `R, z > 0`. -/
theorem existsUnique_heisenbergProfile_eq {R z : ℝ} (ε : ℝ) (hR : 0 < R) (hz : 0 < z) :
    ∃! τ, τ ∈ Ioo 0 (2 * Real.pi) ∧ R ^ 2 * heisenbergProfile τ + ε ^ 2 * τ = z := by
  let Φ : ℝ → ℝ := fun τ ↦ R ^ 2 * heisenbergProfile τ + ε ^ 2 * τ
  have hΦ_mono : StrictMonoOn Φ (Ioo 0 (2 * Real.pi)) := fun a ha b hb hab ↦ by
    dsimp [Φ]; linarith [mul_lt_mul_of_pos_left (strictMonoOn_heisenbergProfile ha hb hab)
      (sq_pos_of_pos hR), mul_le_mul_of_nonneg_left hab.le (sq_nonneg ε)]
  have hΦ_lim0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    simpa [Φ] using (tendsto_const_nhds (x := R ^ 2).mul tendsto_heisenbergProfile_zero).add
      (((continuous_const.mul continuous_id).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds)
  obtain ⟨a, ha_lt, ha_Ioo⟩ := ((hΦ_lim0.eventually (gt_mem_nhds hz)).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  obtain ⟨b, hb_gt, hb_Ioo⟩ := (((Filter.tendsto_atTop.mp
    (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hR) tendsto_heisenbergProfile_two_pi) z).and
    (Ioo_mem_nhdsLT (by linarith [ha_Ioo.2, Real.pi_pos] : a < 2 * Real.pi)))).exists
  have hcont : ContinuousOn Φ (Icc a b) :=
    (continuous_const.continuousOn.mul (continuousOn_heisenbergProfile.mono
      fun u (hu : u ∈ Icc a b) ↦ ⟨by linarith [ha_Ioo.1, hu.1, Real.pi_pos],
        lt_of_le_of_lt hu.2 hb_Ioo.2⟩)).add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨τ, hτ_Icc, hΦτ⟩ := intermediate_value_Icc hb_Ioo.1.le hcont ⟨ha_lt.le, by
    dsimp [Φ]; linarith [hb_gt, mul_nonneg (sq_nonneg ε) (ha_Ioo.1.trans hb_Ioo.1).le]⟩
  have hτ : τ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨lt_of_lt_of_le ha_Ioo.1 hτ_Icc.1, lt_of_le_of_lt hτ_Icc.2 hb_Ioo.2⟩
  exact ⟨τ, ⟨hτ, hΦτ⟩, fun τ' ⟨hτ', hΦτ'⟩ ↦ hΦ_mono.injOn hτ' hτ (hΦτ'.trans hΦτ.symm)⟩

/-! ### 3. Bijectivity, Smooth Local Diffeomorphism, and Proposition 2(2) -/

private lemma expTauRaw_snd_snd_eq_profile {ε : ℝ} (hε : ε ≠ 0) {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (φ : AddCircle (2 * Real.pi)) {τ : ℝ} (hτ : Real.sin (τ / 2) ≠ 0) :
    (expTauRaw ε θ φ τ).2.2 =
      ((expTauRaw ε θ φ τ).1 ^ 2 + (expTauRaw ε θ φ τ).2.1 ^ 2) * heisenbergProfile τ +
        ε ^ 2 * τ := by
  rw [expTauRaw_sq_add_sq hε hsin φ τ]
  induction φ using QuotientAddGroup.induction_on with
  | H φ₀ =>
    rw [expTauRaw_coe_eq_polar hε hsin, heisenbergProfile_def]; dsimp only
    rw [one_sub_cos_eq]; field_simp [hτ]; ring

private lemma expTauRaw_polar_radius {ε : ℝ} (hε : 0 < ε) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (φ : AddCircle (2 * Real.pi)) {τ : ℝ} (hτ : τ ∈ Ioo 0 (2 * Real.pi)) :
    2 * ε * (Real.cos θ / Real.sin θ) * Real.sin (τ / 2) =
      Real.sqrt ((expTauRaw ε θ φ τ).1 ^ 2 + (expTauRaw ε θ φ τ).2.1 ^ 2) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsh : 0 < Real.sin (τ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hτ.1]) (by linarith [hτ.2])
  rw [expTauRaw_sq_add_sq hε.ne' hsin.ne' φ τ, one_sub_cos_eq,
    show 2 * ε ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 * (2 * Real.sin (τ / 2) ^ 2) =
      (2 * ε * (Real.cos θ / Real.sin θ) * Real.sin (τ / 2)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private lemma addCircle_eq_of_cos_sin_add {φ₁ φ₂ c : ℝ}
    (hc : Real.cos (φ₁ + c) = Real.cos (φ₂ + c)) (hs : Real.sin (φ₁ + c) = Real.sin (φ₂ + c)) :
    (φ₁ : AddCircle (2 * Real.pi)) = (φ₂ : AddCircle (2 * Real.pi)) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩

/-- Global bijectivity of `expMapND ε hε : ExpDomainN → openTargetD`. -/
theorem bijective_expMapND (ε : ℝ) (hε : 0 < ε) : Function.Bijective (expMapND ε hε) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun q ↦ ?_⟩
  · have hq : expTauRaw ε p₁.1.1 p₁.2.1 p₁.2.2.1 = expTauRaw ε p₂.1.1 p₂.2.1 p₂.2.2.1 :=
      congrArg Subtype.val hp
    have hθ1 := mem_openThetaInterval_iff.mp p₁.1.2
    have hθ2 := mem_openThetaInterval_iff.mp p₂.1.2
    have hτ1 := mem_openTauInterval_iff.mp p₁.2.2.2
    have hτ2 := mem_openTauInterval_iff.mp p₂.2.2.2
    let q₀ := expTauRaw ε p₁.1.1 p₁.2.1 p₁.2.2.1
    have hq₀ : q₀ ∈ expTargetSet := mem_openTargetD_iff.mp (expMapND ε hε p₁).2
    set R := Real.sqrt (q₀.1 ^ 2 + q₀.2.1 ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hq₀.1
    have hR_sq : R ^ 2 = q₀.1 ^ 2 + q₀.2.1 ^ 2 := Real.sq_sqrt hq₀.1.le
    have hsin1 := Real.sin_pos_of_pos_of_lt_pi hθ1.1 (by linarith [hθ1.2, Real.pi_pos])
    have hsin2 := Real.sin_pos_of_pos_of_lt_pi hθ2.1 (by linarith [hθ2.2, Real.pi_pos])
    have hsh1 := Real.sin_pos_of_pos_of_lt_pi (x := p₁.2.2.1 / 2) (by linarith [hτ1.1])
      (by linarith [hτ1.2])
    have hsh2 := Real.sin_pos_of_pos_of_lt_pi (x := p₂.2.2.1 / 2) (by linarith [hτ2.1])
      (by linarith [hτ2.2])
    have hz1 : R ^ 2 * heisenbergProfile p₁.2.2.1 + ε ^ 2 * p₁.2.2.1 = q₀.2.2 := by
      rw [hR_sq]; exact (expTauRaw_snd_snd_eq_profile hε.ne' hsin1.ne' p₁.2.1 hsh1.ne').symm
    have hz2 : R ^ 2 * heisenbergProfile p₂.2.2.1 + ε ^ 2 * p₂.2.2.1 = q₀.2.2 := by
      rw [hR_sq, show q₀ = expTauRaw ε p₂.1.1 p₂.2.1 p₂.2.2.1 from hq]
      exact (expTauRaw_snd_snd_eq_profile hε.ne' hsin2.ne' p₂.2.1 hsh2.ne').symm
    obtain ⟨_, _, huniq_tau⟩ := existsUnique_heisenbergProfile_eq ε hR_pos hq₀.2
    have hτ_eq : p₁.2.2.1 = p₂.2.2.1 :=
      (huniq_tau p₁.2.2.1 ⟨hτ1, hz1⟩).trans (huniq_tau p₂.2.2.1 ⟨hτ2, hz2⟩).symm
    have hrad1 := expTauRaw_polar_radius hε hθ1 p₁.2.1 hτ1
    have hrad2 : 2 * ε * (Real.cos p₂.1.1 / Real.sin p₂.1.1) * Real.sin (p₁.2.2.1 / 2) = R := by
      rw [hτ_eq]; simpa [R, q₀, hq] using expTauRaw_polar_radius hε hθ2 p₂.2.1 hτ2
    have hcot : Real.cos p₁.1.1 / Real.sin p₁.1.1 = Real.cos p₂.1.1 / Real.sin p₂.1.1 :=
      mul_left_cancel₀ (by positivity : 2 * ε ≠ 0)
        (mul_right_cancel₀ hsh1.ne' (hrad1.trans hrad2.symm))
    have htan : Real.tan p₁.1.1 = Real.tan p₂.1.1 := by
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      simpa [inv_div] using congrArg Inv.inv hcot
    have hθ_eq : p₁.1.1 = p₂.1.1 := by
      rw [← Real.arctan_tan (by linarith [hθ1.1, Real.pi_pos]) hθ1.2,
        ← Real.arctan_tan (by linarith [hθ2.1, Real.pi_pos]) hθ2.2, htan]
    have hφ_eq : p₁.2.1 = p₂.2.1 := by
      obtain ⟨φ₁, hφ₁⟩ := QuotientAddGroup.mk_surjective p₁.2.1
      obtain ⟨φ₂, hφ₂⟩ := QuotientAddGroup.mk_surjective p₂.2.1
      rw [← hφ₁, ← hφ₂] at hq ⊢
      rw [← hθ_eq, ← hτ_eq, expTauRaw_coe_eq_polar hε.ne' hsin1.ne',
        expTauRaw_coe_eq_polar hε.ne' hsin1.ne', hrad1] at hq
      exact addCircle_eq_of_cos_sin_add (mul_left_cancel₀ hR_pos.ne' (congrArg Prod.fst hq))
        (mul_left_cancel₀ hR_pos.ne' (congrArg (Prod.fst ∘ Prod.snd) hq))
    exact Prod.ext (Subtype.ext hθ_eq) (Prod.ext hφ_eq (Subtype.ext hτ_eq))
  · have hq : q.1 ∈ expTargetSet := mem_openTargetD_iff.mp q.2
    set R := Real.sqrt (q.1.1 ^ 2 + q.1.2.1 ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hq.1
    have hR_sq : R ^ 2 = q.1.1 ^ 2 + q.1.2.1 ^ 2 := Real.sq_sqrt hq.1.le
    obtain ⟨τ, ⟨hτ_mem, hz⟩, _⟩ := existsUnique_heisenbergProfile_eq ε hR_pos hq.2
    have hsh := Real.sin_pos_of_pos_of_lt_pi (x := τ / 2) (by linarith [hτ_mem.1])
      (by linarith [hτ_mem.2])
    set u := 2 * ε * Real.sin (τ / 2) / R
    set θ := Real.arctan u
    have hθ_mem : θ ∈ Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.mpr (by positivity), Real.arctan_lt_pi_div_two u⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])
    have hcot : Real.cos θ / Real.sin θ = R / (2 * ε * Real.sin (τ / 2)) := by
      have hinv := congrArg Inv.inv (Real.tan_eq_sin_div_cos θ ▸ Real.tan_arctan u)
      dsimp only [u] at hinv; simpa [inv_div] using hinv
    have hrad : 2 * ε * (Real.cos θ / Real.sin θ) * Real.sin (τ / 2) = R := by
      rw [hcot]; field_simp [hε.ne', hsh.ne']
    set zc : ℂ := ((q.1.1 / R : ℝ) : ℂ) + ((q.1.2.1 / R : ℝ) : ℂ) * Complex.I
    have hzc_norm : ‖zc‖ = 1 := by
      rw [Complex.norm_def, show Complex.normSq zc = (q.1.1 / R) ^ 2 + (q.1.2.1 / R) ^ 2 by
        simp [zc, Complex.normSq_apply, sq], div_pow, div_pow, ← add_div, ← hR_sq,
        div_self (pow_ne_zero 2 hR_pos.ne'), Real.sqrt_one]
    have hzc_ne : zc ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hzc_norm; norm_num at hzc_norm
    set φ₀ := Complex.arg zc - τ / 2
    refine ⟨(⟨θ, mem_openThetaInterval_iff.mpr hθ_mem⟩, (φ₀ : AddCircle (2 * Real.pi)),
      ⟨τ, mem_openTauInterval_iff.mpr hτ_mem⟩), Subtype.ext ?_⟩
    rw [coe_expMapND, expTauRaw_coe_eq_polar hε.ne' hsin.ne', hrad,
      show φ₀ + τ / 2 = Complex.arg zc by dsimp [φ₀]; ring]
    have hcos_arg : Real.cos (Complex.arg zc) = q.1.1 / R := by
      have h := Complex.cos_arg hzc_ne; rwa [show zc.re = q.1.1 / R by simp [zc], hzc_norm,
        div_one] at h
    have hsin_arg : Real.sin (Complex.arg zc) = q.1.2.1 / R := by
      have h := Complex.sin_arg zc; rwa [show zc.im = q.1.2.1 / R by simp [zc], hzc_norm,
        div_one] at h
    rw [hcos_arg, hsin_arg]
    refine Prod.ext (mul_div_cancel₀ _ hR_pos.ne') (Prod.ext (mul_div_cancel₀ _ hR_pos.ne') ?_)
    exact (by rw [hcot, heisenbergProfile_def]; field_simp [hε.ne', hsh.ne']; ring :
      ε ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 * (τ - Real.sin τ) / 2 + ε ^ 2 * τ =
        R ^ 2 * heisenbergProfile τ + ε ^ 2 * τ).trans hz

/-- Unique geodesic preimage in `(θ, φ, t)` coordinates on `expTargetSet` before the first
conjugate time. -/
theorem existsUnique_mem_N_expEpsCircle_eq {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ expTargetSet) :
    ∃! p : ℝ × AddCircle (2 * Real.pi) × ℝ,
      (p.1 ∈ Ioo 0 (Real.pi / 2) ∧ p.2.2 ∈ Ioo 0 (2 * Real.pi * ε / Real.sin p.1)) ∧
        expEpsCircle ε p.1 p.2.1 p.2.2 = q := by
  obtain ⟨p₀, hp₀⟩ := (bijective_expMapND ε hε).2 ⟨q, mem_openTargetD_iff.mpr hq⟩
  have hθ₀ := mem_openThetaInterval_iff.mp p₀.1.2
  have hτ₀ := mem_openTauInterval_iff.mp p₀.2.2.2
  have hsin₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (by linarith [hθ₀.2, Real.pi_pos])
  set t₀ := ε * p₀.2.2.1 / Real.sin p₀.1.1
  have ht₀ : t₀ ∈ Ioo 0 (2 * Real.pi * ε / Real.sin p₀.1.1) :=
    ⟨div_pos (mul_pos hε hτ₀.1) hsin₀,
      (div_lt_div_iff_of_pos_right hsin₀).mpr (by nlinarith [hτ₀.2])⟩
  refine ⟨(p₀.1.1, p₀.2.1, t₀), ⟨⟨hθ₀, ht₀⟩, ?_⟩, fun p ⟨⟨hθ, ht⟩, heq⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val hp₀; rwa [coe_expMapND, expTauRaw_def] at hval
  · have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    set τ := Real.sin p.1 * p.2.2 / ε
    have hτ : τ ∈ Ioo 0 (2 * Real.pi) := ⟨div_pos (mul_pos hsin ht.1) hε, by
      dsimp [τ]; rw [div_lt_iff₀ hε]; linarith [(lt_div_iff₀ hsin).mp ht.2]⟩
    have ht_eq : ε * τ / Real.sin p.1 = p.2.2 := by dsimp [τ]; field_simp [hε.ne', hsin.ne']
    let p_N : ExpDomainN :=
      (⟨p.1, mem_openThetaInterval_iff.mpr hθ⟩, p.2.1, ⟨τ, mem_openTauInterval_iff.mpr hτ⟩)
    have hp_N : expMapND ε hε p_N = ⟨q, mem_openTargetD_iff.mpr hq⟩ := by
      apply Subtype.ext; rw [coe_expMapND, expTauRaw_def, ht_eq]; exact heq
    have heq_N := (bijective_expMapND ε hε).1 (hp_N.trans hp₀.symm)
    have h1 : p.1 = p₀.1.1 := congrArg (fun x : ExpDomainN ↦ x.1.1) heq_N
    have h3 : τ = p₀.2.2.1 := congrArg (fun x : ExpDomainN ↦ x.2.2.1) heq_N
    exact Prod.ext h1 (Prod.ext (congrArg (fun x : ExpDomainN ↦ x.2.1) heq_N)
      (by rw [← ht_eq, h1, h3]))

private def tauToTimeMap (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, ε * p.2.2 / Real.sin p.1)

private def timeToTauMap (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, Real.sin p.1 * p.2.2 / ε)

private def expTauReal (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  expEps ε p.1 p.2.1 (ε * p.2.2 / Real.sin p.1)

private lemma isLocalDiffeomorphAt_expTauReal {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ × ℝ}
    (hθ : p.1 ∈ Ioo 0 (Real.pi / 2)) (hτ : p.2.2 ∈ Ioo 0 (2 * Real.pi)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (expTauReal ε) p := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  let S : Set (ℝ × ℝ × ℝ) := {q | Real.sin q.1 ≠ 0}
  have hS_open : IsOpen S := isOpen_ne.preimage (Real.continuous_sin.comp continuous_fst)
  have hpS : p ∈ S := hsin.ne'
  have h2 := contDiffOn_fst.comp (contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := S)) (mapsTo_univ _ _)
  have h3 := contDiffOn_snd.comp (contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := S)) (mapsTo_univ _ _)
  have hsin_diff := Real.contDiff_sin.contDiffOn.comp (contDiffOn_fst (n := ∞) (s := S))
    (mapsTo_univ _ _)
  have hg_diff : ContDiffOn ℝ ∞ (tauToTimeMap ε) S :=
    contDiffOn_fst.prodMk (h2.prodMk ((contDiffOn_const.mul h3).div hsin_diff fun _ hq ↦ hq))
  have hginv_diff : ContDiffOn ℝ ∞ (timeToTauMap ε) S :=
    contDiffOn_fst.prodMk (h2.prodMk ((hsin_diff.mul h3).div_const ε))
  have hg_at := (hg_diff.contDiffAt (hS_open.mem_nhds hpS)).differentiableAt (by simp)
  have hginv_at := (hginv_diff.contDiffAt (x := tauToTimeMap ε p)
    (hS_open.mem_nhds hsin.ne')).differentiableAt (by simp)
  have hleft : id =ᶠ[𝓝 p] timeToTauMap ε ∘ tauToTimeMap ε := by
    filter_upwards [hS_open.mem_nhds hpS] with q (hq : Real.sin q.1 ≠ 0)
    ext <;> dsimp [tauToTimeMap, timeToTauMap]; field_simp [hε.ne', hq]
  have hid_fderiv : (fderiv ℝ (timeToTauMap ε) (tauToTimeMap ε p)).comp
      (fderiv ℝ (tauToTimeMap ε) p) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    ((hginv_at.hasFDerivAt.comp p hg_at.hasFDerivAt).congr_of_eventuallyEq hleft).unique
      (hasFDerivAt_id p)
  have hinj_g : Function.Injective (fderiv ℝ (tauToTimeMap ε) p) :=
    Function.LeftInverse.injective fun u ↦ by simpa using DFunLike.congr_fun hid_fderiv u
  let expTuple : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ expEps ε q.1 q.2.1 q.2.2
  have hexp_smooth : ContDiff ℝ ∞ expTuple := ((contDiff_cartExpEps ε).of_le le_top).comp
    ((contDiff_snd.comp contDiff_snd).smul
      (((Real.contDiff_cos.comp contDiff_fst).mul
        (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_snd))).prodMk
        ((((Real.contDiff_cos.comp contDiff_fst).mul
          (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)))).prodMk
          (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)))))
  have hinj_exp : Function.Injective (fderiv ℝ expTuple (tauToTimeMap ε p)) := by
    rw [injective_iff_det_toLinearMap_ne_zero]
    change LinearMap.det
      (fderiv ℝ expTuple (p.1, p.2.1, ε * p.2.2 / Real.sin p.1)).toLinearMap ≠ 0
    rw [det_fderiv_expEps hε.ne' hsin.ne',
      show Real.sin p.1 / ε * (ε * p.2.2 / Real.sin p.1) = p.2.2 by field_simp [hε.ne', hsin.ne']]
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hj := jacobianFactor_neg (θ := p.1)
      ⟨abs_pos.mpr hτ.1.ne', by rw [abs_of_pos hτ.1]; exact hτ.2⟩
    exact mul_ne_zero (div_ne_zero (by positivity) (pow_ne_zero 4 hsin.ne')) hj.ne
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (hexp_smooth.contMDiff.comp_contMDiffOn hg_diff.contMDiffOn) hS_open hpS
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_eq_fderiv, show expTauReal ε = expTuple ∘ tauToTimeMap ε from rfl,
    fderiv_comp p (hexp_smooth.differentiable (by simp) _) hg_at]
  exact hinj_exp.comp hinj_g

/-- Smooth local diffeomorphism property of `expMapND ε hε : ExpDomainN → openTargetD`. -/
theorem isLocalDiffeomorph_expMapND (ε : ℝ) (hε : 0 < ε) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (expMapND ε hε) := by
  let modelN := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
  let πN : openThetaInterval × ℝ × openTauInterval → ExpDomainN :=
    Prod.map id (Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) id)
  let ιN : openThetaInterval × ℝ × openTauInterval → ℝ × ℝ × ℝ :=
    Prod.map Subtype.val (Prod.map id Subtype.val)
  have hπN : IsLocalDiffeomorph modelN modelN ∞ πN :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) openThetaInterval ∞).isLocalDiffeomorph.prodMap
      ((AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) openTauInterval ∞).isLocalDiffeomorph)
  have hι2 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (Prod.map (id : ℝ → ℝ) (Subtype.val : openTauInterval → ℝ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      TauCeti.isLocalDiffeomorph_subtype_val
  have hιN : IsLocalDiffeomorph modelN 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ιN := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact TauCeti.isLocalDiffeomorph_subtype_val.prodMap hι2
  have hcomp_val : ∀ x : ExpDomainN,
      IsLocalDiffeomorphAt modelN 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Subtype.val ∘ expMapND ε hε) x := by
    intro x
    obtain ⟨φ₀, hφ₀⟩ := QuotientAddGroup.mk_surjective x.2.1
    let y : openThetaInterval × ℝ × openTauInterval := (x.1, φ₀, x.2.2)
    have hcomm : (Subtype.val ∘ expMapND ε hε) ∘ πN = expTauReal ε ∘ ιN := by
      funext z; dsimp only [Function.comp_apply, πN, ιN, Prod.map, id]
      rw [coe_expMapND, expTauRaw_def, expEpsCircle_coe]; rfl
    have h_rhs : IsLocalDiffeomorphAt modelN 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (expTauReal ε ∘ ιN) y :=
      (hιN y).comp (hg := isLocalDiffeomorphAt_expTauReal (p := ιN y) hε
        (mem_openThetaInterval_iff.mp y.1.2) (mem_openTauInterval_iff.mp y.2.2.2))
    rw [← hcomm] at h_rhs
    exact (Prod.ext rfl (Prod.ext hφ₀ rfl) : πN y = x) ▸ h_rhs.of_comp_right (hπN y)
  have hcont_ND : Continuous (expMapND ε hε) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_iff_continuousAt.mpr fun x ↦ (hcomp_val x).contMDiffAt.continuousAt)
  exact fun x ↦ (hcomp_val x).of_comp_left
    (TauCeti.isLocalDiffeomorph_subtype_val (U := openTargetD) (expMapND ε hε x))
    hcont_ND.continuousAt

/-- Smooth `C^∞` diffeomorphism `expNDiffeomorph ε hε : ExpDomainN ≃ₘ^∞ openTargetD`. -/
@[nolint defsWithUnderscore]
def expNDiffeomorph (ε : ℝ) (hε : 0 < ε) :
    Diffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ)
      ExpDomainN openTargetD ∞ where
  toEquiv := Equiv.ofBijective (expMapND ε hε) (bijective_expMapND ε hε)
  contMDiff_toFun := by
    have heq : ⇑(Equiv.ofBijective (expMapND ε hε) (bijective_expMapND ε hε)) = expMapND ε hε :=
      funext (Equiv.ofBijective_apply _ _)
    rw [heq]; exact (isLocalDiffeomorph_expMapND ε hε).contMDiff
  contMDiff_invFun y := by
    let e := (Equiv.ofBijective (expMapND ε hε)
      (bijective_expMapND ε hε)).toHomeomorphOfContinuousOpen
      (isLocalDiffeomorph_expMapND ε hε).isLocalHomeomorph.continuous
      (isLocalDiffeomorph_expMapND ε hε).isOpenMap
    let x := e.symm y
    have hfx : expMapND ε hε x = y :=
      Equiv.ofBijective_apply_symm_apply (expMapND ε hε) (bijective_expMapND ε hε) y
    have hloc := isLocalDiffeomorph_expMapND ε hε x
    have hev : e.toEquiv.symm =ᶠ[𝓝 y] hloc.localInverse := by
      filter_upwards [e.continuous_symm.continuousAt.eventually
        hloc.localInverse_eventuallyEq_left] with z hz
      have hfz : expMapND ε hε (e.symm z) = z :=
        Equiv.ofBijective_apply_symm_apply (expMapND ε hε) (bijective_expMapND ε hε) z
      dsimp only [Function.comp_apply, id_eq] at hz
      change e.symm z = hloc.localInverse z
      rw [hfz] at hz; exact hz.symm
    exact (hfx ▸ hloc.contMDiffAt_localInverse).congr_of_eventuallyEq hev

theorem expNDiffeomorph_toEquiv (ε : ℝ) (hε : 0 < ε) :
    (expNDiffeomorph ε hε).toEquiv = Equiv.ofBijective (expMapND ε hε) (bijective_expMapND ε hε) :=
  by rfl

@[simp] theorem expNDiffeomorph_apply (ε : ℝ) (hε : 0 < ε) (p : ExpDomainN) :
    expNDiffeomorph ε hε p = expMapND ε hε p :=
  Equiv.ofBijective_apply (expMapND ε hε) (bijective_expMapND ε hε) p

/-- Properness of `expMapND ε hε : ExpDomainN → openTargetD`. -/
theorem isProperMap_expMapND (ε : ℝ) (hε : 0 < ε) : IsProperMap (expMapND ε hε) := by
  have heq : (expNDiffeomorph ε hε : ExpDomainN → openTargetD) = expMapND ε hε :=
    funext (expNDiffeomorph_apply ε hε)
  exact heq ▸ (expNDiffeomorph ε hε).toHomeomorph.isProperMap

/-- Covering-map property of `expMapND ε hε : ExpDomainN → openTargetD`. -/
theorem isCoveringMap_expMapND (ε : ℝ) (hε : 0 < ε) : IsCoveringMap (expMapND ε hε) :=
  (isLocalDiffeomorph_expMapND ε hε).isLocalHomeomorph.isCoveringMap_of_isProperMap
    (isProperMap_expMapND ε hε)

/-! ### 4. Global Cartesian Slab Injectivity and Image (`|v₃| < 2π ε²`) -/

/-- Image of `cartSlabSet ε = {v | |v₃| < 2π ε²}` under `cartExpEps ε`. -/
@[nolint defsWithUnderscore]
def cartSlabTargetSet (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 = 0 ∧ q.2.1 = 0 → |q.2.2| < 2 * Real.pi * ε ^ 2}

theorem cartSlabTargetSet_def (ε : ℝ) :
    cartSlabTargetSet ε = {q | q.1 = 0 ∧ q.2.1 = 0 → |q.2.2| < 2 * Real.pi * ε ^ 2} := by rfl

@[simp] theorem mem_cartSlabTargetSet_iff {ε : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ cartSlabTargetSet ε ↔ (q.1 = 0 ∧ q.2.1 = 0 → |q.2.2| < 2 * Real.pi * ε ^ 2) := by rfl

/-- Openness of `cartSlabTargetSet ε ⊆ ℝ³`. -/
theorem isOpen_cartSlabTargetSet (ε : ℝ) : IsOpen (cartSlabTargetSet ε) := by
  have heq : cartSlabTargetSet ε =
      ({q : ℝ × ℝ × ℝ | q.1 ≠ 0} ∪ {q | q.2.1 ≠ 0}) ∪ {q | |q.2.2| < 2 * Real.pi * ε ^ 2} := by
    ext q; simp [cartSlabTargetSet_def]; tauto
  rw [heq]
  exact ((isOpen_ne.preimage continuous_fst).union
    (isOpen_ne.preimage (continuous_fst.comp continuous_snd))).union
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const)

private lemma sinc_sq_add_cosSubOneDiv_sq (w : ℝ) :
    Real.sinc w ^ 2 + cosSubOneDiv w ^ 2 = Real.sinc (w / 2) ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Real.sinc_of_ne_zero hw, cosSubOneDiv_of_ne_zero hw,
      Real.sinc_of_ne_zero (div_ne_zero hw two_ne_zero),
      show Real.cos w = 1 - 2 * Real.sin (w / 2) ^ 2 by linarith [one_sub_cos_eq w],
      sin_eq_two_mul_half]; field_simp [hw]
    linear_combination 4 * Real.sin (w / 2) ^ 2 * Real.cos_sq_add_sin_sq (w / 2)

private lemma cartExpEps_coords (ε : ℝ) (v : ℝ × ℝ × ℝ) :
    let w := v.2.2 / ε ^ 2
    cartExpEps ε v = (v.1 * Real.sinc w + v.2.1 * cosSubOneDiv w,
      v.2.1 * Real.sinc w - v.1 * cosSubOneDiv w,
      v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / 2 * subSinDivSq w) := rfl

private lemma cartExpEps_sq_and_snd_snd {ε : ℝ} (hε : 0 < ε) {v : ℝ × ℝ × ℝ}
    (hv : |v.2.2| < 2 * Real.pi * ε ^ 2) :
    let w := v.2.2 / ε ^ 2; let q := cartExpEps ε v
    q.1 ^ 2 + q.2.1 ^ 2 = (v.1 ^ 2 + v.2.1 ^ 2) * Real.sinc (w / 2) ^ 2 ∧
      q.2.2 = (q.1 ^ 2 + q.2.1 ^ 2) * heisenbergProfile w + ε ^ 2 * w := by
  intro w q
  have hw_abs : |w| < 2 * Real.pi := by
    dsimp [w]; rwa [abs_div, abs_of_pos (sq_pos_of_pos hε), div_lt_iff₀ (sq_pos_of_pos hε)]
  have hsinc_pos := sinc_half_pos_of_abs_lt hw_abs
  have hsq : q.1 ^ 2 + q.2.1 ^ 2 = (v.1 ^ 2 + v.2.1 ^ 2) * Real.sinc (w / 2) ^ 2 := by
    rw [show q.1 ^ 2 + q.2.1 ^ 2 = (v.1 ^ 2 + v.2.1 ^ 2) * (Real.sinc w ^ 2 + cosSubOneDiv w ^ 2)
      by dsimp [q]; rw [cartExpEps_coords]; dsimp only; ring, sinc_sq_add_cosSubOneDiv_sq]
  refine ⟨hsq, ?_⟩
  rw [hsq, heisenbergProfile_eq_subSinDivSq_div_sinc, show q.2.2 =
      v.2.2 + (v.1 ^ 2 + v.2.1 ^ 2) / 2 * subSinDivSq w by dsimp [q]; rw [cartExpEps_coords],
    show ε ^ 2 * w = v.2.2 by dsimp [w]; field_simp [hε.ne']]
  field_simp [hsinc_pos.ne']; ring

/-- Global injectivity of `cartExpEps ε` on the open slab `cartSlabSet ε = {v | |v₃| < 2π ε²}`. -/
theorem injOn_cartExpEps_cartSlabSet {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (cartExpEps ε) (cartSlabSet ε) := by
  intro u hu v hv huv
  rw [mem_cartSlabSet_iff] at hu hv
  obtain ⟨_, hzu⟩ := cartExpEps_sq_and_snd_snd hε hu
  obtain ⟨_, hzv⟩ := cartExpEps_sq_and_snd_snd hε hv
  rw [huv] at hzu
  let q := cartExpEps ε v
  set wu := u.2.2 / ε ^ 2; set wv := v.2.2 / ε ^ 2
  have hwu : wu ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) := abs_lt.mp (by
    dsimp [wu]; rwa [abs_div, abs_of_pos (sq_pos_of_pos hε), div_lt_iff₀ (sq_pos_of_pos hε)])
  have hwv : wv ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) := abs_lt.mp (by
    dsimp [wv]; rwa [abs_div, abs_of_pos (sq_pos_of_pos hε), div_lt_iff₀ (sq_pos_of_pos hε)])
  have hmono : StrictMonoOn (fun w ↦ (q.1 ^ 2 + q.2.1 ^ 2) * heisenbergProfile w + ε ^ 2 * w)
      (Ioo (-(2 * Real.pi)) (2 * Real.pi)) := fun a ha b hb hab ↦ by
    dsimp only
    linarith [mul_le_mul_of_nonneg_left (strictMonoOn_heisenbergProfile_symm ha hb hab).le
      (add_nonneg (sq_nonneg q.1) (sq_nonneg q.2.1)), mul_lt_mul_of_pos_left hab (sq_pos_of_pos hε)]
  have hw_eq : wu = wv := hmono.injOn hwu hwv (hzu.symm.trans hzv)
  have hu3 : u.2.2 = v.2.2 := by
    have h := congrArg (· * ε ^ 2) hw_eq
    simpa [wu, wv, div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')] using h
  set a := Real.sinc wv; set b := cosSubOneDiv wv
  have hab_pos : a ^ 2 + b ^ 2 ≠ 0 := by
    rw [sinc_sq_add_cosSubOneDiv_sq]
    exact (sq_pos_of_pos (sinc_half_pos_of_abs_lt (abs_lt.mpr hwv))).ne'
  have hcu : cartExpEps ε u = (u.1 * a + u.2.1 * b, u.2.1 * a - u.1 * b, (cartExpEps ε u).2.2) := by
    rw [cartExpEps_coords ε u]; dsimp only; rw [hu3]
  have hcv : cartExpEps ε v = (v.1 * a + v.2.1 * b, v.2.1 * a - v.1 * b, (cartExpEps ε v).2.2) := by
    rw [cartExpEps_coords ε v]
  have hx : u.1 * a + u.2.1 * b = v.1 * a + v.2.1 * b := by
    have := congrArg Prod.fst huv; rwa [hcu, hcv] at this
  have hy : u.2.1 * a - u.1 * b = v.2.1 * a - v.1 * b := by
    have := congrArg (Prod.fst ∘ Prod.snd) huv; rwa [hcu, hcv] at this
  exact Prod.ext (mul_right_cancel₀ hab_pos (by linear_combination a * hx - b * hy))
    (Prod.ext (mul_right_cancel₀ hab_pos (by linear_combination b * hx + a * hy)) hu3)

/-- Exact image of `cartSlabSet ε` under `cartExpEps ε`: `cartSlabTargetSet ε`. -/
theorem image_cartExpEps_cartSlabSet {ε : ℝ} (hε : 0 < ε) :
    cartExpEps ε '' cartSlabSet ε = cartSlabTargetSet ε := by
  ext q; simp only [Set.mem_image, mem_cartSlabSet_iff, mem_cartSlabTargetSet_iff]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩ ⟨hq1, hq2⟩
    obtain ⟨_, hz⟩ := cartExpEps_sq_and_snd_snd hε hv
    rw [hq1, hq2, zero_pow two_ne_zero, add_zero, zero_mul, zero_add,
      mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')] at hz
    rwa [hz]
  · have hexists_w : ∃ w ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi),
        (q.1 ^ 2 + q.2.1 ^ 2) * heisenbergProfile w + ε ^ 2 * w = q.2.2 := by
      rcases eq_or_lt_of_le (add_nonneg (sq_nonneg q.1) (sq_nonneg q.2.1)) with hR0 | hR_pos
      · refine ⟨q.2.2 / ε ^ 2, abs_lt.mp ?_, ?_⟩
        · rw [abs_div, abs_of_pos (sq_pos_of_pos hε), div_lt_iff₀ (sq_pos_of_pos hε)]
          exact hq ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1],
            by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]⟩
        · rw [← hR0, zero_mul, zero_add, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      · set R := Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2)
        have hR : 0 < R := Real.sqrt_pos.mpr hR_pos
        have hR2 : R ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 := Real.sq_sqrt hR_pos.le
        rcases lt_trichotomy q.2.2 0 with hz_neg | hz0 | hz_pos
        · obtain ⟨τ, ⟨hτ, hsol⟩, _⟩ := existsUnique_heisenbergProfile_eq ε hR (neg_pos.mpr hz_neg)
          refine ⟨-τ, ⟨by linarith [hτ.2], by linarith [hτ.1, Real.pi_pos]⟩, ?_⟩
          rw [← hR2, heisenbergProfile_neg]; linarith
        · exact ⟨0, ⟨by linarith [Real.pi_pos], by positivity⟩, by simp [hz0]⟩
        · obtain ⟨τ, ⟨hτ, hsol⟩, _⟩ := existsUnique_heisenbergProfile_eq ε hR hz_pos
          exact ⟨τ, ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩, hR2 ▸ hsol⟩
    obtain ⟨w, hw, hw_sol⟩ := hexists_w
    set a := Real.sinc w; set b := cosSubOneDiv w
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      dsimp [a, b]; rw [sinc_sq_add_cosSubOneDiv_sq]
      exact sq_pos_of_pos (sinc_half_pos_of_abs_lt (abs_lt.mpr hw))
    let v : ℝ × ℝ × ℝ := ((q.1 * a - q.2.1 * b) / (a ^ 2 + b ^ 2),
      (q.1 * b + q.2.1 * a) / (a ^ 2 + b ^ 2), ε ^ 2 * w)
    have hv_slab : |v.2.2| < 2 * Real.pi * ε ^ 2 := by
      dsimp [v]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hε)]
      nlinarith [abs_lt.mpr hw, sq_pos_of_pos hε]
    refine ⟨v, hv_slab, ?_⟩
    have hw_v : v.2.2 / ε ^ 2 = w := by dsimp [v]; field_simp [hε.ne']
    obtain ⟨_, hzv⟩ := cartExpEps_sq_and_snd_snd hε hv_slab
    have hx : (cartExpEps ε v).1 = q.1 := by
      rw [cartExpEps_coords ε v]; dsimp only [v]; rw [hw_v]
      change (q.1 * a - q.2.1 * b) / (a ^ 2 + b ^ 2) * a +
        (q.1 * b + q.2.1 * a) / (a ^ 2 + b ^ 2) * b = q.1
      field_simp [hab_pos.ne']; ring
    have hy : (cartExpEps ε v).2.1 = q.2.1 := by
      rw [cartExpEps_coords ε v]; dsimp only [v]; rw [hw_v]
      change (q.1 * b + q.2.1 * a) / (a ^ 2 + b ^ 2) * a -
        (q.1 * a - q.2.1 * b) / (a ^ 2 + b ^ 2) * b = q.2.1
      field_simp [hab_pos.ne']; ring
    exact Prod.ext hx (Prod.ext hy (by rw [hx, hy, hw_v] at hzv; exact hzv.trans hw_sol))

end Papers.arxiv_2511_20491
