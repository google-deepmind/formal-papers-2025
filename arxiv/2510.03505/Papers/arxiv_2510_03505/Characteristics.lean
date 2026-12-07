module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamsahel Noureddine, Carole Rosier, "A
   Direct Approach for Detection of Bottom Topography in Shallow Water", arXiv:2510.03505 (v1),
   https://arxiv.org/abs/2510.03505, DOI: https://doi.org/10.1111/sapm.70290. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03505.InverseModel
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Characteristic Curves and Riemann-Invariant Balance Laws

This module develops the shallow-water characteristic speeds, Riemann invariants, balance-law
reformulation, and backward boundary-hitting characteristic curves used in Section 3.1 of Lamsahel
Noureddine and Carole Rosier, *"A Direct Approach for Detection of Bottom Topography in Shallow
Water"*, `arXiv:2510.03505v1`, under standard Lean axioms.

All PDE, characteristic, and Riemann-invariant results are formulated on arbitrary open time
intervals `(ts, tf)` (supporting Remark 3.2) and specialized to `(0, tf)` for Theorem 3.1 and
Corollary 3.1.

## Main declarations

* `Papers.«arxiv-2510.03505».charSpeedRight`, `Papers.«arxiv-2510.03505».charSpeedLeft`,
  `Papers.«arxiv-2510.03505».riemannInvRight`, `Papers.«arxiv-2510.03505».riemannInvLeft`:
  characteristic speeds `u ± √(g h)` and Riemann invariants `u ± 2 √(g h)`.
* `Papers.«arxiv-2510.03505».IsVelocitySurfaceSolutionOn`,
  `Papers.«arxiv-2510.03505».IsDischargeDepthSolutionOn`,
  `Papers.«arxiv-2510.03505».IsStronglySubcriticalOn`,
  `Papers.«arxiv-2510.03505».HasRightCharSpeedLowerBoundOn`: shifted-horizon shallow-water systems
  and characteristic wave-speed bounds, with `ts = 0` specializations.
* `Papers.«arxiv-2510.03505».riemann_invariant_balance_laws`,
  `Papers.«arxiv-2510.03505».exists_backward_right_characteristic`,
  `Papers.«arxiv-2510.03505».exists_backward_left_characteristic`,
  `Papers.«arxiv-2510.03505».riemannInv_along_characteristic_eq`: Riemann-invariant balance laws,
  backward characteristic trajectories, and evolution of Riemann invariants along characteristics.

## Source correspondence

* `Inverse_p_SW.tex`, `arXiv:2510.03505v1`:
  Equation (11) (L283–285), Equations (14)–(18) (L301–353), Remark 3.2 (L391–393),
  Equation (23) (L407–409).
-/

public section
noncomputable section

namespace Papers.arxiv_2510_03505

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Characteristic speeds, Riemann invariants, flow regimes, and positive bed variation -/

/-- Right-going shallow-water characteristic speed `λ₁(t, x) = u(t, x) + √(g h(t, x))`. -/
def charSpeedRight (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u t x + Real.sqrt (g * h t x)

theorem charSpeedRight_def (g : ℝ) (u h : ℝ → ℝ → ℝ) :
    charSpeedRight g u h = fun t x ↦ u t x + Real.sqrt (g * h t x) := by rfl

@[simp, grind =] theorem charSpeedRight_apply (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    charSpeedRight g u h t x = u t x + Real.sqrt (g * h t x) := by rfl

/-- Left-going shallow-water characteristic speed `λ₂(t, x) = u(t, x) - √(g h(t, x))`. -/
def charSpeedLeft (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u t x - Real.sqrt (g * h t x)

theorem charSpeedLeft_def (g : ℝ) (u h : ℝ → ℝ → ℝ) :
    charSpeedLeft g u h = fun t x ↦ u t x - Real.sqrt (g * h t x) := by rfl

@[simp, grind =] theorem charSpeedLeft_apply (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    charSpeedLeft g u h t x = u t x - Real.sqrt (g * h t x) := by rfl

/-- Right-going Riemann invariant `R₁(t, x) = u(t, x) + 2 √(g h(t, x))`. -/
def riemannInvRight (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u t x + 2 * Real.sqrt (g * h t x)

theorem riemannInvRight_def (g : ℝ) (u h : ℝ → ℝ → ℝ) :
    riemannInvRight g u h = fun t x ↦ u t x + 2 * Real.sqrt (g * h t x) := by rfl

@[simp, grind =] theorem riemannInvRight_apply (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannInvRight g u h t x = u t x + 2 * Real.sqrt (g * h t x) := by rfl

/-- Left-going Riemann invariant `R₂(t, x) = u(t, x) - 2 √(g h(t, x))`. -/
def riemannInvLeft (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := u t x - 2 * Real.sqrt (g * h t x)

theorem riemannInvLeft_def (g : ℝ) (u h : ℝ → ℝ → ℝ) :
    riemannInvLeft g u h = fun t x ↦ u t x - 2 * Real.sqrt (g * h t x) := by rfl

@[simp, grind =] theorem riemannInvLeft_apply (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannInvLeft g u h t x = u t x - 2 * Real.sqrt (g * h t x) := by rfl

/-- Algebraic velocity recovery `R₁(t, x) + R₂(t, x) = 2 u(t, x)` from the Riemann invariants. -/
theorem riemannInvRight_add_riemannInvLeft (g : ℝ) (u h : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannInvRight g u h t x + riemannInvLeft g u h t x = 2 * u t x := by
  rw [riemannInvRight_apply, riemannInvLeft_apply]; ring

/-- Classical solution of the velocity-elevation Saint-Venant system on `(ts, tf) × (a₁, a₂)`. -/
def IsVelocitySurfaceSolutionOn (g ts tf a₁ a₂ : ℝ) (b : ℝ → ℝ) (ζ u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0)

theorem isVelocitySurfaceSolutionOn_def (g ts tf a₁ a₂ : ℝ) (b : ℝ → ℝ) (ζ u : ℝ → ℝ → ℝ) :
    IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u =
      ((∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0)) := by rfl

@[grind =]
theorem isVelocitySurfaceSolutionOn_iff {g ts tf a₁ a₂ : ℝ} {b : ℝ → ℝ} {ζ u : ℝ → ℝ → ℝ} :
    IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u ↔
      (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ ζ s x) t ∧ DifferentiableAt ℝ (ζ t) x ∧
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT ζ t x + deriv (fun y ↦ (ζ t y - b y) * u t y) x = 0) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT u t x + u t x * partialX u t x + g * partialX ζ t x = 0) := by rfl

/-- At `ts = 0`, `IsVelocitySurfaceSolutionOn` coincides with `IsVelocitySurfaceSolution`. -/
@[simp, grind =]
theorem isVelocitySurfaceSolutionOn_zero_iff {g tf a₁ a₂ : ℝ} {b : ℝ → ℝ} {ζ u : ℝ → ℝ → ℝ} :
    IsVelocitySurfaceSolutionOn g 0 tf a₁ a₂ b ζ u ↔
      IsVelocitySurfaceSolution g a₁ a₂ tf b ζ u := by
  rw [isVelocitySurfaceSolutionOn_iff, isVelocitySurfaceSolution_iff]

/-- Classical solution of the discharge-depth Saint-Venant system on `(ts, tf) × (a₁, a₂)`. -/
def IsDischargeDepthSolutionOn (g ts tf a₁ a₂ : ℝ) (b : ℝ → ℝ) (h q : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
    DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, partialT h t x + partialX q t x = 0) ∧
  (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
      g * h t x * deriv (fun y ↦ h t y + b y) x = 0)

theorem isDischargeDepthSolutionOn_def (g ts tf a₁ a₂ : ℝ) (b : ℝ → ℝ) (h q : ℝ → ℝ → ℝ) :
    IsDischargeDepthSolutionOn g ts tf a₁ a₂ b h q =
      ((∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, partialT h t x + partialX q t x = 0) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
          g * h t x * deriv (fun y ↦ h t y + b y) x = 0)) := by rfl

@[grind =]
theorem isDischargeDepthSolutionOn_iff {g ts tf a₁ a₂ : ℝ} {b : ℝ → ℝ} {h q : ℝ → ℝ → ℝ} :
    IsDischargeDepthSolutionOn g ts tf a₁ a₂ b h q ↔
      (∀ x ∈ Set.Ioo a₁ a₂, DifferentiableAt ℝ b x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        DifferentiableAt ℝ (fun s ↦ h s x) t ∧ DifferentiableAt ℝ (h t) x ∧
        DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (q t) x) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, partialT h t x + partialX q t x = 0) ∧
      (∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        partialT q t x + deriv (fun y ↦ (q t y) ^ 2 / h t y) x +
          g * h t x * deriv (fun y ↦ h t y + b y) x = 0) := by rfl

/-- At `ts = 0`, `IsDischargeDepthSolutionOn` coincides with `IsDischargeDepthSolution`. -/
@[simp, grind =]
theorem isDischargeDepthSolutionOn_zero_iff {g tf a₁ a₂ : ℝ} {b : ℝ → ℝ} {h q : ℝ → ℝ → ℝ} :
    IsDischargeDepthSolutionOn g 0 tf a₁ a₂ b h q ↔
      IsDischargeDepthSolution g a₁ a₂ tf b h q := by
  rw [isDischargeDepthSolutionOn_iff, isDischargeDepthSolution_iff]

private lemma partialT_shift_eq (f : ℝ → ℝ → ℝ) (ts t x : ℝ) :
    partialT (fun s y ↦ f (s + ts) y) t x = partialT f (t + ts) x := by
  rw [partialT_apply, partialT_apply]; exact deriv_comp_add_const (fun s ↦ f s x) ts t

/-- Equivalence between the `(ζ, u)` and `(h, q)` Saint-Venant formulations on `(ts, tf) × (a₁, a₂)`
under strictly positive water depth `h = ζ - b > 0`. -/
theorem isVelocitySurfaceSolutionOn_iff_isDischargeDepthSolutionOn
    {g ts tf a₁ a₂ : ℝ} {b : ℝ → ℝ} {ζ u : ℝ → ℝ → ℝ}
    (hpos : ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < ζ t x - b x) :
    IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u ↔
      IsDischargeDepthSolutionOn g ts tf a₁ a₂ b
        (fun t x ↦ ζ t x - b x) (fun t x ↦ (ζ t x - b x) * u t x) := by
  let ζ' : ℝ → ℝ → ℝ := fun s x ↦ ζ (s + ts) x
  let u' : ℝ → ℝ → ℝ := fun s x ↦ u (s + ts) x
  have hpos' : ∀ s ∈ Set.Ioo 0 (tf - ts), ∀ x ∈ Set.Ioo a₁ a₂, 0 < ζ' s x - b x :=
    fun s hs x hx ↦ hpos (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
  have h1 : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u ↔
      IsVelocitySurfaceSolution g a₁ a₂ (tf - ts) b ζ' u' := by
    rw [isVelocitySurfaceSolutionOn_iff, isVelocitySurfaceSolution_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hd, hm, hmo⟩ ↦ ⟨?_, ?_, ?_⟩,
      fun ⟨hd, hm, hmo⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro s hs x hx
      obtain ⟨d1, d2, d3, d4⟩ := hd (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
      exact ⟨d1.comp s (differentiableAt_id.add_const ts), d2,
        d3.comp s (differentiableAt_id.add_const ts), d4⟩
    · intro s hs x hx
      simpa only [ζ', u', partialT_shift_eq] using
        hm (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
    · intro s hs x hx
      simpa only [ζ', u', partialT_shift_eq, partialX_apply] using
        hmo (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
    · intro t ht x hx
      obtain ⟨d1, d2, d3, d4⟩ := hd (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
      exact ⟨by simpa only [ζ', Function.comp_def, id_eq, sub_add_cancel] using
          d1.comp t (differentiableAt_id.sub_const ts),
        by simpa only [ζ', sub_add_cancel] using d2,
        by simpa only [u', Function.comp_def, id_eq, sub_add_cancel] using
          d3.comp t (differentiableAt_id.sub_const ts),
        by simpa only [u', sub_add_cancel] using d4⟩
    · intro t ht x hx
      simpa only [ζ', u', partialT_shift_eq, sub_add_cancel] using
        hm (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    · intro t ht x hx
      simpa only [ζ', u', partialT_shift_eq, partialX_apply, sub_add_cancel] using
        hmo (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  have h2 : IsDischargeDepthSolution g a₁ a₂ (tf - ts) b
      (fun s x ↦ ζ' s x - b x) (fun s x ↦ (ζ' s x - b x) * u' s x) ↔
      IsDischargeDepthSolutionOn g ts tf a₁ a₂ b
        (fun t x ↦ ζ t x - b x) (fun t x ↦ (ζ t x - b x) * u t x) := by
    rw [isDischargeDepthSolution_iff, isDischargeDepthSolutionOn_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hd, hm, hmo⟩ ↦ ⟨?_, ?_, ?_⟩,
      fun ⟨hd, hm, hmo⟩ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro t ht x hx
      obtain ⟨d1, d2, d3, d4⟩ := hd (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
      exact ⟨by simpa only [ζ', Function.comp_def, id_eq, sub_add_cancel] using
          d1.comp t (differentiableAt_id.sub_const ts),
        by simpa only [ζ', sub_add_cancel] using d2,
        by simpa only [ζ', u', Function.comp_def, id_eq, sub_add_cancel] using
          d3.comp t (differentiableAt_id.sub_const ts),
        by simpa only [ζ', u', sub_add_cancel] using d4⟩
    · intro t ht x hx
      simpa only [ζ', u', partialT_shift_eq (fun t x ↦ ζ t x - b x), partialX_apply,
        sub_add_cancel] using hm (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    · intro t ht x hx
      simpa only [ζ', u', partialT_shift_eq (fun t x ↦ (ζ t x - b x) * u t x), sub_add_cancel] using
        hmo (t - ts) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    · intro s hs x hx
      obtain ⟨d1, d2, d3, d4⟩ := hd (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
      exact ⟨d1.comp s (differentiableAt_id.add_const ts), d2,
        d3.comp s (differentiableAt_id.add_const ts), d4⟩
    · intro s hs x hx
      simpa only [ζ', u', partialT_shift_eq (fun t x ↦ ζ t x - b x), partialX_apply] using
        hm (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
    · intro s hs x hx
      simpa only [ζ', u', partialT_shift_eq (fun t x ↦ (ζ t x - b x) * u t x)] using
        hmo (s + ts) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
  exact h1.trans ((isVelocitySurfaceSolution_iff_isDischargeDepthSolution hpos').trans h2)

/-- Strong subcritical flow regime `λ₁ ≥ c₁ > 0` and `λ₂ ≤ -c₂ < 0` on `(ts, tf) × (a₁, a₂)`. -/
def IsStronglySubcriticalOn (g ts tf a₁ a₂ c₁ c₂ : ℝ) (u h : ℝ → ℝ → ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
    c₁ ≤ charSpeedRight g u h t x ∧ charSpeedLeft g u h t x ≤ -c₂

theorem isStronglySubcriticalOn_def (g ts tf a₁ a₂ c₁ c₂ : ℝ) (u h : ℝ → ℝ → ℝ) :
    IsStronglySubcriticalOn g ts tf a₁ a₂ c₁ c₂ u h =
      (0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        c₁ ≤ charSpeedRight g u h t x ∧ charSpeedLeft g u h t x ≤ -c₂) := by rfl

@[simp, grind =]
theorem isStronglySubcriticalOn_iff {g ts tf a₁ a₂ c₁ c₂ : ℝ} {u h : ℝ → ℝ → ℝ} :
    IsStronglySubcriticalOn g ts tf a₁ a₂ c₁ c₂ u h ↔
      0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂,
        c₁ ≤ charSpeedRight g u h t x ∧ charSpeedLeft g u h t x ≤ -c₂ := by rfl

/-- Strong subcritical flow regime on `(0, tf) × (a₁, a₂)`. -/
def IsStronglySubcritical (g a₁ a₂ tf c₁ c₂ : ℝ) (u h : ℝ → ℝ → ℝ) : Prop :=
  IsStronglySubcriticalOn g 0 tf a₁ a₂ c₁ c₂ u h

theorem isStronglySubcritical_def (g a₁ a₂ tf c₁ c₂ : ℝ) (u h : ℝ → ℝ → ℝ) :
    IsStronglySubcritical g a₁ a₂ tf c₁ c₂ u h =
      IsStronglySubcriticalOn g 0 tf a₁ a₂ c₁ c₂ u h := by rfl

@[simp, grind =]
theorem isStronglySubcritical_iff {g a₁ a₂ tf c₁ c₂ : ℝ} {u h : ℝ → ℝ → ℝ} :
    IsStronglySubcritical g a₁ a₂ tf c₁ c₂ u h ↔
      0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂,
        c₁ ≤ charSpeedRight g u h t x ∧ charSpeedLeft g u h t x ≤ -c₂ := by rfl

/-- Uniform positive lower bound `λ₁(t, x) ≥ c₁ > 0` on `(ts, tf) × (a₁, a₂)`. -/
def HasRightCharSpeedLowerBoundOn (g ts tf a₁ a₂ c₁ : ℝ) (u h : ℝ → ℝ → ℝ) : Prop :=
  0 < c₁ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, c₁ ≤ charSpeedRight g u h t x

theorem hasRightCharSpeedLowerBoundOn_def (g ts tf a₁ a₂ c₁ : ℝ) (u h : ℝ → ℝ → ℝ) :
    HasRightCharSpeedLowerBoundOn g ts tf a₁ a₂ c₁ u h =
      (0 < c₁ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, c₁ ≤ charSpeedRight g u h t x) := by rfl

@[simp, grind =]
theorem hasRightCharSpeedLowerBoundOn_iff {g ts tf a₁ a₂ c₁ : ℝ} {u h : ℝ → ℝ → ℝ} :
    HasRightCharSpeedLowerBoundOn g ts tf a₁ a₂ c₁ u h ↔
      0 < c₁ ∧ ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, c₁ ≤ charSpeedRight g u h t x := by rfl

/-- Uniform positive lower bound `λ₁(t, x) ≥ c₁ > 0` on `(0, tf) × (a₁, a₂)`. -/
def HasRightCharSpeedLowerBound (g a₁ a₂ tf c₁ : ℝ) (u h : ℝ → ℝ → ℝ) : Prop :=
  HasRightCharSpeedLowerBoundOn g 0 tf a₁ a₂ c₁ u h

theorem hasRightCharSpeedLowerBound_def (g a₁ a₂ tf c₁ : ℝ) (u h : ℝ → ℝ → ℝ) :
    HasRightCharSpeedLowerBound g a₁ a₂ tf c₁ u h =
      HasRightCharSpeedLowerBoundOn g 0 tf a₁ a₂ c₁ u h := by rfl

@[simp, grind =]
theorem hasRightCharSpeedLowerBound_iff {g a₁ a₂ tf c₁ : ℝ} {u h : ℝ → ℝ → ℝ} :
    HasRightCharSpeedLowerBound g a₁ a₂ tf c₁ u h ↔
      0 < c₁ ∧ ∀ t ∈ Set.Ioo 0 tf, ∀ x ∈ Set.Ioo a₁ a₂, c₁ ≤ charSpeedRight g u h t x := by rfl

/-- Every strongly subcritical flow satisfies `HasRightCharSpeedLowerBoundOn`. -/
theorem IsStronglySubcriticalOn.hasRightCharSpeedLowerBoundOn
    {g ts tf a₁ a₂ c₁ c₂ : ℝ} {u h : ℝ → ℝ → ℝ}
    (hsub : IsStronglySubcriticalOn g ts tf a₁ a₂ c₁ c₂ u h) :
    HasRightCharSpeedLowerBoundOn g ts tf a₁ a₂ c₁ u h :=
  ⟨hsub.1, fun t ht x hx ↦ (hsub.2.2 t ht x hx).1⟩

/-! ### Riemann-invariant balance laws -/

/-- Any positive-depth classical solution `(ζ, u)` of the velocity-elevation Saint-Venant system on
`(ts, tf) × (a₁, a₂)` with `ζ = h + b` and `g > 0` satisfies the Riemann-invariant balance laws
`∂_t R₁ + λ₁ ∂_x R₁ = -g b'` and `∂_t R₂ + λ₂ ∂_x R₂ = -g b'`. -/
theorem riemann_invariant_balance_laws
    {g ts tf a₁ a₂ t x : ℝ} {b : ℝ → ℝ} {ζ u h : ℝ → ℝ → ℝ}
    (hg : 0 < g) (hsol : IsVelocitySurfaceSolutionOn g ts tf a₁ a₂ b ζ u)
    (hζ : ∀ s y, ζ s y = h s y + b y)
    (hpos : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, 0 < h s y)
    (ht : t ∈ Set.Ioo ts tf) (hx : x ∈ Set.Ioo a₁ a₂) :
    (DifferentiableAt ℝ (fun s ↦ riemannInvRight g u h s x) t ∧
      DifferentiableAt ℝ (riemannInvRight g u h t) x) ∧
    (DifferentiableAt ℝ (fun s ↦ riemannInvLeft g u h s x) t ∧
      DifferentiableAt ℝ (riemannInvLeft g u h t) x) ∧
    partialT (riemannInvRight g u h) t x +
      charSpeedRight g u h t x * partialX (riemannInvRight g u h) t x = -g * deriv b x ∧
    partialT (riemannInvLeft g u h) t x +
      charSpeedLeft g u h t x * partialX (riemannInvLeft g u h) t x = -g * deriv b x := by
  obtain ⟨hb, hdiff, hmass, hmom⟩ := isVelocitySurfaceSolutionOn_iff.mp hsol
  obtain ⟨hζt, hζx, hut, hux⟩ := hdiff t ht x hx
  have hh_eq : ∀ s y, h s y = ζ s y - b y := fun s y ↦ by linarith [hζ s y]
  have hht : HasDerivAt (fun s ↦ h s x) (deriv (fun s ↦ ζ s x) t) t := by
    rw [funext fun s ↦ hh_eq s x]; exact hζt.hasDerivAt.sub_const (b x)
  have hhx : HasDerivAt (h t) (deriv (ζ t) x - deriv b x) x := by
    rw [funext fun y ↦ hh_eq t y]; exact hζx.hasDerivAt.sub (hb x hx).hasDerivAt
  have hgh_pos : 0 < g * h t x := mul_pos hg (hpos t ht x hx)
  set S : ℝ := Real.sqrt (g * h t x)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hgh_pos).ne'
  have hS_sq : S ^ 2 = g * h t x := Real.sq_sqrt hgh_pos.le
  have hsqrt_t : HasDerivAt (fun s ↦ 2 * Real.sqrt (g * h s x))
      (g * deriv (fun s ↦ ζ s x) t / S) t := by
    convert ((hht.const_mul g).sqrt hgh_pos.ne').const_mul 2 using 1; dsimp [S]; field_simp [hS_ne]
  have hsqrt_x : HasDerivAt (fun y ↦ 2 * Real.sqrt (g * h t y))
      (g * (deriv (ζ t) x - deriv b x) / S) x := by
    convert ((hhx.const_mul g).sqrt hgh_pos.ne').const_mul 2 using 1; dsimp [S]; field_simp [hS_ne]
  have hR1t := hut.hasDerivAt.add hsqrt_t
  have hR1x := hux.hasDerivAt.add hsqrt_x
  have hR2t := hut.hasDerivAt.sub hsqrt_t
  have hR2x := hux.hasDerivAt.sub hsqrt_x
  have hmass_pt := hmass t ht x hx
  have hmom_pt := hmom t ht x hx
  simp only [partialT_apply, partialX_apply] at hmass_pt hmom_pt
  have hprod : deriv (fun y ↦ (ζ t y - b y) * u t y) x =
      (deriv (ζ t) x - deriv b x) * u t x + h t x * deriv (u t) x := by
    rw [show (fun y ↦ (ζ t y - b y) * u t y) = fun y ↦ h t y * u t y from
      funext fun y ↦ by rw [hh_eq t y]]
    exact (hhx.mul hux.hasDerivAt).deriv
  rw [hprod] at hmass_pt
  refine ⟨⟨hR1t.differentiableAt, hR1x.differentiableAt⟩,
    ⟨hR2t.differentiableAt, hR2x.differentiableAt⟩, ?_, ?_⟩
  · rw [partialT_apply, partialX_apply, charSpeedRight_apply,
      show deriv (fun s ↦ riemannInvRight g u h s x) t = _ from hR1t.deriv,
      show deriv (riemannInvRight g u h t) x = _ from hR1x.deriv]
    field_simp [hS_ne]
    linear_combination S * hmom_pt + g * hmass_pt + deriv (u t) x * hS_sq
  · rw [partialT_apply, partialX_apply, charSpeedLeft_apply,
      show deriv (fun s ↦ riemannInvLeft g u h s x) t = _ from hR2t.deriv,
      show deriv (riemannInvLeft g u h t) x = _ from hR2x.deriv]
    field_simp [hS_ne]
    linear_combination S * hmom_pt - g * hmass_pt - deriv (u t) x * hS_sq

/-! ### Backward characteristic curves via `ODE.exists_globalForwardODESol_or_compact_exit` -/

/-- `C¹` velocity and positive depth fields on `(ts, tf) × (a₁, a₂)` generate locally Lipschitz
characteristic wave speeds `λ₁` and `λ₂`. -/
theorem locallyLipschitzOn_charSpeed_of_contDiffOn
    {g ts tf a₁ a₂ : ℝ} {u h : ℝ → ℝ → ℝ} (hg : 0 < g)
    (hpos : ∀ t ∈ Set.Ioo ts tf, ∀ x ∈ Set.Ioo a₁ a₂, 0 < h t x)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂)) :
    LocallyLipschitzOn (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂)
        (Function.uncurry (charSpeedRight g u h)) ∧
      LocallyLipschitzOn (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂)
        (Function.uncurry (charSpeedLeft g u h)) := by
  have hconv : Convex ℝ (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) := (convex_Ioo ts tf).prod (convex_Ioo _ _)
  have hsqrt : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ Real.sqrt (g * h z.1 z.2))
      (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) :=
    (contDiffOn_const.mul hh).sqrt fun z hz ↦ (mul_pos hg (hpos z.1 hz.1 z.2 hz.2)).ne'
  exact ⟨(hu.add hsqrt).locallyLipschitzOn hconv, (hu.sub hsqrt).locallyLipschitzOn hconv⟩

private lemma hasDerivAt_fst {f : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {u : ℝ} (h : HasDerivAt f d u) :
    HasDerivAt (fun s ↦ (f s).1) d.1 u :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h

private lemma hasDerivAt_snd {f : ℝ → ℝ × ℝ} {d : ℝ × ℝ} {u : ℝ} (h : HasDerivAt f d u) :
    HasDerivAt (fun s ↦ (f s).2) d.2 u :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u h

/-- Backward existence and upstream exit at `a₁` for the right-going characteristic curve. -/
theorem exists_backward_right_characteristic
    {ts tf a₁ a₂ c₁ t x : ℝ} {lam₁ : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hc₁ : 0 < c₁)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₁) tf) (hx : x ∈ Set.Ioo a₁ a₂)
    (hlam₁_lip : LocallyLipschitzOn (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) (Function.uncurry lam₁))
    (hlam₁_ge : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, c₁ ≤ lam₁ s y) :
    ∃ τ₁ ∈ Set.Ioo ts t, ∃ X₁ : ℝ → ℝ,
      (ContinuousOn X₁ (Set.Icc τ₁ t) ∧ StrictMonoOn X₁ (Set.Icc τ₁ t)) ∧
      (X₁ τ₁ = a₁ ∧ X₁ t = x) ∧
      (∀ s ∈ Set.Ioo τ₁ t, X₁ s ∈ Set.Ioo a₁ x ∧ HasDerivAt X₁ (lam₁ s (X₁ s)) s) ∧
      (∀ s ∈ Set.Icc τ₁ t, X₁ s ≤ x - c₁ * (t - s)) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂
  let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-1, -lam₁ p.1 p.2)
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hv : LocallyLipschitzOn Ω v := fun p₀ hp₀ ↦ by
    obtain ⟨K, U, hU, hlip⟩ := hlam₁_lip hp₀
    refine ⟨K, U, hU, fun p hp q hq ↦ ?_⟩
    change edist ((-1 : ℝ), -lam₁ p.1 p.2) ((-1 : ℝ), -lam₁ q.1 q.2) ≤ K * edist p q
    rw [Prod.edist_eq, edist_self, zero_max, edist_neg_neg]; exact hlip hp hq
  have hspan_pos : 0 < (a₂ - a₁) / c₁ := div_pos (sub_pos.mpr hab) hc₁
  have htx : (t, x) ∈ Ω := ⟨⟨by linarith [ht.1], ht.2⟩, hx⟩
  have htraj : ∀ {R : ℝ} {z : ℝ → ℝ × ℝ}, ODE.IsForwardODESolIco v Ω (t, x) R z →
      (∀ r ∈ Set.Ico 0 R, (z r).1 = t - r) ∧
      (∀ r₁ ∈ Set.Ico 0 R, ∀ r₂ ∈ Set.Ico 0 R, r₁ < r₂ →
        (z r₂).2 - (z r₁).2 ≤ -c₁ * (r₂ - r₁)) ∧
      (∀ r ∈ Set.Ico 0 R, r < (x - a₁) / c₁) := by
    intro R z hz
    have hz1 : ∀ r ∈ Set.Ico 0 R, (z r).1 = t - r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [hz.apply_zero, sub_zero]
      · let g : ℝ → ℝ := fun u ↦ (z u).1 + u - t
        have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
          ((continuous_fst.comp_continuousOn (hz.continuousOn.mono
            (fun (u : ℝ) (hu : u ∈ Set.Icc 0 r) ↦ ⟨hu.1, hu.2.trans_lt hr.2⟩))).add
            continuousOn_id).sub continuousOn_const
        have hg_deriv : ∀ u ∈ Set.Ioo 0 r, HasDerivAt g 0 u := fun u hu ↦
          (((hasDerivAt_fst (hz.hasDerivAt ⟨hu.1, hu.2.trans hr.2⟩)).add
            (hasDerivAt_id' u)).sub_const t).congr_deriv (by ring)
        obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hr_pos hg_cont hg_deriv
        have h0 : g 0 = 0 := by dsimp [g]; rw [hz.apply_zero]; ring
        rw [h0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
        have hgr : g r = 0 := hc.resolve_right hr_pos.ne'
        dsimp [g] at hgr; linarith
    have hz2 : ∀ r₁ ∈ Set.Ico 0 R, ∀ r₂ ∈ Set.Ico 0 R, r₁ < r₂ →
        (z r₂).2 - (z r₁).2 ≤ -c₁ * (r₂ - r₁) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
      let w : ℝ → ℝ := fun u ↦ (z u).2 + c₁ * u
      have hw_cont : ContinuousOn w (Set.Icc r₁ r₂) :=
        (continuous_snd.comp_continuousOn (hz.continuousOn.mono
          (fun (u : ℝ) (hu : u ∈ Set.Icc r₁ r₂) ↦ ⟨hr₁.1.trans hu.1, hu.2.trans_lt hr₂.2⟩))).add
          (continuousOn_const.mul continuousOn_id)
      have hw_deriv : ∀ u ∈ Set.Ioo r₁ r₂, HasDerivAt w (-lam₁ (z u).1 (z u).2 + c₁) u :=
        fun u hu ↦ ((hasDerivAt_snd (hz.hasDerivAt ⟨hr₁.1.trans_lt hu.1, hu.2.trans hr₂.2⟩)).add
          ((hasDerivAt_id' u).const_mul c₁)).congr_deriv (by dsimp [v]; ring)
      obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope w _ hr₁₂ hw_cont hw_deriv
      have hzc : z c ∈ Ω := hz.mem_domain ⟨hr₁.1.trans hcI.1.le, hcI.2.trans hr₂.2⟩
      have hle0 : -lam₁ (z c).1 (z c).2 + c₁ ≤ 0 := by linarith [hlam₁_ge _ hzc.1 _ hzc.2]
      rw [hc, div_le_iff₀ (sub_pos.mpr hr₁₂), zero_mul] at hle0
      dsimp [w] at hle0; linarith
    refine ⟨hz1, hz2, fun r hr ↦ ?_⟩
    have hyr_le : (z r).2 ≤ x - c₁ * r := by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [hz.apply_zero]; linarith
      · have h0 := hz2 0 ⟨le_rfl, hz.pos⟩ r hr hr_pos
        rw [hz.apply_zero, sub_zero] at h0; linarith
    rw [lt_div_iff₀ hc₁]; linarith [(hz.mem_domain hr).2.1]
  rcases ODE.exists_globalForwardODESol_or_compact_exit hΩ hv htx with
    ⟨z, hz, _⟩ | ⟨R_max, hR_pos, z, _, hz, _, hexit⟩
  · exfalso
    have hr0 : 0 < (x - a₁) / c₁ := div_pos (sub_pos.mpr hx.1) hc₁
    exact lt_irrefl _ ((htraj (hz.restrict_Ico (lt_add_of_pos_of_le hr0 zero_le_one))).2.2
      ((x - a₁) / c₁) ⟨hr0.le, lt_add_one _⟩)
  · obtain ⟨hz1, hz2, hz_bound⟩ := htraj hz
    have hR_le : R_max ≤ (x - a₁) / c₁ := by
      by_contra! hgt
      exact lt_irrefl _ (hz_bound ((x - a₁) / c₁)
        ⟨div_nonneg (sub_nonneg.mpr hx.1.le) hc₁.le, hgt⟩)
    have hxa_lt : (x - a₁) / c₁ < (a₂ - a₁) / c₁ :=
      div_lt_div_of_pos_right (by linarith [hx.2]) hc₁
    set τ₁ : ℝ := t - R_max
    have hτ₁_mem : τ₁ ∈ Set.Ioo ts t := ⟨by linarith [ht.1], by linarith⟩
    let y : ℝ → ℝ := fun r ↦ (z r).2
    have hy0 : y 0 = x := by change (z 0).2 = x; rw [hz.apply_zero]
    have hy_anti : StrictAntiOn y (Set.Ico 0 R_max) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
      have h := hz2 r₁ hr₁ r₂ hr₂ hr₁₂
      change y r₂ < y r₁; nlinarith
    have hy_le : ∀ r ∈ Set.Ico 0 R_max, y r ≤ x - c₁ * r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp [hy0]
      · have h := hz2 0 ⟨le_rfl, hR_pos⟩ r hr hr_pos
        change y r - y 0 ≤ -c₁ * (r - 0) at h; linarith [hy0]
    have hy_bdd : BddBelow (y '' Set.Ioo 0 R_max) :=
      ⟨a₁, by rintro _ ⟨r, hr, rfl⟩; exact (hz.mem_domain (Set.Ioo_subset_Ico_self hr)).2.1.le⟩
    have hy_ne : (Set.Ioo 0 R_max).Nonempty := Set.nonempty_Ioo.mpr hR_pos
    set L : ℝ := sInf (y '' Set.Ioo 0 R_max)
    have hy_tend : Tendsto y (𝓝[<] R_max) (𝓝 L) :=
      (hy_anti.antitoneOn.mono Set.Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left hy_ne hy_bdd
    have ha₁_le_L : a₁ ≤ L := le_csInf (hy_ne.image y) (by
      rintro _ ⟨r, hr, rfl⟩; exact (hz.mem_domain (Set.Ioo_subset_Ico_self hr)).2.1.le)
    have hL_eq : L = a₁ := by
      by_contra hne
      have ha₁_lt_L : a₁ < L := lt_of_le_of_ne ha₁_le_L (Ne.symm hne)
      obtain ⟨r₀, hr₀, hout⟩ := hexit (Set.Icc τ₁ t ×ˢ Set.Icc L x)
        (isCompact_Icc.prod isCompact_Icc) fun p hp ↦
          ⟨⟨lt_of_lt_of_le hτ₁_mem.1 hp.1.1, lt_of_le_of_lt hp.1.2 ht.2⟩,
            ⟨lt_of_lt_of_le ha₁_lt_L hp.2.1, lt_of_le_of_lt hp.2.2 hx.2⟩⟩
      apply hout r₀ ⟨le_rfl, hr₀.2⟩
      refine ⟨⟨by rw [hz1 r₀ hr₀]; dsimp [τ₁]; linarith [hr₀.2],
        by rw [hz1 r₀ hr₀]; linarith [hr₀.1]⟩, ?_, ?_⟩
      · rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos
        · have hmid : R_max / 2 ∈ Set.Ioo 0 R_max := ⟨half_pos hR_pos, half_lt_self hR_pos⟩
          exact (csInf_le hy_bdd ⟨R_max / 2, hmid, rfl⟩).trans
            (hy_anti ⟨le_rfl, hR_pos⟩ (Set.Ioo_subset_Ico_self hmid) hmid.1).le
        · exact csInf_le hy_bdd ⟨r₀, ⟨hr₀_pos, hr₀.2⟩, rfl⟩
      · have h := hy_le r₀ hr₀
        have hcr : 0 ≤ c₁ * r₀ := mul_nonneg hc₁.le hr₀.1
        change y r₀ ≤ x; linarith
    rw [hL_eq] at hy_tend
    let X₁ : ℝ → ℝ := fun s ↦ if s = τ₁ then a₁ else y (t - s)
    have hX₁_τ : X₁ τ₁ = a₁ := ite_eq_left rfl
    have hX₁_Ioc : ∀ s ∈ Set.Ioc τ₁ t, X₁ s = y (t - s) := fun s hs ↦ ite_eq_right hs.1.ne'
    have hmap_Ioc : MapsTo (fun s ↦ t - s) (Set.Ioc τ₁ t) (Set.Ico 0 R_max) :=
      fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by dsimp [τ₁] at hs; linarith [hs.1]⟩
    have hy_cont : ContinuousOn y (Set.Ico 0 R_max) :=
      continuous_snd.comp_continuousOn hz.continuousOn
    refine ⟨τ₁, hτ₁_mem, X₁, ⟨?_, ?_⟩, ⟨hX₁_τ, ?_⟩, ?_, ?_⟩
    · intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · have hIcc_eq : Set.Icc τ₁ t = insert τ₁ (Set.Ioc τ₁ t) := by
          ext u; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm fun h ↦ ⟨h, h2⟩,
            fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨le_rfl, hτ₁_mem.2.le⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        rw [hIcc_eq, continuousWithinAt_insert_self]
        change Tendsto X₁ (𝓝[Set.Ioc τ₁ t] τ₁) (𝓝 (X₁ τ₁)); rw [hX₁_τ]
        have hc : Continuous (fun u : ℝ ↦ t - u) := continuous_const.sub continuous_id
        have ht0 : Tendsto (fun u : ℝ ↦ t - u) (𝓝 τ₁) (𝓝 (t - τ₁)) := hc.continuousAt.tendsto
        rw [show t - τ₁ = R_max by dsimp [τ₁]; ring] at ht0
        have hsub_tend : Tendsto (fun u ↦ t - u) (𝓝[Set.Ioc τ₁ t] τ₁) (𝓝[<] R_max) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht0.mono_left nhdsWithin_le_nhds, by
            filter_upwards [self_mem_nhdsWithin] with u hu
            dsimp [τ₁] at hu; exact Set.mem_Iio.mpr (by linarith [hu.1])⟩
        exact (hy_tend.comp hsub_tend).congr'
          (eventually_nhdsWithin_of_forall fun u hu ↦ (hX₁_Ioc u hu).symm)
      · have hcw : ContinuousWithinAt (fun u ↦ y (t - u)) (Set.Ioc τ₁ t) s :=
          hy_cont.comp (continuousOn_const.sub continuousOn_id) hmap_Ioc s ⟨hs_gt, hs.2⟩
        exact (hcw.congr hX₁_Ioc (hX₁_Ioc s ⟨hs_gt, hs.2⟩)).mono_of_mem_nhdsWithin
          (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hs_gt)) fun _ hu ↦ ⟨hu.2, hu.1.2⟩)
    · intro s₁ hs₁ s₂ hs₂ hs₁₂
      have hs₂_gt : τ₁ < s₂ := lt_of_le_of_lt hs₁.1 hs₁₂
      rw [hX₁_Ioc s₂ ⟨hs₂_gt, hs₂.2⟩]
      rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_gt
      · rw [hX₁_τ]; exact (hz.mem_domain (hmap_Ioc ⟨hs₂_gt, hs₂.2⟩)).2.1
      · rw [hX₁_Ioc s₁ ⟨hs₁_gt, hs₁.2⟩]
        exact hy_anti (hmap_Ioc ⟨hs₂_gt, hs₂.2⟩) (hmap_Ioc ⟨hs₁_gt, hs₁.2⟩) (by linarith)
    · rw [hX₁_Ioc t ⟨hτ₁_mem.2, le_rfl⟩, sub_self, hy0]
    · intro s hs
      have hs_Ioc : s ∈ Set.Ioc τ₁ t := ⟨hs.1, hs.2.le⟩
      have hr_Ioo : t - s ∈ Set.Ioo 0 R_max :=
        ⟨sub_pos.mpr hs.2, by dsimp [τ₁] at hs; linarith [hs.1]⟩
      refine ⟨⟨by rw [hX₁_Ioc s hs_Ioc]; exact (hz.mem_domain (Set.Ioo_subset_Ico_self hr_Ioo)).2.1,
        by rw [hX₁_Ioc s hs_Ioc, ← hy0]
           exact hy_anti ⟨le_rfl, hR_pos⟩ (Set.Ioo_subset_Ico_self hr_Ioo) hr_Ioo.1⟩, ?_⟩
      have hy_d : HasDerivAt y (-lam₁ s (X₁ s)) (t - s) := by
        have hd : HasDerivAt y (-lam₁ (z (t - s)).1 (z (t - s)).2) (t - s) :=
          hasDerivAt_snd (hz.hasDerivAt hr_Ioo)
        have hz1_eq : (z (t - s)).1 = s := by
          rw [hz1 (t - s) (Set.Ioo_subset_Ico_self hr_Ioo)]; ring
        have hz2_eq : (z (t - s)).2 = X₁ s := (hX₁_Ioc s hs_Ioc).symm
        rw [hz1_eq, hz2_eq] at hd; exact hd
      have hsub_d : HasDerivAt (fun u ↦ t - u) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hcomp_d : HasDerivAt (fun u ↦ y (t - u)) (lam₁ s (X₁ s)) s :=
        (hy_d.comp s hsub_d).congr_deriv (by ring)
      exact hcomp_d.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu; exact hX₁_Ioc u ⟨hu.1, hu.2.le⟩)
    · intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · rw [hX₁_τ]
        have hcr := (le_div_iff₀ hc₁).mp hR_le
        dsimp [τ₁]; linarith
      · rw [hX₁_Ioc s ⟨hs_gt, hs.2⟩]; exact hy_le (t - s) (hmap_Ioc ⟨hs_gt, hs.2⟩)

/-- Backward existence and downstream exit at `a₂` for the left-going characteristic curve. -/
theorem exists_backward_left_characteristic
    {ts tf a₁ a₂ c₂ t x : ℝ} {lam₂ : ℝ → ℝ → ℝ}
    (hab : a₁ < a₂) (hc₂ : 0 < c₂)
    (ht : t ∈ Set.Ioo (ts + (a₂ - a₁) / c₂) tf) (hx : x ∈ Set.Ioo a₁ a₂)
    (hlam₂_lip : LocallyLipschitzOn (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) (Function.uncurry lam₂))
    (hlam₂_le : ∀ s ∈ Set.Ioo ts tf, ∀ y ∈ Set.Ioo a₁ a₂, lam₂ s y ≤ -c₂) :
    ∃ τ₂ ∈ Set.Ioo ts t, ∃ X₂ : ℝ → ℝ,
      (ContinuousOn X₂ (Set.Icc τ₂ t) ∧ StrictAntiOn X₂ (Set.Icc τ₂ t)) ∧
      (X₂ τ₂ = a₂ ∧ X₂ t = x) ∧
      (∀ s ∈ Set.Ioo τ₂ t, X₂ s ∈ Set.Ioo x a₂ ∧ HasDerivAt X₂ (lam₂ s (X₂ s)) s) ∧
      (∀ s ∈ Set.Icc τ₂ t, x + c₂ * (t - s) ≤ X₂ s) := by
  let lam₁' : ℝ → ℝ → ℝ := fun s y ↦ -lam₂ s (-y)
  have ht' : t ∈ Set.Ioo (ts + (-a₁ - -a₂) / c₂) tf := by convert ht using 3; ring
  have hlam₁'_lip : LocallyLipschitzOn
      (Set.Ioo ts tf ×ˢ Set.Ioo (-a₂) (-a₁)) (Function.uncurry lam₁') := by
    intro p₀ hp₀
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, -p.2)
    have hφp₀ : φ p₀ ∈ Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂ :=
      ⟨hp₀.1, ⟨by dsimp [φ]; linarith [hp₀.2.2], by dsimp [φ]; linarith [hp₀.2.1]⟩⟩
    obtain ⟨K, U, hU, hlip⟩ := hlam₂_lip hφp₀
    have hφ_tend : Tendsto φ (𝓝[Set.Ioo ts tf ×ˢ Set.Ioo (-a₂) (-a₁)] p₀)
        (𝓝[Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂] (φ p₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.prodMk continuous_snd.neg :
        Continuous φ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp ↦
          ⟨hp.1, ⟨by dsimp [φ]; linarith [hp.2.2], by dsimp [φ]; linarith [hp.2.1]⟩⟩⟩
    refine ⟨K, φ ⁻¹' U, hφ_tend hU, fun p hp q hq ↦ ?_⟩
    change edist (-lam₂ p.1 (-p.2)) (-lam₂ q.1 (-q.2)) ≤ K * edist p q
    rw [edist_neg_neg, ← show edist (φ p) (φ q) = edist p q by
      simp only [φ, Prod.edist_eq, edist_neg_neg]]
    exact hlip hp hq
  obtain ⟨τ₂, hτ₂, X₁', ⟨hcont, hmono⟩, ⟨hXτ, hXt⟩, hderiv, hbound⟩ :=
    exists_backward_right_characteristic (neg_lt_neg hab) hc₂ ht' ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
      hlam₁'_lip fun s hs y hy ↦ by
        dsimp [lam₁']; linarith [hlam₂_le s hs (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩]
  refine ⟨τ₂, hτ₂, fun s ↦ -X₁' s, ⟨hcont.neg, hmono.neg⟩,
    ⟨by dsimp; rw [hXτ, neg_neg], by dsimp; rw [hXt, neg_neg]⟩,
    fun s hs ↦ ?_, fun s hs ↦ by linarith [hbound s hs]⟩
  obtain ⟨hmem, hd⟩ := hderiv s hs
  refine ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, ?_⟩
  convert hd.neg using 1; dsimp [lam₁']; ring

/-! ### Evolution along characteristics, change of variables, and Riemann-invariant lower bounds -/

/-- Integrating `∂_t R + λ ∂_x R = -g b'` along a characteristic curve `X` on `[τ, t]` with
`X(t) = x` yields `R(t, x) - R(τ, X(τ)) = -g ∫_τ^t b'(X(s)) ds`. -/
theorem riemannInv_along_characteristic_eq
    {g ts tf a₁ a₂ τ t x : ℝ} {R lam : ℝ → ℝ → ℝ} {b X : ℝ → ℝ}
    (hτ_ts : ts < τ) (hτ_t : τ < t) (ht_tf : t < tf) (hx : x ∈ Set.Ioo a₁ a₂)
    (hR_cont : ContinuousOn (Function.uncurry R) (Set.Ioo ts tf ×ˢ Set.Icc a₁ a₂))
    (hR_c1 : ContDiffOn ℝ 1 (Function.uncurry R) (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂))
    (hX_cont : ContinuousOn X (Set.Icc τ t)) (hX_τ : X τ ∈ Set.Icc a₁ a₂) (hX_t : X t = x)
    (hX_deriv : ∀ s ∈ Set.Ioo τ t, X s ∈ Set.Ioo a₁ a₂ ∧ HasDerivAt X (lam s (X s)) s)
    (hbal : ∀ s ∈ Set.Ioo τ t,
      partialT R s (X s) + lam s (X s) * partialX R s (X s) = -g * deriv b (X s))
    (hdb_cont : ContinuousOn (deriv b) (Set.Icc a₁ a₂)) :
    R t x - R τ (X τ) = -g * ∫ s in τ..t, deriv b (X s) := by
  have hX_Icc : ∀ s ∈ Set.Icc τ t, X s ∈ Set.Icc a₁ a₂ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs1
    · exact hX_τ
    · rcases eq_or_lt_of_le hs.2 with rfl | hs2
      · rw [hX_t]; exact Set.Ioo_subset_Icc_self hx
      · exact Set.Ioo_subset_Icc_self (hX_deriv s ⟨hs1, hs2⟩).1
  let φ : ℝ → ℝ := fun s ↦ R s (X s)
  have hφ_cont : ContinuousOn φ (Set.Icc τ t) :=
    hR_cont.comp (continuousOn_id.prodMk hX_cont) fun s hs ↦
      ⟨⟨lt_of_lt_of_le hτ_ts hs.1, lt_of_le_of_lt hs.2 ht_tf⟩, hX_Icc s hs⟩
  have hopen : IsOpen (Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂) := isOpen_Ioo.prod isOpen_Ioo
  have hφ_deriv : ∀ s ∈ Set.Ioo τ t, HasDerivAt φ (-g * deriv b (X s)) s := by
    intro s hs
    obtain ⟨hXs, hdX⟩ := hX_deriv s hs
    have hmem_s : (s, X s) ∈ Set.Ioo ts tf ×ˢ Set.Ioo a₁ a₂ :=
      ⟨⟨hτ_ts.trans hs.1, hs.2.trans ht_tf⟩, hXs⟩
    have hdR : DifferentiableAt ℝ (Function.uncurry R) (s, X s) :=
      (hR_c1.contDiffAt (hopen.mem_nhds hmem_s)).differentiableAt one_ne_zero
    let L := fderiv ℝ (Function.uncurry R) (s, X s)
    have hpT : partialT R s (X s) = L (1, 0) := by
      rw [partialT_apply]
      exact (hdR.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s (X s)))).deriv
    have hpX : partialX R s (X s) = L (0, 1) := by
      rw [partialX_apply]
      exact (hdR.hasFDerivAt.comp_hasDerivAt (X s)
        (HasDerivAt.prodMk (hasDerivAt_const (X s) s) (hasDerivAt_id' (X s)))).deriv
    have hcomp : HasDerivAt φ (L (1, lam s (X s))) s := by
      change HasDerivAt (Function.uncurry R ∘ fun u ↦ (u, X u)) (L (1, lam s (X s))) s
      exact hdR.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id' s) hdX)
    have hvec : ((1, lam s (X s)) : ℝ × ℝ) =
        (1 : ℝ) • ((1, 0) : ℝ × ℝ) + (lam s (X s)) • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    have hlin : L (1, lam s (X s)) = -g * deriv b (X s) := by
      rw [hvec, L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul, one_mul,
        ← hpT, ← hpX, hbal s hs]
    exact hlin ▸ hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ_t.le hφ_cont hφ_deriv
    (((hdb_cont.comp hX_cont hX_Icc).intervalIntegrable_of_Icc hτ_t.le).const_mul (-g))
  dsimp [φ] at hftc
  rw [hX_t, intervalIntegral.integral_const_mul] at hftc; linarith

end Papers.arxiv_2510_03505
