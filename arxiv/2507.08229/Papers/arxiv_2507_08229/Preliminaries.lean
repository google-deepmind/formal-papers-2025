module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SubcriticalTrace.Euclidean

import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension

/-!
# Preliminaries: Standing Hypotheses and Ambient Sobolev Embeddings (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes the standing hypotheses `(C1)`–`(C5)`,
subcritical interior and boundary Sobolev growth exponents, and the canonical continuous inclusions
and compact trace embeddings on $W = W^{1,\max\{p,q\}}(\Omega)$ for a bounded Lipschitz domain
$\Omega \subset \mathbb{R}^N$ ($N \ge 2$, $1 < p, q < \infty$, $p \neq q$, $r = \max\{p, q\}$).

## Main declarations

* **Standing hypotheses and subcritical exponents**:
  `SubcriticalInteriorExponent`, `ennreal_subcritical_of_interior`,
  `SubcriticalBoundaryExponent`, `ennreal_subcritical_of_boundary`,
  `CondC1`, `CondC2`, `nonempty_of_condC2`, `CondC3`, `CondC4`, `CondC5`,
  `abs_g_le_on_closure_of_condC3_condC5`, `ae_abs_g_le_surface_of_condC3_condC5`.
* **Ambient space, inclusions, and boundary traces**:
  `memLp_top_ae_abs_le`, `toW1p`, `toW1q`, `traceLq`, `frontierTraceLp_w1pToW1pOfLe_ae`,
  `traceLq_ae_eq_frontierTraceLp`, `traceLq_ae_eq_of_continuousOn`,
  `isCompactOperator_traceLq`, `isCompactOperator_valueLp_W`, `isCompactOperator_valueLq_W`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Hypotheses `(C1)`–`(C5)` (lines 105–129): `CondC1`–`CondC5`.
* Ambient space inclusions $W \hookrightarrow W^{1,p}(\Omega), W^{1,q}(\Omega)$ and compact
  interior/boundary trace embeddings (lines 173, 273–276).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Standing Hypotheses `(C1)`–`(C5)` and Subcritical Exponents -/

section StandingHypotheses

/-- Subcritical interior growth exponent condition `0 ≤ s₁` and `s₁ < r^* - 1` when `r < N`. -/
@[nolint defsWithUnderscore]
def SubcriticalInteriorExponent (N : ℕ) (r : ℝ≥0∞) (s₁ : ℝ) : Prop :=
  0 ≤ s₁ ∧ (r.toReal < N → s₁ < r.toReal * N / (N - r.toReal) - 1)

/-- Definitional unfolding of `SubcriticalInteriorExponent`. -/
theorem subcriticalInteriorExponent_def (N : ℕ) (r : ℝ≥0∞) (s₁ : ℝ) :
    SubcriticalInteriorExponent N r s₁ ↔
      0 ≤ s₁ ∧ (r.toReal < N → s₁ < r.toReal * N / (N - r.toReal) - 1) := by rfl

/-- Characterization of `SubcriticalInteriorExponent`. -/
@[simp, grind =]
theorem subcriticalInteriorExponent_iff (N : ℕ) (r : ℝ≥0∞) (s₁ : ℝ) :
    SubcriticalInteriorExponent N r s₁ ↔
      0 ≤ s₁ ∧ (r.toReal < N → s₁ < r.toReal * N / (N - r.toReal) - 1) := by rfl

/-- Extended-real subcritical Sobolev condition from `SubcriticalInteriorExponent N r s₁`. -/
theorem ennreal_subcritical_of_interior {N : ℕ} {r : ℝ≥0∞} {s₁ : ℝ}
    (hN : 2 ≤ N) (hr1 : 1 < r) (hr_top : r ≠ ⊤) (hs₁ : SubcriticalInteriorExponent N r s₁) :
    r⁻¹ < (ENNReal.ofReal (s₁ + 1))⁻¹ + (N : ℝ≥0∞)⁻¹ := by
  have hr_gt : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr1
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_gt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s₁ + 1 := by linarith [hs₁.1]
  have hreal : r.toReal⁻¹ < (s₁ + 1)⁻¹ + (N : ℝ)⁻¹ := by
    rcases lt_or_ge r.toReal N with hrN | hNr
    · have hsub_pos : 0 < (N : ℝ) - r.toReal := sub_pos.mpr hrN
      have hinv := inv_strictAnti₀ hs_pos
        (by linarith [hs₁.2 hrN] : s₁ + 1 < r.toReal * N / (N - r.toReal))
      rw [inv_div] at hinv
      have hid : ((N : ℝ) - r.toReal) / (r.toReal * N) = r.toReal⁻¹ - (N : ℝ)⁻¹ := by field_simp
      linarith
    · exact lt_of_le_of_lt (inv_anti₀ hN_pos hNr) (lt_add_of_pos_left _ (inv_pos.mpr hs_pos))
  rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_inv_of_pos hr_pos,
    ← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_inv_of_pos hN_pos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal

/-- Subcritical boundary trace growth exponent condition `0 ≤ s₂` and `s₂ < r_* - 1` when
`r < N`. -/
@[nolint defsWithUnderscore]
def SubcriticalBoundaryExponent (N : ℕ) (r : ℝ≥0∞) (s₂ : ℝ) : Prop :=
  0 ≤ s₂ ∧ (r.toReal < N → s₂ < r.toReal * (N - 1 : ℕ) / (N - r.toReal) - 1)

/-- Definitional unfolding of `SubcriticalBoundaryExponent`. -/
theorem subcriticalBoundaryExponent_def (N : ℕ) (r : ℝ≥0∞) (s₂ : ℝ) :
    SubcriticalBoundaryExponent N r s₂ ↔
      0 ≤ s₂ ∧ (r.toReal < N → s₂ < r.toReal * (N - 1 : ℕ) / (N - r.toReal) - 1) := by rfl

/-- Characterization of `SubcriticalBoundaryExponent`. -/
@[simp, grind =]
theorem subcriticalBoundaryExponent_iff (N : ℕ) (r : ℝ≥0∞) (s₂ : ℝ) :
    SubcriticalBoundaryExponent N r s₂ ↔
      0 ≤ s₂ ∧ (r.toReal < N → s₂ < r.toReal * (N - 1 : ℕ) / (N - r.toReal) - 1) := by rfl

/-- Extended-real boundary trace condition from `SubcriticalBoundaryExponent N r s₂`. -/
theorem ennreal_subcritical_of_boundary {N : ℕ} {r : ℝ≥0∞} {s₂ : ℝ}
    (hN : 2 ≤ N) (hr1 : 1 < r) (hr_top : r ≠ ⊤) (hs₂ : SubcriticalBoundaryExponent N r s₂) :
    (N : ℝ≥0∞) * r⁻¹ < ((N - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (s₂ + 1))⁻¹ + 1 := by
  have hr_gt : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr1
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_gt
  have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s₂ + 1 := by linarith [hs₂.1]
  have hreal : (N : ℝ) * r.toReal⁻¹ < ((N - 1 : ℕ) : ℝ) * (s₂ + 1)⁻¹ + 1 := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rcases lt_or_ge r.toReal N with hrN | hNr
    · have hsub_pos : 0 < (N : ℝ) - r.toReal := sub_pos.mpr hrN
      have hinv := inv_strictAnti₀ hs_pos
        (by linarith [hs₂.2 hrN] : s₂ + 1 < r.toReal * ((N - 1 : ℕ) : ℝ) / (N - r.toReal))
      rw [inv_div] at hinv
      have hmul := mul_lt_mul_of_pos_left hinv hN1_pos
      have hid : ((N - 1 : ℕ) : ℝ) * (((N : ℝ) - r.toReal) /
          (r.toReal * ((N - 1 : ℕ) : ℝ))) = (N : ℝ) * r.toReal⁻¹ - 1 := by
        rw [hcast]
        have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      linarith
    · have hmul_le : (N : ℝ) * r.toReal⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hr_pos]; exact hNr
      linarith [mul_pos hN1_pos (inv_pos.mpr hs_pos)]
  rw [← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_inv_of_pos hr_pos,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_natCast (N - 1),
    ← ENNReal.ofReal_inv_of_pos hs_pos, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (N - 1)),
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal

section DomainConds

variable {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))

/-- Standing hypothesis `(C1)`: `c₁, c₂ ∈ L^∞(Ω)`, `c₁, c₂ ≥ 0` a.e., `∫_Ω c₁ > 0`, `∫_Ω c₂ > 0`. -/
@[nolint defsWithUnderscore]
def CondC1 (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemLp c₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
  MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x) ∧
  0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₁ x) ∧
  0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x)

/-- Definitional unfolding of `CondC1`. -/
theorem condC1_def (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ) :
    CondC1 Ω c₁ c₂ ↔
      MemLp c₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₁ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) := by rfl

/-- Characterization of `CondC1`. -/
@[simp, grind =]
theorem condC1_iff (c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ) :
    CondC1 Ω c₁ c₂ ↔
      MemLp c₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp c₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₂ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₁ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c₂ x) := by rfl

/-- Standing hypothesis `(C2)`: `m ∈ L^∞(Ω)`, `ρ ∈ L^∞(∂Ω)`, `m ≥ 0`, `ρ ≥ 0`,
`∫_Ω m + ∫_{∂Ω} ρ > 0`. -/
@[nolint defsWithUnderscore]
def CondC2 (m ρ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemLp m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
  MemLp ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ m x) ∧
  (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ ρ x) ∧
  0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) +
    ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))

/-- Definitional unfolding of `CondC2`. -/
theorem condC2_def (m ρ : EuclideanSpace ℝ (Fin N) → ℝ) :
    CondC2 Ω m ρ ↔
      MemLp m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ m x) ∧
      (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ ρ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) +
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

/-- Characterization of `CondC2`. -/
@[simp, grind =]
theorem condC2_iff (m ρ : EuclideanSpace ℝ (Fin N) → ℝ) :
    CondC2 Ω m ρ ↔
      MemLp m ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp ρ ⊤ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ m x) ∧
      (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ ρ x) ∧
      0 < (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) +
        ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) := by rfl

/-- Under `(C2)`, the open domain `Ω` is nonempty. -/
theorem nonempty_of_condC2 {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ) :
    (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hfr : frontier (Ω : Set (EuclideanSpace ℝ (Fin N))) = ∅ := by rw [hempty, frontier_empty]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), m x) = 0 := by simp [hempty]
  have h2 : ∫ x, ρ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) = 0 := by
    rw [euclideanSurfaceMeasure_def, hfr, Measure.restrict_empty, integral_zero_measure]
  linarith [hc2.2.2.2.2]

/-- Standing hypothesis `(C3)`: continuity of `f` and `g` on `closure Ω × ℝ`. -/
@[nolint defsWithUnderscore]
def CondC3 (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) ∧
  ContinuousOn (Function.uncurry g) (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ)

/-- Definitional unfolding of `CondC3`. -/
theorem condC3_def (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC3 Ω f g ↔
      ContinuousOn (Function.uncurry f) (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry g)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) := by rfl

/-- Characterization of `CondC3`. -/
@[simp, grind =]
theorem condC3_iff (f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC3 Ω f g ↔
      ContinuousOn (Function.uncurry f) (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) ∧
      ContinuousOn (Function.uncurry g)
        (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ) := by rfl

/-- Standing hypothesis `(C4)`: subcritical polynomial growth of `f`. -/
@[nolint defsWithUnderscore]
def CondC4 (r : ℝ≥0∞) (a₁ a₂ s₁ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ SubcriticalInteriorExponent N r s₁ ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
    ∀ u : ℝ, |f x u| ≤ a₁ + a₂ * |u| ^ s₁)

/-- Definitional unfolding of `CondC4`. -/
theorem condC4_def (r : ℝ≥0∞) (a₁ a₂ s₁ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC4 Ω r a₁ a₂ s₁ f ↔
      0 < a₁ ∧ 0 < a₂ ∧ SubcriticalInteriorExponent N r s₁ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ u : ℝ, |f x u| ≤ a₁ + a₂ * |u| ^ s₁) := by rfl

/-- Characterization of `CondC4`. -/
@[simp, grind =]
theorem condC4_iff (r : ℝ≥0∞) (a₁ a₂ s₁ : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC4 Ω r a₁ a₂ s₁ f ↔
      0 < a₁ ∧ 0 < a₂ ∧ SubcriticalInteriorExponent N r s₁ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ u : ℝ, |f x u| ≤ a₁ + a₂ * |u| ^ s₁) := by rfl

/-- Standing hypothesis `(C5)`: subcritical polynomial growth of `g`. -/
@[nolint defsWithUnderscore]
def CondC5 (r : ℝ≥0∞) (b₁ b₂ s₂ : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  0 < b₁ ∧ 0 < b₂ ∧ SubcriticalBoundaryExponent N r s₂ ∧
  (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
    ∀ u : ℝ, |g x u| ≤ b₁ + b₂ * |u| ^ s₂)

/-- Definitional unfolding of `CondC5`. -/
theorem condC5_def (r : ℝ≥0∞) (b₁ b₂ s₂ : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC5 Ω r b₁ b₂ s₂ g ↔
      0 < b₁ ∧ 0 < b₂ ∧ SubcriticalBoundaryExponent N r s₂ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ u : ℝ, |g x u| ≤ b₁ + b₂ * |u| ^ s₂) := by rfl

/-- Characterization of `CondC5`. -/
@[simp, grind =]
theorem condC5_iff (r : ℝ≥0∞) (b₁ b₂ s₂ : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) :
    CondC5 Ω r b₁ b₂ s₂ g ↔
      0 < b₁ ∧ 0 < b₂ ∧ SubcriticalBoundaryExponent N r s₂ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ∀ u : ℝ, |g x u| ≤ b₁ + b₂ * |u| ^ s₂) := by rfl

end DomainConds

/-- Extension of the `CondC5` growth bound to all `x ∈ closure Ω` and `u : ℝ` via `CondC3`. -/
theorem abs_g_le_on_closure_of_condC3_condC5 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {r : ℝ≥0∞} {b₁ b₂ s₂ : ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) (hc5 : CondC5 Ω r b₁ b₂ s₂ g) :
    ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ u : ℝ, |g x u| ≤ b₁ + b₂ * |u| ^ s₂ := by
  intro x hx u
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    {y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))) | |g y u| ≤ b₁ + b₂ * |u| ^ s₂}
  have hS_closed : IsClosed S :=
    ((hc3.2.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨hy, mem_univ u⟩).abs).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  suffices hmem : x ∈ S from hmem.2
  rw [← hS_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y₀, hy₀_Ω, hy₀_dist⟩ := Metric.mem_closure_iff.mp hx ε hε
  let U : Set (EuclideanSpace ℝ (Fin N)) := ball x ε ∩ (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hU_open : IsOpen U := isOpen_ball.inter Ω.isOpen
  have hU_res_pos : 0 < volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) U := by
    rw [Measure.restrict_apply hU_open.measurableSet,
      inter_eq_self_of_subset_left inter_subset_right]
    exact hU_open.measure_pos volume ⟨y₀, mem_ball_comm.mp hy₀_dist, hy₀_Ω⟩
  have hnot_sub : ¬ (U ⊆ {y | ¬ (∀ v : ℝ, |g y v| ≤ b₁ + b₂ * |v| ^ s₂)}) := fun hsub ↦
    hU_res_pos.ne' (measure_mono_null hsub (ae_iff.mp hc5.2.2.2))
  rw [not_subset] at hnot_sub
  obtain ⟨y, ⟨hy_ball, hy_Ω⟩, hy_bound⟩ := hnot_sub
  exact ⟨y, ⟨subset_closure hy_Ω, not_not.mp hy_bound u⟩, mem_ball_comm.mp hy_ball⟩

/-- Corollary of `abs_g_le_on_closure_of_condC3_condC5`: growth bound `a.e.` on `∂Ω`. -/
theorem ae_abs_g_le_surface_of_condC3_condC5 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {r : ℝ≥0∞} {b₁ b₂ s₂ : ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc3 : CondC3 Ω f g) (hc5 : CondC5 Ω r b₁ b₂ s₂ g) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ u : ℝ, |g x u| ≤ b₁ + b₂ * |u| ^ s₂ := by
  rw [euclideanSurfaceMeasure_def]
  exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦
    abs_g_le_on_closure_of_condC3_condC5 hc3 hc5 x (frontier_subset_closure hx)

end StandingHypotheses

/-! ### 2. Ambient Space $W^{1,r}(\Omega)$, Inclusions, and Boundary Traces -/

section AmbientSpaceAndInclusions

/-- Almost-everywhere bound `|c x| ≤ (eLpNorm c ⊤ μ).toReal` for `c ∈ L^∞(μ)`. -/
theorem memLp_top_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : α → ℝ} (hc : MemLp c ⊤ μ) :
    ∀ᵐ x ∂μ, |c x| ≤ (eLpNorm c ⊤ μ).toReal := by
  have hae : ∀ᵐ x ∂μ, ‖c x‖ₑ ≤ eLpNorm c ⊤ μ :=
    (eLpNorm_exponent_top hc.aestronglyMeasurable).symm ▸ ae_le_eLpNormEssSup
  refine hae.mono fun x hx ↦ ?_
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg (c x))] using
    ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
      (hx.trans_eq (ENNReal.ofReal_toReal hc.eLpNorm_lt_top.ne).symm)

private lemma max_ne_top {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) : max p q ≠ ⊤ :=
  (max_lt hp.lt_top hq.lt_top).ne

private lemma pos_dim_of_lipschitz {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) : 0 < N := by
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1

private def splitOpens {N : ℕ} (hN : 0 < N) (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
  ⟨euclideanSplitEquiv hN '' (Ω : Set (EuclideanSpace ℝ (Fin N))),
    (euclideanSplitEquiv hN).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitOpens_eq_preimage {N : ℕ} (hN : 0 < N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    (splitOpens hN Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) =
      (euclideanSplitEquiv hN).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
  (euclideanSplitEquiv hN).toEquiv.image_eq_preimage_symm _

private lemma coe_eq_preimage_splitOpens {N : ℕ} (hN : 0 < N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      (euclideanSplitEquiv hN).toAffineIsometryEquiv ⁻¹'
        (splitOpens hN Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) :=
  ((euclideanSplitEquiv hN).injective.preimage_image _).symm

/-- Continuous linear inclusion `W^{1,max p q}(Ω) →L[ℝ] W^{1,p}(Ω)` on a bounded Lipschitz
domain `Ω ⊆ ℝ^N`. -/
@[nolint defsWithUnderscore]
def toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] :
    W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p :=
  w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_left p q)

/-- Definitional unfolding of `toW1p`. -/
theorem toW1p_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    toW1p hΩ p q u =
      w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_left p q) u := by rfl

/-- Almost-everywhere value agreement of `toW1p hΩ p q u` with `u`. -/
theorem value_toW1p_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    W1p.value (toW1p hΩ p q u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.value u :=
  value_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_left p q) u

/-- Almost-everywhere gradient agreement of `toW1p hΩ p q u` with `u`. -/
theorem gradient_toW1p_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    W1p.gradient (toW1p hΩ p q u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.gradient u :=
  gradient_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_left p q) u

/-- Injectivity of `toW1p`. -/
theorem injective_toW1p {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] :
    Function.Injective (toW1p hΩ p q) :=
  injective_w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_left p q)

/-- Continuous linear inclusion `W^{1,max p q}(Ω) →L[ℝ] W^{1,q}(Ω)` on a bounded Lipschitz
domain `Ω ⊆ ℝ^N`. -/
@[nolint defsWithUnderscore]
def toW1q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] :
    W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q :=
  w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_right p q)

/-- Definitional unfolding of `toW1q`. -/
theorem toW1q_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    toW1q hΩ p q u =
      w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_right p q) u := by rfl

/-- Almost-everywhere value agreement of `toW1q hΩ p q u` with `u`. -/
theorem value_toW1q_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    W1p.value (toW1q hΩ p q u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.value u :=
  value_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_right p q) u

/-- Almost-everywhere gradient agreement of `toW1q hΩ p q u` with `u`. -/
theorem gradient_toW1q_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (u : W1p volume Ω (max p q)) :
    W1p.gradient (toW1q hΩ p q u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      W1p.gradient u :=
  gradient_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_right p q) u

/-- Injectivity of `toW1q`. -/
theorem injective_toW1q {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] :
    Function.Injective (toW1q hΩ p q) :=
  injective_w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 (le_max_right p q)

/-- Compactness of the canonical embedding `W^{1,max p q}(Ω) →L[ℝ] L^p(Ω)`. -/
theorem isCompactOperator_valueLp_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ max p q)] :
    IsCompactOperator ((W1p.valueL (mu := volume) (Omega := Ω) (p := p)).comp (toW1p hΩ p q)) :=
  isCompactOperator_valueL_of_le hΩ (le_max_left p q)

/-- Compactness of the canonical embedding `W^{1,max p q}(Ω) →L[ℝ] L^q(Ω)`. -/
theorem isCompactOperator_valueLq_W {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] :
    IsCompactOperator ((W1p.valueL (mu := volume) (Omega := Ω) (p := q)).comp (toW1q hΩ p q)) :=
  isCompactOperator_valueL_of_le hΩ (le_max_right p q)

private lemma isFiniteMeasure_surface {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine ⟨?_⟩
  have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
  rwa [euclideanSurfaceMeasure_univ]

private def lpSurfaceOfLe {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂) :
    Lp ℝ p₂ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ p₁ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let _ : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent hp).toLp (f : EuclideanSpace ℝ (Fin N) → ℝ)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (f₁ + f₂)).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f₁).mono_exponent hp).toLp _)
            (((Lp.memLp f₂).mono_exponent hp).toLp _),
          ((Lp.memLp f₁).mono_exponent hp).coeFn_toLp,
          ((Lp.memLp f₂).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5]
      map_smul' := fun t f ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (t • f)).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_smul t (((Lp.memLp f).mono_exponent hp).toLp _),
          ((Lp.memLp f).mono_exponent hp).coeFn_toLp,
          Lp.coeFn_smul t f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
    ((σ Set.univ ^ (1 / p₁.toReal - 1 / p₂.toReal)).toReal)
    fun f ↦ by
      have hexp : 0 ≤ 1 / p₁.toReal - 1 / p₂.toReal := by
        rcases eq_or_ne p₂ ∞ with rfl | hp₂
        · simp only [ENNReal.toReal_top, div_zero, sub_zero]; positivity
        · exact sub_nonneg.2 (one_div_le_one_div_of_le (ENNReal.toReal_pos
            (zero_lt_one.trans_le Fact.out).ne' (ne_top_of_le_ne_top hp₂ hp))
            (ENNReal.toReal_mono hp₂ hp))
      change ‖((Lp.memLp f).mono_exponent hp).toLp (f : EuclideanSpace ℝ (Fin N) → ℝ)‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (f : EuclideanSpace ℝ (Fin N) → ℝ) p₁ σ).toReal
          ≤ (eLpNorm (f : EuclideanSpace ℝ (Fin N) → ℝ) p₂ σ *
              σ Set.univ ^ (1 / p₁.toReal - 1 / p₂.toReal)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
              (ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top σ _)))
              (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (Lp.aestronglyMeasurable f))
        _ = (σ Set.univ ^ (1 / p₁.toReal - 1 / p₂.toReal)).toReal * (eLpNorm f p₂ σ).toReal := by
            rw [ENNReal.toReal_mul, mul_comm]

private lemma lpSurfaceOfLe_ae_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p₁ p₂ : ℝ≥0∞) [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂)
    (f : Lp ℝ p₂ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    (lpSurfaceOfLe hΩ p₁ p₂ hp f : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      (f : EuclideanSpace ℝ (Fin N) → ℝ) := by
  let _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_surface hΩ
  exact ((Lp.memLp f).mono_exponent hp).coeFn_toLp

/-- Consistency of the Euclidean boundary trace across exponents `1 ≤ p₁ ≤ p₂ < ∞`. -/
theorem frontierTraceLp_w1pToW1pOfLe_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁_top : p₁ ≠ ⊤) (hp₂_top : p₂ ≠ ⊤) (hp : p₁ ≤ p₂)
    (u : W1p volume Ω p₂) :
    euclideanFrontierTraceLp hΩ hp₁_top
        (w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hp u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      euclideanFrontierTraceLp hΩ hp₂_top u := by
  have hN := pos_dim_of_lipschitz hΩ
  obtain ⟨L, hLD, hbd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hN
  let e := (euclideanSplitEquiv hN).toAffineIsometryEquiv
  let Ω' := splitOpens hN Ω
  let pull : W1p volume Ω' p₂ →L[ℝ] W1p volume Ω p₂ :=
    W1p.compAffineIsometryEquivL (p := p₂) e (coe_eq_preimage_splitOpens hN Ω)
  let push : W1p volume Ω p₂ →L[ℝ] W1p volume Ω' p₂ :=
    W1p.compAffineIsometryEquivL (p := p₂) e.symm (splitOpens_eq_preimage hN Ω)
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))))) := by
    have hpre : e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) =
        (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      (euclideanSplitEquiv hN).injective.preimage_image _
    rw [← hpre]
    exact (euclideanSplitEquiv hN).measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have hsurj : Function.Surjective pull := fun w ↦ by
    refine ⟨push w, ?_⟩
    apply W1p.ext_value
    apply Lp.ext
    have h1 := W1p.value_compAffineIsometryEquivL_ae e (coe_eq_preimage_splitOpens hN Ω) (push w)
    have h2 := hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae e.symm
      (splitOpens_eq_preimage hN Ω) w)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    change W1p.value (push w) (e x) = W1p.value w x
    rw [hx2]
    exact congrArg (W1p.value w) (e.symm_apply_apply x)
  have hdense : DenseRange
      (fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))), ℝ) ↦
        pull (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p₂ φ))) :=
    hsurj.denseRange.comp
      (W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') hp₂_top hLD hbd')
      pull.continuous
  let L₁ : W1p volume Ω p₂ →L[ℝ]
      Lp ℝ p₁ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (euclideanFrontierTraceLp hΩ hp₁_top).comp
      (w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hp)
  let L₂ : W1p volume Ω p₂ →L[ℝ]
      Lp ℝ p₁ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (lpSurfaceOfLe hΩ p₁ p₂ hp).comp (euclideanFrontierTraceLp hΩ hp₂_top)
  have heq : L₁ = L₂ := by
    refine DFunLike.coe_injective (hdense.equalizer L₁.continuous L₂.continuous (funext fun φ ↦ ?_))
    let w := pull (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p₂ φ))
    let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ φ (e x)
    have hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      (φ.continuous.comp e.continuous).continuousOn
    have hw_ae : W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f := by
      have h1 := W1p.value_compAffineIsometryEquivL_ae e (coe_eq_preimage_splitOpens hN Ω)
        (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p₂ φ))
      have h2 := hmp.quasiMeasurePreserving.ae
        (W1p.value_restrictL_ofTestFunctionₗ_ae (U := Ω') (p := p₂) le_top φ)
      filter_upwards [h1, h2] with x hx1 hx2
      exact hx1.trans hx2
    have htr1 : euclideanFrontierTraceLp hΩ hp₁_top
        (w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hp w) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f :=
      euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hp₁_top hf_cont
        ((value_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1 hp w).trans hw_ae)
    have htr2 : euclideanFrontierTraceLp hΩ hp₂_top w =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f :=
      euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hp₂_top hf_cont hw_ae
    apply Lp.ext
    refine htr1.trans (htr2.symm.trans ?_)
    exact (lpSurfaceOfLe_ae_eq hΩ p₁ p₂ hp (euclideanFrontierTraceLp hΩ hp₂_top w)).symm
  have heq_u : (L₁ u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      (L₂ u : EuclideanSpace ℝ (Fin N) → ℝ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun T : W1p volume Ω p₂ →L[ℝ]
      Lp ℝ p₁ (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦
      (T u : EuclideanSpace ℝ (Fin N) → ℝ)) heq)
  exact heq_u.trans (lpSurfaceOfLe_ae_eq hΩ p₁ p₂ hp (euclideanFrontierTraceLp hΩ hp₂_top u))

/-- Canonical `L^q(∂Ω)` boundary trace on the ambient space `W = W^{1,max p q}(Ω)`. -/
@[nolint defsWithUnderscore]
def traceLq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤) :
    W1p volume Ω (max p q) →L[ℝ]
      Lp ℝ q (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (euclideanFrontierTraceLp hΩ hq_top).comp (toW1q hΩ p q)

/-- Definitional unfolding of `traceLq`. -/
theorem traceLq_def {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (p q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    traceLq hΩ p q hq_top u = euclideanFrontierTraceLp hΩ hq_top (toW1q hΩ p q u) := by rfl

/-- Almost-everywhere agreement of `traceLq` with the ambient `L^r(∂Ω)` frontier trace. -/
theorem traceLq_ae_eq_frontierTraceLp {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    (u : W1p volume Ω (max p q)) :
    traceLq hΩ p q hq_top u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      euclideanFrontierTraceLp hΩ (max_ne_top hp_top hq_top) u :=
  frontierTraceLp_w1pToW1pOfLe_ae hΩ hq_top (max_ne_top hp_top hq_top) (le_max_right p q) u

/-- Evaluation of `traceLq u` when `u` agrees a.e. on `Ω` with a continuous function on
`closure Ω`. -/
theorem traceLq_ae_eq_of_continuousOn {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq_top : q ≠ ⊤)
    {u : W1p volume Ω (max p q)} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] f) :
    traceLq hΩ p q hq_top u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))] f :=
  euclideanFrontierTraceLp_ae_eq_of_continuousOn hΩ hq_top hf ((value_toW1q_ae hΩ p q u).trans hu)

/-- Compactness of the `L^q(∂Ω)` boundary trace operator `traceLq` for `1 < q < ∞`. -/
theorem isCompactOperator_traceLq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} (hq1 : 1 < q) (hq_top : q ≠ ⊤) :
    let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
    let _ : Fact (1 ≤ max p q) := ⟨le_max_of_le_right hq1.le⟩
    IsCompactOperator (traceLq hΩ p q hq_top) := by
  let _ : Fact (1 ≤ q) := ⟨hq1.le⟩
  let _ : Fact (1 ≤ max p q) := ⟨le_max_of_le_right hq1.le⟩
  exact (isCompactOperator_euclideanFrontierTraceLp hΩ hq1 hq_top).comp_clm (toW1q hΩ p q)

end AmbientSpaceAndInclusions

end Papers.arxiv_2507_08229
