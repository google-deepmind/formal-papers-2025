module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Light-Cone Geometry, Frenet Formulas, and Planar Curves in `𝔼₁³`

This module formalizes Section 2 of the source paper on three-dimensional Minkowski space `𝔼₁³`,
the light-cone Frenet-Serret equations on `LC*`, polar coordinates, and planar curves of constant
light-cone curvature, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.lorentzInner3_comm`,
  `Papers.arxiv_2502_06035.lorentzInner3_cross3_self`,
  `Papers.arxiv_2502_06035.lorentzCross3_cross3_left`: algebraic identities for the Lorentzian
  scalar and pseudo-vector products in `𝔼₁³`.
* `Papers.arxiv_2502_06035.isLightlikeMinkowski_orthogonal_nonneg`,
  `Papers.arxiv_2502_06035.isLightlikeMinkowski_orthogonal_iff_smul`: null orthogonality in
  `𝔼₁³`.
* `Papers.arxiv_2502_06035.lightConeFrame_expand`,
  `Papers.arxiv_2502_06035.existsUnique_lightConeNullNormal`: expansion and uniqueness for
  light-cone Frenet frames `{r, T, Y}`.
* `Papers.arxiv_2502_06035.HasMinkowskiFrenetCase1.eta_mul_and_sum`,
  `Papers.arxiv_2502_06035.HasMinkowskiFrenetCase1.lightCone_curvature_and_torsion`,
  `Papers.arxiv_2502_06035.HasMinkowskiFrenetCase2.lightCone_curvature_and_torsion`:
  relationships between Minkowski Frenet frames and the light-cone Frenet frame.
* `Papers.arxiv_2502_06035.polarTangent_hasDerivAt`,
  `Papers.arxiv_2502_06035.polarNullNormal_hasDerivAt`,
  `Papers.arxiv_2502_06035.HasPolarLift.satisfiesSolitonPsiODE`: polar coordinate Frenet
  formulas and the arc-length profile ODE.
* `Papers.arxiv_2502_06035.hasLightConeFrenet_mem_pseudoPlane_iff_const_kg`,
  `Papers.arxiv_2502_06035.polarCurvature_inv_plane`,
  `Papers.arxiv_2502_06035.exists_plane_of_polarCurvature_eq_const`: characterization and conic
  classification of constant-curvature planar curves on `LC*`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 2 (inner product (2.1), cross product (2.2),
  Frenet equations (2.3)–(2.5), and polar curvature (2.6)) and Section 4 Remark 4.3 (equation
  (1.5)).
-/

public section

namespace Papers.arxiv_2502_06035

open PseudoEuclidean Real Set
open scoped ContDiff

/-! ### 1. Minkowski 3-space `𝔼₁³` algebra and null orthogonality -/

/-- Symmetry of the Lorentzian scalar product in `𝔼₁³`. -/
theorem lorentzInner3_comm (u v : Fin 3 → ℝ) :
    lorentzInner3 u v = lorentzInner3 v u := by
  simp only [lorentzInner3_apply]
  ring

/-- Left additivity of `lorentzInner3`. -/
theorem lorentzInner3_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzInner3 (u₁ + u₂) v = lorentzInner3 u₁ v + lorentzInner3 u₂ v := by
  simp only [lorentzInner3_apply, Pi.add_apply]
  ring

/-- Right additivity of `lorentzInner3`. -/
theorem lorentzInner3_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzInner3 u (v₁ + v₂) = lorentzInner3 u v₁ + lorentzInner3 u v₂ := by
  simp only [lorentzInner3_apply, Pi.add_apply]
  ring

/-- Left subtraction of `lorentzInner3`. -/
theorem lorentzInner3_sub_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzInner3 (u₁ - u₂) v = lorentzInner3 u₁ v - lorentzInner3 u₂ v := by
  simp only [lorentzInner3_apply, Pi.sub_apply]
  ring

/-- Right subtraction of `lorentzInner3`. -/
theorem lorentzInner3_sub_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzInner3 u (v₁ - v₂) = lorentzInner3 u v₁ - lorentzInner3 u v₂ := by
  simp only [lorentzInner3_apply, Pi.sub_apply]
  ring

/-- Left scalar multiplication of `lorentzInner3`. -/
theorem lorentzInner3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 (c • u) v = c * lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Right scalar multiplication of `lorentzInner3`. -/
theorem lorentzInner3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzInner3 u (c • v) = c * lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Left negation of `lorentzInner3`. -/
theorem lorentzInner3_neg_left (u v : Fin 3 → ℝ) :
    lorentzInner3 (-u) v = -lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.neg_apply]
  ring

/-- Right negation of `lorentzInner3`. -/
theorem lorentzInner3_neg_right (u v : Fin 3 → ℝ) :
    lorentzInner3 u (-v) = -lorentzInner3 u v := by
  simp only [lorentzInner3_apply, Pi.neg_apply]
  ring

/-- Left zero for `lorentzInner3`. -/
theorem lorentzInner3_zero_left (v : Fin 3 → ℝ) :
    lorentzInner3 0 v = 0 := by
  simp [lorentzInner3_apply]

/-- Right zero for `lorentzInner3`. -/
theorem lorentzInner3_zero_right (u : Fin 3 → ℝ) :
    lorentzInner3 u 0 = 0 := by
  simp [lorentzInner3_apply]

/-- Antisymmetry of the Lorentzian pseudo-vector product `u ×_L v = -(v ×_L u)`. -/
theorem lorentzCross3_antisymm (u v : Fin 3 → ℝ) :
    lorentzCross3 u v = -lorentzCross3 v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Self cross product vanishes: `u ×_L u = 0`. -/
@[simp] theorem lorentzCross3_self (u : Fin 3 → ℝ) :
    lorentzCross3 u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left additivity of `lorentzCross3`. -/
theorem lorentzCross3_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    lorentzCross3 (u₁ + u₂) v = lorentzCross3 u₁ v + lorentzCross3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right additivity of `lorentzCross3`. -/
theorem lorentzCross3_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    lorentzCross3 u (v₁ + v₂) = lorentzCross3 u v₁ + lorentzCross3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left scalar multiplication of `lorentzCross3`. -/
theorem lorentzCross3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzCross3 (c • u) v = c • lorentzCross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right scalar multiplication of `lorentzCross3`. -/
theorem lorentzCross3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    lorentzCross3 u (c • v) = c • lorentzCross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left negation of `lorentzCross3`. -/
theorem lorentzCross3_neg_left (u v : Fin 3 → ℝ) :
    lorentzCross3 (-u) v = -lorentzCross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right negation of `lorentzCross3`. -/
theorem lorentzCross3_neg_right (u v : Fin 3 → ℝ) :
    lorentzCross3 u (-v) = -lorentzCross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Orthogonality of `u ×_L v` to its left factor `u`. -/
theorem lorentzInner3_cross3_left (u v : Fin 3 → ℝ) :
    lorentzInner3 (lorentzCross3 u v) u = 0 := by
  simp only [lorentzInner3_apply, lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two]
  ring

/-- Orthogonality of `u ×_L v` to its right factor `v`. -/
theorem lorentzInner3_cross3_right (u v : Fin 3 → ℝ) :
    lorentzInner3 (lorentzCross3 u v) v = 0 := by
  simp only [lorentzInner3_apply, lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two]
  ring

/-- Orthogonality `⟨u, u ×_L v⟩_L = 0`. -/
theorem lorentzInner3_self_cross_left (u v : Fin 3 → ℝ) :
    lorentzInner3 u (lorentzCross3 u v) = 0 := by
  rw [lorentzInner3_comm, lorentzInner3_cross3_left]

/-- Orthogonality `⟨v, u ×_L v⟩_L = 0`. -/
theorem lorentzInner3_self_cross_right (u v : Fin 3 → ℝ) :
    lorentzInner3 v (lorentzCross3 u v) = 0 := by
  rw [lorentzInner3_comm, lorentzInner3_cross3_right]

/-- Lorentzian Lagrange identity `⟨u ×_L v, u ×_L v⟩_L = ⟨u, v⟩_L² - ⟨u, u⟩_L ⟨v, v⟩_L`. -/
theorem lorentzInner3_cross3_self (u v : Fin 3 → ℝ) :
    lorentzInner3 (lorentzCross3 u v) (lorentzCross3 u v) =
      lorentzInner3 u v ^ 2 - lorentzInner3 u u * lorentzInner3 v v := by
  simp only [lorentzInner3_apply, lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two]
  ring

/-- Lorentzian vector triple product `(u ×_L v) ×_L w = ⟨v, w⟩_L u - ⟨u, w⟩_L v`. -/
theorem lorentzCross3_cross3_left (u v w : Fin 3 → ℝ) :
    lorentzCross3 (lorentzCross3 u v) w =
      lorentzInner3 v w • u - lorentzInner3 u w • v := by
  ext i
  fin_cases i <;> simp [lorentzInner3_apply] <;> ring

/-- Lorentzian vector triple product `u ×_L (v ×_L w) = ⟨u, v⟩_L w - ⟨u, w⟩_L v`. -/
theorem lorentzCross3_cross3_right (u v w : Fin 3 → ℝ) :
    lorentzCross3 u (lorentzCross3 v w) =
      lorentzInner3 u v • w - lorentzInner3 u w • v := by
  ext i
  fin_cases i <;> simp [lorentzInner3_apply] <;> ring

/-- Cyclic symmetry of the Lorentzian scalar triple product `⟨u ×_L v, w⟩_L = ⟨v ×_L w, u⟩_L`. -/
theorem lorentzInner3_cross3_cyclic (u v w : Fin 3 → ℝ) :
    lorentzInner3 (lorentzCross3 u v) w = lorentzInner3 (lorentzCross3 v w) u := by
  simp only [lorentzInner3_apply, lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two]
  ring

/-- Product rule for differentiating the Lorentzian inner product of two curves in `𝔼₁³`. -/
theorem hasDerivAt_lorentzInner3 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ lorentzInner3 (f t) (g t))
      (lorentzInner3 f' (g s) + lorentzInner3 (f s) g') s := by
  have hf' : ∀ i : Fin 3, HasDerivAt (fun t ↦ f t i) (f' i) s :=
    fun i ↦ (hasDerivAt_pi.mp hf) i
  have hg' : ∀ i : Fin 3, HasDerivAt (fun t ↦ g t i) (g' i) s :=
    fun i ↦ (hasDerivAt_pi.mp hg) i
  have h0 := ((hf' 0).neg.mul (hg' 0))
  have h1 := (hf' 1).mul (hg' 1)
  have h2 := (hf' 2).mul (hg' 2)
  have hsum := (h0.add h1).add h2
  convert hsum using 1
  · ext t
    simp [lorentzInner3_apply]
  · simp [lorentzInner3_apply]
    ring

/-- A non-zero null vector in `𝔼₁³` has non-zero time coordinate `u 0 ≠ 0`. -/
theorem isLightlikeMinkowski_zero_ne {u : Fin 3 → ℝ} (hu : IsLightlikeMinkowski u) :
    u 0 ≠ 0 := by
  rw [isLightlikeMinkowski_iff, ← lorentzInner3_def, lorentzInner3_apply] at hu
  intro h0
  apply hu.2
  have h1 : u 1 = 0 := by nlinarith [hu.1, h0, sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [hu.1, h0, sq_nonneg (u 1), sq_nonneg (u 2)]
  ext i
  fin_cases i <;> assumption

/-- Any vector orthogonal to a light-like vector in `𝔼₁³` satisfies `⟨v, v⟩_L ≥ 0`. -/
theorem isLightlikeMinkowski_orthogonal_nonneg {u v : Fin 3 → ℝ}
    (hu : IsLightlikeMinkowski u) (huv : lorentzInner3 u v = 0) :
    0 ≤ lorentzInner3 v v := by
  have hu0 : u 0 ≠ 0 := isLightlikeMinkowski_zero_ne hu
  rw [isLightlikeMinkowski_iff, ← lorentzInner3_def, lorentzInner3_apply] at hu
  rw [lorentzInner3_apply] at huv ⊢
  have hkey : u 0 ^ 2 * (-v 0 * v 0 + v 1 * v 1 + v 2 * v 2) = (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    linear_combination (u 1 * v 1 + u 2 * v 2 + u 0 * v 0) * huv - (v 1 ^ 2 + v 2 ^ 2) * hu.1
  have hpos : 0 < u 0 ^ 2 := sq_pos_of_ne_zero hu0
  nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-- Any vector orthogonal to a light-like vector in `𝔼₁³` is either space-like or light-like. -/
theorem isLightlikeMinkowski_orthogonal_spacelike_or_lightlike {u v : Fin 3 → ℝ}
    (hu : IsLightlikeMinkowski u) (huv : lorentzInner3 u v = 0) :
    IsSpacelikeMinkowski v ∨ IsLightlikeMinkowski v := by
  have hnn := isLightlikeMinkowski_orthogonal_nonneg hu huv
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · by_cases hv0 : v = 0
    · exact Or.inl (isSpacelikeMinkowski_iff.mpr (Or.inr hv0))
    · exact Or.inr (isLightlikeMinkowski_iff.mpr ⟨by rwa [← lorentzInner3_def, eq_comm], hv0⟩)
  · exact Or.inl (isSpacelikeMinkowski_iff.mpr (Or.inl (by rwa [← lorentzInner3_def])))

/-- Two light-like vectors in `𝔼₁³` are orthogonal if and only if they are linearly dependent
(nonzero scalar multiples of one another). -/
theorem isLightlikeMinkowski_orthogonal_iff_smul {u v : Fin 3 → ℝ}
    (hu : IsLightlikeMinkowski u) (hv : IsLightlikeMinkowski v) :
    lorentzInner3 u v = 0 ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro huv
    have hu0 : u 0 ≠ 0 := isLightlikeMinkowski_zero_ne hu
    have hv0 : v 0 ≠ 0 := isLightlikeMinkowski_zero_ne hv
    rw [isLightlikeMinkowski_iff, ← lorentzInner3_def, lorentzInner3_apply] at hu hv
    rw [lorentzInner3_apply] at huv
    refine ⟨v 0 / u 0, div_ne_zero hv0 hu0, ?_⟩
    have hdet : (u 1 * v 2 - u 2 * v 1) ^ 2 = 0 := by
      linear_combination u 0 ^ 2 * hv.1 + (v 1 ^ 2 + v 2 ^ 2) * hu.1 -
        (u 1 * v 1 + u 2 * v 2 + u 0 * v 0) * huv
    have hcross : u 1 * v 2 - u 2 * v 1 = 0 := sq_eq_zero_iff.mp hdet
    have h1 : u 0 * (u 0 * v 1 - v 0 * u 1) = 0 := by
      linear_combination u 1 * huv - u 2 * hcross - v 1 * hu.1
    have h2 : u 0 * (u 0 * v 2 - v 0 * u 2) = 0 := by
      linear_combination u 2 * huv + u 1 * hcross - v 2 * hu.1
    have hv1 : u 0 * v 1 - v 0 * u 1 = 0 := (mul_eq_zero.mp h1).resolve_left hu0
    have hv2 : u 0 * v 2 - v 0 * u 2 = 0 := (mul_eq_zero.mp h2).resolve_left hu0
    ext i
    fin_cases i
    · change v 0 = (v 0 / u 0) * u 0; field_simp
    · change v 1 = (v 0 / u 0) * u 1; field_simp; linarith
    · change v 2 = (v 0 / u 0) * u 2; field_simp; linarith
  · rintro ⟨c, _, rfl⟩
    rw [lorentzInner3_smul_right]
    rw [isLightlikeMinkowski_iff, ← lorentzInner3_def] at hu
    rw [hu.1, mul_zero]

/-! ### 2. Light-cone Frenet basis algebra and uniqueness -/

/-- Coordinate expansion of any vector `v ∈ 𝔼₁³` in a light-cone Frenet basis `{r, T, Y}`. -/
theorem lightConeFrame_expand {r T Y : Fin 3 → ℝ}
    (hr : lorentzInner3 r r = 0) (hT : lorentzInner3 T T = 1) (hY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1)
    (v : Fin 3 → ℝ) :
    v = lorentzInner3 v Y • r + lorentzInner3 v T • T + lorentzInner3 v r • Y := by
  let w : Fin 3 → ℝ :=
    v - (lorentzInner3 v Y • r + lorentzInner3 v T • T + lorentzInner3 v r • Y)
  have hwr : lorentzInner3 r w = 0 := by
    simp only [w, lorentzInner3_sub_right, lorentzInner3_add_right, lorentzInner3_smul_right,
      hr, hrT, hrY]
    rw [lorentzInner3_comm r v]
    ring
  have hwT : lorentzInner3 T w = 0 := by
    simp only [w, lorentzInner3_sub_right, lorentzInner3_add_right, lorentzInner3_smul_right,
      hT, hTY, lorentzInner3_comm T r, hrT]
    rw [lorentzInner3_comm T v]
    ring
  have hwY : lorentzInner3 Y w = 0 := by
    simp only [w, lorentzInner3_sub_right, lorentzInner3_add_right, lorentzInner3_smul_right,
      hY, lorentzInner3_comm Y r, hrY, lorentzInner3_comm Y T, hTY]
    rw [lorentzInner3_comm Y v]
    ring
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, lorentzInner3_zero_left] at hrY
    norm_num at hrY
  have hr_ll : IsLightlikeMinkowski r := by
    rw [isLightlikeMinkowski_iff, ← lorentzInner3_def]
    exact ⟨hr, hr_ne⟩
  have hw_zero : w = 0 := by
    by_contra hw_ne
    have hwnn : 0 ≤ lorentzInner3 w w := isLightlikeMinkowski_orthogonal_nonneg hr_ll hwr
    rcases eq_or_lt_of_le hwnn with hw_null | hw_pos
    · have hw_ll : IsLightlikeMinkowski w := by
        rw [isLightlikeMinkowski_iff, ← lorentzInner3_def]
        exact ⟨hw_null.symm, hw_ne⟩
      obtain ⟨c, hc, hwc⟩ := (isLightlikeMinkowski_orthogonal_iff_smul hr_ll hw_ll).mp hwr
      rw [hwc, lorentzInner3_smul_right, lorentzInner3_comm Y r, hrY, mul_one] at hwY
      exact hc hwY
    · have hcross_inner : lorentzInner3 (lorentzCross3 T w) (lorentzCross3 T w) =
          -lorentzInner3 w w := by
        rw [lorentzInner3_cross3_self, hwT, hT]
        ring
      have hcross_orth : lorentzInner3 r (lorentzCross3 T w) = 0 := by
        have : lorentzInner3 (lorentzCross3 r T) (lorentzCross3 r T) = 0 := by
          rw [lorentzInner3_cross3_self, hrT, hr, hT]
          ring
        have hrt_orth : lorentzInner3 r (lorentzCross3 r T) = 0 := lorentzInner3_self_cross_left r T
        by_cases hrt0 : lorentzCross3 r T = 0
        · rw [lorentzInner3_comm, lorentzInner3_cross3_cyclic, lorentzInner3_cross3_cyclic]
          rw [hrt0, lorentzInner3_zero_left]
        · have hrt_ll : IsLightlikeMinkowski (lorentzCross3 r T) := by
            rw [isLightlikeMinkowski_iff, ← lorentzInner3_def]
            exact ⟨this, hrt0⟩
          obtain ⟨c, _, hrtc⟩ :=
            (isLightlikeMinkowski_orthogonal_iff_smul hr_ll hrt_ll).mp hrt_orth
          rw [lorentzInner3_comm, lorentzInner3_cross3_cyclic, lorentzInner3_cross3_cyclic,
            hrtc, lorentzInner3_smul_left, hwr, mul_zero]
      have hcross_nn : 0 ≤ lorentzInner3 (lorentzCross3 T w) (lorentzCross3 T w) :=
        isLightlikeMinkowski_orthogonal_nonneg hr_ll hcross_orth
      linarith
  exact sub_eq_zero.mp hw_zero

/-- Lorentzian squared norm in a light-cone Frenet basis `{r, T, Y}`:
`⟨v, v⟩_L = 2 ⟨v, r⟩_L ⟨v, Y⟩_L + ⟨v, T⟩_L²`. -/
theorem lightConeFrame_inner_self {r T Y : Fin 3 → ℝ}
    (hr : lorentzInner3 r r = 0) (hT : lorentzInner3 T T = 1) (hY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1)
    (v : Fin 3 → ℝ) :
    lorentzInner3 v v =
      2 * lorentzInner3 v r * lorentzInner3 v Y + lorentzInner3 v T ^ 2 := by
  have hv := lightConeFrame_expand hr hT hY hrT hTY hrY v
  conv_lhs => rw [hv]
  simp only [lorentzInner3_add_left, lorentzInner3_add_right, lorentzInner3_smul_left,
    lorentzInner3_smul_right, hr, hT, hY, hrT, hTY, hrY, lorentzInner3_comm T r,
    lorentzInner3_comm Y r, lorentzInner3_comm Y T]
  ring

/-- Existence and uniqueness of the complementary null normal `Y` for a light-cone vector
`r ∈ LC*` and unit space-like tangent `T` orthogonal to `r`. -/
theorem existsUnique_lightConeNullNormal {r T : Fin 3 → ℝ}
    (hr : r ∈ rightLightCone) (hT : lorentzInner3 T T = 1) (hrT : lorentzInner3 r T = 0) :
    ∃! Y : Fin 3 → ℝ,
      lorentzInner3 Y Y = 0 ∧ lorentzInner3 T Y = 0 ∧ lorentzInner3 r Y = 1 := by
  rw [mem_rightLightCone_iff] at hr
  let u : Fin 3 → ℝ := vec3 (-1) 0 0
  have hru : lorentzInner3 r u = r 0 := by
    simp [u, lorentzInner3_apply]
  have hr0_ne : r 0 ≠ 0 := ne_of_gt hr.1
  let e : Fin 3 → ℝ := (r 0)⁻¹ • u
  have hre : lorentzInner3 r e = 1 := by
    rw [lorentzInner3_smul_right, hru, inv_mul_cancel₀ hr0_ne]
  let w : Fin 3 → ℝ := e - lorentzInner3 e T • T
  have hrw : lorentzInner3 r w = 1 := by
    simp only [w, lorentzInner3_sub_right, lorentzInner3_smul_right, hre, hrT]
    ring
  have hTw : lorentzInner3 T w = 0 := by
    simp only [w, lorentzInner3_sub_right, lorentzInner3_smul_right, hT, lorentzInner3_comm T e]
    ring
  let Y₀ : Fin 3 → ℝ := w - (lorentzInner3 w w / 2) • r
  refine ⟨Y₀, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [Y₀, lorentzInner3_sub_left, lorentzInner3_sub_right, lorentzInner3_smul_left,
        lorentzInner3_smul_right, hr.2, lorentzInner3_comm w r, hrw]
      ring
    · simp only [Y₀, lorentzInner3_sub_right, lorentzInner3_smul_right, hTw,
        lorentzInner3_comm T r, hrT]
      ring
    · simp only [Y₀, lorentzInner3_sub_right, lorentzInner3_smul_right, hrw, hr.2]
      ring
  · intro Y ⟨hYY, hTY, hrY⟩
    have hY0 : lorentzInner3 Y₀ Y₀ = 0 := by
      simp only [Y₀, lorentzInner3_sub_left, lorentzInner3_sub_right, lorentzInner3_smul_left,
        lorentzInner3_smul_right, hr.2, lorentzInner3_comm w r, hrw]
      ring
    have hTY0 : lorentzInner3 T Y₀ = 0 := by
      simp only [Y₀, lorentzInner3_sub_right, lorentzInner3_smul_right, hTw,
        lorentzInner3_comm T r, hrT]
      ring
    have hrY0 : lorentzInner3 r Y₀ = 1 := by
      simp only [Y₀, lorentzInner3_sub_right, lorentzInner3_smul_right, hrw, hr.2]
      ring
    have hexp := lightConeFrame_expand hr.2 hT hY0 hrT hTY0 hrY0 Y
    have hnorm := lightConeFrame_inner_self hr.2 hT hY0 hrT hTY0 hrY0 Y
    rw [hYY, lorentzInner3_comm Y r, hrY, lorentzInner3_comm Y T, hTY] at hnorm
    have hYY0 : lorentzInner3 Y Y₀ = 0 := by linarith
    rw [hYY0, lorentzInner3_comm Y T, hTY, lorentzInner3_comm Y r, hrY] at hexp
    simpa using hexp

/-- Cross product of a vector with `r` in a positively-oriented light-cone frame `{r, T, Y}`. -/
theorem lightConeFrame_cross_right {r T Y : Fin 3 → ℝ}
    (hr : lorentzInner3 r r = 0) (hT : lorentzInner3 T T = 1) (hY : lorentzInner3 Y Y = 0)
    (hrT : lorentzInner3 r T = 0) (hTY : lorentzInner3 T Y = 0) (hrY : lorentzInner3 r Y = 1)
    (hcross_rT : lorentzCross3 r T = -r) (hcross_Yr : lorentzCross3 Y r = -T)
    (v : Fin 3 → ℝ) :
    lorentzCross3 v r = lorentzInner3 v T • r - lorentzInner3 v r • T := by
  have hv := lightConeFrame_expand hr hT hY hrT hTY hrY v
  conv_lhs => rw [hv]
  rw [lorentzCross3_add_left, lorentzCross3_add_left, lorentzCross3_smul_left,
    lorentzCross3_smul_left, lorentzCross3_smul_left, lorentzCross3_self,
    lorentzCross3_antisymm T r, hcross_rT, neg_neg, hcross_Yr]
  simp only [smul_zero, zero_add, smul_neg, sub_eq_add_neg]

/-! ### 3. Minkowski Frenet formulas and light-cone curvature relations -/

/-- Causal sign constraints `η₁ η₂ η₃ = -1` and `η₁ + η₂ + η₃ = 1` for a Case 1 Minkowski Frenet
frame in `𝔼₁³`. -/
theorem HasMinkowskiFrenetCase1.eta_mul_and_sum {r T N B : ℝ → Fin 3 → ℝ} {κ τ : ℝ → ℝ}
    {η₁ η₂ η₃ : ℝ} (h : HasMinkowskiFrenetCase1 r T N B κ τ η₁ η₂ η₃) :
    η₁ * η₂ * η₃ = -1 ∧ η₁ + η₂ + η₃ = 1 := by
  have hB : lorentzInner3 (B 0) (B 0) = -(η₁ * η₂) := by
    rw [h.binormal_eq 0, lorentzInner3_cross3_self, h.inner_T_N 0,
      h.inner_T_self 0, h.inner_N_self 0]
    ring
  have hη3 : η₃ = -(η₁ * η₂) := by linarith [h.inner_B_self 0, hB]
  have hmul : η₁ * η₂ * η₃ = -1 := by
    rw [hη3]
    calc η₁ * η₂ * -(η₁ * η₂) = -(η₁ ^ 2 * η₂ ^ 2) := by ring
      _ = -1 := by rw [h.sq_eta1, h.sq_eta2]; norm_num
  have hnot_all_neg : ¬ (η₁ = -1 ∧ η₂ = -1 ∧ η₃ = -1) := by
    rintro ⟨rfl, rfl, rfl⟩
    have hT0 := h.inner_T_self 0
    have hN0 := h.inner_N_self 0
    have hTN0 := h.inner_T_N 0
    rw [lorentzInner3_apply] at hT0 hN0 hTN0
    have hTsq : T 0 0 ^ 2 = 1 + T 0 1 ^ 2 + T 0 2 ^ 2 := by linarith
    have hNsq : N 0 0 ^ 2 = 1 + N 0 1 ^ 2 + N 0 2 ^ 2 := by linarith
    have hcs : (T 0 1 * N 0 1 + T 0 2 * N 0 2) ^ 2 ≤
        (T 0 1 ^ 2 + T 0 2 ^ 2) * (N 0 1 ^ 2 + N 0 2 ^ 2) := by
      nlinarith [sq_nonneg (T 0 1 * N 0 2 - T 0 2 * N 0 1)]
    have hTNsq : (T 0 0 * N 0 0) ^ 2 = (T 0 1 * N 0 1 + T 0 2 * N 0 2) ^ 2 := by
      have : T 0 0 * N 0 0 = T 0 1 * N 0 1 + T 0 2 * N 0 2 := by linarith
      rw [this]
    have hprod : (T 0 0 * N 0 0) ^ 2 =
        (1 + T 0 1 ^ 2 + T 0 2 ^ 2) * (1 + N 0 1 ^ 2 + N 0 2 ^ 2) := by
      calc (T 0 0 * N 0 0) ^ 2 = T 0 0 ^ 2 * N 0 0 ^ 2 := by ring
        _ = (1 + T 0 1 ^ 2 + T 0 2 ^ 2) * (1 + N 0 1 ^ 2 + N 0 2 ^ 2) := by rw [hTsq, hNsq]
    nlinarith [sq_nonneg (T 0 1), sq_nonneg (T 0 2), sq_nonneg (N 0 1), sq_nonneg (N 0 2)]
  have h1 : η₁ = 1 ∨ η₁ = -1 := sq_eq_one_iff.mp h.sq_eta1
  have h2 : η₂ = 1 ∨ η₂ = -1 := sq_eq_one_iff.mp h.sq_eta2
  have h3 : η₃ = 1 ∨ η₃ = -1 := sq_eq_one_iff.mp h.sq_eta3
  refine ⟨hmul, ?_⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · norm_num at hmul
  · norm_num
  · norm_num
  · norm_num at hmul
  · norm_num
  · norm_num at hmul
  · norm_num at hmul
  · exact absurd ⟨rfl, rfl, rfl⟩ hnot_all_neg

/-- Relation between Case 1 Minkowski Frenet invariants `(κ, τ, η₂)` and the light-cone curvature
`k_g` along a curve on `LC*`: `k_g = -η₂ κ² / 2` and `τ² κ² = (κ_s)²`. -/
theorem HasMinkowskiFrenetCase1.lightCone_curvature_and_torsion
    {r T N B Y : ℝ → Fin 3 → ℝ} {κ τ kg : ℝ → ℝ} {η₁ η₂ η₃ : ℝ}
    (hM : HasMinkowskiFrenetCase1 r T N B κ τ η₁ η₂ η₃)
    (hLC : HasLightConeFrenet r T Y kg)
    (hκ : Differentiable ℝ κ) :
    (∀ s, kg s = -(η₂ * κ s ^ 2) / 2) ∧ (∀ s, τ s ^ 2 * κ s ^ 2 = deriv κ s ^ 2) := by
  have hη1 : η₁ = 1 := by
    have h1 := hM.inner_T_self 0
    have h2 := hLC.inner_T_self 0
    linarith
  have hη23 : η₂ * η₃ = -1 := by
    have hmul := hM.eta_mul_and_sum.1
    rw [hη1, one_mul] at hmul
    exact hmul
  have hTs_eq : ∀ s, κ s • N s = kg s • r s - Y s := fun s ↦
    (hM.hasDerivAt_T s).unique (hLC.hasDerivAt_T s)
  have hkg : ∀ s, kg s = -(η₂ * κ s ^ 2) / 2 := by
    intro s
    have hinner : lorentzInner3 (κ s • N s) (κ s • N s) =
        lorentzInner3 (kg s • r s - Y s) (kg s • r s - Y s) := by
      rw [hTs_eq s]
    have hL : lorentzInner3 (κ s • N s) (κ s • N s) = η₂ * κ s ^ 2 := by
      rw [lorentzInner3_smul_left, lorentzInner3_smul_right, hM.inner_N_self s]
      ring
    have hr_null : lorentzInner3 (r s) (r s) = 0 :=
      (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    have hR : lorentzInner3 (kg s • r s - Y s) (kg s • r s - Y s) = -2 * kg s := by
      simp only [lorentzInner3_sub_left, lorentzInner3_sub_right, lorentzInner3_smul_left,
        lorentzInner3_smul_right, hr_null, hLC.inner_Y_self s, hLC.inner_r_Y s,
        lorentzInner3_comm (Y s) (r s)]
      ring
    linarith
  refine ⟨hkg, ?_⟩
  intro s
  have hκ_d : HasDerivAt κ (deriv κ s) s := (hκ s).hasDerivAt
  have hkg_d : HasDerivAt kg (-(η₂ * κ s * deriv κ s)) s := by
    have hd : HasDerivAt (fun t ↦ -(η₂ * κ t ^ 2) / 2)
        (-(η₂ * (2 * κ s ^ (2 - 1) * deriv κ s)) / 2) s := by
      exact (((hκ_d.pow 2).const_mul η₂).neg).div_const 2
    convert hd using 1
    · ext t
      exact hkg t
    · ring
  have hTss_M := hκ_d.smul (hM.hasDerivAt_N s)
  have hTss_LC := (hkg_d.smul (hLC.hasDerivAt_r s)).sub (hLC.hasDerivAt_Y s)
  have hTss_LC' : HasDerivAt (κ • N)
      ((kg s • T s + -(η₂ * κ s * deriv κ s) • r s) - (-kg s) • T s) s := by
    convert hTss_LC using 1
    ext t i
    exact congrFun (hTs_eq t) i
  have hTss_eq := hTss_M.unique hTss_LC'
  have hTB : lorentzInner3 (T s) (B s) = 0 := by
    rw [hM.binormal_eq s, lorentzInner3_self_cross_left]
  have hNB : lorentzInner3 (N s) (B s) = 0 := by
    rw [hM.binormal_eq s, lorentzInner3_self_cross_right]
  have hL : lorentzInner3
      (κ s • ((η₃ * κ s) • T s + τ s • B s) + deriv κ s • N s)
      (κ s • ((η₃ * κ s) • T s + τ s • B s) + deriv κ s • N s) =
      η₂ * deriv κ s ^ 2 + κ s ^ 4 + η₃ * τ s ^ 2 * κ s ^ 2 := by
    simp only [lorentzInner3_add_left, lorentzInner3_add_right, lorentzInner3_smul_left,
      lorentzInner3_smul_right, hM.inner_T_self s, hM.inner_N_self s, hM.inner_B_self s,
      hM.inner_T_N s, hTB, hNB, lorentzInner3_comm (N s) (T s),
      lorentzInner3_comm (B s) (T s), lorentzInner3_comm (B s) (N s), hη1]
    linear_combination κ s ^ 4 * hM.sq_eta3
  have hr_null : lorentzInner3 (r s) (r s) = 0 :=
    (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
  have hR : lorentzInner3
      ((kg s • T s + -(η₂ * κ s * deriv κ s) • r s) - (-kg s) • T s)
      ((kg s • T s + -(η₂ * κ s * deriv κ s) • r s) - (-kg s) • T s) =
      κ s ^ 4 := by
    simp only [lorentzInner3_sub_left, lorentzInner3_sub_right, lorentzInner3_add_left,
      lorentzInner3_add_right, lorentzInner3_smul_left, lorentzInner3_smul_right,
      hr_null, hLC.inner_T_self s, hLC.inner_r_T s, lorentzInner3_comm (T s) (r s)]
    rw [hkg s]
    linear_combination κ s ^ 4 * hM.sq_eta2
  have heq : η₂ * deriv κ s ^ 2 + κ s ^ 4 + η₃ * τ s ^ 2 * κ s ^ 2 = κ s ^ 4 := by
    rw [← hL, ← hR, hTss_eq]
  linear_combination -η₂ * heq + (deriv κ s ^ 2) * hM.sq_eta2 + (τ s ^ 2 * κ s ^ 2) * hη23

/-- Relation between Case 2 Minkowski Frenet invariants (`τ̄`) and the light-cone curvature `k_g`
along a curve on `LC*`: `k_g = 0` and `τ̄ = 0`. -/
theorem HasMinkowskiFrenetCase2.lightCone_curvature_and_torsion
    {r T N B Y : ℝ → Fin 3 → ℝ} {τBar kg : ℝ → ℝ}
    (hM : HasMinkowskiFrenetCase2 r T N B τBar)
    (hLC : HasLightConeFrenet r T Y kg) :
    (∀ s, kg s = 0) ∧ (∀ s, τBar s = 0) := by
  have hTs_eq : ∀ s, N s = kg s • r s - Y s := fun s ↦
    (hM.hasDerivAt_T s).unique (hLC.hasDerivAt_T s)
  have hkg : ∀ s, kg s = 0 := by
    intro s
    have hinner : lorentzInner3 (N s) (N s) =
        lorentzInner3 (kg s • r s - Y s) (kg s • r s - Y s) := by
      rw [hTs_eq s]
    have hr_null : lorentzInner3 (r s) (r s) = 0 :=
      (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    have hR : lorentzInner3 (kg s • r s - Y s) (kg s • r s - Y s) = -2 * kg s := by
      simp only [lorentzInner3_sub_left, lorentzInner3_sub_right, lorentzInner3_smul_left,
        lorentzInner3_smul_right, hr_null, hLC.inner_Y_self s, hLC.inner_r_Y s,
        lorentzInner3_comm (Y s) (r s)]
      ring
    linarith [hM.inner_N_self s, hinner, hR]
  refine ⟨hkg, ?_⟩
  intro s
  have hNY : ∀ t, N t = -Y t := fun t ↦ by rw [hTs_eq t, hkg t, zero_smul, zero_sub]
  have hNs_zero : HasDerivAt N 0 s := by
    have h1 := (hLC.hasDerivAt_Y s).neg
    convert h1 using 1
    · ext t i
      exact congrFun (hNY t) i
    · rw [hkg s]; simp
  have htauN : τBar s • N s = 0 := (hM.hasDerivAt_N s).unique hNs_zero
  have hinner := congrArg (fun v ↦ lorentzInner3 v (B s)) htauN
  simp only [lorentzInner3_smul_left, hM.inner_N_B s, mul_one, lorentzInner3_zero_left] at hinner
  exact hinner

/-! ### 4. Polar coordinates on `LC*` and arc-length lift equivalence -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Any positive radius `ψ > 0` maps `lightConePolar ψ θ` into the right light-cone `LC*`. -/
theorem lightConePolar_mem_rightLightCone {ψ : ℝ} (hψ : 0 < ψ) (θ : ℝ) :
    lightConePolar ψ θ ∈ rightLightCone := by
  rw [mem_rightLightCone_iff]
  refine ⟨by rwa [lightConePolar_zero], ?_⟩
  simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two]
  linear_combination ψ ^ 2 * sin_sq_add_cos_sq θ

/-- Helper: algebraic frame vector `T` for polar parameters `(a, θ)`. -/
private noncomputable def polarFrameT (a θ : ℝ) : Fin 3 → ℝ :=
  vec3 a (a * cos θ - sin θ) (a * sin θ + cos θ)

/-- Helper: algebraic frame vector `Y` for polar parameters `(ψ, a, θ)`. -/
private noncomputable def polarFrameY (ψ a θ : ℝ) : Fin 3 → ℝ :=
  (2 * ψ)⁻¹ • vec3 (-(1 + a ^ 2)) ((1 - a ^ 2) * cos θ + 2 * a * sin θ)
    (-(2 * a) * cos θ + (1 - a ^ 2) * sin θ)

private theorem polarTangent_eq_polarFrameT (ψ : ℝ → ℝ) (θ : ℝ) (hψ : ψ θ ≠ 0) :
    polarTangent ψ θ = polarFrameT (deriv ψ θ / ψ θ) θ := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [polarTangent_apply, polarFrameT, vec3_zero, vec3_one, vec3_two] <;>
    field_simp

private theorem polarNullNormal_eq_polarFrameY (ψ : ℝ → ℝ) (θ : ℝ) :
    polarNullNormal ψ θ = polarFrameY (ψ θ) (deriv ψ θ / ψ θ) θ := by
  ext i
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [polarNullNormal_apply, polarFrameY, Pi.smul_apply, smul_eq_mul,
      vec3_zero, vec3_one, vec3_two] <;>
    ring

private theorem polarFrame_orthonormal {ψ a θ : ℝ} (hψ : ψ ≠ 0) :
    lorentzInner3 (lightConePolar ψ θ) (lightConePolar ψ θ) = 0 ∧
      lorentzInner3 (polarFrameT a θ) (polarFrameT a θ) = 1 ∧
      lorentzInner3 (polarFrameY ψ a θ) (polarFrameY ψ a θ) = 0 ∧
      lorentzInner3 (lightConePolar ψ θ) (polarFrameT a θ) = 0 ∧
      lorentzInner3 (polarFrameT a θ) (polarFrameY ψ a θ) = 0 ∧
      lorentzInner3 (lightConePolar ψ θ) (polarFrameY ψ a θ) = 1 := by
  have hsc := sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two]
    linear_combination ψ ^ 2 * hsc
  · simp only [lorentzInner3_apply, polarFrameT, vec3_zero, vec3_one, vec3_two]
    linear_combination (a ^ 2 + 1) * hsc
  · simp only [lorentzInner3_apply, polarFrameY, Pi.smul_apply, smul_eq_mul,
      vec3_zero, vec3_one, vec3_two]
    field_simp
    linear_combination (a ^ 2 + 1) ^ 2 * hsc
  · simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two,
      polarFrameT, vec3_zero, vec3_one, vec3_two]
    linear_combination a * ψ * hsc
  · simp only [lorentzInner3_apply, polarFrameT, polarFrameY, Pi.smul_apply, smul_eq_mul,
      vec3_zero, vec3_one, vec3_two]
    field_simp
    linear_combination -(a * (a ^ 2 + 1)) * hsc
  · simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two,
      polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    field_simp
    linear_combination (1 - a ^ 2) * hsc

private theorem polarFrame_cross {ψ a θ : ℝ} (hψ : ψ ≠ 0) :
    lorentzCross3 (lightConePolar ψ θ) (polarFrameT a θ) = -lightConePolar ψ θ ∧
      lorentzCross3 (polarFrameT a θ) (polarFrameY ψ a θ) = -polarFrameY ψ a θ ∧
      lorentzCross3 (polarFrameY ψ a θ) (lightConePolar ψ θ) = -polarFrameT a θ := by
  have hsc := sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two, Pi.neg_apply,
        lightConePolar_zero, lightConePolar_one, lightConePolar_two, polarFrameT,
        vec3_zero, vec3_one, vec3_two]
    · linear_combination -ψ * hsc
    · ring
    · ring
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two, Pi.neg_apply,
        polarFrameT, polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two] <;>
      field_simp
    · linear_combination (1 + a ^ 2) * hsc
    · ring
    · ring
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [lorentzCross3_zero, lorentzCross3_one, lorentzCross3_two, Pi.neg_apply,
        lightConePolar_zero, lightConePolar_one, lightConePolar_two, polarFrameT, polarFrameY,
        Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two] <;>
      field_simp
    · linear_combination -2 * a * hsc
    · ring
    · ring

/-- Derivative of the polar graph `θ ↦ lightConePolar (ψ θ) θ` in terms of `polarTangent`. -/
theorem hasDerivAt_lightConePolar_polarTangent {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψ : ψ θ ≠ 0) :
    HasDerivAt (fun t ↦ lightConePolar (ψ t) t) (ψ θ • polarTangent ψ θ) θ := by
  have hd : HasDerivAt ψ (deriv ψ θ) θ := hψd.hasDerivAt
  rw [hasDerivAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [lightConePolar_zero, Pi.smul_apply, smul_eq_mul, polarTangent_apply, vec3_zero]
    simpa [mul_inv_cancel_left₀ hψ] using hd
  · simp only [lightConePolar_one, Pi.smul_apply, smul_eq_mul, polarTangent_apply, vec3_one]
    convert hd.mul (hasDerivAt_cos θ) using 1
    field_simp
    ring
  · simp only [lightConePolar_two, Pi.smul_apply, smul_eq_mul, polarTangent_apply, vec3_two]
    convert hd.mul (hasDerivAt_sin θ) using 1
    field_simp

/-- Speed squared `⟨r_θ, r_θ⟩_L = ψ(θ)²` of a polar graph
`r(θ) = (ψ(θ), ψ(θ) cos θ, ψ(θ) sin θ)`. -/
theorem lorentzInner3_deriv_lightConePolar {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψ : ψ θ ≠ 0) :
    lorentzInner3 (deriv (fun t ↦ lightConePolar (ψ t) t) θ)
      (deriv (fun t ↦ lightConePolar (ψ t) t) θ) = ψ θ ^ 2 := by
  rw [(hasDerivAt_lightConePolar_polarTangent hψd hψ).deriv, lorentzInner3_smul_left,
    lorentzInner3_smul_right, polarTangent_eq_polarFrameT ψ θ hψ,
    (polarFrame_orthonormal hψ).2.1]
  ring

/-- Orthonormality of the polar light-cone frame `{r, T, Y}` at `θ` when `ψ θ ≠ 0`. -/
theorem polarFrame_inner_relations {ψ : ℝ → ℝ} {θ : ℝ} (hψ : ψ θ ≠ 0) :
    lorentzInner3 (polarTangent ψ θ) (polarTangent ψ θ) = 1 ∧
      lorentzInner3 (polarNullNormal ψ θ) (polarNullNormal ψ θ) = 0 ∧
      lorentzInner3 (lightConePolar (ψ θ) θ) (polarTangent ψ θ) = 0 ∧
      lorentzInner3 (polarTangent ψ θ) (polarNullNormal ψ θ) = 0 ∧
      lorentzInner3 (lightConePolar (ψ θ) θ) (polarNullNormal ψ θ) = 1 := by
  rw [polarTangent_eq_polarFrameT ψ θ hψ, polarNullNormal_eq_polarFrameY]
  exact (polarFrame_orthonormal hψ).2

/-- Cross products of the polar light-cone frame `{r, T, Y}` when `ψ θ ≠ 0`. -/
theorem polarFrame_cross_relations {ψ : ℝ → ℝ} {θ : ℝ} (hψ : ψ θ ≠ 0) :
    lorentzCross3 (lightConePolar (ψ θ) θ) (polarTangent ψ θ) = -lightConePolar (ψ θ) θ ∧
      lorentzCross3 (polarTangent ψ θ) (polarNullNormal ψ θ) = -polarNullNormal ψ θ ∧
      lorentzCross3 (polarNullNormal ψ θ) (lightConePolar (ψ θ) θ) = -polarTangent ψ θ := by
  rw [polarTangent_eq_polarFrameT ψ θ hψ, polarNullNormal_eq_polarFrameY]
  exact polarFrame_cross hψ

private theorem differentiableAt_polarTangent {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψdd : DifferentiableAt ℝ (deriv ψ) θ) (hψ : ψ θ ≠ 0) :
    DifferentiableAt ℝ (polarTangent ψ) θ := by
  rw [differentiableAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [polarTangent_apply, vec3_zero]
    exact (hψd.inv hψ).mul hψdd
  · simp only [polarTangent_apply, vec3_one]
    exact (hψd.inv hψ).mul
      ((hψdd.mul (differentiableAt_cos (x := θ))).sub (hψd.mul (differentiableAt_sin (x := θ))))
  · simp only [polarTangent_apply, vec3_two]
    exact (hψd.inv hψ).mul
      ((hψdd.mul (differentiableAt_sin (x := θ))).add (hψd.mul (differentiableAt_cos (x := θ))))

private theorem differentiableAt_polarNullNormal {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψdd : DifferentiableAt ℝ (deriv ψ) θ) (hψ : ψ θ ≠ 0) :
    DifferentiableAt ℝ (polarNullNormal ψ) θ := by
  have h2ψ : 2 * ψ θ ≠ 0 := mul_ne_zero two_ne_zero hψ
  have hq : DifferentiableAt ℝ (fun t ↦ deriv ψ t / ψ t) θ := hψdd.div hψd hψ
  have hq2 : DifferentiableAt ℝ (fun t ↦ deriv ψ t ^ 2 / ψ t ^ 2) θ :=
    (hψdd.pow 2).div (hψd.pow 2) (pow_ne_zero 2 hψ)
  have hinv : DifferentiableAt ℝ (fun t ↦ (2 * ψ t)⁻¹) θ :=
    (hψd.const_mul 2).inv h2ψ
  rw [differentiableAt_pi]
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [polarNullNormal_apply, vec3_zero]
    exact hinv.mul (hq2.const_add 1).neg
  · simp only [polarNullNormal_apply, vec3_one]
    have h2q : DifferentiableAt ℝ (fun t ↦ 2 * deriv ψ t / ψ t) θ :=
      (hψdd.const_mul 2).div hψd hψ
    exact hinv.mul (((hq2.const_sub 1).mul (differentiableAt_cos (x := θ))).add
      (h2q.mul (differentiableAt_sin (x := θ))))
  · simp only [polarNullNormal_apply, vec3_two]
    have h2q : DifferentiableAt ℝ (fun t ↦ 2 * deriv ψ t / ψ t) θ :=
      (hψdd.const_mul 2).div hψd hψ
    exact hinv.mul (((h2q.neg).mul (differentiableAt_cos (x := θ))).add
      ((hq2.const_sub 1).mul (differentiableAt_sin (x := θ))))

/-- Derivative of `polarTangent ψ` giving the light-cone curvature formula (equation (2.6)):
`T_θ = ψ (k_g r - Y)`. -/
theorem polarTangent_hasDerivAt {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψdd : DifferentiableAt ℝ (deriv ψ) θ) (hψ : ψ θ ≠ 0) :
    HasDerivAt (polarTangent ψ)
      (ψ θ • (polarCurvature ψ θ • lightConePolar (ψ θ) θ - polarNullNormal ψ θ)) θ := by
  have hTdiff := differentiableAt_polarTangent hψd hψdd hψ
  have hTd := hTdiff.hasDerivAt
  have hne : ∀ᶠ t in nhds θ, ψ t ≠ 0 := hψd.continuousAt.eventually_ne hψ
  have hTT_ev : ∀ᶠ t in nhds θ, lorentzInner3 (polarTangent ψ t) (polarTangent ψ t) = 1 :=
    hne.mono fun t ht ↦ (polarFrame_inner_relations ht).1
  have hrT_ev : ∀ᶠ t in nhds θ,
      lorentzInner3 (lightConePolar (ψ t) t) (polarTangent ψ t) = 0 :=
    hne.mono fun t ht ↦ (polarFrame_inner_relations ht).2.2.1
  have hTT_d : HasDerivAt (fun t ↦ lorentzInner3 (polarTangent ψ t) (polarTangent ψ t)) 0 θ :=
    (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hTT_ev
  have hrT_d : HasDerivAt (fun t ↦ lorentzInner3 (lightConePolar (ψ t) t) (polarTangent ψ t)) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hrT_ev
  have hT'_T : lorentzInner3 (deriv (polarTangent ψ) θ) (polarTangent ψ θ) = 0 := by
    have h1 := (hasDerivAt_lorentzInner3 hTd hTd).unique hTT_d
    rw [lorentzInner3_comm (polarTangent ψ θ)] at h1
    linarith
  have hT'_r : lorentzInner3 (deriv (polarTangent ψ) θ) (lightConePolar (ψ θ) θ) = -ψ θ := by
    have hr_d := hasDerivAt_lightConePolar_polarTangent hψd hψ
    have h1 := (hasDerivAt_lorentzInner3 hr_d hTd).unique hrT_d
    rw [lorentzInner3_smul_left, (polarFrame_inner_relations hψ).1, mul_one,
      lorentzInner3_comm (lightConePolar (ψ θ) θ)] at h1
    linarith
  have horth := polarFrame_inner_relations hψ
  have hr0 : lorentzInner3 (lightConePolar (ψ θ) θ) (lightConePolar (ψ θ) θ) = 0 := by
    rw [← (polarFrame_orthonormal (a := 0) hψ).1]
  have hexp := lightConeFrame_expand hr0 horth.1 horth.2.1 horth.2.2.1 horth.2.2.2.1
    horth.2.2.2.2 (deriv (polarTangent ψ) θ)
  rw [hT'_T, zero_smul, add_zero, hT'_r] at hexp
  have hT0_d : HasDerivAt (fun t ↦ polarTangent ψ t 0)
      ((deriv (deriv ψ) θ * ψ θ - deriv ψ θ ^ 2) / ψ θ ^ 2) θ := by
    have hq := hψdd.hasDerivAt.div hψd.hasDerivAt hψ
    convert hq using 1
    · ext t; simp [polarTangent_apply, div_eq_inv_mul]
    · ring
  have hT0_eq : deriv (polarTangent ψ) θ 0 =
      (deriv (deriv ψ) θ * ψ θ - deriv ψ θ ^ 2) / ψ θ ^ 2 :=
    ((hasDerivAt_pi.mp hTd) 0).unique hT0_d
  have hcoeff : lorentzInner3 (deriv (polarTangent ψ) θ) (polarNullNormal ψ θ) =
      ψ θ * polarCurvature ψ θ := by
    have h0 := congrFun hexp 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lightConePolar_zero,
      polarNullNormal_apply, vec3_zero] at h0
    rw [hT0_eq] at h0
    rw [polarCurvature_apply]
    have hmul : ψ θ * lorentzInner3 (deriv (polarTangent ψ) θ) (polarNullNormal ψ θ) =
        ψ θ * (ψ θ * (-(ψ θ ^ 2 + 3 * deriv ψ θ ^ 2 - 2 * deriv (deriv ψ) θ * ψ θ) /
          (2 * ψ θ ^ 4))) := by
      have h0' : lorentzInner3 (deriv (polarTangent ψ) θ) (polarNullNormal ψ θ) * ψ θ =
          (deriv (deriv ψ) θ * ψ θ - deriv ψ θ ^ 2) / ψ θ ^ 2 -
            -ψ θ * ((2 * ψ θ)⁻¹ * -(1 + deriv ψ θ ^ 2 / ψ θ ^ 2)) := by
        linarith
      rw [mul_comm, h0']
      field_simp
      ring
    exact mul_left_cancel₀ hψ hmul
  convert hTd using 1
  rw [hexp, hcoeff, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

/-- Derivative of `polarNullNormal ψ`: `Y_θ = -(ψ k_g) T`. -/
theorem polarNullNormal_hasDerivAt {ψ : ℝ → ℝ} {θ : ℝ}
    (hψd : DifferentiableAt ℝ ψ θ) (hψdd : DifferentiableAt ℝ (deriv ψ) θ) (hψ : ψ θ ≠ 0) :
    HasDerivAt (polarNullNormal ψ) (-(ψ θ * polarCurvature ψ θ) • polarTangent ψ θ) θ := by
  have hYdiff := differentiableAt_polarNullNormal hψd hψdd hψ
  have hYd := hYdiff.hasDerivAt
  have hTd := polarTangent_hasDerivAt hψd hψdd hψ
  have hr_d := hasDerivAt_lightConePolar_polarTangent hψd hψ
  have hne : ∀ᶠ t in nhds θ, ψ t ≠ 0 := hψd.continuousAt.eventually_ne hψ
  have hYY_d : HasDerivAt (fun t ↦ lorentzInner3 (polarNullNormal ψ t) (polarNullNormal ψ t)) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
      (hne.mono fun t ht ↦ (polarFrame_inner_relations ht).2.1)
  have hrY_d : HasDerivAt (fun t ↦
      lorentzInner3 (lightConePolar (ψ t) t) (polarNullNormal ψ t)) 0 θ :=
    (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
      (hne.mono fun t ht ↦ (polarFrame_inner_relations ht).2.2.2.2)
  have hTY_d : HasDerivAt (fun t ↦ lorentzInner3 (polarTangent ψ t) (polarNullNormal ψ t)) 0 θ :=
    (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
      (hne.mono fun t ht ↦ (polarFrame_inner_relations ht).2.2.2.1)
  have horth := polarFrame_inner_relations hψ
  have hr0 : lorentzInner3 (lightConePolar (ψ θ) θ) (lightConePolar (ψ θ) θ) = 0 :=
    (polarFrame_orthonormal (a := 0) hψ).1
  have hY'_Y : lorentzInner3 (deriv (polarNullNormal ψ) θ) (polarNullNormal ψ θ) = 0 := by
    have h1 := (hasDerivAt_lorentzInner3 hYd hYd).unique hYY_d
    rw [lorentzInner3_comm (polarNullNormal ψ θ)] at h1
    linarith
  have hY'_r : lorentzInner3 (deriv (polarNullNormal ψ) θ) (lightConePolar (ψ θ) θ) = 0 := by
    have h1 := (hasDerivAt_lorentzInner3 hr_d hYd).unique hrY_d
    rw [lorentzInner3_smul_left, horth.2.2.2.1, mul_zero, zero_add,
      lorentzInner3_comm (lightConePolar (ψ θ) θ)] at h1
    exact h1
  have hY'_T : lorentzInner3 (deriv (polarNullNormal ψ) θ) (polarTangent ψ θ) =
      -(ψ θ * polarCurvature ψ θ) := by
    have h1 := (hasDerivAt_lorentzInner3 hTd hYd).unique hTY_d
    simp only [lorentzInner3_smul_left, lorentzInner3_sub_left, horth.2.1, horth.2.2.2.2,
      mul_one, sub_zero, lorentzInner3_comm (polarTangent ψ θ)] at h1
    linarith
  have hexp := lightConeFrame_expand hr0 horth.1 horth.2.1 horth.2.2.1 horth.2.2.2.1
    horth.2.2.2.2 (deriv (polarNullNormal ψ) θ)
  rw [hY'_Y, hY'_T, hY'_r, zero_smul, zero_add, zero_smul, add_zero] at hexp
  convert hYd using 1
  exact hexp.symm

/-- Explicit tangent vector formula along an arc-length polar lift `HasPolarLift r ψ θ`. -/
theorem HasPolarLift.tangent_eq {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg) (s : ℝ) :
    T s = vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s))
      (deriv ψ s * sin (θ s) + cos (θ s)) := by
  have hψd : HasDerivAt ψ (deriv ψ s) s :=
    (hLift.contDiff_ψ.differentiable (by simp) s).hasDerivAt
  have hθd := hLift.hasDerivAt_θ s
  have hψne : ψ s ≠ 0 := ne_of_gt (hLift.ψ_pos s)
  have hrd : HasDerivAt r (vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s))
      (deriv ψ s * sin (θ s) + cos (θ s))) s := by
    rw [hasDerivAt_pi]
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [vec3_zero]
      convert hψd using 1
      ext t
      rw [hLift.eq_polar t, lightConePolar_zero]
    · simp only [vec3_one]
      have h1 := hψd.mul ((hasDerivAt_cos (θ s)).comp s hθd)
      convert h1 using 1
      · ext t
        simp only [Pi.mul_apply, Function.comp_apply, hLift.eq_polar t, lightConePolar_one]
      · simp only [Function.comp_apply]
        field_simp
        ring
    · simp only [vec3_two]
      have h1 := hψd.mul ((hasDerivAt_sin (θ s)).comp s hθd)
      convert h1 using 1
      · ext t
        simp only [Pi.mul_apply, Function.comp_apply, hLift.eq_polar t, lightConePolar_two]
      · simp only [Function.comp_apply]
        field_simp
  exact (hLC.hasDerivAt_r s).unique hrd

/-- Explicit null normal formula along an arc-length polar lift `HasPolarLift r ψ θ`. -/
theorem HasPolarLift.nullNormal_eq {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg) (s : ℝ) :
    Y s = (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
      ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
      (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s)) := by
  have hψne : ψ s ≠ 0 := ne_of_gt (hLift.ψ_pos s)
  have hT := hLift.tangent_eq hLC s
  have horth := polarFrame_orthonormal (ψ := ψ s) (a := deriv ψ s) (θ := θ s) hψne
  have huniq := existsUnique_lightConeNullNormal (hLC.mem_rightLightCone s)
    (hLC.inner_T_self s) (hLC.inner_r_T s)
  refine huniq.unique ⟨hLC.inner_Y_self s, hLC.inner_T_Y s, hLC.inner_r_Y s⟩ ?_
  rw [hLift.eq_polar s, hT]
  exact ⟨horth.2.2.1, horth.2.2.2.2.1, horth.2.2.2.2.2⟩

/-- Positive orientation cross products `{r, T, Y}` along an arc-length polar lift. -/
theorem HasPolarLift.frame_cross {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg) (s : ℝ) :
    lorentzCross3 (r s) (T s) = -r s ∧
      lorentzCross3 (T s) (Y s) = -Y s ∧
      lorentzCross3 (Y s) (r s) = -T s := by
  have hψne : ψ s ≠ 0 := ne_of_gt (hLift.ψ_pos s)
  rw [hLift.eq_polar s, hLift.tangent_eq hLC s, hLift.nullNormal_eq hLC s]
  exact polarFrame_cross (ψ := ψ s) (a := deriv ψ s) (θ := θ s) hψne

/-- Remark 4.3 (equation (1.5)): the radial coordinate `ψ` of an arc-length polar lift
satisfies the second-order profile ODE `ψ_{ss} - (ψ_s² + 1) / (2 ψ) - k_g ψ = 0`. -/
theorem HasPolarLift.satisfiesSolitonPsiODE {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ}
    (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg) :
    SatisfiesSolitonPsiODE kg ψ := by
  rw [satisfiesSolitonPsiODE_iff]
  refine ⟨hLift.contDiff_ψ.of_le (by simp), hLift.ψ_pos, ?_⟩
  intro s
  have hT0 : HasDerivAt (deriv ψ) (kg s * ψ s - Y s 0) s := by
    have h1 := (hasDerivAt_pi.mp (hLC.hasDerivAt_T s)) 0
    convert h1 using 1
    · ext t
      rw [hLift.tangent_eq hLC t, vec3_zero]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hLift.eq_polar s, lightConePolar_zero]
  have hdd := hT0.deriv
  have hY0 : Y s 0 = (2 * ψ s)⁻¹ * -(1 + deriv ψ s ^ 2) := by
    rw [hLift.nullNormal_eq hLC s]
    simp [vec3_zero]
  rw [hdd, hY0]
  have hψne : ψ s ≠ 0 := ne_of_gt (hLift.ψ_pos s)
  field_simp
  ring

/-- Converse to Remark 4.3: any smooth positive `ψ` and angular integral `θ' = ψ⁻¹` determine a
light-cone Frenet frame `{r, T, Y}` on `LC*` with curvature
`k_g = (ψ_{ss} - (ψ_s² + 1) / (2 ψ)) / ψ`. -/
theorem hasLightConeFrenet_of_polar_profile {ψ θ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_pos : ∀ s, 0 < ψ s)
    (hθ : ∀ s, HasDerivAt θ ((ψ s)⁻¹) s) :
    HasLightConeFrenet
      (fun s ↦ lightConePolar (ψ s) (θ s))
      (fun s ↦ vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s))
        (deriv ψ s * sin (θ s) + cos (θ s)))
      (fun s ↦ (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
        ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
        (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s)))
      (fun s ↦ (deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s)) / ψ s) := by
  let r : ℝ → Fin 3 → ℝ := fun s ↦ lightConePolar (ψ s) (θ s)
  let T : ℝ → Fin 3 → ℝ := fun s ↦ polarFrameT (deriv ψ s) (θ s)
  let Y : ℝ → Fin 3 → ℝ := fun s ↦ polarFrameY (ψ s) (deriv ψ s) (θ s)
  let kg : ℝ → ℝ := fun s ↦ (deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s)) / ψ s
  have horth : ∀ s, lorentzInner3 (r s) (r s) = 0 ∧ lorentzInner3 (T s) (T s) = 1 ∧
      lorentzInner3 (Y s) (Y s) = 0 ∧ lorentzInner3 (r s) (T s) = 0 ∧
      lorentzInner3 (T s) (Y s) = 0 ∧ lorentzInner3 (r s) (Y s) = 1 :=
    fun s ↦ polarFrame_orthonormal (ne_of_gt (hψ_pos s))
  have hψd : ∀ s, DifferentiableAt ℝ ψ s :=
    fun s ↦ hψ_smooth.differentiable (by simp) s
  have hψdd : ∀ s, DifferentiableAt ℝ (deriv ψ) s := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_smooth).2
    exact fun s ↦ h1.differentiable (by simp) s
  have hθd : ∀ s, DifferentiableAt ℝ θ s := fun s ↦ (hθ s).differentiableAt
  have hr_deriv : ∀ s, HasDerivAt r (T s) s := by
    intro s
    have hψne : ψ s ≠ 0 := ne_of_gt (hψ_pos s)
    rw [hasDerivAt_pi]
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [r, T, polarFrameT, lightConePolar_zero, vec3_zero]
      exact (hψd s).hasDerivAt
    · simp only [r, T, polarFrameT, lightConePolar_one, vec3_one]
      have h1 := (hψd s).hasDerivAt.mul ((hasDerivAt_cos (θ s)).comp s (hθ s))
      convert h1 using 1
      · rfl
      · simp only [Function.comp_apply]
        field_simp
        ring
    · simp only [r, T, polarFrameT, lightConePolar_two, vec3_two]
      have h1 := (hψd s).hasDerivAt.mul ((hasDerivAt_sin (θ s)).comp s (hθ s))
      convert h1 using 1
      · rfl
      · simp only [Function.comp_apply]
        field_simp
  have hT_diff : ∀ s, DifferentiableAt ℝ T s := by
    intro s
    rw [differentiableAt_pi]
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [T, polarFrameT, vec3_zero]
      exact hψdd s
    · simp only [T, polarFrameT, vec3_one]
      exact ((hψdd s).mul ((differentiableAt_cos (x := θ s)).comp s (hθd s))).sub
        ((differentiableAt_sin (x := θ s)).comp s (hθd s))
    · simp only [T, polarFrameT, vec3_two]
      exact ((hψdd s).mul ((differentiableAt_sin (x := θ s)).comp s (hθd s))).add
        ((differentiableAt_cos (x := θ s)).comp s (hθd s))
  have hY_diff : ∀ s, DifferentiableAt ℝ Y s := by
    intro s
    have h2ψ : 2 * ψ s ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hψ_pos s))
    have hinv : DifferentiableAt ℝ (fun t ↦ (2 * ψ t)⁻¹) s := ((hψd s).const_mul 2).inv h2ψ
    have hc : DifferentiableAt ℝ (fun t ↦ cos (θ t)) s :=
      (differentiableAt_cos (x := θ s)).comp s (hθd s)
    have hs : DifferentiableAt ℝ (fun t ↦ sin (θ t)) s :=
      (differentiableAt_sin (x := θ s)).comp s (hθd s)
    rw [differentiableAt_pi]
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · simp only [Y, polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_zero]
      exact hinv.mul (((hψdd s).pow 2).const_add 1).neg
    · simp only [Y, polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_one]
      exact hinv.mul ((((hψdd s).pow 2).const_sub 1).mul hc |>.add
        (((hψdd s).const_mul 2).mul hs))
    · simp only [Y, polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_two]
      exact hinv.mul (((((hψdd s).const_mul 2).neg).mul hc).add
        ((((hψdd s).pow 2).const_sub 1).mul hs))
  have hT_deriv : ∀ s, HasDerivAt T (kg s • r s - Y s) s := by
    intro s
    have hTd := (hT_diff s).hasDerivAt
    have hTT_d : HasDerivAt (fun t ↦ lorentzInner3 (T t) (T t)) 0 s := by
      convert hasDerivAt_const s (1 : ℝ) using 1
      ext t; exact (horth t).2.1
    have hrT_d : HasDerivAt (fun t ↦ lorentzInner3 (r t) (T t)) 0 s := by
      convert hasDerivAt_const s (0 : ℝ) using 1
      ext t; exact (horth t).2.2.2.1
    have hT'_T : lorentzInner3 (deriv T s) (T s) = 0 := by
      have h1 := (hasDerivAt_lorentzInner3 hTd hTd).unique hTT_d
      rw [lorentzInner3_comm (T s)] at h1; linarith
    have hT'_r : lorentzInner3 (deriv T s) (r s) = -1 := by
      have h1 := (hasDerivAt_lorentzInner3 (hr_deriv s) hTd).unique hrT_d
      rw [(horth s).2.1, lorentzInner3_comm (r s)] at h1; linarith
    have hexp := lightConeFrame_expand (horth s).1 (horth s).2.1 (horth s).2.2.1
      (horth s).2.2.2.1 (horth s).2.2.2.2.1 (horth s).2.2.2.2.2 (deriv T s)
    rw [hT'_T, zero_smul, add_zero, hT'_r] at hexp
    have hT0 : deriv T s 0 = deriv (deriv ψ) s := by
      have h1 := (hasDerivAt_pi.mp hTd) 0
      simp only [T, polarFrameT, vec3_zero] at h1
      exact h1.unique (hψdd s).hasDerivAt
    have hY0 : Y s 0 = (2 * ψ s)⁻¹ * -(1 + deriv ψ s ^ 2) := by
      simp only [Y, polarFrameY, Pi.smul_apply, smul_eq_mul, vec3_zero]
    have h0 := congrFun hexp 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r, lightConePolar_zero] at h0
    rw [hT0, hY0] at h0
    have hψne : ψ s ≠ 0 := ne_of_gt (hψ_pos s)
    have hcoeff : lorentzInner3 (deriv T s) (Y s) = kg s := by
      have hmul : ψ s * lorentzInner3 (deriv T s) (Y s) = ψ s * kg s := by
        simp only [kg]
        have h0' : lorentzInner3 (deriv T s) (Y s) * ψ s =
            deriv (deriv ψ) s - (-1) * ((2 * ψ s)⁻¹ * -(1 + deriv ψ s ^ 2)) := by
          linarith
        rw [mul_comm, h0']
        field_simp
        ring
      exact mul_left_cancel₀ hψne hmul
    convert hTd using 1
    rw [hexp, hcoeff, neg_one_smul, sub_eq_add_neg]
  have hY_deriv : ∀ s, HasDerivAt Y ((-kg s) • T s) s := by
    intro s
    have hYd := (hY_diff s).hasDerivAt
    have hYY_d : HasDerivAt (fun t ↦ lorentzInner3 (Y t) (Y t)) 0 s := by
      convert hasDerivAt_const s (0 : ℝ) using 1
      ext t; exact (horth t).2.2.1
    have hrY_d : HasDerivAt (fun t ↦ lorentzInner3 (r t) (Y t)) 0 s := by
      convert hasDerivAt_const s (1 : ℝ) using 1
      ext t; exact (horth t).2.2.2.2.2
    have hTY_d : HasDerivAt (fun t ↦ lorentzInner3 (T t) (Y t)) 0 s := by
      convert hasDerivAt_const s (0 : ℝ) using 1
      ext t; exact (horth t).2.2.2.2.1
    have hY'_Y : lorentzInner3 (deriv Y s) (Y s) = 0 := by
      have h1 := (hasDerivAt_lorentzInner3 hYd hYd).unique hYY_d
      rw [lorentzInner3_comm (Y s)] at h1; linarith
    have hY'_r : lorentzInner3 (deriv Y s) (r s) = 0 := by
      have h1 := (hasDerivAt_lorentzInner3 (hr_deriv s) hYd).unique hrY_d
      rw [(horth s).2.2.2.2.1, zero_add, lorentzInner3_comm (r s)] at h1; exact h1
    have hY'_T : lorentzInner3 (deriv Y s) (T s) = -kg s := by
      have h1 := (hasDerivAt_lorentzInner3 (hT_deriv s) hYd).unique hTY_d
      simp only [lorentzInner3_sub_left, lorentzInner3_smul_left, (horth s).2.2.2.2.2,
        (horth s).2.2.1, mul_one, sub_zero, lorentzInner3_comm (T s)] at h1
      linarith
    have hexp := lightConeFrame_expand (horth s).1 (horth s).2.1 (horth s).2.2.1
      (horth s).2.2.2.1 (horth s).2.2.2.2.1 (horth s).2.2.2.2.2 (deriv Y s)
    rw [hY'_Y, hY'_T, hY'_r, zero_smul, zero_add, zero_smul, add_zero] at hexp
    convert hYd using 1
    exact hexp.symm
  exact ⟨fun s ↦ lightConePolar_mem_rightLightCone (hψ_pos s) (θ s),
    fun s ↦ (horth s).2.1, fun s ↦ (horth s).2.2.1, fun s ↦ (horth s).2.2.2.1,
    fun s ↦ (horth s).2.2.2.2.1, fun s ↦ (horth s).2.2.2.2.2,
    hr_deriv, hT_deriv, hY_deriv⟩

/-! ### 5. Proposition 2.1: Planar curves on `LC*` and conic classification -/

/-- If a curve with light-cone Frenet frame lies in the pseudo-plane `P(v, 1)`, then its
light-cone curvature is identically `k_g = ⟨v, v⟩_L / 2`. -/
theorem hasLightConeFrenet_const_kg_of_mem_pseudoPlane {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    {v : Fin 3 → ℝ} (hLC : HasLightConeFrenet r T Y kg)
    (hplane : ∀ s, r s ∈ pseudoPlane v 1) :
    ∀ s, kg s = lorentzInner3 v v / 2 := by
  have hrv : ∀ s, lorentzInner3 (r s) v = 1 := fun s ↦ by
    have h := hplane s
    rwa [mem_pseudoPlane_iff, ← lorentzInner3_def] at h
  have hTv : ∀ s, lorentzInner3 (T s) v = 0 := by
    intro s
    have h1 := hasDerivAt_lorentzInner3 (hLC.hasDerivAt_r s) (hasDerivAt_const s v)
    have h2 : HasDerivAt (fun t ↦ lorentzInner3 (r t) v) 0 s := by
      convert hasDerivAt_const s (1 : ℝ) using 1
      ext t; exact hrv t
    have heq := h1.unique h2
    simp only [lorentzInner3_zero_right, add_zero] at heq
    exact heq
  have hYv : ∀ s, lorentzInner3 (Y s) v = kg s := by
    intro s
    have h1 := hasDerivAt_lorentzInner3 (hLC.hasDerivAt_T s) (hasDerivAt_const s v)
    have h2 : HasDerivAt (fun t ↦ lorentzInner3 (T t) v) 0 s := by
      convert hasDerivAt_const s (0 : ℝ) using 1
      ext t; exact hTv t
    have heq := h1.unique h2
    simp only [lorentzInner3_zero_right, add_zero, lorentzInner3_sub_left,
      lorentzInner3_smul_left, hrv s, mul_one] at heq
    linarith
  intro s
  have hr0 : lorentzInner3 (r s) (r s) = 0 :=
    (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
  have hnorm := lightConeFrame_inner_self hr0 (hLC.inner_T_self s) (hLC.inner_Y_self s)
    (hLC.inner_r_T s) (hLC.inner_T_Y s) (hLC.inner_r_Y s) v
  rw [lorentzInner3_comm v (r s), hrv s, lorentzInner3_comm v (Y s), hYv s,
    lorentzInner3_comm v (T s), hTv s] at hnorm
  linarith

/-- Proposition 2.1: a curve on `LC*` with light-cone Frenet frame lies in
some pseudo-plane `P(v, 1)` if and only if its light-cone curvature `k_g` is constant. -/
theorem hasLightConeFrenet_mem_pseudoPlane_iff_const_kg {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    (hLC : HasLightConeFrenet r T Y kg) :
    (∃ v : Fin 3 → ℝ, ∀ s, r s ∈ pseudoPlane v 1) ↔ (∃ c : ℝ, ∀ s, kg s = c) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨lorentzInner3 v v / 2, hasLightConeFrenet_const_kg_of_mem_pseudoPlane hLC hv⟩
  · rintro ⟨c, hc⟩
    let w : ℝ → Fin 3 → ℝ := fun s ↦ c • r s + Y s
    have hw_d : ∀ s, HasDerivAt w 0 s := by
      intro s
      have h1 := ((hLC.hasDerivAt_r s).const_smul c).add (hLC.hasDerivAt_Y s)
      convert h1 using 1
      rw [hc s, neg_smul, add_neg_cancel]
    have hw_const : ∀ s, w s = w 0 := fun s ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hw_d t).differentiableAt)
        (fun t ↦ (hw_d t).deriv) s 0
    refine ⟨w 0, fun s ↦ ?_⟩
    rw [mem_pseudoPlane_iff, ← lorentzInner3_def, ← hw_const s]
    have hr0 : lorentzInner3 (r s) (r s) = 0 :=
      (mem_rightLightCone_iff.mp (hLC.mem_rightLightCone s)).2
    simp only [w, lorentzInner3_add_right, lorentzInner3_smul_right, hr0, hLC.inner_r_Y s]
    ring

/-- Conic classification (Proposition 2.1): for a curve in `P(v, 1) ∩ LC*`, the pseudo-normal `v`
is time-like (ellipse) iff `k_g < 0`, light-like (parabola) iff `k_g = 0`, and space-like
(hyperbola) iff `k_g > 0`. -/
theorem hasLightConeFrenet_plane_conic_classification {r T Y : ℝ → Fin 3 → ℝ} {kg : ℝ → ℝ}
    {v : Fin 3 → ℝ} (hLC : HasLightConeFrenet r T Y kg)
    (hplane : ∀ s, r s ∈ pseudoPlane v 1) :
    (IsTimelikeMinkowski v ↔ ∀ s, kg s < 0) ∧
      (IsLightlikeMinkowski v ↔ ∀ s, kg s = 0) ∧
      (IsSpacelikeMinkowski v ↔ ∀ s, 0 < kg s) := by
  have hkg := hasLightConeFrenet_const_kg_of_mem_pseudoPlane hLC hplane
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := hplane 0
    rw [mem_pseudoPlane_iff, ← lorentzInner3_def, h0, lorentzInner3_zero_right] at h1
    norm_num at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [isTimelikeMinkowski_iff, ← lorentzInner3_def]
    exact ⟨fun h s ↦ by rw [hkg s]; linarith, fun h ↦ by have := h 0; rw [hkg 0] at this; linarith⟩
  · rw [isLightlikeMinkowski_iff, ← lorentzInner3_def]
    exact ⟨fun h s ↦ by rw [hkg s, h.1]; norm_num,
      fun h ↦ ⟨by have := h 0; rw [hkg 0] at this; linarith, hv_ne⟩⟩
  · rw [isSpacelikeMinkowski_iff, ← lorentzInner3_def]
    exact ⟨fun h s ↦ by
        rcases h with hpos | h0
        · rw [hkg s]; linarith
        · exact absurd h0 hv_ne,
      fun h ↦ Or.inl (by have := h 0; rw [hkg 0] at this; linarith)⟩

/-- Polar curvature of the planar slice `ψ(θ) = (-v₀ + v₁ cos θ + v₂ sin θ)⁻¹` equals
`⟨v, v⟩_L / 2` on the interior of any positivity set `I`. -/
theorem polarCurvature_inv_plane {v : Fin 3 → ℝ} {I : Set ℝ}
    (hpos : ∀ θ ∈ I, 0 < -v 0 + v 1 * cos θ + v 2 * sin θ) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ interior I) :
    polarCurvature (fun θ ↦ (-v 0 + v 1 * cos θ + v 2 * sin θ)⁻¹) θ₀ =
      lorentzInner3 v v / 2 := by
  let d : ℝ → ℝ := fun θ ↦ -v 0 + v 1 * cos θ + v 2 * sin θ
  let ψ : ℝ → ℝ := fun θ ↦ (d θ)⁻¹
  have hd_smooth : ContDiff ℝ (⊤ : ℕ∞) d := by
    fun_prop
  have hmem_nhds : I ∈ nhds θ₀ := mem_interior_iff_mem_nhds.mp hθ₀
  have hpos_ev : ∀ᶠ θ in nhds θ₀, 0 < d θ := Filter.mem_of_superset hmem_nhds hpos
  have hψ_smooth_at : ContDiffAt ℝ 2 ψ θ₀ :=
    (hd_smooth.contDiffAt.of_le (by simp)).inv (ne_of_gt (hpos θ₀ (interior_subset hθ₀)))
  have hψd_ev : ∀ᶠ θ in nhds θ₀, DifferentiableAt ℝ ψ θ :=
    (hψ_smooth_at.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hψdd : DifferentiableAt ℝ (deriv ψ) θ₀ :=
    (hψ_smooth_at.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hψne : ∀ θ ∈ I, ψ θ ≠ 0 := fun θ hθ ↦ inv_ne_zero (ne_of_gt (hpos θ hθ))
  have hrv_ev : ∀ᶠ θ in nhds θ₀, lorentzInner3 (lightConePolar (ψ θ) θ) v = 1 := by
    refine hpos_ev.mono fun θ hθ ↦ ?_
    simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two,
      ψ, d]
    have hne : -v 0 + v 1 * cos θ + v 2 * sin θ ≠ 0 := ne_of_gt hθ
    field_simp
  have hTv_ev : ∀ᶠ θ in nhds θ₀, lorentzInner3 (polarTangent ψ θ) v = 0 := by
    refine ((hψd_ev.and hpos_ev).and (hrv_ev.eventually_nhds)).mono fun θ ⟨⟨hdθ, hpθ⟩, hrvθ⟩ ↦ ?_
    have hψθ : ψ θ ≠ 0 := inv_ne_zero (ne_of_gt hpθ)
    have h1 := hasDerivAt_lorentzInner3
      (hasDerivAt_lightConePolar_polarTangent hdθ hψθ) (hasDerivAt_const θ v)
    have h2 : HasDerivAt (fun t ↦ lorentzInner3 (lightConePolar (ψ t) t) v) 0 θ :=
      (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hrvθ
    have heq := h1.unique h2
    simp only [lorentzInner3_zero_right, add_zero, lorentzInner3_smul_left] at heq
    exact (mul_eq_zero.mp heq).resolve_left hψθ
  have hψθ₀ : ψ θ₀ ≠ 0 := hψne θ₀ (interior_subset hθ₀)
  have hψd₀ : DifferentiableAt ℝ ψ θ₀ := hψ_smooth_at.differentiableAt (by simp)
  have h1 := hasDerivAt_lorentzInner3
    (polarTangent_hasDerivAt hψd₀ hψdd hψθ₀) (hasDerivAt_const θ₀ v)
  have h2 : HasDerivAt (fun t ↦ lorentzInner3 (polarTangent ψ t) v) 0 θ₀ :=
    (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq hTv_ev
  have heq := h1.unique h2
  have hrv₀ : lorentzInner3 (lightConePolar (ψ θ₀) θ₀) v = 1 := hrv_ev.self_of_nhds
  have hTv₀ : lorentzInner3 (polarTangent ψ θ₀) v = 0 := hTv_ev.self_of_nhds
  simp only [lorentzInner3_zero_right, add_zero, lorentzInner3_smul_left, lorentzInner3_sub_left,
    hrv₀, mul_one] at heq
  have hYv₀ : lorentzInner3 (polarNullNormal ψ θ₀) v = polarCurvature ψ θ₀ := by
    have hsub := (mul_eq_zero.mp heq).resolve_left hψθ₀
    linarith
  have horth := polarFrame_inner_relations hψθ₀
  have hr0 : lorentzInner3 (lightConePolar (ψ θ₀) θ₀) (lightConePolar (ψ θ₀) θ₀) = 0 :=
    (polarFrame_orthonormal (a := 0) hψθ₀).1
  have hnorm := lightConeFrame_inner_self hr0 horth.1 horth.2.1 horth.2.2.1 horth.2.2.2.1
    horth.2.2.2.2 v
  rw [lorentzInner3_comm v (lightConePolar (ψ θ₀) θ₀), hrv₀,
    lorentzInner3_comm v (polarNullNormal ψ θ₀), hYv₀,
    lorentzInner3_comm v (polarTangent ψ θ₀), hTv₀] at hnorm
  linarith

/-- Global polar curvature of a planar slice positive on all of `ℝ`. -/
theorem polarCurvature_inv_plane_univ {v : Fin 3 → ℝ}
    (hpos : ∀ θ, 0 < -v 0 + v 1 * cos θ + v 2 * sin θ) (θ : ℝ) :
    polarCurvature (fun t ↦ (-v 0 + v 1 * cos t + v 2 * sin t)⁻¹) θ =
      lorentzInner3 v v / 2 :=
  polarCurvature_inv_plane (I := univ) (fun t _ ↦ hpos t) (by simp)

/-- Converse polar plane ODE formula: any positive `C²` function `ψ : ℝ → ℝ` of constant
`polarCurvature ψ θ = c` is the planar slice `ψ(θ) = (-v₀ + v₁ cos θ + v₂ sin θ)⁻¹` for a
constant vector `v ∈ 𝔼₁³` with `⟨v, v⟩_L = 2 c`. -/
theorem exists_plane_of_polarCurvature_eq_const {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hpos : ∀ θ, 0 < ψ θ) (hkg : ∀ θ, polarCurvature ψ θ = c) :
    ∃ v : Fin 3 → ℝ, lorentzInner3 v v = 2 * c ∧
      ∀ θ, ψ θ = (-v 0 + v 1 * cos θ + v 2 * sin θ)⁻¹ := by
  let w : ℝ → Fin 3 → ℝ := fun θ ↦ c • lightConePolar (ψ θ) θ + polarNullNormal ψ θ
  have hψd : ∀ θ, DifferentiableAt ℝ ψ θ := fun θ ↦ hψ.differentiable (by norm_num) θ
  have hψdd : ∀ θ, DifferentiableAt ℝ (deriv ψ) θ := fun θ ↦ hψ.differentiable_deriv_two θ
  have hw_d : ∀ θ, HasDerivAt w 0 θ := by
    intro θ
    have hψne : ψ θ ≠ 0 := ne_of_gt (hpos θ)
    have h1 := ((hasDerivAt_lightConePolar_polarTangent (hψd θ) hψne).const_smul c).add
      (polarNullNormal_hasDerivAt (hψd θ) (hψdd θ) hψne)
    convert h1 using 1
    rw [hkg θ, smul_smul, mul_comm c (ψ θ), neg_smul, add_neg_cancel]
  have hw_const : ∀ θ, w θ = w 0 := fun θ ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hw_d t).differentiableAt)
      (fun t ↦ (hw_d t).deriv) θ 0
  refine ⟨w 0, ?_, ?_⟩
  · have hψ0 : ψ 0 ≠ 0 := ne_of_gt (hpos 0)
    have horth := polarFrame_inner_relations hψ0
    have hr0 : lorentzInner3 (lightConePolar (ψ 0) 0) (lightConePolar (ψ 0) 0) = 0 :=
      (polarFrame_orthonormal (a := 0) hψ0).1
    simp only [w, lorentzInner3_add_left, lorentzInner3_add_right, lorentzInner3_smul_left,
      lorentzInner3_smul_right, hr0, horth.2.1, horth.2.2.2.2,
      lorentzInner3_comm (polarNullNormal ψ 0)]
    ring
  · intro θ
    have hψne : ψ θ ≠ 0 := ne_of_gt (hpos θ)
    have horth := polarFrame_inner_relations hψne
    have hr0 : lorentzInner3 (lightConePolar (ψ θ) θ) (lightConePolar (ψ θ) θ) = 0 :=
      (polarFrame_orthonormal (a := 0) hψne).1
    have hinner : lorentzInner3 (lightConePolar (ψ θ) θ) (w 0) = 1 := by
      rw [← hw_const θ]
      simp only [w, lorentzInner3_add_right, lorentzInner3_smul_right, hr0, horth.2.2.2.2]
      ring
    simp only [lorentzInner3_apply, lightConePolar_zero, lightConePolar_one, lightConePolar_two]
      at hinner
    have hprod : ψ θ * (-w 0 0 + w 0 1 * cos θ + w 0 2 * sin θ) = 1 := by linarith
    exact eq_inv_of_mul_eq_one_left hprod

end Papers.arxiv_2502_06035
