module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_17314.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Moving Frames, $\alpha$-Stationary Curves, and Lorentzian $\alpha$-Energy

Moving-frame calculus, $\alpha$-stationary curve API, and Lorentzian $\alpha$-energy functionals
on $\mathbb{L}^2$ for `arXiv:2508.17314v1` under standard Lean axioms:

- Spacelike, timelike, and non-degenerate $C^2$ curves and $C^1$ spacelike curves on $[a, b]$;
- Lorentzian speed, unit tangent $T$, canonical unit normal $N = \Phi(T)$, geodesic curvature
  $\kappa$, unit-speed Weingarten/Frenet formulas, general-speed Frenet equations, and graph
  curvature formulas;
- Definition of $\alpha$-stationary curves (`IsAlphaStationaryEqAt`, `IsAlphaStationaryOn`) and
  their invariance under $C^2$ diffeomorphic reparametrizations, linear Lorentzian isometries, and
  nonzero dilations;
- Real-valued and `ENNReal`-valued Lorentzian $\alpha$-energy functionals on $[a, b]$.

## Main declarations

- `Papers.arxiv_2508_17314.IsSpacelikeCurveOn`, `Papers.arxiv_2508_17314.IsTimelikeCurveOn`,
  `Papers.arxiv_2508_17314.IsNonDegenerateCurveOn`, `Papers.arxiv_2508_17314.IsSpacelikeC1On`
- `Papers.arxiv_2508_17314.lorentzSpeed`, `Papers.arxiv_2508_17314.lorentzUnitTangent`,
  `Papers.arxiv_2508_17314.lorentzUnitNormal`, `Papers.arxiv_2508_17314.lorentzCurvature`,
  `Papers.arxiv_2508_17314.hasDerivAt_lorentzUnitTangent`,
  `Papers.arxiv_2508_17314.hasDerivAt_lorentzUnitNormal`
- `Papers.arxiv_2508_17314.IsAlphaStationaryEqAt`,
  `Papers.arxiv_2508_17314.IsAlphaStationaryOn`,
  `Papers.arxiv_2508_17314.IsAlphaStationaryOn.comp`,
  `Papers.arxiv_2508_17314.IsAlphaStationaryOn.map_isIsometry`,
  `Papers.arxiv_2508_17314.IsAlphaStationaryOn.const_smul`
- `Papers.arxiv_2508_17314.lorentzAlphaEnergyDensity`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergy`,
  `Papers.arxiv_2508_17314.lorentzAlphaEnergyENNReal`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  - Section 1 (`\label{Eu1}`, lines 63--96):
    `lorentzAlphaEnergyDensity`, `lorentzAlphaEnergy`, `lorentzAlphaEnergyENNReal`,
    `IsAlphaStationaryEqAt`, `IsAlphaStationaryOn`.
  - Section 2 (`\label{s2}`, lines 114--157):
    `isSpacelikeCurveOn_graph`, `lorentzUnitNormal_graph`, `lorentzCurvature_graph`,
    `lorentzCurvature_graph_eq_deriv`, `IsAlphaStationaryOn.map_isIsometry`,
    `IsAlphaStationaryOn.const_smul`, `lorentzCurvature_of_unitSpeed`,
    `lorentzCurvature_eq_deriv_unitNormal_of_unitSpeed`, `deriv_deriv_of_unitSpeed`.

## Formalization Notes

None in this module (`IsAlphaStationaryOn` formalizes Definition 1.1 verbatim).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Causal Curves, Moving Frame & Geodesic Curvature -/

section CausalCurvesAndFrame

theorem isSpacelikeVec_lorentzPlaneBilin_iff (v : ℝ × ℝ) :
    TauCeti.Manifold.IsSpacelikeVec lorentzPlaneBilin v ↔ 0 < lorentzPlaneQuad v := by
  rw [TauCeti.Manifold.isSpacelikeVec_iff, lorentzPlaneQuad_eq_bilin_self]

theorem isTimelikeVec_lorentzPlaneBilin_iff (v : ℝ × ℝ) :
    TauCeti.Manifold.IsTimelikeVec lorentzPlaneBilin v ↔ lorentzPlaneQuad v < 0 := by
  rw [TauCeti.Manifold.isTimelikeVec_iff, lorentzPlaneQuad_eq_bilin_self]

theorem isNullVec_lorentzPlaneBilin_iff (v : ℝ × ℝ) :
    TauCeti.Manifold.IsNullVec lorentzPlaneBilin v ↔ lorentzPlaneQuad v = 0 := by
  rw [TauCeti.Manifold.isNullVec_iff, lorentzPlaneQuad_eq_bilin_self]

theorem isNonNullVec_lorentzPlaneBilin_iff (v : ℝ × ℝ) :
    TauCeti.Manifold.IsNonNullVec lorentzPlaneBilin v ↔ lorentzPlaneQuad v ≠ 0 := by
  rw [TauCeti.Manifold.isNonNullVec_iff, lorentzPlaneQuad_eq_bilin_self]

/-- A $C^2$ curve $\gamma : \mathbb{R} \to \mathbb{L}^2$ is spacelike on `I` if $Q(\gamma') > 0$. -/
def IsSpacelikeCurveOn (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, 0 < lorentzPlaneQuad (deriv γ t)

theorem isSpacelikeCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsSpacelikeCurveOn I γ =
      (ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, 0 < lorentzPlaneQuad (deriv γ t)) := by rfl

@[simp, grind =] theorem isSpacelikeCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    IsSpacelikeCurveOn I γ ↔ ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, 0 < lorentzPlaneQuad (deriv γ t) :=
  Iff.rfl

/-- A $C^2$ curve $\gamma : \mathbb{R} \to \mathbb{L}^2$ is timelike on `I` if $Q(\gamma') < 0$. -/
def IsTimelikeCurveOn (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, lorentzPlaneQuad (deriv γ t) < 0

theorem isTimelikeCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsTimelikeCurveOn I γ =
      (ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, lorentzPlaneQuad (deriv γ t) < 0) := by rfl

@[simp, grind =] theorem isTimelikeCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    IsTimelikeCurveOn I γ ↔ ContDiffOn ℝ 2 γ I ∧ ∀ t ∈ I, lorentzPlaneQuad (deriv γ t) < 0 :=
  Iff.rfl

/-- A curve $\gamma$ is non-degenerate on `I` if it is spacelike on `I` or timelike on `I`. -/
def IsNonDegenerateCurveOn (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsSpacelikeCurveOn I γ ∨ IsTimelikeCurveOn I γ

theorem isNonDegenerateCurveOn_def (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsNonDegenerateCurveOn I γ = (IsSpacelikeCurveOn I γ ∨ IsTimelikeCurveOn I γ) := by rfl

@[simp, grind =] theorem isNonDegenerateCurveOn_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    IsNonDegenerateCurveOn I γ ↔ IsSpacelikeCurveOn I γ ∨ IsTimelikeCurveOn I γ := Iff.rfl

theorem IsNonDegenerateCurveOn.contDiffOn {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsNonDegenerateCurveOn I γ) : ContDiffOn ℝ 2 γ I :=
  (isNonDegenerateCurveOn_iff.mp hγ).elim (fun h ↦ (isSpacelikeCurveOn_iff.mp h).1)
    (fun h ↦ (isTimelikeCurveOn_iff.mp h).1)

theorem IsNonDegenerateCurveOn.lorentzPlaneQuad_deriv_ne_zero {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    lorentzPlaneQuad (deriv γ t) ≠ 0 :=
  (isNonDegenerateCurveOn_iff.mp hγ).elim (fun h ↦ ((isSpacelikeCurveOn_iff.mp h).2 t ht).ne')
    (fun h ↦ ((isTimelikeCurveOn_iff.mp h).2 t ht).ne)

/-- $C^1$ spacelike curve condition on $[a, b]$ formulated with `derivWithin`. -/
def IsSpacelikeC1On (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 1 γ (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < lorentzPlaneQuad (derivWithin γ (Icc a b) t)

theorem isSpacelikeC1On_def (a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsSpacelikeC1On a b γ = (ContDiffOn ℝ 1 γ (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < lorentzPlaneQuad (derivWithin γ (Icc a b) t)) := by rfl

@[simp, grind =] theorem isSpacelikeC1On_iff {a b : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsSpacelikeC1On a b γ ↔ ContDiffOn ℝ 1 γ (Icc a b) ∧
      ∀ t ∈ Icc a b, 0 < lorentzPlaneQuad (derivWithin γ (Icc a b) t) := Iff.rfl

theorem IsSpacelikeCurveOn.isSpacelikeC1On {I : Set ℝ} {a b : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsSpacelikeCurveOn I γ) (hI : IsOpen I) (hab : a < b) (hsub : Icc a b ⊆ I) :
    IsSpacelikeC1On a b γ := by
  rcases isSpacelikeCurveOn_iff.mp hγ with ⟨hc2, hpos⟩
  refine isSpacelikeC1On_iff.mpr ⟨(hc2.mono hsub).of_le (by norm_num), fun t ht ↦ ?_⟩
  have hdiff := (hc2.differentiableOn (by simp)).differentiableAt (hI.mem_nhds (hsub ht))
  rw [hdiff.derivWithin (uniqueDiffOn_Icc hab t ht)]; exact hpos t (hsub ht)

/-- Lorentzian speed $|\gamma'(t)|_{\mathbb{L}^2} = \sqrt{|Q(\gamma'(t))|}$ along $\gamma$. -/
def lorentzSpeed (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ := Real.sqrt |lorentzPlaneQuad (deriv γ t)|

theorem lorentzSpeed_def (γ : ℝ → ℝ × ℝ) :
    lorentzSpeed γ = fun t ↦ Real.sqrt |lorentzPlaneQuad (deriv γ t)| := by rfl

@[simp, grind =] theorem lorentzSpeed_apply (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzSpeed γ t = Real.sqrt |lorentzPlaneQuad (deriv γ t)| := by rfl

theorem lorentzSpeed_nonneg (γ : ℝ → ℝ × ℝ) (t : ℝ) : 0 ≤ lorentzSpeed γ t := by
  rw [lorentzSpeed_apply]; exact Real.sqrt_nonneg _

theorem lorentzSpeed_pos_of_ne_zero {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : lorentzPlaneQuad (deriv γ t) ≠ 0) : 0 < lorentzSpeed γ t := by
  rw [lorentzSpeed_apply]; exact Real.sqrt_pos.mpr (abs_pos.mpr ht)

theorem sq_lorentzSpeed (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzSpeed γ t ^ 2 = |lorentzPlaneQuad (deriv γ t)| := by
  rw [lorentzSpeed_apply]; exact Real.sq_sqrt (abs_nonneg _)

/-- Lorentzian unit tangent vector $T(t) = |\gamma'(t)|_{\mathbb{L}^2}^{-1} \gamma'(t)$. -/
def lorentzUnitTangent (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := (lorentzSpeed γ t)⁻¹ • deriv γ t

theorem lorentzUnitTangent_def (γ : ℝ → ℝ × ℝ) :
    lorentzUnitTangent γ = fun t ↦ (lorentzSpeed γ t)⁻¹ • deriv γ t := by rfl

@[simp, grind =] theorem lorentzUnitTangent_apply (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzUnitTangent γ t = (lorentzSpeed γ t)⁻¹ • deriv γ t := by rfl

/-- Canonical Lorentzian unit normal vector $N(t) = \Phi(T(t))$. -/
def lorentzUnitNormal (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ := coneSymmetry (lorentzUnitTangent γ t)

theorem lorentzUnitNormal_def (γ : ℝ → ℝ × ℝ) :
    lorentzUnitNormal γ = fun t ↦ coneSymmetry (lorentzUnitTangent γ t) := by rfl

@[simp, grind =] theorem lorentzUnitNormal_apply (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzUnitNormal γ t = coneSymmetry (lorentzUnitTangent γ t) := by rfl

/-- Geodesic curvature $\kappa(t) = -\langle N(t), \gamma''(t)\rangle / |Q(\gamma'(t))|$. -/
def lorentzCurvature (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  -lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) / |lorentzPlaneQuad (deriv γ t)|

theorem lorentzCurvature_def (γ : ℝ → ℝ × ℝ) :
    lorentzCurvature γ = fun t ↦
      -lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) /
        |lorentzPlaneQuad (deriv γ t)| := by rfl

@[simp, grind =] theorem lorentzCurvature_apply (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzCurvature γ t =
      -lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) /
        |lorentzPlaneQuad (deriv γ t)| := by rfl

theorem lorentzPlaneQuad_lorentzUnitTangent (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzPlaneQuad (lorentzUnitTangent γ t) =
      lorentzPlaneQuad (deriv γ t) / |lorentzPlaneQuad (deriv γ t)| := by
  rw [lorentzUnitTangent_apply, lorentzPlaneQuad_smul, inv_pow, sq_lorentzSpeed, inv_mul_eq_div]

theorem abs_lorentzPlaneQuad_lorentzUnitTangent {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : lorentzPlaneQuad (deriv γ t) ≠ 0) :
    |lorentzPlaneQuad (lorentzUnitTangent γ t)| = 1 := by
  rw [lorentzPlaneQuad_lorentzUnitTangent, abs_div, abs_abs, div_self (abs_ne_zero.mpr ht)]

theorem lorentzPlaneQuad_lorentzUnitNormal (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzPlaneQuad (lorentzUnitNormal γ t) =
      -lorentzPlaneQuad (deriv γ t) / |lorentzPlaneQuad (deriv γ t)| := by
  rw [lorentzUnitNormal_apply, lorentzPlaneQuad_coneSymmetry, lorentzPlaneQuad_lorentzUnitTangent,
    neg_div]

theorem abs_lorentzPlaneQuad_lorentzUnitNormal {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : lorentzPlaneQuad (deriv γ t) ≠ 0) :
    |lorentzPlaneQuad (lorentzUnitNormal γ t)| = 1 := by
  rw [lorentzUnitNormal_apply, abs_lorentzPlaneQuad_coneSymmetry]
  exact abs_lorentzPlaneQuad_lorentzUnitTangent ht

theorem lorentzPlaneBilin_lorentzUnitNormal_lorentzUnitTangent (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzPlaneBilin (lorentzUnitNormal γ t) (lorentzUnitTangent γ t) = 0 := by
  rw [lorentzUnitNormal_apply, lorentzPlaneBilin_coneSymmetry_self]

theorem lorentzPlaneBilin_lorentzUnitNormal_deriv (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv γ t) = 0 := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, map_smul, LinearMap.map_smul₂,
    lorentzPlaneBilin_coneSymmetry_self, smul_zero]

/-- Orthonormal frame expansion $w = \varepsilon \langle T, w\rangle T -
\varepsilon \langle N, w\rangle N$ along a non-null tangent vector on $\mathbb{L}^2$. -/
theorem eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hq : lorentzPlaneQuad (deriv γ t) ≠ 0) (w : ℝ × ℝ) :
    let ε := lorentzPlaneQuad (lorentzUnitTangent γ t)
    w = (ε * lorentzPlaneBilin (lorentzUnitTangent γ t) w) • lorentzUnitTangent γ t -
      (ε * lorentzPlaneBilin (lorentzUnitNormal γ t) w) • lorentzUnitNormal γ t := by
  intro ε
  set T := lorentzUnitTangent γ t
  have hT_sq : |ε| = 1 := abs_lorentzPlaneQuad_lorentzUnitTangent hq
  have hε_sq : ε ^ 2 = 1 := by rw [← sq_abs, hT_sq]; norm_num
  have hdef : T.1 ^ 2 - T.2 ^ 2 = ε := (lorentzPlaneQuad_apply T).symm
  rw [lorentzUnitNormal_apply]
  change w = (ε * lorentzPlaneBilin T w) • T -
    (ε * lorentzPlaneBilin (coneSymmetry T) w) • coneSymmetry T
  ext <;> simp only [coneSymmetry_apply, lorentzPlaneBilin_apply,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    [linear_combination -w.1 * ε * hdef - w.1 * hε_sq;
     linear_combination -w.2 * ε * hdef - w.2 * hε_sq]

/-- Determinant formula for Lorentzian geodesic curvature. -/
theorem lorentzCurvature_eq_det (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lorentzCurvature γ t =
      ((deriv γ t).1 * (deriv (deriv γ) t).2 - (deriv γ t).2 * (deriv (deriv γ) t).1) /
        |lorentzPlaneQuad (deriv γ t)| ^ ((3 : ℝ) / 2) := by
  set q := |lorentzPlaneQuad (deriv γ t)|
  by_cases hq : q = 0
  · have h32 : (3 : ℝ) / 2 ≠ 0 := by norm_num
    rw [lorentzCurvature_apply]; change _ / q = _ / q ^ ((3 : ℝ) / 2)
    rw [hq, Real.zero_rpow h32, div_zero, div_zero]
  · have hq_pos : 0 < q := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hq)
    have hrpow : Real.sqrt q * q = q ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']; norm_num
    rw [lorentzCurvature_apply, lorentzUnitNormal_apply, lorentzUnitTangent_apply,
      lorentzSpeed_apply]
    change -lorentzPlaneBilin (coneSymmetry ((Real.sqrt q)⁻¹ • deriv γ t)) (deriv (deriv γ) t) / q =
      ((deriv γ t).1 * (deriv (deriv γ) t).2 - (deriv γ t).2 * (deriv (deriv γ) t).1) /
        q ^ ((3 : ℝ) / 2)
    rw [← hrpow]
    have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    simp only [coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      lorentzPlaneBilin_apply]
    field_simp [hq, hsqrt_ne]; ring

theorem differentiableAt_of_contDiffOn_two {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {f : ℝ → α} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) (hs : s ∈ I) : DifferentiableAt ℝ f s :=
  (hf.differentiableOn (by simp)).differentiableAt (hI.mem_nhds hs)

theorem differentiableAt_deriv_of_contDiffOn_two {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {f : ℝ → α} {I : Set ℝ} {s : ℝ}
    (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) (hs : s ∈ I) : DifferentiableAt ℝ (deriv f) s :=
  ((hf.deriv_of_isOpen hI (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
    (by simp)).differentiableAt (hI.mem_nhds hs)

/-- General-speed Frenet derivative $T'(t) = (\varepsilon |\gamma'(t)| \kappa(t)) N(t)$ along a
$C^2$ non-degenerate curve on an open set `I`. -/
theorem hasDerivAt_lorentzUnitTangent {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (lorentzUnitTangent γ)
      ((lorentzPlaneQuad (lorentzUnitTangent γ t) * lorentzSpeed γ t * lorentzCurvature γ t) •
        lorentzUnitNormal γ t) t := by
  have hc2 := hγ.contDiffOn
  have hdγ' := (differentiableAt_deriv_of_contDiffOn_two hI hc2 ht).hasDerivAt
  have hq_ne := hγ.lorentzPlaneQuad_deriv_ne_zero ht
  have hv_pos := lorentzSpeed_pos_of_ne_zero hq_ne
  set ε := lorentzPlaneQuad (lorentzUnitTangent γ t)
  have hq_ev : (fun r ↦ |lorentzPlaneQuad (deriv γ r)|) =ᶠ[𝓝 t]
      fun r ↦ ε * lorentzPlaneQuad (deriv γ r) := by
    rcases isNonDegenerateCurveOn_iff.mp hγ with hsp | htl
    · have hpos := (isSpacelikeCurveOn_iff.mp hsp).2
      have hε1 : ε = 1 := by
        dsimp [ε]; rw [lorentzPlaneQuad_lorentzUnitTangent, abs_of_pos (hpos t ht),
          div_self (hpos t ht).ne']
      filter_upwards [hI.mem_nhds ht] with r hr
      rw [hε1, one_mul, abs_of_pos (hpos r hr)]
    · have hneg := (isTimelikeCurveOn_iff.mp htl).2
      have hε1 : ε = -1 := by
        dsimp [ε]; rw [lorentzPlaneQuad_lorentzUnitTangent, abs_of_neg (hneg t ht),
          div_neg, div_self (hneg t ht).ne]
      filter_upwards [hI.mem_nhds ht] with r hr
      rw [hε1, neg_one_mul, abs_of_neg (hneg r hr)]
  have hd_abs : HasDerivAt (fun r ↦ |lorentzPlaneQuad (deriv γ r)|)
      (ε * (2 * lorentzPlaneBilin (deriv γ t) (deriv (deriv γ) t))) t :=
    hq_ev.hasDerivAt_iff.mpr ((hasDerivAt_lorentzPlaneQuad hdγ').const_mul ε)
  have hd_speed : HasDerivAt (lorentzSpeed γ)
      (ε * lorentzPlaneBilin (lorentzUnitTangent γ t) (deriv (deriv γ) t)) t := by
    rw [lorentzSpeed_def]
    refine (hd_abs.sqrt (abs_ne_zero.mpr hq_ne)).congr_deriv ?_
    rw [lorentzUnitTangent_apply, LinearMap.map_smul₂, smul_eq_mul, ← lorentzSpeed_apply]
    field_simp [hv_pos.ne']
  have hd_inv : HasDerivAt (fun r ↦ (lorentzSpeed γ r)⁻¹)
      (-(ε * lorentzPlaneBilin (lorentzUnitTangent γ t) (deriv (deriv γ) t)) /
        lorentzSpeed γ t ^ 2) t := hd_speed.inv hv_pos.ne'
  rw [lorentzUnitTangent_def]
  refine (hd_inv.smul hdγ').congr_deriv ?_
  have hexp := eq_smul_lorentzUnitTangent_sub_lorentzUnitNormal hq_ne (deriv (deriv γ) t)
  dsimp only at hexp
  have hcurv : -lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) =
      lorentzSpeed γ t ^ 2 * lorentzCurvature γ t := by
    rw [lorentzCurvature_apply, sq_lorentzSpeed]
    field_simp [abs_ne_zero.mpr hq_ne]
  have hderiv_T : deriv γ t = lorentzSpeed γ t • lorentzUnitTangent γ t := by
    rw [lorentzUnitTangent_apply, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  change (lorentzSpeed γ t)⁻¹ • deriv (deriv γ) t +
      (-(ε * lorentzPlaneBilin (lorentzUnitTangent γ t) (deriv (deriv γ) t)) /
        lorentzSpeed γ t ^ 2) • deriv γ t = _
  conv_lhs =>
    enter [1, 2]; rw [hexp]
  conv_lhs =>
    enter [2, 2]; rw [hderiv_T]
  change (lorentzSpeed γ t)⁻¹ •
      ((ε * lorentzPlaneBilin (lorentzUnitTangent γ t) (deriv (deriv γ) t)) •
        lorentzUnitTangent γ t -
      (ε * lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t)) •
        lorentzUnitNormal γ t) +
    (-(ε * lorentzPlaneBilin (lorentzUnitTangent γ t) (deriv (deriv γ) t)) /
      lorentzSpeed γ t ^ 2) • (lorentzSpeed γ t • lorentzUnitTangent γ t) =
    (ε * lorentzSpeed γ t * lorentzCurvature γ t) • lorentzUnitNormal γ t
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;>
    field_simp [hv_pos.ne'] <;>
    [linear_combination ε * (lorentzUnitNormal γ t).1 * hcurv;
     linear_combination ε * (lorentzUnitNormal γ t).2 * hcurv]

/-- General-speed Weingarten derivative $N'(t) = (\varepsilon |\gamma'(t)| \kappa(t)) T(t)$ along a
$C^2$ non-degenerate curve on an open set `I`. -/
theorem hasDerivAt_lorentzUnitNormal {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : IsNonDegenerateCurveOn I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (lorentzUnitNormal γ)
      ((lorentzPlaneQuad (lorentzUnitTangent γ t) * lorentzSpeed γ t * lorentzCurvature γ t) •
        lorentzUnitTangent γ t) t := by
  rw [lorentzUnitNormal_def]
  exact (coneSymmetry.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_lorentzUnitTangent hI hγ ht)).congr_deriv (by
    ext <;> simp [lorentzUnitNormal_apply])

/-- Along a unit-speed curve ($Q(\gamma'(s)) = \varepsilon$, $\varepsilon^2 = 1$),
$\kappa(s) = -\langle N(s), \gamma''(s)\rangle$. -/
theorem lorentzCurvature_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {ε : ℝ}
    (hε : ε ^ 2 = 1) (hspeed : ∀ s ∈ I, lorentzPlaneQuad (deriv γ s) = ε) {s : ℝ} (hs : s ∈ I) :
    lorentzCurvature γ s = -lorentzPlaneBilin (lorentzUnitNormal γ s) (deriv (deriv γ) s) := by
  have habs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> norm_num
  rw [lorentzCurvature_apply, hspeed s hs, habs, div_one]

/-- Weingarten curvature formula $\kappa(s) = \langle N'(s), \gamma'(s)\rangle$ along a $C^2$
unit-speed curve on an open set `I`. -/
theorem lorentzCurvature_eq_deriv_unitNormal_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {ε : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hε : ε ^ 2 = 1)
    (hspeed : ∀ s ∈ I, lorentzPlaneQuad (deriv γ s) = ε) {s : ℝ} (hs : s ∈ I) :
    lorentzCurvature γ s = lorentzPlaneBilin (deriv (lorentzUnitNormal γ) s) (deriv γ s) := by
  have habs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> norm_num
  have hN_ev : lorentzUnitNormal γ =ᶠ[𝓝 s] fun r ↦ coneSymmetry (deriv γ r) := by
    filter_upwards [hI.mem_nhds hs] with r hr
    rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply, hspeed r hr, habs,
      Real.sqrt_one, inv_one, one_smul]
  have hdγ' := (differentiableAt_deriv_of_contDiffOn_two hI hγ hs).hasDerivAt
  have hdN_fun := coneSymmetry.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hdγ'
  have hdN := (hN_ev.hasDerivAt_iff.mpr hdN_fun).differentiableAt.hasDerivAt
  have hzero : HasDerivAt (fun r ↦ lorentzPlaneBilin (lorentzUnitNormal γ r) (deriv γ r)) 0 s := by
    simpa only [lorentzPlaneBilin_lorentzUnitNormal_deriv] using hasDerivAt_const s (0 : ℝ)
  have hsum := (hasDerivAt_lorentzPlaneBilin hdN hdγ').unique hzero
  rw [lorentzCurvature_of_unitSpeed hε hspeed hs]; linarith

/-- Frenet--Serret acceleration formula $\gamma''(s) = (\varepsilon \kappa(s)) N(s)$ along a $C^2$
unit-speed curve on an open set `I`. -/
theorem deriv_deriv_of_unitSpeed {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {ε : ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hε : ε ^ 2 = 1)
    (hspeed : ∀ s ∈ I, lorentzPlaneQuad (deriv γ s) = ε) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv γ) s = (ε * lorentzCurvature γ s) • lorentzUnitNormal γ s := by
  have habs : |ε| = 1 := by rcases sq_eq_one_iff.mp hε with rfl | rfl <;> norm_num
  have hdγ' := (differentiableAt_deriv_of_contDiffOn_two hI hγ hs).hasDerivAt
  have hq_ev : (fun r ↦ lorentzPlaneQuad (deriv γ r)) =ᶠ[𝓝 s] fun _ ↦ ε := by
    filter_upwards [hI.mem_nhds hs] with r hr using hspeed r hr
  have horth : lorentzPlaneBilin (deriv γ s) (deriv (deriv γ) s) = 0 := by
    have h := (hasDerivAt_lorentzPlaneQuad hdγ').unique
      (hq_ev.hasDerivAt_iff.mpr (hasDerivAt_const s ε))
    linarith
  have hN : lorentzUnitNormal γ s = coneSymmetry (deriv γ s) := by
    rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply, hspeed s hs, habs,
      Real.sqrt_one, inv_one, one_smul]
  rw [lorentzCurvature_of_unitSpeed hε hspeed hs, hN]
  have hsp := hspeed s hs
  rw [lorentzPlaneQuad_apply] at hsp; rw [lorentzPlaneBilin_apply] at horth
  ext <;> simp only [coneSymmetry_apply, lorentzPlaneBilin_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;>
    [linear_combination
      ε * (deriv γ s).1 * horth - ε * (deriv (deriv γ) s).1 * hsp - (deriv (deriv γ) s).1 * hε;
     linear_combination
      ε * (deriv γ s).2 * horth - ε * (deriv (deriv γ) s).2 * hsp - (deriv (deriv γ) s).2 * hε]

private theorem hasDerivAt_graph {I : Set ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hI : IsOpen I) (hy : ContDiffOn ℝ 2 y I) (hx : x ∈ I) :
    HasDerivAt (fun u ↦ (u, y u)) (1, deriv y x) x :=
  (hasDerivAt_id x).prodMk ((differentiableAt_of_contDiffOn_two hI hy hx).hasDerivAt)

/-- Spacelike graph criterion for $x \mapsto (x, y(x))$ when $y'(x)^2 < 1$ on open `I`. -/
theorem isSpacelikeCurveOn_graph {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, deriv y x ^ 2 < 1) :
    IsSpacelikeCurveOn I (fun x ↦ (x, y x)) := by
  refine isSpacelikeCurveOn_iff.mpr ⟨contDiffOn_id.prodMk hy, fun x hx ↦ ?_⟩
  rw [(hasDerivAt_graph hI hy hx).deriv, lorentzPlaneQuad_apply]; linarith [hslope x hx]

/-- Unit normal formula $N(x) = (1 - y'(x)^2)^{-1/2} (y'(x), 1)$ along a spacelike graph. -/
theorem lorentzUnitNormal_graph {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, deriv y x ^ 2 < 1) {x : ℝ} (hx : x ∈ I) :
    lorentzUnitNormal (fun u ↦ (u, y u)) x =
      (Real.sqrt (1 - deriv y x ^ 2))⁻¹ • (deriv y x, 1) := by
  have hpos : 0 < 1 - deriv y x ^ 2 := sub_pos.mpr (hslope x hx)
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply,
    (hasDerivAt_graph hI hy hx).deriv, lorentzPlaneQuad_apply]
  have h1 : (1 : ℝ) ^ 2 - deriv y x ^ 2 = 1 - deriv y x ^ 2 := by ring
  rw [h1, abs_of_pos hpos]; ext <;> simp

/-- Curvature formula $\kappa(x) = y''(x) / (1 - y'(x)^2)^{3/2}$ along a spacelike graph. -/
theorem lorentzCurvature_graph {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, deriv y x ^ 2 < 1) {x : ℝ} (hx : x ∈ I) :
    lorentzCurvature (fun u ↦ (u, y u)) x =
      deriv (deriv y) x / (1 - deriv y x ^ 2) ^ ((3 : ℝ) / 2) := by
  have hpos : 0 < 1 - deriv y x ^ 2 := sub_pos.mpr (hslope x hx)
  have hd_ev : deriv (fun u ↦ (u, y u)) =ᶠ[𝓝 x] fun u ↦ (1, deriv y u) := by
    filter_upwards [hI.mem_nhds hx] with u hu using (hasDerivAt_graph hI hy hu).deriv
  have hdy' := (differentiableAt_deriv_of_contDiffOn_two hI hy hx).hasDerivAt
  have hdd : deriv (deriv (fun u ↦ (u, y u))) x = (0, deriv (deriv y) x) :=
    (hd_ev.hasDerivAt_iff.mpr ((hasDerivAt_const x (1 : ℝ)).prodMk hdy')).deriv
  rw [lorentzCurvature_eq_det, (hasDerivAt_graph hI hy hx).deriv, hdd, lorentzPlaneQuad_apply]
  have h1 : (1 : ℝ) ^ 2 - deriv y x ^ 2 = 1 - deriv y x ^ 2 := by ring
  rw [h1, abs_of_pos hpos]; ring

/-- Divergence-form curvature identity along a spacelike graph $x \mapsto (x, y(x))$. -/
theorem lorentzCurvature_graph_eq_deriv {I : Set ℝ} {y : ℝ → ℝ} (hI : IsOpen I)
    (hy : ContDiffOn ℝ 2 y I) (hslope : ∀ x ∈ I, deriv y x ^ 2 < 1) {x : ℝ} (hx : x ∈ I) :
    lorentzCurvature (fun u ↦ (u, y u)) x =
      deriv (fun u ↦ deriv y u / Real.sqrt (1 - deriv y u ^ 2)) x := by
  rw [lorentzCurvature_graph hI hy hslope hx]
  have hpos : 0 < 1 - deriv y x ^ 2 := sub_pos.mpr (hslope x hx)
  have hsqrt_pos : 0 < Real.sqrt (1 - deriv y x ^ 2) := Real.sqrt_pos.mpr hpos
  have hdy' := (differentiableAt_deriv_of_contDiffOn_two hI hy hx).hasDerivAt
  have hsub : HasDerivAt (fun u ↦ 1 - deriv y u ^ 2) (-(2 * deriv y x * deriv (deriv y) x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hdy'.pow 2)).congr_deriv (by simp)
  have hquot : HasDerivAt (fun u ↦ deriv y u / Real.sqrt (1 - deriv y u ^ 2))
      ((deriv (deriv y) x * Real.sqrt (1 - deriv y x ^ 2) -
        deriv y x * (-(2 * deriv y x * deriv (deriv y) x) / (2 * Real.sqrt (1 - deriv y x ^ 2)))) /
          Real.sqrt (1 - deriv y x ^ 2) ^ 2) x :=
    hdy'.div (hsub.sqrt hpos.ne') hsqrt_pos.ne'
  rw [hquot.deriv]
  have hrpow : (1 - deriv y x ^ 2) ^ ((3 : ℝ) / 2) =
      (1 - deriv y x ^ 2) * Real.sqrt (1 - deriv y x ^ 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
  rw [hrpow]; field_simp [hpos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring

end CausalCurvesAndFrame

/-! ### 2. $\alpha$-Stationary Curves and Invariance Properties -/

section AlphaStationary

/-- Pointwise $\alpha$-stationary curvature equation
$\kappa(t) = -\alpha \langle N(t), \gamma(t)\rangle / |Q(\gamma(t))|$. -/
def IsAlphaStationaryEqAt (α : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : Prop :=
  lorentzCurvature γ t =
    -α * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) / |lorentzPlaneQuad (γ t)|

theorem isAlphaStationaryEqAt_def (α : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    IsAlphaStationaryEqAt α γ t = (lorentzCurvature γ t =
      -α * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) / |lorentzPlaneQuad (γ t)|) := by rfl

@[simp, grind =] theorem isAlphaStationaryEqAt_iff {α : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ} :
    IsAlphaStationaryEqAt α γ t ↔ lorentzCurvature γ t =
      -α * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) / |lorentzPlaneQuad (γ t)| := Iff.rfl

/-- A non-degenerate curve avoiding $\mathcal{C}$ on `I` and satisfying `IsAlphaStationaryEqAt`. -/
def IsAlphaStationaryOn (α : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  IsNonDegenerateCurveOn I γ ∧ (∀ t ∈ I, γ t ∉ lightlikeCone) ∧ ∀ t ∈ I, IsAlphaStationaryEqAt α γ t

theorem isAlphaStationaryOn_def (α : ℝ) (I : Set ℝ) (γ : ℝ → ℝ × ℝ) :
    IsAlphaStationaryOn α I γ = (IsNonDegenerateCurveOn I γ ∧
      (∀ t ∈ I, γ t ∉ lightlikeCone) ∧ ∀ t ∈ I, IsAlphaStationaryEqAt α γ t) := by rfl

@[simp, grind =] theorem isAlphaStationaryOn_iff {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    IsAlphaStationaryOn α I γ ↔ IsNonDegenerateCurveOn I γ ∧
      (∀ t ∈ I, γ t ∉ lightlikeCone) ∧ ∀ t ∈ I, IsAlphaStationaryEqAt α γ t := Iff.rfl

theorem eq_or_eq_neg_lorentzUnitNormal {γ : ℝ → ℝ × ℝ} {t : ℝ} {N : ℝ × ℝ}
    (hq : lorentzPlaneQuad (deriv γ t) ≠ 0) (horth : lorentzPlaneBilin N (deriv γ t) = 0)
    (hN : |lorentzPlaneQuad N| = 1) :
    N = lorentzUnitNormal γ t ∨ N = -lorentzUnitNormal γ t := by
  have hs_ne : lorentzSpeed γ t ≠ 0 := (lorentzSpeed_pos_of_ne_zero hq).ne'
  let c := (N.2 * (deriv γ t).1 - N.1 * (deriv γ t).2) * lorentzSpeed γ t /
    lorentzPlaneQuad (deriv γ t)
  have hN_eq : N = c • lorentzUnitNormal γ t := by
    rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply]; rw [lorentzPlaneBilin_apply] at horth
    have hq_val : (deriv γ t).1 ^ 2 - (deriv γ t).2 ^ 2 ≠ 0 := by
      simpa [lorentzPlaneQuad_apply] using hq
    ext <;> simp only [c, lorentzPlaneQuad_apply, coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hq_val, hs_ne] <;>
      [linear_combination (deriv γ t).1 * horth; linear_combination (deriv γ t).2 * horth]
  have hc_sq : c ^ 2 = 1 := by
    have h1 : |lorentzPlaneQuad (c • lorentzUnitNormal γ t)| = 1 := hN_eq ▸ hN
    rwa [lorentzPlaneQuad_smul, abs_mul, abs_of_nonneg (sq_nonneg c),
      abs_lorentzPlaneQuad_lorentzUnitNormal hq, mul_one] at h1
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hc1
  · exact Or.inl (by rw [hN_eq, hc1, one_smul])
  · exact Or.inr (by rw [hN_eq, hc1, neg_one_smul])

/-- Unit-normal sign independence of `IsAlphaStationaryEqAt α γ t`. -/
theorem isAlphaStationaryEqAt_iff_unitNormal {α : ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ} {N : ℝ × ℝ}
    (hq : lorentzPlaneQuad (deriv γ t) ≠ 0) (horth : lorentzPlaneBilin N (deriv γ t) = 0)
    (hN : |lorentzPlaneQuad N| = 1) :
    IsAlphaStationaryEqAt α γ t ↔
      -lorentzPlaneBilin N (deriv (deriv γ) t) / |lorentzPlaneQuad (deriv γ t)| =
        -α * lorentzPlaneBilin N (γ t) / |lorentzPlaneQuad (γ t)| := by
  rcases eq_or_eq_neg_lorentzUnitNormal hq horth hN with rfl | rfl
  · rw [isAlphaStationaryEqAt_iff, lorentzCurvature_apply]
  · rw [isAlphaStationaryEqAt_iff, lorentzCurvature_apply, LinearMap.map_neg₂, LinearMap.map_neg₂]
    constructor <;> intro h <;> [linear_combination -h; linear_combination -h]

private theorem isNonDegenerateCurveOn_of_pos_scale {I J : Set ℝ} {γ γ' : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hnd : IsNonDegenerateCurveOn I γ) (hc2 : ContDiffOn ℝ 2 γ' J) (hmaps : MapsTo φ J I)
    (hscale : ∀ u ∈ J, ∃ μ > 0, lorentzPlaneQuad (deriv γ' u) =
      μ * lorentzPlaneQuad (deriv γ (φ u))) : IsNonDegenerateCurveOn J γ' := by
  rcases isNonDegenerateCurveOn_iff.mp hnd with hsp | htl
  · rcases isSpacelikeCurveOn_iff.mp hsp with ⟨_, hpos⟩
    refine isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_iff.mpr ⟨hc2, fun u hu ↦ ?_⟩))
    rcases hscale u hu with ⟨μ, hμ, hq⟩; rw [hq]; exact mul_pos hμ (hpos (φ u) (hmaps hu))
  · rcases isTimelikeCurveOn_iff.mp htl with ⟨_, hneg⟩
    refine isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_iff.mpr ⟨hc2, fun u hu ↦ ?_⟩))
    rcases hscale u hu with ⟨μ, hμ, hq⟩; rw [hq]
    exact mul_neg_of_pos_of_neg hμ (hneg (φ u) (hmaps hu))

/-- Invariance of `IsAlphaStationaryOn` under $C^2$ reparametrizations with nonzero derivative. -/
theorem IsAlphaStationaryOn.comp {α : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hγ : IsAlphaStationaryOn α I γ) (hI : IsOpen I) (hJ : IsOpen J)
    (hφ : ContDiffOn ℝ 2 φ J) (hmaps : MapsTo φ J I) (hdφ : ∀ u ∈ J, deriv φ u ≠ 0) :
    IsAlphaStationaryOn α J (γ ∘ φ) := by
  rcases isAlphaStationaryOn_iff.mp hγ with ⟨hnd, hcone, hstat⟩
  have hγ_c2 := hnd.contDiffOn
  have hd_comp : ∀ u ∈ J, deriv (γ ∘ φ) u = deriv φ u • deriv γ (φ u) := fun u hu ↦
    ((differentiableAt_of_contDiffOn_two hI hγ_c2 (hmaps hu)).hasDerivAt.scomp u
      (differentiableAt_of_contDiffOn_two hJ hφ hu).hasDerivAt).deriv
  have hnd_comp := isNonDegenerateCurveOn_of_pos_scale hnd (hγ_c2.comp hφ hmaps) hmaps fun u hu ↦
    ⟨deriv φ u ^ 2, sq_pos_of_ne_zero (hdφ u hu), by rw [hd_comp u hu, lorentzPlaneQuad_smul]⟩
  refine isAlphaStationaryOn_iff.mpr ⟨hnd_comp, fun u hu ↦ hcone (φ u) (hmaps hu), fun u hu ↦ ?_⟩
  have htu : φ u ∈ I := hmaps hu
  have hd : deriv φ u ≠ 0 := hdφ u hu
  have hd_ev : deriv (γ ∘ φ) =ᶠ[𝓝 u] fun w ↦ deriv φ w • deriv γ (φ w) := by
    filter_upwards [hJ.mem_nhds hu] with w hw using hd_comp w hw
  have hdd_comp : deriv (deriv (γ ∘ φ)) u =
      deriv (deriv φ) u • deriv γ (φ u) + (deriv φ u ^ 2) • deriv (deriv γ) (φ u) := by
    rw [(hd_ev.hasDerivAt_iff.mpr
      (((differentiableAt_deriv_of_contDiffOn_two hJ hφ hu).hasDerivAt).smul
        (((differentiableAt_deriv_of_contDiffOn_two hI hγ_c2 htu).hasDerivAt).scomp u
          ((differentiableAt_of_contDiffOn_two hJ hφ hu).hasDerivAt)))).deriv]
    ext <;> simp <;> ring
  set N₀ := lorentzUnitNormal γ (φ u)
  have horth_N₀ : lorentzPlaneBilin N₀ (deriv (γ ∘ φ) u) = 0 := by
    rw [hd_comp u hu, map_smul, lorentzPlaneBilin_lorentzUnitNormal_deriv, smul_zero]
  rw [isAlphaStationaryEqAt_iff_unitNormal (hnd_comp.lorentzPlaneQuad_deriv_ne_zero hu) horth_N₀
      (abs_lorentzPlaneQuad_lorentzUnitNormal (hnd.lorentzPlaneQuad_deriv_ne_zero htu)),
    hdd_comp, hd_comp u hu, lorentzPlaneQuad_smul, abs_mul, abs_of_pos (sq_pos_of_ne_zero hd),
    map_add, map_smul, map_smul, lorentzPlaneBilin_lorentzUnitNormal_deriv, smul_zero, zero_add,
    smul_eq_mul]
  have hd2_ne : deriv φ u ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hcancel : -(deriv φ u ^ 2 * lorentzPlaneBilin N₀ (deriv (deriv γ) (φ u))) /
      (deriv φ u ^ 2 * |lorentzPlaneQuad (deriv γ (φ u))|) = lorentzCurvature γ (φ u) := by
    dsimp only [N₀]; rw [lorentzCurvature_apply]; field_simp [hd2_ne]
  rw [hcancel]; exact isAlphaStationaryEqAt_iff.mp (hstat (φ u) htu)

private theorem map_lorentzSimilarity {α μ : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hγ : IsAlphaStationaryOn α I γ) (hI : IsOpen I)
    (hμ : 0 < μ) (hM : ∀ u v : ℝ × ℝ, lorentzPlaneBilin (M u) (M v) = μ * lorentzPlaneBilin u v) :
    IsAlphaStationaryOn α I (M ∘ γ) := by
  rcases isAlphaStationaryOn_iff.mp hγ with ⟨hnd, hcone, hstat⟩
  let Mc : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := M.toContinuousLinearMap
  have hγ_c2 := hnd.contDiffOn
  have hd_M : ∀ t ∈ I, deriv (M ∘ γ) t = M (deriv γ t) := fun t ht ↦
    (Mc.hasFDerivAt.comp_hasDerivAt t
      (differentiableAt_of_contDiffOn_two hI hγ_c2 ht).hasDerivAt).deriv
  have hq_M : ∀ v : ℝ × ℝ, lorentzPlaneQuad (M v) = μ * lorentzPlaneQuad v := fun v ↦ by
    rw [lorentzPlaneQuad_eq_bilin_self, lorentzPlaneQuad_eq_bilin_self, hM]
  have hMγ_c2 : ContDiffOn ℝ 2 (M ∘ γ) I := Mc.contDiff.comp_contDiffOn hγ_c2
  have hnd_M := isNonDegenerateCurveOn_of_pos_scale hnd hMγ_c2
    (mapsTo_id I) fun t ht ↦ ⟨μ, hμ, by rw [hd_M t ht, hq_M]; rfl⟩
  refine isAlphaStationaryOn_iff.mpr ⟨hnd_M, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Function.comp_apply, mem_lightlikeCone_iff, hq_M]
    exact mul_ne_zero hμ.ne' (mt mem_lightlikeCone_iff.mpr (hcone t ht))
  · have hd_ev : deriv (M ∘ γ) =ᶠ[𝓝 t] fun s ↦ M (deriv γ s) := by
      filter_upwards [hI.mem_nhds ht] with s hs using hd_M s hs
    have hdd_M : deriv (deriv (M ∘ γ)) t = M (deriv (deriv γ) t) :=
      (hd_ev.hasDerivAt_iff.mpr (Mc.hasFDerivAt.comp_hasDerivAt t
        (differentiableAt_deriv_of_contDiffOn_two hI hγ_c2 ht).hasDerivAt)).deriv
    have hq_ne := hnd.lorentzPlaneQuad_deriv_ne_zero ht
    have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    let NM := (Real.sqrt μ)⁻¹ • M (lorentzUnitNormal γ t)
    have horth_NM : lorentzPlaneBilin NM (deriv (M ∘ γ) t) = 0 := by
      rw [hd_M t ht, LinearMap.map_smul₂, smul_eq_mul, hM,
        lorentzPlaneBilin_lorentzUnitNormal_deriv, mul_zero, mul_zero]
    have hnorm_NM : |lorentzPlaneQuad NM| = 1 := by
      rw [lorentzPlaneQuad_smul, hq_M, abs_mul, abs_mul, inv_pow, Real.sq_sqrt hμ.le,
        abs_of_pos (inv_pos.mpr hμ), abs_of_pos hμ, abs_lorentzPlaneQuad_lorentzUnitNormal hq_ne,
        mul_one, inv_mul_cancel₀ hμ.ne']
    rw [isAlphaStationaryEqAt_iff_unitNormal (hnd_M.lorentzPlaneQuad_deriv_ne_zero ht)
        horth_NM hnorm_NM, hd_M t ht, hdd_M, Function.comp_apply, LinearMap.map_smul₂,
      LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, hM, hM, hq_M, hq_M, abs_mul, abs_mul,
      abs_of_pos hμ]
    have hst := isAlphaStationaryEqAt_iff.mp (hstat t ht)
    rw [lorentzCurvature_apply] at hst
    have h1 : -((Real.sqrt μ)⁻¹ * (μ * lorentzPlaneBilin (lorentzUnitNormal γ t)
          (deriv (deriv γ) t))) / (μ * |lorentzPlaneQuad (deriv γ t)|) =
        (Real.sqrt μ)⁻¹ * (-lorentzPlaneBilin (lorentzUnitNormal γ t) (deriv (deriv γ) t) /
          |lorentzPlaneQuad (deriv γ t)|) := by field_simp [hμ.ne', hsμ]
    have h2 : -α * ((Real.sqrt μ)⁻¹ * (μ * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t))) /
          (μ * |lorentzPlaneQuad (γ t)|) =
        (Real.sqrt μ)⁻¹ * (-α * lorentzPlaneBilin (lorentzUnitNormal γ t) (γ t) /
          |lorentzPlaneQuad (γ t)|) := by field_simp [hμ.ne', hsμ]
    rw [h1, h2, hst]

/-- Invariance of `IsAlphaStationaryOn` under every linear Lorentzian isometry $L \in O(1, 1)$. -/
theorem IsAlphaStationaryOn.map_isIsometry {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} (hγ : IsAlphaStationaryOn α I γ) (hI : IsOpen I)
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L) :
    IsAlphaStationaryOn α I (L ∘ γ) :=
  map_lorentzSimilarity hγ hI zero_lt_one fun u v ↦ by simpa using hL.apply u v

/-- Invariance of `IsAlphaStationaryOn` under nonzero dilations $t \mapsto c \cdot \gamma(t)$. -/
theorem IsAlphaStationaryOn.const_smul {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ} {c : ℝ}
    (hγ : IsAlphaStationaryOn α I γ) (hI : IsOpen I) (hc : c ≠ 0) :
    IsAlphaStationaryOn α I (fun t ↦ c • γ t) := by
  have heq : (⇑(c • LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ γ) = fun t ↦ c • γ t :=
    funext fun t ↦ by simp
  rw [← heq]
  exact map_lorentzSimilarity (M := c • LinearMap.id) hγ hI (sq_pos_of_ne_zero hc) fun u v ↦ by
    simp; ring

end AlphaStationary

/-! ### 3. The Lorentzian $\alpha$-Energy Functional -/

section EnergyFunctional

/-- Integrand $|Q(p)|^{\alpha/2} \sqrt{Q(v)}$ of the Lorentzian $\alpha$-energy functional. -/
def lorentzAlphaEnergyDensity (α : ℝ) (p v : ℝ × ℝ) : ℝ :=
  |lorentzPlaneQuad p| ^ (α / 2) * Real.sqrt (lorentzPlaneQuad v)

theorem lorentzAlphaEnergyDensity_def (α : ℝ) (p v : ℝ × ℝ) :
    lorentzAlphaEnergyDensity α p v =
      |lorentzPlaneQuad p| ^ (α / 2) * Real.sqrt (lorentzPlaneQuad v) := by rfl

@[grind =] theorem lorentzAlphaEnergyDensity_apply (α : ℝ) (p v : ℝ × ℝ) :
    lorentzAlphaEnergyDensity α p v =
      |lorentzPlaneQuad p| ^ (α / 2) * Real.sqrt (lorentzPlaneQuad v) := by rfl

@[simp] theorem lorentzAlphaEnergyDensity_zero_alpha (p v : ℝ × ℝ) :
    lorentzAlphaEnergyDensity 0 p v = Real.sqrt (lorentzPlaneQuad v) := by
  rw [lorentzAlphaEnergyDensity_def, zero_div, Real.rpow_zero, one_mul]

@[simp] theorem lorentzAlphaEnergyDensity_zero_right (α : ℝ) (p : ℝ × ℝ) :
    lorentzAlphaEnergyDensity α p 0 = 0 := by simp [lorentzAlphaEnergyDensity_def]

theorem lorentzAlphaEnergyDensity_nonneg (α : ℝ) (p v : ℝ × ℝ) :
    0 ≤ lorentzAlphaEnergyDensity α p v := by
  rw [lorentzAlphaEnergyDensity_def]
  exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.sqrt_nonneg _)

/-- Real-valued interval $\alpha$-energy functional on $[a, b]$. -/
def lorentzAlphaEnergy (α a b : ℝ) (γ : ℝ → ℝ × ℝ) : ℝ :=
  ∫ t in a..b, lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)

theorem lorentzAlphaEnergy_def (α a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergy α a b γ =
      ∫ t in a..b, lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t) := by rfl

@[grind =] theorem lorentzAlphaEnergy_apply (α a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergy α a b γ =
      ∫ t in a..b, lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t) := by rfl

@[simp] theorem lorentzAlphaEnergy_same (α a : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergy α a a γ = 0 := by simp [lorentzAlphaEnergy_def]

/-- Extended nonnegative real (`ENNReal`) $\alpha$-energy functional on $[a, b]$. -/
def lorentzAlphaEnergyENNReal (α a b : ℝ) (γ : ℝ → ℝ × ℝ) : ENNReal :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t))

theorem lorentzAlphaEnergyENNReal_def (α a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergyENNReal α a b γ = ∫⁻ t in Icc a b,
      ENNReal.ofReal (lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)) := by rfl

@[grind =] theorem lorentzAlphaEnergyENNReal_apply (α a b : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergyENNReal α a b γ = ∫⁻ t in Icc a b,
      ENNReal.ofReal (lorentzAlphaEnergyDensity α (γ t) (derivWithin γ (Icc a b) t)) := by rfl

@[simp] theorem lorentzAlphaEnergyENNReal_same (α a : ℝ) (γ : ℝ → ℝ × ℝ) :
    lorentzAlphaEnergyENNReal α a a γ = 0 := by rw [lorentzAlphaEnergyENNReal_def, Icc_self]; simp

end EnergyFunctional

end Papers.arxiv_2508_17314
end
