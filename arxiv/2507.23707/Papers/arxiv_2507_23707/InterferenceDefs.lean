module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Basic

/-!
# Interference Mappings, Monotone Norms, and Asymptotic Mappings

Core definitions and foundational properties for Section II.A (`def.sif`, `def.am`) of Cavalcante,
Piotrowski, and Stanczak, `arXiv:2507.23707v6`.

## Main declarations

* `Papers.«arxiv-2507.23707».orthant`, `Papers.«arxiv-2507.23707».posOrthant`:
  the nonnegative cone $\mathbb{R}_+^N$ and positive cone $\mathbb{R}_{++}^N$ on `Fin N → ℝ`.
* `Papers.«arxiv-2507.23707».MonotoneNorm`, `Papers.«arxiv-2507.23707».seminormUnitConeSlice`,
  `Papers.«arxiv-2507.23707».IsPolyhedralMonotoneNorm`: norms and definite seminorms on
  $\mathbb{R}^N$, monotone norms on $\mathbb{R}_+^N$, and polyhedral monotone norms.
* `Papers.«arxiv-2507.23707».IsWeakPareto`,
  `Papers.«arxiv-2507.23707».IsDownwardComprehensive`: weak Pareto boundary (maximization
  convention) and downward comprehensiveness in $\mathbb{R}_+^N$.
* `Papers.«arxiv-2507.23707».IsGeneralInterference`,
  `Papers.«arxiv-2507.23707».IsStandardInterference`,
  `Papers.«arxiv-2507.23707».IsPositiveConcave`: Yates standard interference mappings, general
  interference mappings, and positive concave mappings.
* `Papers.«arxiv-2507.23707».asymptoticMap`,
  `Papers.«arxiv-2507.23707».IsStandardInterference.continuousOn_asymptoticMap`,
  `Papers.«arxiv-2507.23707».IsStandardInterference.isGeneralInterference_asymptoticMap`:
  asymptotic mapping $T_\infty(x) = \lim_{h \to \infty} h^{-1} T(h x)$ and proof that it is
  unconditionally a general interference mapping (`def.am`).

## Source correspondence

* Source: `scheduling.tex` (`arXiv:2507.23707v6`).
* Section II.A (`sect.notation`), Definition 1 (`def.sif`), Definition 2 (`def.am`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2507_23707

section OrthantAndPareto

variable {N : ℕ}

/-- The nonnegative orthant $\mathbb{R}_+^N = [0, \infty)^N$ in `Fin N → ℝ`. -/
def orthant (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional expansion of `orthant`. -/
theorem orthant_def (N : ℕ) : orthant N = {x : Fin N → ℝ | ∀ i, 0 ≤ x i} := by rfl

@[simp, grind =]
theorem mem_orthant_iff {x : Fin N → ℝ} : x ∈ orthant N ↔ ∀ i, 0 ≤ x i := by rfl

/-- `orthant N` is closed. -/
theorem isClosed_orthant (N : ℕ) : IsClosed (orthant N) := by
  have h : orthant N = ⋂ i : Fin N, (fun x : Fin N → ℝ ↦ x i) ⁻¹' Set.Ici 0 := by
    ext x; simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- `orthant N` is convex. -/
theorem convex_orthant (N : ℕ) : Convex ℝ (orthant N) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The strictly positive orthant $\mathbb{R}_{++}^N = (0, \infty)^N$ in `Fin N → ℝ`. -/
def posOrthant (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i, 0 < x i}

/-- Definitional expansion of `posOrthant`. -/
theorem posOrthant_def (N : ℕ) : posOrthant N = {x : Fin N → ℝ | ∀ i, 0 < x i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {x : Fin N → ℝ} : x ∈ posOrthant N ↔ ∀ i, 0 < x i := by rfl

/-- Every point of `posOrthant N` belongs to `orthant N`. -/
theorem posOrthant_subset_orthant (N : ℕ) : posOrthant N ⊆ orthant N :=
  fun _ hx i ↦ (hx i).le

/-- `posOrthant N` is open. -/
theorem isOpen_posOrthant (N : ℕ) : IsOpen (posOrthant N) := by
  have h : posOrthant N = ⋂ i : Fin N, (fun x : Fin N → ℝ ↦ x i) ⁻¹' Set.Ioi 0 := by
    ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- `posOrthant N` is convex. -/
theorem convex_posOrthant (N : ℕ) : Convex ℝ (posOrthant N) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- `posOrthant N` equals the topological interior of `orthant N`. -/
theorem interior_orthant (N : ℕ) : interior (orthant N) = posOrthant N := by
  apply Set.Subset.antisymm
  · intro x hx i
    obtain ⟨U, hUsub, hUo, hxU⟩ := mem_interior.mp hx
    rw [Metric.isOpen_iff] at hUo
    obtain ⟨ε, hε, hball⟩ := hUo x hxU
    have hx' : x - Function.update (0 : Fin N → ℝ) i (ε / 2) ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x - Function.update (0 : Fin N → ℝ) i (ε / 2) - x =
          -Function.update (0 : Fin N → ℝ) i (ε / 2) := by
        ext j; simp
      rw [hsub, norm_neg, pi_norm_lt_iff hε]
      intro j
      by_cases hj : j = i
      · subst hj; simp [abs_of_pos hε]; linarith
      · simp [hj, hε]
    have hnn := (hUsub hx') i
    simp [Function.update_self] at hnn
    linarith
  · exact interior_maximal (posOrthant_subset_orthant N) (isOpen_posOrthant N)

/-- The nonnegative truncation `[x]_+` setting negative coordinates to zero. -/
def posPartVec (x : Fin N → ℝ) : Fin N → ℝ := fun i ↦ max (x i) 0

/-- Definitional expansion of `posPartVec`. -/
theorem posPartVec_def (x : Fin N → ℝ) : posPartVec x = fun i ↦ max (x i) 0 := by rfl

@[simp, grind =]
theorem posPartVec_apply (x : Fin N → ℝ) (i : Fin N) : posPartVec x i = max (x i) 0 := by rfl

/-- `posPartVec x` belongs to `orthant N`. -/
theorem posPartVec_mem_orthant (x : Fin N → ℝ) : posPartVec x ∈ orthant N :=
  fun i ↦ le_max_right (x i) 0

/-- `posPartVec x = x` when `x ∈ orthant N`. -/
theorem posPartVec_eq_self {x : Fin N → ℝ} (hx : x ∈ orthant N) : posPartVec x = x := by
  ext i; exact max_eq_left (hx i)

/-- Coordinatewise monotonicity of `posPartVec`. -/
theorem posPartVec_mono {x y : Fin N → ℝ} (hxy : x ≤ y) : posPartVec x ≤ posPartVec y :=
  fun i ↦ max_le_max_right 0 (hxy i)

/-- Componentwise absolute value `|x|` of a vector in `Fin N → ℝ`. -/
def absVec (x : Fin N → ℝ) : Fin N → ℝ := fun i ↦ |x i|

/-- Definitional expansion of `absVec`. -/
theorem absVec_def (x : Fin N → ℝ) : absVec x = fun i ↦ |x i| := by rfl

@[simp, grind =]
theorem absVec_apply (x : Fin N → ℝ) (i : Fin N) : absVec x i = |x i| := by rfl

/-- `absVec x` belongs to `orthant N`. -/
theorem absVec_mem_orthant (x : Fin N → ℝ) : absVec x ∈ orthant N :=
  fun i ↦ abs_nonneg (x i)

/-- Weak Pareto boundary condition (maximization convention from Sect. II.A):
`x ∈ S` and `{y ∈ ℝ^N_{++} | x + y ∈ S} = ∅`. -/
def IsWeakPareto (S : Set (Fin N → ℝ)) (x : Fin N → ℝ) : Prop :=
  x ∈ S ∧ ∀ y : Fin N → ℝ, y ∈ posOrthant N → x + y ∉ S

/-- Definitional expansion of `IsWeakPareto`. -/
theorem isWeakPareto_def (S : Set (Fin N → ℝ)) (x : Fin N → ℝ) :
    IsWeakPareto S x ↔ (x ∈ S ∧ ∀ y : Fin N → ℝ, y ∈ posOrthant N → x + y ∉ S) := by rfl

@[simp, grind =]
theorem isWeakPareto_iff {S : Set (Fin N → ℝ)} {x : Fin N → ℝ} :
    IsWeakPareto S x ↔ x ∈ S ∧ ∀ y : Fin N → ℝ, y ∈ posOrthant N → x + y ∉ S := by rfl

/-- Downward comprehensiveness of a set `S` in `orthant N`:
if `x ∈ S`, `y ∈ orthant N`, and `y ≤ x`, then `y ∈ S`. -/
def IsDownwardComprehensive (S : Set (Fin N → ℝ)) : Prop :=
  ∀ ⦃x y : Fin N → ℝ⦄, x ∈ S → y ∈ orthant N → y ≤ x → y ∈ S

/-- Definitional expansion of `IsDownwardComprehensive`. -/
theorem isDownwardComprehensive_def (S : Set (Fin N → ℝ)) :
    IsDownwardComprehensive S ↔
      ∀ ⦃x y : Fin N → ℝ⦄, x ∈ S → y ∈ orthant N → y ≤ x → y ∈ S := by rfl

@[simp, grind =]
theorem isDownwardComprehensive_iff {S : Set (Fin N → ℝ)} :
    IsDownwardComprehensive S ↔
      ∀ ⦃x y : Fin N → ℝ⦄, x ∈ S → y ∈ orthant N → y ≤ x → y ∈ S := by rfl

end OrthantAndPareto

section MonotoneNorm

/-- A norm on `ℝ^N = Fin N → ℝ` that is monotone on the nonnegative orthant `orthant N`. -/
@[ext]
structure MonotoneNorm (N : ℕ) where
  /-- Underlying norm function `Fin N → ℝ → ℝ`. -/
  toFun : (Fin N → ℝ) → ℝ
  /-- Nonnegativity. -/
  nonneg' : ∀ x, 0 ≤ toFun x
  /-- Triangle inequality. -/
  add_le' : ∀ x y, toFun (x + y) ≤ toFun x + toFun y
  /-- Absolute homogeneity. -/
  smul' : ∀ (c : ℝ) (x : Fin N → ℝ), toFun (c • x) = |c| * toFun x
  /-- Definiteness. -/
  eq_zero_of_map_eq_zero' : ∀ x, toFun x = 0 → x = 0
  /-- Monotonicity on `orthant N`. -/
  mono' : ∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → toFun x ≤ toFun y

instance (N : ℕ) : CoeFun (MonotoneNorm N) (fun _ ↦ (Fin N → ℝ) → ℝ) where
  coe := MonotoneNorm.toFun

section NormAPI

variable {N : ℕ} (ν : MonotoneNorm N)

@[simp]
theorem MonotoneNorm.nonneg (x : Fin N → ℝ) : 0 ≤ ν x := ν.nonneg' x

@[simp]
theorem MonotoneNorm.map_zero : ν 0 = 0 := by
  simpa using ν.smul' 0 0

theorem MonotoneNorm.add_le (x y : Fin N → ℝ) : ν (x + y) ≤ ν x + ν y := ν.add_le' x y

theorem MonotoneNorm.smul (c : ℝ) (x : Fin N → ℝ) : ν (c • x) = |c| * ν x := ν.smul' c x

theorem MonotoneNorm.map_neg (x : Fin N → ℝ) : ν (-x) = ν x := by
  simpa [neg_one_smul] using ν.smul (-1) x

theorem MonotoneNorm.eq_zero_iff {x : Fin N → ℝ} : ν x = 0 ↔ x = 0 :=
  ⟨ν.eq_zero_of_map_eq_zero' x, fun h ↦ h ▸ ν.map_zero⟩

theorem MonotoneNorm.pos_of_ne_zero {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < ν x :=
  (ν.nonneg x).lt_of_ne' fun h ↦ hx (ν.eq_zero_iff.mp h)

theorem MonotoneNorm.mono {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N)
    (hxy : x ≤ y) : ν x ≤ ν y := ν.mono' hx hy hxy

/-- Underlying `Seminorm ℝ (Fin N → ℝ)` of a `MonotoneNorm N`. -/
def MonotoneNorm.toSeminorm (ν : MonotoneNorm N) : Seminorm ℝ (Fin N → ℝ) where
  toFun := ν
  map_zero' := ν.map_zero
  add_le' := ν.add_le
  neg' := ν.map_neg
  smul' := fun r x ↦ by simpa [Real.norm_eq_abs] using ν.smul r x

@[simp]
theorem MonotoneNorm.toSeminorm_apply (ν : MonotoneNorm N) (x : Fin N → ℝ) :
    ν.toSeminorm x = ν x := by rfl

/-- Every `Seminorm ℝ (Fin N → ℝ)` is a convex positively homogeneous gauge. -/
theorem seminorm_isGauge (p : Seminorm ℝ (Fin N → ℝ)) :
    Convex.IsGauge (p : (Fin N → ℝ) → ℝ) := by
  rw [Convex.isGauge_iff]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩, apply_nonneg p, fun x t ht ↦ ?_⟩
  · calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = ‖a‖ * p x + ‖b‖ * p y := by rw [map_smul_eq_mul, map_smul_eq_mul]
      _ = a * p x + b * p y := by
          simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  · simpa [Real.norm_eq_abs, abs_of_nonneg ht] using map_smul_eq_mul p t x

/-- Every `Seminorm ℝ (Fin N → ℝ)` is continuous on finite-dimensional `Fin N → ℝ`. -/
theorem seminorm_continuous (p : Seminorm ℝ (Fin N → ℝ)) :
    Continuous (p : (Fin N → ℝ) → ℝ) :=
  (seminorm_isGauge p).continuous_of_finiteDimensional

/-- Every definite `Seminorm ℝ (Fin N → ℝ)` (i.e., an arbitrary norm on `Fin N → ℝ`) is equivalent
to the standard supremum norm `‖·‖`. -/
theorem seminorm_exists_norm_equiv (p : Seminorm ℝ (Fin N → ℝ))
    (hp : ∀ x : Fin N → ℝ, p x = 0 → x = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin N → ℝ, c * ‖x‖ ≤ p x ∧ p x ≤ C * ‖x‖ := by
  have hp_pos : ∀ {x : Fin N → ℝ}, x ≠ 0 → 0 < p x := fun {x} hx ↦
    (apply_nonneg p x).lt_of_ne' fun h ↦ hx (hp x h)
  have hS : Convex.IsCenteredSymmetricConvexBody {x : Fin N → ℝ | p x ≤ 1} := by
    rw [Convex.isCenteredSymmetricConvexBody_iff]
    obtain ⟨K, hK⟩ := (seminorm_isGauge p).exists_le_mul_norm_of_finiteDimensional
    have hball : Metric.closedBall (0 : Fin N → ℝ) ((K + 1 : ℝ)⁻¹) ⊆ {x | p x ≤ 1} := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc p x ≤ (K : ℝ) * ‖x‖ := hK x
        _ ≤ (K + 1) * ‖x‖ := by nlinarith [norm_nonneg x]
        _ ≤ (K + 1) * (K + 1 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 1 := by field_simp
    have hcont : Continuous (p : (Fin N → ℝ) → ℝ) := seminorm_continuous p
    have hclosed : IsClosed {x : Fin N → ℝ | p x ≤ 1} := isClosed_Iic.preimage hcont
    have hconv : Convex ℝ {x : Fin N → ℝ | p x ≤ 1} := by
      intro x hx y hy a b ha hb hab
      have hx1 : p x ≤ 1 := hx
      have hy1 : p y ≤ 1 := hy
      calc p (a • x + b • y) ≤ a * p x + b * p y := by
            calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
              _ = a * p x + b * p y := by
                  simp [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx1 ha)
            (mul_le_mul_of_nonneg_left hy1 hb)
        _ = 1 := by linarith
    have hbdd : Bornology.IsBounded {x : Fin N → ℝ | p x ≤ 1} := by
      rcases subsingleton_or_nontrivial (Fin N → ℝ) with _ | _
      · exact Set.Finite.isBounded (Set.toFinite _)
      · have hcomp : IsCompact (Metric.sphere (0 : Fin N → ℝ) 1) := isCompact_sphere 0 1
        have hne : (Metric.sphere (0 : Fin N → ℝ) 1).Nonempty := by
          obtain ⟨v, hv⟩ := exists_ne (0 : Fin N → ℝ)
          refine ⟨‖v‖⁻¹ • v, ?_⟩
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        obtain ⟨x₀, hx₀S, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
        have hm : 0 < p x₀ := hp_pos (fun h ↦ by simp [h] at hx₀S)
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨(p x₀)⁻¹, fun x hx ↦ ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hx0 : x = 0
        · simp [hx0, (inv_pos.mpr hm).le]
        · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hus : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin N → ℝ) 1 := by
            simp [norm_smul, inv_mul_cancel₀ hnx.ne']
          have h1 : p x₀ ≤ p (‖x‖⁻¹ • x) := hmin hus
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hnx).le] at h1
          have h2 : p x₀ ≤ ‖x‖⁻¹ * 1 :=
            h1.trans (mul_le_mul_of_nonneg_left hx (inv_pos.mpr hnx).le)
          rw [mul_one, le_inv_comm₀ hm hnx] at h2
          exact h2
    refine ⟨hconv, hclosed, hbdd, ?_, fun x hx ↦ by simpa [map_neg_eq_map] using hx⟩
    exact mem_interior.mpr ⟨Metric.ball 0 ((K + 1 : ℝ)⁻¹),
      Metric.ball_subset_closedBall.trans hball, Metric.isOpen_ball,
      Metric.mem_ball_self (inv_pos.mpr (by positivity))⟩
  obtain ⟨c, C, hc, hC, hbound⟩ := hS.exists_gauge_equiv_norm
  have hgauge : ∀ x : Fin N → ℝ, gauge {y : Fin N → ℝ | p y ≤ 1} x = p x := by
    intro x
    apply le_antisymm
    · by_cases hx0 : x = 0
      · simp [hx0]
      · have hnx : 0 < p x := hp_pos hx0
        refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hnx, ?_⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hnx.ne']
        change p ((p x)⁻¹ • x) ≤ 1
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hnx).le,
          inv_mul_cancel₀ hnx.ne']
    · by_cases hx0 : x = 0
      · simp [hx0]
      · have hpos := hS.pos_gauge_of_ne_zero hx0
        have hmem : ((gauge {y | p y ≤ 1} x)⁻¹ • x) ∈ {y | p y ≤ 1} := by
          rw [hS.mem_iff_gauge_le_one, hS.gauge_smul, abs_of_nonneg (inv_pos.mpr hpos).le,
            inv_mul_cancel₀ hpos.ne']
        change p ((gauge {y | p y ≤ 1} x)⁻¹ • x) ≤ 1 at hmem
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hpos).le] at hmem
        exact (inv_mul_le_iff₀ hpos).mp hmem |>.trans (le_of_eq (mul_one _))
  exact ⟨c, C, hc, hC, fun x ↦ by simpa [hgauge x] using hbound x⟩

theorem MonotoneNorm.isGauge : Convex.IsGauge (ν : (Fin N → ℝ) → ℝ) :=
  seminorm_isGauge ν.toSeminorm

theorem MonotoneNorm.continuous : Continuous (ν : (Fin N → ℝ) → ℝ) :=
  seminorm_continuous ν.toSeminorm

theorem MonotoneNorm.exists_norm_equiv :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : Fin N → ℝ, c * ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖ :=
  seminorm_exists_norm_equiv ν.toSeminorm ν.eq_zero_of_map_eq_zero'

/-- Scaling a `MonotoneNorm` by a positive factor `α > 0`. -/
def MonotoneNorm.scale (ν : MonotoneNorm N) (α : ℝ) (hα : 0 < α) : MonotoneNorm N where
  toFun := fun x ↦ α * ν x
  nonneg' := fun x ↦ mul_nonneg hα.le (ν.nonneg x)
  add_le' := fun x y ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (ν.add_le x y) hα.le
  smul' := fun c x ↦ by rw [ν.smul]; ring
  eq_zero_of_map_eq_zero' := fun x hx ↦
    ν.eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hα.ne')
  mono' := fun _ _ hx hy hxy ↦ mul_le_mul_of_nonneg_left (ν.mono hx hy hxy) hα.le

@[simp]
theorem MonotoneNorm.scale_apply (ν : MonotoneNorm N) {α : ℝ} (hα : 0 < α) (x : Fin N → ℝ) :
    ν.scale α hα x = α * ν x := by rfl

/-- Weighted $\ell_1$-norm `x ↦ ∑ i, r i * |x i|` for positive weights `r ∈ posOrthant N`. -/
def weightedL1Norm {r : Fin N → ℝ} (hr : r ∈ posOrthant N) : MonotoneNorm N where
  toFun := fun x ↦ ∑ i, r i * |x i|
  nonneg' := fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i).le (abs_nonneg (x i))
  add_le' := fun x y ↦ by
    calc ∑ i, r i * |x i + y i| ≤ ∑ i, r i * (|x i| + |y i|) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (abs_add_le _ _) (hr i).le
      _ = (∑ i, r i * |x i|) + ∑ i, r i * |y i| := by simp [mul_add, Finset.sum_add_distrib]
  smul' := fun c x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  eq_zero_of_map_eq_zero' := fun x hx ↦ by
    have hterm : ∀ i ∈ Finset.univ, r i * |x i| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ mul_nonneg (hr i).le (abs_nonneg (x i)))).mp hx
    ext i
    have hi := mul_eq_zero.mp (hterm i (Finset.mem_univ i))
    exact abs_eq_zero.mp (hi.resolve_left (hr i).ne')
  mono' := fun _ _ hx hy hxy ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (hx i), abs_of_nonneg (hy i)]; exact hxy i)
      (hr i).le

@[simp]
theorem weightedL1Norm_apply {r : Fin N → ℝ} (hr : r ∈ posOrthant N) (x : Fin N → ℝ) :
    weightedL1Norm hr x = ∑ i, r i * |x i| := by rfl

/-- The unit sphere section $\mathcal{P} = \{x \in \mathbb{R}_+^N \mid p(x) = 1\}$ of an arbitrary
seminorm `p` on `Fin N → ℝ` (`fact.continuity`, `scheduling.tex:886`). -/
def seminormUnitConeSlice (p : Seminorm ℝ (Fin N → ℝ)) : Set (Fin N → ℝ) :=
  {x ∈ orthant N | p x = 1}

@[simp, grind =]
theorem mem_seminormUnitConeSlice_iff {p : Seminorm ℝ (Fin N → ℝ)} {x : Fin N → ℝ} :
    x ∈ seminormUnitConeSlice p ↔ x ∈ orthant N ∧ p x = 1 := by rfl

/-- Compactness of `seminormUnitConeSlice p` for any definite seminorm (arbitrary norm) `p` on
`Fin N → ℝ`. -/
theorem isCompact_seminormUnitConeSlice (p : Seminorm ℝ (Fin N → ℝ))
    (hp : ∀ x : Fin N → ℝ, p x = 0 → x = 0) : IsCompact (seminormUnitConeSlice p) := by
  obtain ⟨c, _, hc, _, hbound⟩ := seminorm_exists_norm_equiv p hp
  have hclosed : IsClosed (seminormUnitConeSlice p) :=
    (isClosed_orthant N).inter (isClosed_singleton.preimage (seminorm_continuous p))
  have hbdd : Bornology.IsBounded (seminormUnitConeSlice p) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨c⁻¹, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : c * ‖x‖ ≤ 1 := by simpa [hx.2] using (hbound x).1
    exact (le_div_iff₀' hc).mpr h1 |>.trans (by simp [div_eq_inv_mul])
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- The compact unit sphere section $\mathcal{P}_\nu = \{x \in \mathbb{R}_+^N \mid \nu(x) = 1\}$. -/
def unitConeSlice (ν : MonotoneNorm N) : Set (Fin N → ℝ) :=
  {x ∈ orthant N | ν x = 1}

@[simp, grind =]
theorem mem_unitConeSlice_iff {ν : MonotoneNorm N} {x : Fin N → ℝ} :
    x ∈ unitConeSlice ν ↔ x ∈ orthant N ∧ ν x = 1 := by rfl

theorem unitConeSlice_eq_seminormUnitConeSlice (ν : MonotoneNorm N) :
    unitConeSlice ν = seminormUnitConeSlice ν.toSeminorm := by rfl

theorem isCompact_unitConeSlice (ν : MonotoneNorm N) : IsCompact (unitConeSlice ν) :=
  isCompact_seminormUnitConeSlice ν.toSeminorm ν.eq_zero_of_map_eq_zero'

open scoped Matrix in
/-- The induced matrix operator norm for a `MonotoneNorm`, defined as
`‖M‖_ν := sSup {ν (M *ᵥ x) | x : Fin N → ℝ, ν x ≤ 1}`. -/
noncomputable def matrixOpNorm (ν : MonotoneNorm N) (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  sSup ((fun x ↦ ν (M *ᵥ x)) '' {x | ν x ≤ 1})

open scoped Matrix in
theorem matrixOpNorm_def (ν : MonotoneNorm N) (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixOpNorm ν M = sSup ((fun x ↦ ν (M *ᵥ x)) '' {x | ν x ≤ 1}) := by rfl

open scoped Matrix Matrix.Norms.Operator in
theorem matrixOpNorm_bddAbove (ν : MonotoneNorm N) (M : Matrix (Fin N) (Fin N) ℝ) :
    BddAbove ((fun x ↦ ν (M *ᵥ x)) '' {x | ν x ≤ 1}) := by
  obtain ⟨c, C, hc, _, hbound⟩ := ν.exists_norm_equiv
  refine ⟨C * ‖M‖ * c⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc ν (M *ᵥ x) ≤ C * ‖M *ᵥ x‖ := (hbound _).2
    _ ≤ C * (‖M‖ * ‖x‖) := by gcongr; exact Matrix.linfty_opNorm_mulVec M x
    _ = C * ‖M‖ * ‖x‖ := by ring
    _ ≤ C * ‖M‖ * (c⁻¹ * 1) := by gcongr; exact (le_inv_mul_iff₀ hc).mpr ((hbound x).1.trans hx)
    _ = C * ‖M‖ * c⁻¹ := by ring

theorem matrixOpNorm_nonneg (ν : MonotoneNorm N) (M : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matrixOpNorm ν M :=
  le_csSup (matrixOpNorm_bddAbove ν M) ⟨0, by simp [ν.map_zero], by simp [ν.map_zero]⟩

open scoped Matrix in
theorem MonotoneNorm.mulVec_le_matrixOpNorm (ν : MonotoneNorm N) (M : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : ν (M *ᵥ x) ≤ matrixOpNorm ν M * ν x := by
  by_cases hx0 : x = 0
  · simp [hx0, ν.map_zero]
  · have hnx : 0 < ν x := ν.pos_of_ne_zero hx0
    let y : Fin N → ℝ := (ν x)⁻¹ • x
    have hy1 : ν y ≤ 1 := by
      simp [y, ν.smul, abs_of_nonneg (inv_pos.mpr hnx).le, inv_mul_cancel₀ hnx.ne']
    have hsup : ν (M *ᵥ y) ≤ matrixOpNorm ν M :=
      le_csSup (matrixOpNorm_bddAbove ν M) ⟨y, hy1, rfl⟩
    have hmul : ν (M *ᵥ y) = (ν x)⁻¹ * ν (M *ᵥ x) := by
      simp only [y, Matrix.mulVec_smul, ν.smul, abs_of_nonneg (inv_pos.mpr hnx).le]
    rw [hmul, inv_mul_le_iff₀ hnx] at hsup
    simpa [mul_comm] using hsup

/-- Polyhedral monotone norm specification (Sect. II.A): `ν` is represented as
`ν x = max_{k : Fin K} (a k ⬝ᵥ |x|)` for `K ≥ 1` nonnegative nonzero vectors `a_1, ..., a_K`. -/
def IsPolyhedralMonotoneNorm (ν : MonotoneNorm N) (K : ℕ) (a : Fin K → Fin N → ℝ) : Prop :=
  ∃ hK : 0 < K, (∀ k, a k ∈ orthant N ∧ a k ≠ 0) ∧
    ∀ x : Fin N → ℝ, ν x = Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ a k ⬝ᵥ absVec x)

@[simp, grind =]
theorem isPolyhedralMonotoneNorm_iff {ν : MonotoneNorm N} {K : ℕ} {a : Fin K → Fin N → ℝ} :
    IsPolyhedralMonotoneNorm ν K a ↔
      ∃ hK : 0 < K, (∀ k, a k ∈ orthant N ∧ a k ≠ 0) ∧
        ∀ x : Fin N → ℝ, ν x = Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (fun k ↦ a k ⬝ᵥ absVec x) := by rfl

end NormAPI

end MonotoneNorm

section InterferenceMappings

variable {N : ℕ}

/-- A **general interference function** `t : (Fin N → ℝ) → ℝ` (`def.sif`):
continuous on `orthant N`, nonnegative on `orthant N`, monotone on `orthant N`, and positively
homogeneous on `orthant N`. -/
def IsGeneralInterferenceFn (t : (Fin N → ℝ) → ℝ) : Prop :=
  ContinuousOn t (orthant N) ∧
    (∀ x ∈ orthant N, 0 ≤ t x) ∧
    (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → t x ≤ t y) ∧
    (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 0 < α → t (α • x) = α * t x)

theorem isGeneralInterferenceFn_def (t : (Fin N → ℝ) → ℝ) :
    IsGeneralInterferenceFn t ↔
      ContinuousOn t (orthant N) ∧ (∀ x ∈ orthant N, 0 ≤ t x) ∧
        (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → t x ≤ t y) ∧
        (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 0 < α → t (α • x) = α * t x) := by
  rfl

/-- A **standard interference function** `t : (Fin N → ℝ) → ℝ` (`def.sif`):
continuous on `orthant N`, positive on `orthant N`, monotone on `orthant N`, and scalable
(`∀ α > 1, t (α • x) < α * t x`) on `orthant N`. -/
def IsStandardInterferenceFn (t : (Fin N → ℝ) → ℝ) : Prop :=
  ContinuousOn t (orthant N) ∧
    (∀ x ∈ orthant N, 0 < t x) ∧
    (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → t x ≤ t y) ∧
    (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 1 < α → t (α • x) < α * t x)

theorem isStandardInterferenceFn_def (t : (Fin N → ℝ) → ℝ) :
    IsStandardInterferenceFn t ↔
      ContinuousOn t (orthant N) ∧ (∀ x ∈ orthant N, 0 < t x) ∧
        (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → t x ≤ t y) ∧
        (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 1 < α → t (α • x) < α * t x) := by
  rfl

/-- A **general interference mapping** `G : (Fin N → ℝ) → (Fin N → ℝ)` (`def.sif`):
each coordinate function `x ↦ G x i` is a general interference function. -/
def IsGeneralInterference (G : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ContinuousOn G (orthant N) ∧
    (∀ x ∈ orthant N, G x ∈ orthant N) ∧
    (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → G x ≤ G y) ∧
    (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 0 < α → G (α • x) = α • G x)

theorem isGeneralInterference_def (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsGeneralInterference G ↔
      ContinuousOn G (orthant N) ∧ (∀ x ∈ orthant N, G x ∈ orthant N) ∧
        (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → G x ≤ G y) ∧
        (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 0 < α → G (α • x) = α • G x) := by
  rfl

theorem IsGeneralInterference.continuousOn {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) : ContinuousOn G (orthant N) := hG.1

theorem IsGeneralInterference.mem_orthant {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ orthant N) : G x ∈ orthant N :=
  hG.2.1 x hx

theorem IsGeneralInterference.mono {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N)
    (hxy : x ≤ y) : G x ≤ G y :=
  hG.2.2.1 hx hy hxy

theorem IsGeneralInterference.map_smul {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) {x : Fin N → ℝ} (hx : x ∈ orthant N) {α : ℝ} (hα : 0 < α) :
    G (α • x) = α • G x :=
  hG.2.2.2 hx hα

theorem isGeneralInterference_iff_coords (G : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsGeneralInterference G ↔ ∀ i : Fin N, IsGeneralInterferenceFn (fun x ↦ G x i) := by
  constructor
  · intro ⟨hc, hnn, hmo, hho⟩ i
    exact ⟨(continuous_apply i).continuousOn.comp hc (Set.mapsTo_univ _ _),
      fun x hx ↦ hnn x hx i, fun x y hx hy hxy ↦ hmo hx hy hxy i,
      fun x hx α hα ↦ congrFun (hho hx hα) i⟩
  · intro h
    refine ⟨continuousOn_pi.mpr fun i ↦ (h i).1, fun x hx i ↦ (h i).2.1 x hx,
      fun x y hx hy hxy i ↦ (h i).2.2.1 hx hy hxy,
      fun x hx α hα ↦ funext fun i ↦ (h i).2.2.2 hx hα⟩

/-- A **standard interference mapping** `T : (Fin N → ℝ) → (Fin N → ℝ)` (`def.sif`):
each coordinate function `x ↦ T x i` is a standard interference function. -/
def IsStandardInterference (T : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ContinuousOn T (orthant N) ∧
    (∀ x ∈ orthant N, T x ∈ posOrthant N) ∧
    (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → T x ≤ T y) ∧
    (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 1 < α → ∀ i, T (α • x) i < α * T x i)

theorem isStandardInterference_def (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsStandardInterference T ↔
      ContinuousOn T (orthant N) ∧ (∀ x ∈ orthant N, T x ∈ posOrthant N) ∧
        (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N → x ≤ y → T x ≤ T y) ∧
        (∀ ⦃x : Fin N → ℝ⦄, x ∈ orthant N → ∀ ⦃α : ℝ⦄, 1 < α →
          ∀ i, T (α • x) i < α * T x i) := by
  rfl

theorem IsStandardInterference.continuousOn {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) : ContinuousOn T (orthant N) := hT.1

theorem IsStandardInterference.mem_posOrthant {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N) : T x ∈ posOrthant N :=
  hT.2.1 x hx

theorem IsStandardInterference.mono {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N)
    (hxy : x ≤ y) : T x ≤ T y :=
  hT.2.2.1 hx hy hxy

theorem IsStandardInterference.scalable {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N) {α : ℝ} (hα : 1 < α)
    (i : Fin N) : T (α • x) i < α * T x i :=
  hT.2.2.2 hx hα i

theorem isStandardInterference_iff_coords (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsStandardInterference T ↔ ∀ i : Fin N, IsStandardInterferenceFn (fun x ↦ T x i) := by
  constructor
  · intro ⟨hc, hpos, hmo, hsc⟩ i
    exact ⟨(continuous_apply i).continuousOn.comp hc (Set.mapsTo_univ _ _),
      fun x hx ↦ hpos x hx i, fun x y hx hy hxy ↦ hmo hx hy hxy i,
      fun x hx α hα ↦ hsc hx hα i⟩
  · intro h
    refine ⟨continuousOn_pi.mpr fun i ↦ (h i).1, fun x hx i ↦ (h i).2.1 x hx,
      fun x y hx hy hxy i ↦ (h i).2.2.1 hx hy hxy,
      fun x hx α hα i ↦ (h i).2.2.2 hx hα⟩

/-- A **continuous positive concave mapping** `T : (Fin N → ℝ) → (Fin N → ℝ)` (`def.sif`). -/
def IsPositiveConcave (T : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ContinuousOn T (orthant N) ∧
    (∀ x ∈ orthant N, T x ∈ posOrthant N) ∧
    (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N →
      ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
        α • T x + (1 - α) • T y ≤ T (α • x + (1 - α) • y))

theorem isPositiveConcave_def (T : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPositiveConcave T ↔
      ContinuousOn T (orthant N) ∧ (∀ x ∈ orthant N, T x ∈ posOrthant N) ∧
        (∀ ⦃x y : Fin N → ℝ⦄, x ∈ orthant N → y ∈ orthant N →
          ∀ ⦃α : ℝ⦄, 0 < α → α < 1 →
            α • T x + (1 - α) • T y ≤ T (α • x + (1 - α) • y)) := by
  rfl

/-- Helper: any continuous positive concave function on `orthant N` is standard interference
(Cavalcante–Shen–Stańczak 2016, Prop. 1; cited in `def.sif` & `lemma.f` discussions). -/
theorem IsPositiveConcave.isStandardInterference {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsPositiveConcave T) : IsStandardInterference T := by
  rcases hT with ⟨hcont, hpos, hconc⟩
  refine ⟨hcont, hpos, ?_, ?_⟩
  · -- Monotonicity on orthant: if `x ≤ y`, take `z = y - x ∈ orthant N`; by concavity on
    -- `x + t⁻¹ z`, `T x + (1 - t) ...` and `t → 0⁺`: actually `y = (1 - ε) x + ε (x + ε⁻¹ (y - x))`
    intro x y hx hy hxy i
    by_contra hlt
    push Not at hlt
    have hdiff_nn : y - x ∈ orthant N := fun j ↦ sub_nonneg.mpr (hxy j)
    let δ : ℝ := T x i - T y i
    have hδ : 0 < δ := sub_pos.mpr hlt
    have h0_pos : 0 < T 0 i := hpos 0 (fun _ ↦ le_rfl) i
    -- For every m : ℕ with m ≥ 1, take z_m = x + (m + 1) • (y - x) ∈ orthant N,
    -- α_m = m / (m + 1) so y = α_m x + (1 - α_m) z_m! Wait: that puts y between x and z_m:
    -- `T y i ≥ α_m * T x i + (1 - α_m) * T z_m i ≥ α_m * T x i` since `T z_m i > 0`!
    -- Wait: `(m / (m + 1)) * T x i → T x i` as `m → ∞`!! 5 lines, NO continuity needed!
    have hle_nat : ∀ m : ℕ, 0 < m →
        ((m : ℝ) / ((m : ℝ) + 1)) * T x i ≤ T y i := by
      intro m hm
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hα0 : 0 < (m : ℝ) / ((m : ℝ) + 1) := div_pos (Nat.cast_pos.mpr hm) hm1
      have hα1 : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by linarith)
      let z : Fin N → ℝ := x + ((m : ℝ) + 1) • (y - x)
      have hz : z ∈ orthant N := fun j ↦ add_nonneg (hx j) (mul_nonneg hm1.le (hdiff_nn j))
      have hy_eq : (m / ((m : ℝ) + 1)) • x + (1 - m / ((m : ℝ) + 1)) • z = y := by
        ext j
        have h1m : 1 - (m : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
          field_simp; ring
        simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h1m]
        field_simp
        ring
      have hc := hconc hx hz hα0 hα1 i
      rw [hy_eq] at hc
      have hTz : 0 < T z i := hpos z hz i
      have hpos2 : 0 ≤ (1 - (m : ℝ) / ((m : ℝ) + 1)) * T z i :=
        mul_nonneg (sub_nonneg.mpr hα1.le) hTz.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
      linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (T x i / δ)
    have hm' : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exfalso; have : T x i / δ < 0 := by simpa using hm
        have := div_pos (hpos x hx i) hδ
        linarith
      · exact h
    have hbound := hle_nat m hm'
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmul : (m : ℝ) * T x i ≤ ((m : ℝ) + 1) * T y i := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm1] at hbound
      linarith [mul_comm (T y i) ((m : ℝ) + 1)]
    have hTxi_lt : T x i < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    linarith [show (m : ℝ) * δ = (m : ℝ) * T x i - (m : ℝ) * T y i by simp [δ]; ring]
  · -- Scalability: `x = (1 / α) • (α • x) + (1 - 1 / α) • 0`, so
    -- `T x i ≥ α⁻¹ * T (α • x) i + (1 - α⁻¹) * T 0 i > α⁻¹ * T (α • x) i`!
    intro x hx α hα i
    have hα0 : 0 < α := zero_lt_one.trans hα
    have h1a0 : 0 < α⁻¹ := inv_pos.mpr hα0
    have h1a1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    have hzero : (0 : Fin N → ℝ) ∈ orthant N := fun _ ↦ le_rfl
    have hαx : α • x ∈ orthant N := fun j ↦ mul_nonneg hα0.le (hx j)
    have hc := hconc hαx hzero h1a0 h1a1 i
    have hx_eq : α⁻¹ • (α • x) + (1 - α⁻¹) • (0 : Fin N → ℝ) = x := by
      ext j; simp [smul_smul, inv_mul_cancel₀ hα0.ne']
    rw [hx_eq] at hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    have hT0 : 0 < (1 - α⁻¹) * T 0 i := mul_pos (sub_pos.mpr h1a1) (hpos 0 hzero i)
    have hlt : α⁻¹ * T (α • x) i < T x i := by linarith
    rwa [inv_mul_lt_iff₀ hα0] at hlt

/-- Every general interference mapping preserves scalar multiplication at `0`: `G 0 = 0`. -/
theorem IsGeneralInterference.map_zero {G : (Fin N → ℝ) → (Fin N → ℝ)}
    (hG : IsGeneralInterference G) : G 0 = 0 := by
  have h0 : (0 : Fin N → ℝ) ∈ orthant N := fun _ ↦ le_rfl
  have h2 := hG.2.2.2 h0 (two_pos : (0 : ℝ) < 2)
  rw [smul_zero] at h2
  ext i
  have hi := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  change G 0 i = 0
  linarith

open scoped Matrix in
/-- Any matrix `M` with nonnegative entries induces a general interference mapping `x ↦ M *ᵥ x`. -/
theorem isGeneralInterference_mulVec {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : IsGeneralInterference (fun x : Fin N → ℝ ↦ M *ᵥ x) := by
  refine ⟨(Matrix.mulVecLin M).toContinuousLinearMap.continuous.continuousOn, ?_, ?_, ?_⟩
  · intro x hx i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hx j)
  · intro x y _ _ hxy i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hM i j)
  · intro x _ α _
    exact Matrix.mulVec_smul M α x

/-- The asymptotic mapping `T_∞` associated with a standard interference mapping `T` (`def.am`). -/
noncomputable def asymptoticMap (T : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ sInf {r : ℝ | ∃ h : ℝ, 0 < h ∧ r = h⁻¹ * T (h • x) i}

theorem asymptoticMap_apply (T : (Fin N → ℝ) → (Fin N → ℝ)) (x : Fin N → ℝ) (i : Fin N) :
    asymptoticMap T x i = sInf {r : ℝ | ∃ h : ℝ, 0 < h ∧ r = h⁻¹ * T (h • x) i} := by rfl

section AsymptoticAPI

/-- Scalability monotonicity: for a standard interference mapping `T`, the ray quotient
`h ↦ h⁻¹ * T (h • x) i` is antitone on `(0, ∞)`. -/
theorem IsStandardInterference.rayQuotient_antitone {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) :
    AntitoneOn (fun h : ℝ ↦ h⁻¹ * T (h • x) i) (Set.Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hh₁_pos : 0 < h₁ := hh₁
    have hh₂_pos : 0 < h₂ := hh₂
    have hratio : 1 < h₂ / h₁ := (one_lt_div hh₁_pos).mpr hlt
    have hh₁x : h₁ • x ∈ orthant N := fun j ↦ mul_nonneg hh₁_pos.le (hx j)
    have hsc := hT.2.2.2 hh₁x hratio i
    rw [smul_smul, div_mul_cancel₀ _ hh₁_pos.ne'] at hsc
    calc h₂⁻¹ * T (h₂ • x) i ≤ h₂⁻¹ * ((h₂ / h₁) * T (h₁ • x) i) :=
          mul_le_mul_of_nonneg_left hsc.le (inv_pos.mpr hh₂_pos).le
      _ = h₁⁻¹ * T (h₁ • x) i := by field_simp

/-- The limit `T_∞(x) = lim_{h → ∞} h⁻¹ T(h x)` exists and equals `asymptoticMap T x` (`def.am`). -/
theorem IsStandardInterference.tendsto_asymptoticMap {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • T (h • x)) atTop (𝓝 (asymptoticMap T x)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hanti : AntitoneOn (fun h : ℝ ↦ h⁻¹ * T (h • x) i) (Set.Ioi 0) :=
    hT.rayQuotient_antitone hx i
  have hbdd : BddBelow ((fun h : ℝ ↦ h⁻¹ * T (h • x) i) '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact mul_nonneg (inv_pos.mpr hh).le (hT.2.1 (h • x) (fun j ↦ mul_nonneg hh.le (hx j)) i).le
  have hset : {r : ℝ | ∃ h : ℝ, 0 < h ∧ r = h⁻¹ * T (h • x) i} =
      (fun h : ℝ ↦ h⁻¹ * T (h • x) i) '' Set.Ioi 0 := by
    ext r; simp [eq_comm]
  rw [asymptoticMap_apply, hset]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set S := (fun h : ℝ ↦ h⁻¹ * T (h • x) i) '' Set.Ioi 0
  have hne : S.Nonempty := ⟨1⁻¹ * T ((1 : ℝ) • x) i, 1, zero_lt_one, rfl⟩
  have hlt : sInf S < sInf S + ε := lt_add_of_pos_right _ hε
  obtain ⟨r₀, ⟨h₀, hh₀, rfl⟩, hr₀⟩ := exists_lt_of_csInf_lt hne hlt
  refine ⟨h₀, fun h hh ↦ ?_⟩
  have hh_pos : 0 < h := lt_of_lt_of_le hh₀ hh
  have hlow : sInf S ≤ h⁻¹ * T (h • x) i := csInf_le hbdd ⟨h, hh_pos, rfl⟩
  have hup : h⁻¹ * T (h • x) i ≤ h₀⁻¹ * T (h₀ • x) i := hanti hh₀ hh_pos hh
  change |h⁻¹ * T (h • x) i - sInf S| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- `asymptoticMap T x` belongs to `orthant N` whenever `x ∈ orthant N`. -/
theorem IsStandardInterference.asymptoticMap_mem_orthant {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    asymptoticMap T x ∈ orthant N := by
  intro i
  apply ge_of_tendsto ((tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap hx)) i)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  exact mul_nonneg (inv_pos.mpr hh).le (hT.2.1 (h • x) (fun j ↦ mul_nonneg hh.le (hx j)) i).le

/-- Monotonicity of `asymptoticMap T` on `orthant N`. -/
theorem IsStandardInterference.asymptoticMap_mono {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x y : Fin N → ℝ} (hx : x ∈ orthant N)
    (hy : y ∈ orthant N) (hxy : x ≤ y) :
    asymptoticMap T x ≤ asymptoticMap T y := by
  intro i
  have htx := (tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap hx)) i
  have hty := (tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap hy)) i
  refine le_of_tendsto_of_tendsto htx hty ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hh).le
  exact hT.2.2.1 (fun j ↦ mul_nonneg hh.le (hx j)) (fun j ↦ mul_nonneg hh.le (hy j))
    (fun j ↦ mul_le_mul_of_nonneg_left (hxy j) hh.le) i

/-- Positive homogeneity of `asymptoticMap T` on `orthant N`. -/
theorem IsStandardInterference.asymptoticMap_smul {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x : Fin N → ℝ} (hx : x ∈ orthant N)
    {α : ℝ} (hα : 0 < α) :
    asymptoticMap T (α • x) = α • asymptoticMap T x := by
  ext i
  have hL := (tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap (fun j ↦ mul_nonneg hα.le (hx j)))) i
  have hR : Tendsto (fun h : ℝ ↦ h⁻¹ * T (h • (α • x)) i) atTop
      (𝓝 (α * asymptoticMap T x i)) := by
    have hcomp : Tendsto (fun h : ℝ ↦ h * α) atTop atTop :=
      tendsto_id.atTop_mul_const hα
    have hlim := ((tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap hx)) i).comp hcomp
    have hlim' := hlim.const_mul α
    refine hlim'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h _
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  exact tendsto_nhds_unique hL hR

/-- `asymptoticMap T` at `0` vanishes (`T_∞ 0 = 0`). -/
theorem IsStandardInterference.asymptoticMap_zero {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) : asymptoticMap T 0 = 0 := by
  have h0 : (0 : Fin N → ℝ) ∈ orthant N := fun _ ↦ le_rfl
  have h2 := hT.asymptoticMap_smul h0 (two_pos : (0 : ℝ) < 2)
  rw [smul_zero] at h2
  ext i
  have hi := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  change asymptoticMap T 0 i = 0
  linarith

/-- Upper bound `T_∞(x) ≤ h⁻¹ T(h x)` for every `h > 0` and `x ∈ orthant N`. -/
theorem IsStandardInterference.asymptoticMap_le_rayQuotient
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) {h : ℝ} (hh : 0 < h) :
    asymptoticMap T x ≤ h⁻¹ • T (h • x) := by
  intro i
  have hset : {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = t⁻¹ * T (t • x) i} =
      (fun t : ℝ ↦ t⁻¹ * T (t • x) i) '' Set.Ioi 0 := by
    ext r; simp [eq_comm]
  rw [asymptoticMap_apply, hset]
  refine csInf_le ⟨0, ?_⟩ ⟨h, hh, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact mul_nonneg (inv_pos.mpr ht).le (hT.2.1 (t • x) (fun j ↦ mul_nonneg ht.le (hx j)) i).le

/-- Unconditional continuity of `asymptoticMap T` on `orthant N` (`def.am`,
`scheduling.tex:181–184`): upper semicontinuity follows from `asymptoticMap_le_rayQuotient` and
continuity of `T`, while lower semicontinuity follows from monotonicity and positive homogeneity on
`(1 - η) • x ≤ y`. -/
theorem IsStandardInterference.continuousOn_asymptoticMap
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) :
    ContinuousOn (asymptoticMap T) (orthant N) := by
  classical
  rw [continuousOn_pi]
  intro i x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hupp : ∃ δ₁ > 0, ∀ y ∈ orthant N, dist y x < δ₁ →
      asymptoticMap T y i < asymptoticMap T x i + ε := by
    have hlim := (tendsto_pi_nhds.mp (hT.tendsto_asymptoticMap hx)) i
    obtain ⟨H, hH⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
    let h₀ : ℝ := max H 1
    have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one (le_max_right H 1)
    have hh₀_bound : h₀⁻¹ * T (h₀ • x) i < asymptoticMap T x i + ε / 2 := by
      have hd := hH h₀ (le_max_left H 1)
      rw [Real.dist_eq, abs_lt] at hd
      simp only [Pi.smul_apply, smul_eq_mul] at hd
      linarith
    have hq_cont : ContinuousOn (fun y : Fin N → ℝ ↦ h₀⁻¹ * T (h₀ • y) i) (orthant N) := by
      have hsmul_maps : Set.MapsTo (fun y : Fin N → ℝ ↦ h₀ • y) (orthant N) (orthant N) :=
        fun y hy j ↦ mul_nonneg hh₀_pos.le (hy j)
      have hT_coord : ContinuousOn (fun z : Fin N → ℝ ↦ T z i) (orthant N) :=
        (continuous_apply i).comp_continuousOn hT.1
      exact continuousOn_const.mul
        (hT_coord.comp (continuous_const_smul h₀).continuousOn hsmul_maps)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hq_cont x hx) (ε / 2) (half_pos hε)
    refine ⟨δ₁, hδ₁_pos, fun y hy hyd ↦ ?_⟩
    have hqy := hδ₁ hy hyd
    rw [Real.dist_eq, abs_lt] at hqy
    have hle : asymptoticMap T y i ≤ h₀⁻¹ * T (h₀ • y) i :=
      hT.asymptoticMap_le_rayQuotient hy hh₀_pos i
    linarith
  have hlow : ∃ δ₂ > 0, ∀ y ∈ orthant N, dist y x < δ₂ →
      asymptoticMap T x i - ε < asymptoticMap T y i := by
    by_cases hxi_pos : 0 < asymptoticMap T x i
    · have hx_ne : x ≠ 0 := by
        intro h0
        rw [h0, hT.asymptoticMap_zero] at hxi_pos
        exact lt_irrefl 0 hxi_pos
      let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 0 < x j)
      have hS_ne : S.Nonempty := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hx_ne
        exact ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hx j) (Ne.symm hj)⟩⟩
      let m : ℝ := S.inf' hS_ne (fun j ↦ x j)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      let η : ℝ := min (1 / 2) (ε / (2 * asymptoticMap T x i))
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have h1η_pos : 0 < 1 - η := by
        have : η ≤ 1 / 2 := min_le_left _ _
        linarith
      have hη_val : asymptoticMap T x i - ε < (1 - η) * asymptoticMap T x i := by
        have hle : η ≤ ε / (2 * asymptoticMap T x i) := min_le_right _ _
        have hmul : η * asymptoticMap T x i ≤ ε / 2 := by
          calc η * asymptoticMap T x i
              ≤ (ε / (2 * asymptoticMap T x i)) * asymptoticMap T x i :=
                mul_le_mul_of_nonneg_right hle hxi_pos.le
            _ = ε / 2 := by field_simp [hxi_pos.ne']
        linarith
      refine ⟨η * m, mul_pos hη_pos hm_pos, fun y hy hyd ↦ ?_⟩
      have hle_vec : (1 - η) • x ≤ y := by
        intro j
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hj : 0 < x j
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hm_le : m ≤ x j := Finset.inf'_le (fun k ↦ x k) hjS
          have hcj : |y j - x j| ≤ dist y x := by
            simpa [dist_eq_norm, Real.norm_eq_abs] using norm_le_pi_norm (y - x) j
          have hsub : x j - y j < η * x j := by
            calc x j - y j ≤ |y j - x j| := by
                  rw [abs_sub_comm]; exact le_abs_self _
              _ ≤ dist y x := hcj
              _ < η * m := hyd
              _ ≤ η * x j := mul_le_mul_of_nonneg_left hm_le hη_pos.le
          linarith
        · have hxj0 : x j = 0 := le_antisymm (le_of_not_gt hj) (hx j)
          rw [hxj0, mul_zero]
          exact hy j
      have h1η_ort : (1 - η) • x ∈ orthant N := fun j ↦ mul_nonneg h1η_pos.le (hx j)
      have hmono := hT.asymptoticMap_mono h1η_ort hy hle_vec i
      rw [hT.asymptoticMap_smul hx h1η_pos] at hmono
      simp only [Pi.smul_apply, smul_eq_mul] at hmono
      linarith
    · have hxi0 : asymptoticMap T x i = 0 :=
        le_antisymm (le_of_not_gt hxi_pos) (hT.asymptoticMap_mem_orthant hx i)
      refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hy0 : 0 ≤ asymptoticMap T y i := hT.asymptoticMap_mem_orthant hy i
      linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hupp
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hlow
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy hyd ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hδ₂ y hy (hyd.trans_le (min_le_right _ _))],
    by linarith [hδ₁ y hy (hyd.trans_le (min_le_left _ _))]⟩

/-- For every standard interference mapping `T`, its asymptotic mapping `T_∞` is a general
interference mapping (`def.am`, `scheduling.tex:181–184`). -/
theorem IsStandardInterference.isGeneralInterference_asymptoticMap
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) :
    IsGeneralInterference (asymptoticMap T) :=
  ⟨hT.continuousOn_asymptoticMap, fun _ hx ↦ hT.asymptoticMap_mem_orthant hx,
    fun _ _ hx hy hxy ↦ hT.asymptoticMap_mono hx hy hxy,
    fun _ hx _ hα ↦ hT.asymptoticMap_smul hx hα⟩

open scoped Matrix in
/-- Asymptotic mapping of an affine mapping `x ↦ M *ᵥ x + u` is `x ↦ M *ᵥ x`. -/
theorem asymptoticMap_affine {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {u : Fin N → ℝ} (hu : u ∈ posOrthant N) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    asymptoticMap (fun p ↦ M *ᵥ p + u) x = M *ᵥ x := by
  have hT : IsStandardInterference (fun p ↦ M *ᵥ p + u) := by
    refine ⟨((Matrix.mulVecLin M).toContinuousLinearMap.continuous.add
        continuous_const).continuousOn, ?_, ?_, ?_⟩
    · intro p hp i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hp j)) (hu i)
    · intro p q _ _ hpq i
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact add_le_add_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hpq j) (hM i j)) (u i)
    · intro p _ α hα i
      simp only [Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_add]
      exact add_lt_add_right (lt_mul_of_one_lt_left (hu i) hα) _
  have hlim1 := hT.tendsto_asymptoticMap hx
  have hlim2 : Tendsto (fun h : ℝ ↦ h⁻¹ • (M *ᵥ (h • x) + u)) atTop (𝓝 (M *ᵥ x)) := by
    have hpi : Tendsto (fun h : ℝ ↦ M *ᵥ x + h⁻¹ • u) atTop (𝓝 (M *ᵥ x + 0)) := by
      have h0 : Tendsto (fun h : ℝ ↦ h⁻¹ • u) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun j ↦ by
          simpa using
            (tendsto_inv_atTop_zero : Tendsto (fun h : ℝ ↦ h⁻¹) atTop (𝓝 0)).mul_const (u j)
      exact tendsto_const_nhds.add h0
    rw [add_zero] at hpi
    refine hpi.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  exact tendsto_nhds_unique hlim1 hlim2

end AsymptoticAPI

end InterferenceMappings

attribute [nolint defsWithUnderscore]
  orthant posOrthant posPartVec absVec IsWeakPareto IsDownwardComprehensive unitConeSlice
  MonotoneNorm.toFun instCoeFunMonotoneNormForallForallFinReal MonotoneNorm.toSeminorm
  MonotoneNorm.scale weightedL1Norm seminormUnitConeSlice matrixOpNorm IsPolyhedralMonotoneNorm
  IsGeneralInterferenceFn IsStandardInterferenceFn IsGeneralInterference IsStandardInterference
  IsPositiveConcave asymptoticMap

end Papers.arxiv_2507_23707
