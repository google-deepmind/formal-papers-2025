module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.SlowFastSystem
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Planar Trapping-Lens Shooting for Coupled Travelling Waves (`Pe⁻¹ > 0`)

Constructive geometric shooting argument on the coupled `(y, w)` phase plane
(`y = F`, `w = G = q_e * F - Pe⁻¹ * (q_e + Da) * F'`) supporting Subsection 3.2
(`\label{sec:TWComp}`, lines 484–563) of J. Anglada Lloveras, M. Aguareles, and E. Barrabés,
*Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`):

1. **Planar vector field and trapping lens `Ω` (`InTrappingLens`)**:
   in `(y, w)` coordinates, `y' = (1 / (Pe⁻¹ * (q_e + Da))) * (q_e * y - w)` and
   `w' = -(q_e + Da) * Q(y, w)`, where `Q(y, w) = α * y ^ m * (1 - w) ^ n - (1 - α) * w ^ n`.
   For `1 ≤ m ≤ n`, the open lens
   `Ω = {(y, w) ∈ (0, 1) × (0, q_e) | w - q_e * y > 0 ∧ Q(y, w) > 0}` separates the equilibria
   `(0, 0)` and `(1, q_e)`, and along its two curved boundaries `w = q_e * y` and `Q(y, w) = 0`
   the vector field points strictly outward.
2. **Forward and backward trapping-lens invariance (`forward_stays_in_trappingLens`,
   `backward_stays_in_trappingLens`)**:
   an orbit starting on `{1/2} × (q_e / 2, w_*)` that never exits across `w = q_e * y` or
   `Q(y, w) = 0` stays inside `Ω` for all `η ≥ 0`, and every orbit starting inside `Ω` stays
   inside `Ω` for all `η ≤ 0` (see `PlanarConnectednessShooting` for the connectedness argument
   yielding `exists_global_trappingLens_orbit`).

## Main declarations

* `Papers.«arxiv-2507.16404».InTrappingLens`,
  `Papers.«arxiv-2507.16404».inTrappingLens_iff`
* `Papers.«arxiv-2507.16404».forward_stays_in_trappingLens`,
  `Papers.«arxiv-2507.16404».backward_stays_in_trappingLens`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), `\label{sec:TWComp}`
  (lines 484–563).
-/

@[expose] public section

open Filter Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2507_16404

section PlanarShooting

/-- Open planar trapping lens `Ω` in the `(y, w)` phase plane
(`w = q_e * y - Pe⁻¹ * (q_e + Da) * z`): `y ∈ (0, 1)`, `w ∈ (0, q_e)`, `w - q_e * y > 0`,
and `α * y ^ m * (1 - w) ^ n - (1 - α) * w ^ n > 0`. -/
def InTrappingLens (α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Ioo 0 1 ∧
  p.2 ∈ Ioo 0 q_e ∧
  0 < p.2 - q_e * p.1 ∧
  0 < α * p.1 ^ m * (1 - p.2) ^ n - (1 - α) * p.2 ^ n

@[simp]
theorem inTrappingLens_iff (α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    InTrappingLens α q_e m n p ↔
      p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 q_e ∧ 0 < p.2 - q_e * p.1 ∧
        0 < α * p.1 ^ m * (1 - p.2) ^ n - (1 - α) * p.2 ^ n :=
  Iff.rfl

/-- Coupled planar vector field `(y', w')` in the `(y, w)` phase plane (`y = F`, `w = G`). -/
noncomputable def planarField (Da PeInv α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / (PeInv * (q_e + Da)) * (q_e * p.1 - p.2),
    (q_e + Da) * ((1 - α) * p.2 ^ n - α * p.1 ^ m * (1 - p.2) ^ n))

/-- Definitional unfolding of `planarField`. -/
theorem planarField_def (Da PeInv α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    planarField Da PeInv α q_e m n p =
      (1 / (PeInv * (q_e + Da)) * (q_e * p.1 - p.2),
        (q_e + Da) * ((1 - α) * p.2 ^ n - α * p.1 ^ m * (1 - p.2) ^ n)) :=
  rfl

/-- Coordinatewise projection of a planar point `(y, w)` onto `[-1, 2] × [-1, 2]`. -/
noncomputable def clampBox (p : ℝ × ℝ) : ℝ × ℝ :=
  ((projIcc (-1 : ℝ) 2 (by norm_num) p.1 : ℝ),
    (projIcc (-1 : ℝ) 2 (by norm_num) p.2 : ℝ))

/-- On the compact rectangle `[-1, 2] × [-1, 2]`, `clampBox` acts as the identity. -/
lemma clampBox_of_mem {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (-1 : ℝ) 2) (h2 : p.2 ∈ Icc (-1 : ℝ) 2) :
    clampBox p = p := by
  ext
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 2) h1)
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 2) h2)

private lemma clampBox_mem (p : ℝ × ℝ) :
    (clampBox p).1 ∈ Icc (-1 : ℝ) 2 ∧ (clampBox p).2 ∈ Icc (-1 : ℝ) 2 :=
  ⟨(projIcc (-1 : ℝ) 2 (by norm_num) p.1).2, (projIcc (-1 : ℝ) 2 (by norm_num) p.2).2⟩

private lemma clampBox_dist_le (p q : ℝ × ℝ) :
    dist (clampBox p) (clampBox q) ≤ dist p q := by
  have h1d : ∀ x y : ℝ,
      |(projIcc (-1 : ℝ) 2 (by norm_num) x : ℝ) - (projIcc (-1 : ℝ) 2 (by norm_num) y : ℝ)| ≤
        |x - y| := by
    intro x y
    dsimp only [projIcc]
    rcases le_total x y with hxy | hyx
    · have hle : max (-1 : ℝ) (min 2 x) ≤ max (-1 : ℝ) (min 2 y) :=
        max_le_max_left (-1) (min_le_min_left 2 hxy)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy)]
      simp only [max_def, min_def]; split_ifs <;> linarith
    · have hle : max (-1 : ℝ) (min 2 y) ≤ max (-1 : ℝ) (min 2 x) :=
        max_le_max_left (-1) (min_le_min_left 2 hyx)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hyx)]
      simp only [max_def, min_def]; split_ifs <;> linarith
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le_max (h1d p.1 q.1) (h1d p.2 q.2)

private lemma pow_sub_bound_of_abs_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b|
  | 0 => by simp
  | k + 1 => by
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hsplit]
    have h1 : |(a - b) * a ^ k| ≤ M ^ k * |a - b| := by
      rw [abs_mul, abs_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha k) (abs_nonneg _)
    have h2 : |b * (a ^ k - b ^ k)| ≤ M * ((k : ℝ) * M ^ (k - 1) * |a - b|) := by
      rw [abs_mul]
      exact mul_le_mul hb (pow_sub_bound_of_abs_le hM ha hb k) (abs_nonneg _) hM
    have hk_term : M * ((k : ℝ) * M ^ (k - 1) * |a - b|) = (k : ℝ) * M ^ k * |a - b| := by
      rcases k with _ | k'
      · simp
      · have hpow : M * M ^ k' = M ^ (k' + 1) := by ring
        calc M * (((k' + 1 : ℕ) : ℝ) * M ^ (k' + 1 - 1) * |a - b|)
            = ((k' + 1 : ℕ) : ℝ) * (M * M ^ k') * |a - b| := by
                simp only [Nat.add_sub_cancel]; ring
          _ = ((k' + 1 : ℕ) : ℝ) * M ^ (k' + 1) * |a - b| := by rw [hpow]
    calc |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
        ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
      _ ≤ M ^ k * |a - b| + M * ((k : ℝ) * M ^ (k - 1) * |a - b|) := add_le_add h1 h2
      _ = M ^ k * |a - b| + (k : ℝ) * M ^ k * |a - b| := by rw [hk_term]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k * |a - b| := by push_cast; ring

/-- Globally Lipschitz extension of `planarField` obtained by clamping to `[-1, 2] × [-1, 2]`. -/
noncomputable def clampedPlanarField (Da PeInv α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  planarField Da PeInv α q_e m n (clampBox p)

/-- Definitional unfolding of `clampedPlanarField`. -/
theorem clampedPlanarField_def (Da PeInv α q_e : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    clampedPlanarField Da PeInv α q_e m n p =
      planarField Da PeInv α q_e m n (clampBox p) :=
  rfl

/-- Global Lipschitz constant for `clampedPlanarField`. -/
lemma exists_lipschitzWith_clampedPlanarField (Da PeInv α q_e : ℝ) (m n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedPlanarField Da PeInv α q_e m n) := by
  let c1 : ℝ := |1 / (PeInv * (q_e + Da))|
  let c2 : ℝ := |q_e + Da|
  let L1 : ℝ := c1 * (|q_e| + 1)
  let L2 : ℝ := c2 * (|1 - α| * ((n : ℝ) * 2 ^ (n - 1)) +
    |α| * (((m : ℝ) * 2 ^ (m - 1)) * 3 ^ n + 2 ^ m * ((n : ℝ) * 3 ^ (n - 1))))
  let K : ℝ≥0 := ⟨max L1 L2, le_max_of_le_left (by positivity)⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  set cp := clampBox p
  set cq := clampBox q
  have hcp := clampBox_mem p
  have hcq := clampBox_mem q
  have hcp1_abs : |cp.1| ≤ 2 := abs_le.mpr ⟨by linarith [hcp.1.1], hcp.1.2⟩
  have hcq1_abs : |cq.1| ≤ 2 := abs_le.mpr ⟨by linarith [hcq.1.1], hcq.1.2⟩
  have hcp2_abs : |cp.2| ≤ 2 := abs_le.mpr ⟨by linarith [hcp.2.1], hcp.2.2⟩
  have hcq2_abs : |cq.2| ≤ 2 := abs_le.mpr ⟨by linarith [hcq.2.1], hcq.2.2⟩
  have h1cp2_abs : |1 - cp.2| ≤ 3 := abs_le.mpr ⟨by linarith [hcp.2.2], by linarith [hcp.2.1]⟩
  have h1cq2_abs : |1 - cq.2| ≤ 3 := abs_le.mpr ⟨by linarith [hcq.2.2], by linarith [hcq.2.1]⟩
  have hd1 : |cp.1 - cq.1| ≤ dist cp cq := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |cp.2 - cq.2| ≤ dist cp cq := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hcomp1 : |(planarField Da PeInv α q_e m n cp).1 - (planarField Da PeInv α q_e m n cq).1| ≤
      L1 * dist cp cq := by
    dsimp only [planarField, L1, c1]
    have hrew : 1 / (PeInv * (q_e + Da)) * (q_e * cp.1 - cp.2) -
        1 / (PeInv * (q_e + Da)) * (q_e * cq.1 - cq.2) =
        1 / (PeInv * (q_e + Da)) * (q_e * (cp.1 - cq.1) - (cp.2 - cq.2)) := by ring
    rw [hrew, abs_mul]
    have htri : |q_e * (cp.1 - cq.1) - (cp.2 - cq.2)| ≤
        |q_e| * |cp.1 - cq.1| + |cp.2 - cq.2| := by
      calc |q_e * (cp.1 - cq.1) - (cp.2 - cq.2)|
          ≤ |q_e * (cp.1 - cq.1)| + |cp.2 - cq.2| := abs_sub _ _
        _ = |q_e| * |cp.1 - cq.1| + |cp.2 - cq.2| := by rw [abs_mul]
    calc |1 / (PeInv * (q_e + Da))| * |q_e * (cp.1 - cq.1) - (cp.2 - cq.2)|
        ≤ |1 / (PeInv * (q_e + Da))| * (|q_e| * |cp.1 - cq.1| + |cp.2 - cq.2|) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ ≤ |1 / (PeInv * (q_e + Da))| * (|q_e| * dist cp cq + dist cp cq) := by
          gcongr
      _ = |1 / (PeInv * (q_e + Da))| * (|q_e| + 1) * dist cp cq := by ring
  have hcomp2 : |(planarField Da PeInv α q_e m n cp).2 - (planarField Da PeInv α q_e m n cq).2| ≤
      L2 * dist cp cq := by
    dsimp only [planarField, L2, c2]
    have hrew : (q_e + Da) * ((1 - α) * cp.2 ^ n - α * cp.1 ^ m * (1 - cp.2) ^ n) -
        (q_e + Da) * ((1 - α) * cq.2 ^ n - α * cq.1 ^ m * (1 - cq.2) ^ n) =
        (q_e + Da) * ((1 - α) * (cp.2 ^ n - cq.2 ^ n) -
          α * ((cp.1 ^ m - cq.1 ^ m) * (1 - cp.2) ^ n +
            cq.1 ^ m * ((1 - cp.2) ^ n - (1 - cq.2) ^ n))) := by ring
    rw [hrew, abs_mul]
    have hpow_w := pow_sub_bound_of_abs_le (by norm_num : (0 : ℝ) ≤ 2) hcp2_abs hcq2_abs n
    have hpow_y := pow_sub_bound_of_abs_le (by norm_num : (0 : ℝ) ≤ 2) hcp1_abs hcq1_abs m
    have hpow_1w := pow_sub_bound_of_abs_le (by norm_num : (0 : ℝ) ≤ 3) h1cp2_abs h1cq2_abs n
    have h1w_eq : |(1 - cp.2) - (1 - cq.2)| = |cp.2 - cq.2| := by
      have : (1 - cp.2) - (1 - cq.2) = -(cp.2 - cq.2) := by ring
      rw [this, abs_neg]
    rw [h1w_eq] at hpow_1w
    have h1cp_pow : |(1 - cp.2) ^ n| ≤ 3 ^ n := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1cp2_abs n
    have hcq1_pow : |cq.1 ^ m| ≤ 2 ^ m := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcq1_abs m
    have htri : |(1 - α) * (cp.2 ^ n - cq.2 ^ n) -
        α * ((cp.1 ^ m - cq.1 ^ m) * (1 - cp.2) ^ n +
          cq.1 ^ m * ((1 - cp.2) ^ n - (1 - cq.2) ^ n))| ≤
        (|1 - α| * ((n : ℝ) * 2 ^ (n - 1)) +
          |α| * (((m : ℝ) * 2 ^ (m - 1)) * 3 ^ n + 2 ^ m * ((n : ℝ) * 3 ^ (n - 1)))) *
            dist cp cq := by
      calc |(1 - α) * (cp.2 ^ n - cq.2 ^ n) -
              α * ((cp.1 ^ m - cq.1 ^ m) * (1 - cp.2) ^ n +
                cq.1 ^ m * ((1 - cp.2) ^ n - (1 - cq.2) ^ n))|
          ≤ |(1 - α) * (cp.2 ^ n - cq.2 ^ n)| +
              |α * ((cp.1 ^ m - cq.1 ^ m) * (1 - cp.2) ^ n +
                cq.1 ^ m * ((1 - cp.2) ^ n - (1 - cq.2) ^ n))| := abs_sub _ _
        _ ≤ |1 - α| * |cp.2 ^ n - cq.2 ^ n| +
              |α| * (|cp.1 ^ m - cq.1 ^ m| * |(1 - cp.2) ^ n| +
                |cq.1 ^ m| * |(1 - cp.2) ^ n - (1 - cq.2) ^ n|) := by
            rw [abs_mul, abs_mul]
            gcongr
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ |1 - α| * ((n : ℝ) * 2 ^ (n - 1) * dist cp cq) +
              |α| * (((m : ℝ) * 2 ^ (m - 1) * dist cp cq) * 3 ^ n +
                2 ^ m * ((n : ℝ) * 3 ^ (n - 1) * dist cp cq)) := by
            gcongr
            · exact hpow_w.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
            · exact hpow_y.trans (mul_le_mul_of_nonneg_left hd1 (by positivity))
            · exact hpow_1w.trans (mul_le_mul_of_nonneg_left hd2 (by positivity))
        _ = (|1 - α| * ((n : ℝ) * 2 ^ (n - 1)) +
              |α| * (((m : ℝ) * 2 ^ (m - 1)) * 3 ^ n + 2 ^ m * ((n : ℝ) * 3 ^ (n - 1)))) *
                dist cp cq := by ring
    exact (mul_le_mul_of_nonneg_left htri (abs_nonneg _)).trans_eq (by ring)
  change dist (planarField Da PeInv α q_e m n cp) (planarField Da PeInv α q_e m n cq) ≤
    (K : ℝ) * dist p q
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hmax : max |(planarField Da PeInv α q_e m n cp).1 - (planarField Da PeInv α q_e m n cq).1|
      |(planarField Da PeInv α q_e m n cp).2 - (planarField Da PeInv α q_e m n cq).2| ≤
      (K : ℝ) * dist cp cq :=
    max_le (hcomp1.trans (mul_le_mul_of_nonneg_right (le_max_left L1 L2) dist_nonneg))
      (hcomp2.trans (mul_le_mul_of_nonneg_right (le_max_right L1 L2) dist_nonneg))
  exact hmax.trans (mul_le_mul_of_nonneg_left (clampBox_dist_le p q) K.coe_nonneg)

/-- Trapping-lens upper-boundary polynomial `Q(y, w) = α y^m (1 - w)^n - (1 - α) w^n`. -/
def lensPolyQ (α : ℝ) (m n : ℕ) (y w : ℝ) : ℝ :=
  α * y ^ m * (1 - w) ^ n - (1 - α) * w ^ n

/-- Definitional unfolding of `lensPolyQ`. -/
theorem lensPolyQ_def (α : ℝ) (m n : ℕ) (y w : ℝ) :
    lensPolyQ α m n y w = α * y ^ m * (1 - w) ^ n - (1 - α) * w ^ n :=
  rfl

/-- Evaluation of `lensPolyQ` along the lower line `w = q_e * y` for `q_e ≠ 0`. -/
lemma lensPolyQ_at_qey {α q_e : ℝ} (m n : ℕ) (hq : q_e ≠ 0) (y : ℝ) :
    lensPolyQ α m n y (q_e * y) = -q_e ^ n * leadingOrderPoly α q_e m n y := by
  unfold lensPolyQ
  rw [leadingOrderPoly_def, mul_sub, mul_pow]
  have hsub : q_e ^ n * (1 / q_e - y) ^ n = (1 - q_e * y) ^ n := by
    rw [← mul_pow]; congr 1; field_simp [hq]
  rw [← hsub]; ring

/-- At `w = q_e` and `y ∈ (0, 1)`, `lensPolyQ` is strictly negative. -/
lemma lensPolyQ_neg_at_qe {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m)
    (hsips : nonDimSipsRelation α q_e n) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    lensPolyQ α m n y q_e < 0 := by
  have h1a : 1 - α = α * (1 / q_e - 1) ^ n :=
    one_sub_alpha_eq_of_sips (sub_ne_zero.mpr hα1.ne') hq0.ne' (sub_ne_zero.mpr hq1.ne') n hsips
  unfold lensPolyQ
  rw [h1a]
  have hq_id : (1 / q_e - 1) * q_e = 1 - q_e := by field_simp [hq0.ne']
  have hrew : α * y ^ m * (1 - q_e) ^ n - α * (1 / q_e - 1) ^ n * q_e ^ n =
      α * (1 - q_e) ^ n * (y ^ m - 1) := by
    calc α * y ^ m * (1 - q_e) ^ n - α * (1 / q_e - 1) ^ n * q_e ^ n
        = α * y ^ m * (1 - q_e) ^ n - α * ((1 / q_e - 1) ^ n * q_e ^ n) := by ring
      _ = α * y ^ m * (1 - q_e) ^ n - α * ((1 / q_e - 1) * q_e) ^ n := by rw [← mul_pow]
      _ = α * y ^ m * (1 - q_e) ^ n - α * (1 - q_e) ^ n := by rw [hq_id]
      _ = α * (1 - q_e) ^ n * (y ^ m - 1) := by ring
  rw [hrew]
  have hym : y ^ m < 1 := pow_lt_one₀ hy0.le hy1 (by omega)
  exact mul_neg_of_pos_of_neg (mul_pos hα0 (pow_pos (by linarith) n)) (sub_neg.mpr hym)

/-- `lensPolyQ` is strictly antitone in its second argument `w ∈ [0, 1]` when `y ≥ 0` and
`n ≥ 1`. -/
lemma lensPolyQ_strictAnti_w {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy0 : 0 ≤ y)
    {w₁ w₂ : ℝ} (hw1_0 : 0 ≤ w₁) (hw2_1 : w₂ ≤ 1) (hw12 : w₁ < w₂) :
    lensPolyQ α m n y w₂ < lensPolyQ α m n y w₁ := by
  unfold lensPolyQ
  have h1 : (1 - w₂) ^ n ≤ (1 - w₁) ^ n :=
    pow_le_pow_left₀ (by linarith) (by linarith) n
  have h2 : w₁ ^ n < w₂ ^ n := pow_lt_pow_left₀ hw12 hw1_0 (by omega)
  have h3 : α * y ^ m * (1 - w₂) ^ n ≤ α * y ^ m * (1 - w₁) ^ n :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0.le (pow_nonneg hy0 m))
  have h4 : (1 - α) * w₁ ^ n < (1 - α) * w₂ ^ n :=
    mul_lt_mul_of_pos_left h2 (by linarith)
  linarith

private lemma hasDerivAt_fst_comp {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s : ℝ ↦ (γ s).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ

private lemma hasDerivAt_snd_comp {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s : ℝ ↦ (γ s).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ

/-- Derivative of `w(s) - q_e * y(s)` along a clamped planar trajectory inside `[-1, 2]^2`. -/
lemma deriv_sub_qey_along_clamped {Da PeInv α q_e : ℝ} (m n : ℕ)
    {K : ℝ≥0} (hK : LipschitzWith K (clampedPlanarField Da PeInv α q_e m n))
    (p₀ : ℝ × ℝ) (t : ℝ)
    (hbox :
      (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).1 ∈ Icc (-1 : ℝ) 2 ∧
      (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).2 ∈ Icc (-1 : ℝ) 2) :
    HasDerivAt
      (fun s : ℝ ↦ (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ s).2 -
        q_e * (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ s).1)
      (-(q_e + Da) * lensPolyQ α m n
          (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).1
          (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).2 -
        q_e * (1 / (PeInv * (q_e + Da)) *
          (q_e * (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).1 -
            (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).2)))
      t := by
  set γ := ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀
  have hγ := ODE.hasDerivAt_globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t
  dsimp only [clampedPlanarField] at hγ
  rw [clampBox_of_mem hbox.1 hbox.2] at hγ
  have h1 : HasDerivAt (fun s : ℝ ↦ (γ s).1) (planarField Da PeInv α q_e m n (γ t)).1 t :=
    hasDerivAt_fst_comp hγ
  have h2 : HasDerivAt (fun s : ℝ ↦ (γ s).2) (planarField Da PeInv α q_e m n (γ t)).2 t :=
    hasDerivAt_snd_comp hγ
  convert h2.sub (h1.const_mul q_e) using 1
  dsimp only [planarField]
  unfold lensPolyQ
  ring

/-- Derivative of `lensPolyQ α m n (y(s)) (w(s))` along a clamped planar trajectory in
`[-1, 2]^2`. -/
lemma deriv_lensPolyQ_along_clamped {Da PeInv α q_e : ℝ} (m n : ℕ)
    {K : ℝ≥0} (hK : LipschitzWith K (clampedPlanarField Da PeInv α q_e m n))
    (p₀ : ℝ × ℝ) (t : ℝ)
    (hbox :
      (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).1 ∈ Icc (-1 : ℝ) 2 ∧
      (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t).2 ∈ Icc (-1 : ℝ) 2) :
    let γ := ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀
    let v1 := (planarField Da PeInv α q_e m n (γ t)).1
    let v2 := (planarField Da PeInv α q_e m n (γ t)).2
    HasDerivAt (fun s : ℝ ↦ lensPolyQ α m n (γ s).1 (γ s).2)
      (α * ((m : ℝ) * (γ t).1 ^ (m - 1) * v1) * (1 - (γ t).2) ^ n +
        α * (γ t).1 ^ m * ((n : ℝ) * (1 - (γ t).2) ^ (n - 1) * (-v2)) -
        (1 - α) * ((n : ℝ) * (γ t).2 ^ (n - 1) * v2)) t := by
  intro γ v1 v2
  have hγ := ODE.hasDerivAt_globalSolution (clampedPlanarField Da PeInv α q_e m n) hK p₀ t
  dsimp only [clampedPlanarField] at hγ
  rw [clampBox_of_mem hbox.1 hbox.2] at hγ
  have h1 : HasDerivAt (fun s : ℝ ↦ (γ s).1) v1 t := hasDerivAt_fst_comp hγ
  have h2 : HasDerivAt (fun s : ℝ ↦ (γ s).2) v2 t := hasDerivAt_snd_comp hγ
  have hym : HasDerivAt (fun s : ℝ ↦ (γ s).1 ^ m) ((m : ℝ) * (γ t).1 ^ (m - 1) * v1) t := by
    simpa [Function.comp_def] using (hasDerivAt_pow m (γ t).1).comp t h1
  have h1w : HasDerivAt (fun s : ℝ ↦ (1 - (γ s).2) ^ n)
      ((n : ℝ) * (1 - (γ t).2) ^ (n - 1) * (-v2)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - (γ s).2) (-v2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub h2 using 1
      ring
    simpa [Function.comp_def] using (hasDerivAt_pow n (1 - (γ t).2)).comp t hsub
  have hwn : HasDerivAt (fun s : ℝ ↦ (γ s).2 ^ n) ((n : ℝ) * (γ t).2 ^ (n - 1) * v2) t := by
    simpa [Function.comp_def] using (hasDerivAt_pow n (γ t).2).comp t h2
  have hfull := ((hym.const_mul α).mul h1w).sub (hwn.const_mul (1 - α))
  convert hfull using 1
  ext s; unfold lensPolyQ; rfl

/-- Forward trapping-lens invariance: if an orbit starting at `(1 / 2, w₀)` inside the lens never
exits through the bottom or upper boundary, it stays inside `InTrappingLens` for all `η ≥ 0`. -/
lemma forward_stays_in_trappingLens {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n)
    {K : ℝ≥0} (hK : LipschitzWith K (clampedPlanarField Da PeInv α q_e m n))
    {w₀ : ℝ} (hw₀_gt : q_e / 2 < w₀) (hw₀_lt : w₀ < q_e)
    (hQ₀ : 0 < lensPolyQ α m n (1 / 2) w₀)
    (hno_bot : ∀ η > 0,
      (∀ s ∈ Icc 0 η,
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) s).1 ∈ Ioo 0 1 ∧
        (ODE.globalSolution
          (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) s).2 ∈ Ioo 0 q_e) →
      ¬ ((ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η).2 -
        q_e * (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η).1 < 0))
    (hno_top : ∀ η > 0,
      (∀ s ∈ Icc 0 η,
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) s).1 ∈ Ioo 0 1 ∧
        (ODE.globalSolution
          (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) s).2 ∈ Ioo 0 q_e) →
      ¬ (lensPolyQ α m n
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η).1
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η).2 < 0)) :
    ∀ η : ℝ, 0 ≤ η →
      InTrappingLens α q_e m n
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  let V := clampedPlanarField Da PeInv α q_e m n
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution V hK (1 / 2, w₀)
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hK (1 / 2, w₀)
  have hγ_box_of_lens : ∀ {y w : ℝ}, y ∈ Ioo 0 1 → w ∈ Ioo 0 q_e →
      y ∈ Icc (-1 : ℝ) 2 ∧ w ∈ Icc (-1 : ℝ) 2 := fun hy hw ↦
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  have h0_eq : γ 0 = (1 / 2, w₀) := ODE.globalSolution_zero V hK (1 / 2, w₀)
  have h0_lens : InTrappingLens α q_e m n (γ 0) := by
    rw [h0_eq, inTrappingLens_iff]
    exact ⟨by norm_num, ⟨by linarith, hw₀_lt⟩, by linarith, hQ₀⟩
  have hcont_f1 : Continuous (fun s : ℝ ↦ (γ s).2 - q_e * (γ s).1) :=
    (continuous_snd.comp hγ_cont).sub (continuous_const.mul (continuous_fst.comp hγ_cont))
  have hcont_f2 : Continuous (fun s : ℝ ↦ lensPolyQ α m n (γ s).1 (γ s).2) := by
    unfold lensPolyQ
    exact ((continuous_const.mul ((continuous_fst.comp hγ_cont).pow m)).mul
      ((continuous_const.sub (continuous_snd.comp hγ_cont)).pow n)).sub
      (continuous_const.mul ((continuous_snd.comp hγ_cont).pow n))
  have h_eq_zero_unique : ∀ t_eq : ℝ, γ t_eq = (0, 0) → False := by
    intro t_eq heq
    have hconst : ODE.globalSolution V hK (0, 0) = fun _ ↦ (0, 0) := by
      refine (ODE.eq_globalSolution V hK (γ := fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) fun t ↦ ?_).symm
      have h0b : ((0 : ℝ), (0 : ℝ)).1 ∈ Icc (-1 : ℝ) 2 ∧ ((0 : ℝ), (0 : ℝ)).2 ∈ Icc (-1 : ℝ) 2 :=
        ⟨by norm_num, by norm_num⟩
      change HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) (V (0, 0)) t
      dsimp only [V, clampedPlanarField]
      rw [clampBox_of_mem h0b.1 h0b.2]
      dsimp only [planarField]
      simp only [zero_pow (by omega : m ≠ 0), zero_pow (by omega : n ≠ 0),
        mul_zero, sub_self, sub_zero, one_pow, mul_one]
      exact hasDerivAt_const t ((0 : ℝ), (0 : ℝ))
    have h0 := ODE.globalSolution_add V hK (1 / 2, w₀) t_eq (-t_eq)
    rw [add_neg_cancel, ODE.globalSolution_zero] at h0
    change (1 / 2, w₀) = ODE.globalSolution V hK (γ t_eq) (-t_eq) at h0
    rw [heq, hconst] at h0
    have hfst := congrArg Prod.fst h0
    norm_num at hfst
  have hopen_lens : IsOpen {p : ℝ × ℝ | InTrappingLens α q_e m n p} := by
    have hset : {p : ℝ × ℝ | InTrappingLens α q_e m n p} =
        ((Ioo (0 : ℝ) 1).preimage Prod.fst ∩ (Ioo (0 : ℝ) q_e).preimage Prod.snd) ∩
        ({p : ℝ × ℝ | (0 : ℝ) < p.2 - q_e * p.1} ∩
          {p : ℝ × ℝ | (0 : ℝ) < α * p.1 ^ m * (1 - p.2) ^ n - (1 - α) * p.2 ^ n}) := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, InTrappingLens]; tauto
    rw [hset]
    refine ((isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage continuous_snd)).inter
      ((isOpen_lt continuous_const (continuous_snd.sub (continuous_const.mul continuous_fst))).inter
        (isOpen_lt continuous_const ?_))
    exact ((continuous_const.mul (continuous_fst.pow m)).mul
      ((continuous_const.sub continuous_snd).pow n)).sub
      (continuous_const.mul (continuous_snd.pow n))
  intro η hη0
  by_contra hbad
  let S : Set ℝ := Icc 0 η ∩ {s : ℝ | ¬ InTrappingLens α q_e m n (γ s)}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (hopen_lens.preimage hγ_cont).isClosed_compl
  obtain ⟨t_star, hts_mem, hts_min⟩ := hS_comp.exists_isMinOn ⟨η, right_mem_Icc.mpr hη0, hbad⟩
    continuous_id.continuousOn
  have hts_pos : 0 < t_star := by
    refine lt_of_le_of_ne hts_mem.1.1 fun h0 ↦ ?_
    rw [← h0] at hts_mem; exact hts_mem.2 h0_lens
  have h_in_before : ∀ s ∈ Ico (0 : ℝ) t_star, InTrappingLens α q_e m n (γ s) := by
    intro s hs
    by_contra hns
    exact hs.2.not_ge (hts_min ⟨⟨hs.1, hs.2.le.trans hts_mem.1.2⟩, hns⟩)
  have hy_anti : AntitoneOn (fun s ↦ (γ s).1) (Icc 0 t_star) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
      (continuous_fst.comp hγ_cont).continuousOn
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_before s ⟨hs.1.le, hs.2⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h1 : HasDerivAt (fun s ↦ (γ s).1) (planarField Da PeInv α q_e m n (γ s)).1 s :=
        hasDerivAt_fst_comp hγ
      exact h1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_before s ⟨hs.1.le, hs.2⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h1 : HasDerivAt (fun s ↦ (γ s).1) (planarField Da PeInv α q_e m n (γ s)).1 s :=
        hasDerivAt_fst_comp hγ
      rw [h1.deriv]
      dsimp only [planarField]
      exact (mul_neg_of_pos_of_neg hc1_pos (by linarith [hin.2.2.1])).le
  have hw_anti : AntitoneOn (fun s ↦ (γ s).2) (Icc 0 t_star) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
      (continuous_snd.comp hγ_cont).continuousOn
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_before s ⟨hs.1.le, hs.2⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h2 : HasDerivAt (fun s ↦ (γ s).2) (planarField Da PeInv α q_e m n (γ s)).2 s :=
        hasDerivAt_snd_comp hγ
      exact h2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_before s ⟨hs.1.le, hs.2⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h2 : HasDerivAt (fun s ↦ (γ s).2) (planarField Da PeInv α q_e m n (γ s)).2 s :=
        hasDerivAt_snd_comp hγ
      rw [h2.deriv]
      dsimp only [planarField]
      exact (mul_neg_of_pos_of_neg hqDa (by linarith [hin.2.2.2])).le
  have hy_le_half : (γ t_star).1 ≤ 1 / 2 := by
    have h1 := hy_anti (left_mem_Icc.mpr hts_pos.le) (right_mem_Icc.mpr hts_pos.le) hts_pos.le
    dsimp only at h1; rw [h0_eq] at h1; exact h1
  have hw_lt_qe : (γ t_star).2 < q_e := by
    have h1 := hw_anti (left_mem_Icc.mpr hts_pos.le) (right_mem_Icc.mpr hts_pos.le) hts_pos.le
    dsimp only at h1; rw [h0_eq] at h1; exact h1.trans_lt hw₀_lt
  have hy_ge0 : 0 ≤ (γ t_star).1 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_pos.le
      (continuous_fst.comp hγ_cont).continuousOn
      ⟨(not_le.mp hlt).le, by simp only [Function.comp_apply, h0_eq]; norm_num⟩
    simp only [Function.comp_apply] at hs_eq
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_before s ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩)
    linarith [hin.1.1, hs_eq]
  have hw_ge0 : 0 ≤ (γ t_star).2 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_pos.le
      (continuous_snd.comp hγ_cont).continuousOn
      ⟨(not_le.mp hlt).le, by simp only [Function.comp_apply, h0_eq]; linarith⟩
    simp only [Function.comp_apply] at hs_eq
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_before s ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩)
    linarith [hin.2.1.1, hs_eq]
  have hf1_ge0 : 0 ≤ (γ t_star).2 - q_e * (γ t_star).1 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_pos.le hcont_f1.continuousOn
      ⟨(not_le.mp hlt).le, by rw [h0_eq]; linarith⟩
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_before s ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩)
    linarith [hin.2.2.1]
  have hf2_ge0 : 0 ≤ lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_pos.le hcont_f2.continuousOn
      ⟨(not_le.mp hlt).le, by rw [h0_eq]; exact hQ₀.le⟩
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_before s ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩)
    unfold lensPolyQ at hs_eq
    linarith [hin.2.2.2]
  have hy_pos : 0 < (γ t_star).1 := by
    refine lt_of_le_of_ne hy_ge0 fun hy0 ↦ ?_
    by_cases hw0_eq : (γ t_star).2 = 0
    · exact h_eq_zero_unique t_star (Prod.ext hy0.symm hw0_eq)
    · have hw_pos : 0 < (γ t_star).2 := lt_of_le_of_ne hw_ge0 (Ne.symm hw0_eq)
      have hQ_neg : lensPolyQ α m n (γ t_star).1 (γ t_star).2 < 0 := by
        unfold lensPolyQ
        rw [← hy0, zero_pow (by omega : m ≠ 0)]
        simp only [mul_zero, zero_mul, zero_sub]
        exact neg_lt_zero.mpr (mul_pos (by linarith) (pow_pos hw_pos n))
      linarith
  have hw_pos : 0 < (γ t_star).2 := by
    refine lt_of_le_of_ne hw_ge0 fun hw0_eq ↦ ?_
    have hy0 : (γ t_star).1 = 0 := by
      have h1 : 0 - q_e * (γ t_star).1 ≥ 0 := hw0_eq ▸ hf1_ge0
      nlinarith
    exact h_eq_zero_unique t_star (Prod.ext hy0 hw0_eq.symm)
  have hbox_ts : ∀ s ∈ Icc (0 : ℝ) t_star, (γ s).1 ∈ Ioo 0 1 ∧ (γ s).2 ∈ Ioo 0 q_e := by
    intro s hs
    by_cases heq : s = t_star
    · rw [heq]; exact ⟨⟨hy_pos, by linarith⟩, ⟨hw_pos, hw_lt_qe⟩⟩
    · have hin := (inTrappingLens_iff _ _ _ _ _).mp
        (h_in_before s ⟨hs.1, lt_of_le_of_ne hs.2 heq⟩)
      exact ⟨hin.1, hin.2.1⟩
  by_cases hf1_zero : (γ t_star).2 - q_e * (γ t_star).1 = 0
  · have hQ_ts_pos : 0 < lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by
      have hw_eq : (γ t_star).2 = q_e * (γ t_star).1 := by linarith
      rw [hw_eq, lensPolyQ_at_qey m n hq0.ne']
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
        (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips hy_pos (by linarith))
    have hd_ts := deriv_sub_qey_along_clamped m n hK (1 / 2, w₀) t_star
      (hγ_box_of_lens (hbox_ts t_star (right_mem_Icc.mpr hts_pos.le)).1
        (hbox_ts t_star (right_mem_Icc.mpr hts_pos.le)).2)
    have hd_neg : -(q_e + Da) * lensPolyQ α m n (γ t_star).1 (γ t_star).2 -
        q_e * (1 / (PeInv * (q_e + Da)) * (q_e * (γ t_star).1 - (γ t_star).2)) < 0 := by
      have : q_e * (γ t_star).1 - (γ t_star).2 = 0 := by linarith
      rw [this, mul_zero, mul_zero, sub_zero]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) hQ_ts_pos
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ts).mono_left
      (nhdsWithin_mono t_star fun x (hx : x ∈ Ioi t_star) ↦ ne_of_gt hx)
    have hne : (𝓝[>] t_star).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_box : ∀ᶠ s in 𝓝 t_star, (γ s).1 ∈ Ioo 0 1 ∧ (γ s).2 ∈ Ioo 0 q_e :=
      (((continuous_fst.comp hγ_cont).tendsto t_star).eventually
        (isOpen_Ioo.mem_nhds ⟨hy_pos, by dsimp only [Function.comp_apply]; linarith⟩)).and
        (((continuous_snd.comp hγ_cont).tendsto t_star).eventually
          (isOpen_Ioo.mem_nhds ⟨hw_pos, hw_lt_qe⟩))
    obtain ⟨δ_b, hδ_b, hδ_b_sub⟩ := Metric.mem_nhds_iff.mp hev_box
    obtain ⟨η_exit, ⟨hsl_neg, hgt⟩, hlt⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t_star hδ_b)))).exists
    rw [slope_def_field] at hsl_neg
    have hexit_val : (γ η_exit).2 - q_e * (γ η_exit).1 < 0 := by
      have hnum := (div_neg_iff.mp hsl_neg).resolve_left
        (fun h ↦ (sub_pos.mpr hgt).not_gt h.2) |>.1
      linarith
    refine hno_bot η_exit (hts_pos.trans hgt) (fun s hs ↦ ?_) hexit_val
    rcases le_total s t_star with hle | hge
    · exact hbox_ts s ⟨hs.1, hle⟩
    · apply hδ_b_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith [hs.2]
  · have hf2_zero : lensPolyQ α m n (γ t_star).1 (γ t_star).2 = 0 := by
      refine le_antisymm ?_ hf2_ge0
      by_contra hpos2
      refine hts_mem.2 ((inTrappingLens_iff _ _ _ _ _).mpr ?_)
      exact ⟨⟨hy_pos, by linarith⟩, ⟨hw_pos, hw_lt_qe⟩,
        lt_of_le_of_ne hf1_ge0 (Ne.symm hf1_zero), not_le.mp hpos2⟩
    have hd_ts := deriv_lensPolyQ_along_clamped m n hK (1 / 2, w₀) t_star
      (hγ_box_of_lens (hbox_ts t_star (right_mem_Icc.mpr hts_pos.le)).1
        (hbox_ts t_star (right_mem_Icc.mpr hts_pos.le)).2)
    dsimp only at hd_ts
    have hv2_ts : (planarField Da PeInv α q_e m n (γ t_star)).2 = 0 := by
      dsimp only [planarField]
      have : (1 - α) * (γ t_star).2 ^ n - α * (γ t_star).1 ^ m * (1 - (γ t_star).2) ^ n =
          -lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by unfold lensPolyQ; ring
      rw [this, hf2_zero, neg_zero, mul_zero]
    have hv1_ts : (planarField Da PeInv α q_e m n (γ t_star)).1 < 0 := by
      dsimp only [planarField]
      have hf1_pos : 0 < (γ t_star).2 - q_e * (γ t_star).1 :=
        lt_of_le_of_ne hf1_ge0 (Ne.symm hf1_zero)
      exact mul_neg_of_pos_of_neg hc1_pos (by linarith)
    rw [hv2_ts] at hd_ts
    simp only [neg_zero, mul_zero, add_zero, sub_zero] at hd_ts
    have hd_neg : α * ((m : ℝ) * (γ t_star).1 ^ (m - 1) *
        (planarField Da PeInv α q_e m n (γ t_star)).1) * (1 - (γ t_star).2) ^ n < 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (m : ℝ) * (γ t_star).1 ^ (m - 1) *
          (planarField Da PeInv α q_e m n (γ t_star)).1 < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hm_pos (pow_pos hy_pos _)) hv1_ts
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 h1) (pow_pos (by linarith) n)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ts).mono_left
      (nhdsWithin_mono t_star fun x (hx : x ∈ Ioi t_star) ↦ ne_of_gt hx)
    have hne : (𝓝[>] t_star).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_box : ∀ᶠ s in 𝓝 t_star, (γ s).1 ∈ Ioo 0 1 ∧ (γ s).2 ∈ Ioo 0 q_e :=
      (((continuous_fst.comp hγ_cont).tendsto t_star).eventually
        (isOpen_Ioo.mem_nhds ⟨hy_pos, by dsimp only [Function.comp_apply]; linarith⟩)).and
        (((continuous_snd.comp hγ_cont).tendsto t_star).eventually
          (isOpen_Ioo.mem_nhds ⟨hw_pos, hw_lt_qe⟩))
    obtain ⟨δ_b, hδ_b, hδ_b_sub⟩ := Metric.mem_nhds_iff.mp hev_box
    obtain ⟨η_exit, ⟨hsl_neg, hgt⟩, hlt⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_of_pos_right t_star hδ_b)))).exists
    rw [slope_def_field] at hsl_neg
    have hexit_val : lensPolyQ α m n (γ η_exit).1 (γ η_exit).2 < 0 := by
      have hnum := (div_neg_iff.mp hsl_neg).resolve_left
        (fun h ↦ (sub_pos.mpr hgt).not_gt h.2) |>.1
      linarith
    refine hno_top η_exit (hts_pos.trans hgt) (fun s hs ↦ ?_) hexit_val
    rcases le_total s t_star with hle | hge
    · exact hbox_ts s ⟨hs.1, hle⟩
    · apply hδ_b_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith [hs.2]

/-- Backward trapping-lens invariance: every orbit starting at `(1 / 2, w₀)` inside the lens
stays inside `InTrappingLens` for all backward times `η ≤ 0`. -/
lemma backward_stays_in_trappingLens {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n)
    {K : ℝ≥0} (hK : LipschitzWith K (clampedPlanarField Da PeInv α q_e m n))
    {w₀ : ℝ} (hw₀_gt : q_e / 2 < w₀) (hw₀_lt : w₀ < q_e)
    (hQ₀ : 0 < lensPolyQ α m n (1 / 2) w₀) :
    ∀ η : ℝ, η ≤ 0 →
      InTrappingLens α q_e m n
        (ODE.globalSolution (clampedPlanarField Da PeInv α q_e m n) hK (1 / 2, w₀) η) := by
  have hn : 1 ≤ n := hm.trans hmn
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  let V := clampedPlanarField Da PeInv α q_e m n
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution V hK (1 / 2, w₀)
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply V hK (1 / 2, w₀)
  have hγ_box_of_lens : ∀ {y w : ℝ}, y ∈ Ioo 0 1 → w ∈ Ioo 0 q_e →
      y ∈ Icc (-1 : ℝ) 2 ∧ w ∈ Icc (-1 : ℝ) 2 := fun hy hw ↦
    ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
  have h0_eq : γ 0 = (1 / 2, w₀) := ODE.globalSolution_zero V hK (1 / 2, w₀)
  have h0_lens : InTrappingLens α q_e m n (γ 0) := by
    rw [h0_eq, inTrappingLens_iff]
    exact ⟨by norm_num, ⟨by linarith, hw₀_lt⟩, by linarith, hQ₀⟩
  have hcont_f1 : Continuous (fun s : ℝ ↦ (γ s).2 - q_e * (γ s).1) :=
    (continuous_snd.comp hγ_cont).sub (continuous_const.mul (continuous_fst.comp hγ_cont))
  have hcont_f2 : Continuous (fun s : ℝ ↦ lensPolyQ α m n (γ s).1 (γ s).2) := by
    unfold lensPolyQ
    exact ((continuous_const.mul ((continuous_fst.comp hγ_cont).pow m)).mul
      ((continuous_const.sub (continuous_snd.comp hγ_cont)).pow n)).sub
      (continuous_const.mul ((continuous_snd.comp hγ_cont).pow n))
  have h_eq_one_unique : ∀ t_eq : ℝ, γ t_eq = (1, q_e) → False := by
    intro t_eq heq
    have hconst : ODE.globalSolution V hK (1, q_e) = fun _ ↦ (1, q_e) := by
      refine (ODE.eq_globalSolution V hK (γ := fun _ : ℝ ↦ ((1 : ℝ), q_e)) fun t ↦ ?_).symm
      have h1b : ((1 : ℝ), q_e).1 ∈ Icc (-1 : ℝ) 2 ∧ ((1 : ℝ), q_e).2 ∈ Icc (-1 : ℝ) 2 :=
        ⟨by norm_num, ⟨by linarith, by linarith⟩⟩
      change HasDerivAt (fun _ : ℝ ↦ ((1 : ℝ), q_e)) (V (1, q_e)) t
      dsimp only [V, clampedPlanarField]
      rw [clampBox_of_mem h1b.1 h1b.2]
      dsimp only [planarField]
      have hq_zero : (1 - α) * q_e ^ n - α * (1 : ℝ) ^ m * (1 - q_e) ^ n = 0 := by
        rw [nonDimSipsRelation_iff] at hsips
        rw [div_pow, div_eq_div_iff (sub_ne_zero.mpr hα1.ne')
          (pow_ne_zero n (sub_ne_zero.mpr hq1.ne'))] at hsips
        simp only [one_pow, mul_one]; linarith
      rw [hq_zero]
      simp only [mul_one, sub_self, mul_zero]
      exact hasDerivAt_const t ((1 : ℝ), q_e)
    have h0 := ODE.globalSolution_add V hK (1 / 2, w₀) t_eq (-t_eq)
    rw [add_neg_cancel, ODE.globalSolution_zero] at h0
    change (1 / 2, w₀) = ODE.globalSolution V hK (γ t_eq) (-t_eq) at h0
    rw [heq, hconst] at h0
    have hfst := congrArg Prod.fst h0
    norm_num at hfst
  have hopen_lens : IsOpen {p : ℝ × ℝ | InTrappingLens α q_e m n p} := by
    have hset : {p : ℝ × ℝ | InTrappingLens α q_e m n p} =
        ((Ioo (0 : ℝ) 1).preimage Prod.fst ∩ (Ioo (0 : ℝ) q_e).preimage Prod.snd) ∩
        ({p : ℝ × ℝ | (0 : ℝ) < p.2 - q_e * p.1} ∩
          {p : ℝ × ℝ | (0 : ℝ) < α * p.1 ^ m * (1 - p.2) ^ n - (1 - α) * p.2 ^ n}) := by
      ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, InTrappingLens]; tauto
    rw [hset]
    refine ((isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage continuous_snd)).inter
      ((isOpen_lt continuous_const (continuous_snd.sub (continuous_const.mul continuous_fst))).inter
        (isOpen_lt continuous_const ?_))
    exact ((continuous_const.mul (continuous_fst.pow m)).mul
      ((continuous_const.sub continuous_snd).pow n)).sub
      (continuous_const.mul (continuous_snd.pow n))
  intro η hη0
  by_contra hbad
  let S : Set ℝ := Icc η 0 ∩ {s : ℝ | ¬ InTrappingLens α q_e m n (γ s)}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (hopen_lens.preimage hγ_cont).isClosed_compl
  obtain ⟨t_star, hts_mem, hts_max⟩ := hS_comp.exists_isMaxOn ⟨η, left_mem_Icc.mpr hη0, hbad⟩
    continuous_id.continuousOn
  have hts_neg : t_star < 0 := by
    refine lt_of_le_of_ne hts_mem.1.2 fun h0 ↦ ?_
    rw [h0] at hts_mem; exact hts_mem.2 h0_lens
  have h_in_after : ∀ s ∈ Ioc t_star (0 : ℝ), InTrappingLens α q_e m n (γ s) := by
    intro s hs
    by_contra hns
    exact hs.1.not_ge (hts_max ⟨⟨hts_mem.1.1.trans hs.1.le, hs.2⟩, hns⟩)
  have hy_anti : AntitoneOn (fun s ↦ (γ s).1) (Icc t_star 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t_star 0)
      (continuous_fst.comp hγ_cont).continuousOn
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after s ⟨hs.1, hs.2.le⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h1 : HasDerivAt (fun s ↦ (γ s).1) (planarField Da PeInv α q_e m n (γ s)).1 s :=
        hasDerivAt_fst_comp hγ
      exact h1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after s ⟨hs.1, hs.2.le⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h1 : HasDerivAt (fun s ↦ (γ s).1) (planarField Da PeInv α q_e m n (γ s)).1 s :=
        hasDerivAt_fst_comp hγ
      rw [h1.deriv]
      dsimp only [planarField]
      exact (mul_neg_of_pos_of_neg hc1_pos (by linarith [hin.2.2.1])).le
  have hw_anti : AntitoneOn (fun s ↦ (γ s).2) (Icc t_star 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t_star 0)
      (continuous_snd.comp hγ_cont).continuousOn
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after s ⟨hs.1, hs.2.le⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h2 : HasDerivAt (fun s ↦ (γ s).2) (planarField Da PeInv α q_e m n (γ s)).2 s :=
        hasDerivAt_snd_comp hγ
      exact h2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hin := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after s ⟨hs.1, hs.2.le⟩)
      have hγ := ODE.hasDerivAt_globalSolution V hK (1 / 2, w₀) s
      dsimp only [V, clampedPlanarField] at hγ
      rw [clampBox_of_mem (hγ_box_of_lens hin.1 hin.2.1).1 (hγ_box_of_lens hin.1 hin.2.1).2] at hγ
      have h2 : HasDerivAt (fun s ↦ (γ s).2) (planarField Da PeInv α q_e m n (γ s)).2 s :=
        hasDerivAt_snd_comp hγ
      rw [h2.deriv]
      dsimp only [planarField]
      exact (mul_neg_of_pos_of_neg hqDa (by linarith [hin.2.2.2])).le
  have hy_ge_half : 1 / 2 ≤ (γ t_star).1 := by
    have h1 := hy_anti (left_mem_Icc.mpr hts_neg.le) (right_mem_Icc.mpr hts_neg.le) hts_neg.le
    dsimp only at h1; rw [h0_eq] at h1; exact h1
  have hw_gt_lo : q_e / 2 < (γ t_star).2 := by
    have h1 := hw_anti (left_mem_Icc.mpr hts_neg.le) (right_mem_Icc.mpr hts_neg.le) hts_neg.le
    dsimp only at h1; rw [h0_eq] at h1; exact hw₀_gt.trans_le h1
  have hy_le1 : (γ t_star).1 ≤ 1 := by
    by_contra hgt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_neg.le
      (continuous_fst.comp hγ_cont).continuousOn
      ⟨by simp only [Function.comp_apply, h0_eq]; norm_num, (not_le.mp hgt).le⟩
    simp only [Function.comp_apply] at hs_eq
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_after s ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩)
    linarith [hin.1.2, hs_eq]
  have hw_leqe : (γ t_star).2 ≤ q_e := by
    by_contra hgt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' hts_neg.le
      (continuous_snd.comp hγ_cont).continuousOn
      ⟨by simp only [Function.comp_apply, h0_eq]; exact hw₀_lt.le, (not_le.mp hgt).le⟩
    simp only [Function.comp_apply] at hs_eq
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_after s ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩)
    linarith [hin.2.1.2, hs_eq]
  have hf1_ge0 : 0 ≤ (γ t_star).2 - q_e * (γ t_star).1 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hts_neg.le hcont_f1.continuousOn
      ⟨(not_le.mp hlt).le, by rw [h0_eq]; linarith⟩
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_after s ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩)
    linarith [hin.2.2.1]
  have hf2_ge0 : 0 ≤ lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by
    by_contra hlt
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hts_neg.le hcont_f2.continuousOn
      ⟨(not_le.mp hlt).le, by rw [h0_eq]; exact hQ₀.le⟩
    have hs_ne : s ≠ t_star := fun h ↦ by linarith [h ▸ hs_eq]
    have hin := (inTrappingLens_iff _ _ _ _ _).mp
      (h_in_after s ⟨lt_of_le_of_ne hs_mem.1 hs_ne.symm, hs_mem.2⟩)
    unfold lensPolyQ at hs_eq
    linarith [hin.2.2.2]
  have hy_lt1 : (γ t_star).1 < 1 := by
    refine lt_of_le_of_ne hy_le1 fun hy1 ↦ ?_
    have hw_ge_qe : q_e ≤ (γ t_star).2 := by linarith [hy1 ▸ hf1_ge0]
    exact h_eq_one_unique t_star (Prod.ext hy1 (le_antisymm hw_leqe hw_ge_qe))
  have hw_lt_qe : (γ t_star).2 < q_e := by
    refine lt_of_le_of_ne hw_leqe fun hwq ↦ ?_
    have hQ_neg := lensPolyQ_neg_at_qe hα0 hα1 hq0 hq1 hm hsips
      (by linarith : 0 < (γ t_star).1) hy_lt1
    rw [hwq] at hf2_ge0
    linarith
  have hbox_ts_pt : (γ t_star).1 ∈ Icc (-1 : ℝ) 2 ∧ (γ t_star).2 ∈ Icc (-1 : ℝ) 2 :=
    hγ_box_of_lens ⟨by linarith, hy_lt1⟩ ⟨by linarith, hw_lt_qe⟩
  by_cases hf1_zero : (γ t_star).2 - q_e * (γ t_star).1 = 0
  · have hQ_ts_pos : 0 < lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by
      have hw_eq : (γ t_star).2 = q_e * (γ t_star).1 := by linarith
      rw [hw_eq, lensPolyQ_at_qey m n hq0.ne']
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
        (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips (by linarith) hy_lt1)
    have hd_ts := deriv_sub_qey_along_clamped m n hK (1 / 2, w₀) t_star hbox_ts_pt
    have hd_neg : -(q_e + Da) * lensPolyQ α m n (γ t_star).1 (γ t_star).2 -
        q_e * (1 / (PeInv * (q_e + Da)) * (q_e * (γ t_star).1 - (γ t_star).2)) < 0 := by
      have : q_e * (γ t_star).1 - (γ t_star).2 = 0 := by linarith
      rw [this, mul_zero, mul_zero, sub_zero]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) hQ_ts_pos
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ts).mono_left
      (nhdsWithin_mono t_star fun x (hx : x ∈ Ioi t_star) ↦ ne_of_gt hx)
    have hne : (𝓝[>] t_star).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨u, ⟨hsl_neg, hu_gt⟩, hu_lt0⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds hts_neg))).exists
    rw [slope_def_field] at hsl_neg
    have hfu_neg : (γ u).2 - q_e * (γ u).1 < 0 := by
      have hnum := (div_neg_iff.mp hsl_neg).resolve_left
        (fun h ↦ (sub_pos.mpr hu_gt).not_gt h.2) |>.1
      linarith
    have hin_u := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after u ⟨hu_gt, hu_lt0.le⟩)
    exact hin_u.2.2.1.not_gt hfu_neg
  · have hf2_zero : lensPolyQ α m n (γ t_star).1 (γ t_star).2 = 0 := by
      refine le_antisymm ?_ hf2_ge0
      by_contra hpos2
      refine hts_mem.2 ((inTrappingLens_iff _ _ _ _ _).mpr ?_)
      exact ⟨⟨by linarith, hy_lt1⟩, ⟨by linarith, hw_lt_qe⟩,
        lt_of_le_of_ne hf1_ge0 (Ne.symm hf1_zero), not_le.mp hpos2⟩
    have hd_ts := deriv_lensPolyQ_along_clamped m n hK (1 / 2, w₀) t_star hbox_ts_pt
    dsimp only at hd_ts
    have hv2_ts : (planarField Da PeInv α q_e m n (γ t_star)).2 = 0 := by
      dsimp only [planarField]
      have : (1 - α) * (γ t_star).2 ^ n - α * (γ t_star).1 ^ m * (1 - (γ t_star).2) ^ n =
          -lensPolyQ α m n (γ t_star).1 (γ t_star).2 := by unfold lensPolyQ; ring
      rw [this, hf2_zero, neg_zero, mul_zero]
    have hv1_ts : (planarField Da PeInv α q_e m n (γ t_star)).1 < 0 := by
      dsimp only [planarField]
      have hf1_pos : 0 < (γ t_star).2 - q_e * (γ t_star).1 :=
        lt_of_le_of_ne hf1_ge0 (Ne.symm hf1_zero)
      exact mul_neg_of_pos_of_neg hc1_pos (by linarith)
    rw [hv2_ts] at hd_ts
    simp only [neg_zero, mul_zero, add_zero, sub_zero] at hd_ts
    have hd_neg : α * ((m : ℝ) * (γ t_star).1 ^ (m - 1) *
        (planarField Da PeInv α q_e m n (γ t_star)).1) * (1 - (γ t_star).2) ^ n < 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (m : ℝ) * (γ t_star).1 ^ (m - 1) *
          (planarField Da PeInv α q_e m n (γ t_star)).1 < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hm_pos (pow_pos (by linarith) _)) hv1_ts
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα0 h1) (pow_pos (by linarith) n)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_ts).mono_left
      (nhdsWithin_mono t_star fun x (hx : x ∈ Ioi t_star) ↦ ne_of_gt hx)
    have hne : (𝓝[>] t_star).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨u, ⟨hsl_neg, hu_gt⟩, hu_lt0⟩ :=
      (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
        (nhdsWithin_le_nhds (Iio_mem_nhds hts_neg))).exists
    rw [slope_def_field] at hsl_neg
    have hfu_neg : lensPolyQ α m n (γ u).1 (γ u).2 < 0 := by
      have hnum := (div_neg_iff.mp hsl_neg).resolve_left
        (fun h ↦ (sub_pos.mpr hu_gt).not_gt h.2) |>.1
      linarith
    have hin_u := (inTrappingLens_iff _ _ _ _ _).mp (h_in_after u ⟨hu_gt, hu_lt0.le⟩)
    exact hin_u.2.2.2.not_gt hfu_neg


end PlanarShooting

end Papers.arxiv_2507_16404
