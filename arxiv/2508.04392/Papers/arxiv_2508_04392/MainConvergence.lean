module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lunji Song, Zilan Cheng, Juan Diego
   Toscano, Li-Lian Wang, "Explicit Construction of Approximate Kolmogorov Superpositions with
   C2 Smoothness", arXiv:2508.04392, https://arxiv.org/abs/2508.04392. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2508_04392.OuterApproximation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Approximation Convergence, Two-Block Ansatz, and Singular Benchmark (Section 4)

Formalization of Theorem 4.1 (`MainResult`), the two-block network ansatz error splitting
(Eqs. (4.14)–(4.15)), and the singular `α`-Hölder benchmark (Eq. (4.13))
from Section 4 of *Explicit Construction of Approximate Kolmogorov Superpositions with C2
Smoothness* (`arXiv:2508.04392v2`) under standard Lean axioms.

## Main declarations

* `exactMainErrorConst`, `interiorErrorConst`, `stripErrorConst`: explicit error bound constants on
  `exactInteriorCube d N`, `interiorCube d N`, and `stripCube d N`.
* `dist_le_sqrt_mul_of_coord_le`, `dist_hypercubeCenter_update`, `dist_le_sqrt_of_mem_unitCube`,
  `dist_hypercubeCenter_rowMajor_succ_le`: Euclidean distance bounds (Eq. (4.9),
  Eq. (4.10)).
* `approxKST_error_*`, `approxKST_supError_*`, `approxKST_supError_tendsto_*`: pointwise, `L^∞`
  supremum, and `N → ∞` convergence on `exactInteriorCube`, `interiorCube`, and `stripCube`.
* `twoBlockSuperposition`, `twoBlockSuperposition_error_le`, `twoBlockSuperposition_supError_le`:
  two-block approximator `f_N^Θ` and error decomposition (Eqs. (4.14)–(4.15)).
* `singularShift`, `singularShift_mem_Icc`, `singularTestFun`, `singularTestFun_holderOnWith`,
  `cubeMidpoint`, `singularTestFun_approxKST_error`: `α`-Hölder benchmark (Eq. (4.13)).

## Source correspondence

* Theorem 4.1 (`MainResult`, Eqs. (4.1)–(4.11)): `exactMainErrorConst`,
  `interiorErrorConst`, `stripErrorConst`, `approxKST_error_*`, `approxKST_supError_*`,
  `approxKST_supError_tendsto_*`.
* Section 4.2 (Eq. (4.13)): `singularShift`, `singularShift_mem_Icc`, `singularTestFun`,
  `singularTestFun_holderOnWith`, `singularTestFun_approxKST_error`.
* Section 4.3 (Eqs. (4.14)–(4.15)): `twoBlockSuperposition`,
  `twoBlockSuperposition_error_le`, `twoBlockSuperposition_supError_le`.

## Formalization Notes

Near the boundary of `[0, 1]^d`, relocated boundary centers (`c_q^{-1} = 0`, `c_q^{N-1} = 1`) have
cell width up to `(N - 1) δ` (Eq. (4.4)), adjacent spacing up to `(3 / 2) h`
(Eq. (4.6)), and row-wrap transitions when `x_1 < h` or `x_1 > 1 - h`. Thus
`exactMainErrorConst` (Eq. (4.2)) holds on `exactInteriorCube d N` (`4 ≤ N`), while
`interiorErrorConst` and `stripErrorConst` hold on `interiorCube d N` and `stripCube d N` (`2 ≤ N`).
In Eq. (4.9), the carry center distance is at most `√((d - 1) + ((3 / 2) h)²)`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_04392

open Filter Set
open scoped NNReal Topology

/-! ### Error bound constants (Eq. (4.2)) and asymptotics -/

/-- Exact error bound constant from Eq. (4.2) on `exactInteriorCube d N`. -/
@[nolint defsWithUnderscore]
noncomputable def exactMainErrorConst (d N : ℕ) (α c : ℝ) : ℝ :=
  (1 + (d : ℝ) ^ (α / 2) / 2 ^ α + 2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) *
    (c / (N : ℝ) ^ α)

theorem exactMainErrorConst_def : exactMainErrorConst = fun (d N : ℕ) (α c : ℝ) ↦
    (1 + (d : ℝ) ^ (α / 2) / 2 ^ α + 2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) *
      (c / (N : ℝ) ^ α) := by rfl

@[simp] theorem exactMainErrorConst_apply (d N : ℕ) (α c : ℝ) : exactMainErrorConst d N α c =
    (1 + (d : ℝ) ^ (α / 2) / 2 ^ α + 2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) *
      (c / (N : ℝ) ^ α) := by rfl

/-- Repaired error bound constant on `interiorCube d N = [h, 1 - h]^d`. -/
@[nolint defsWithUnderscore]
noncomputable def interiorErrorConst (d N : ℕ) (α c : ℝ) : ℝ :=
  ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) / 2 ^ α +
      2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α)

theorem interiorErrorConst_def : interiorErrorConst = fun (d N : ℕ) (α c : ℝ) ↦
    ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) / 2 ^ α +
        2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by rfl

@[simp] theorem interiorErrorConst_apply (d N : ℕ) (α c : ℝ) : interiorErrorConst d N α c =
    ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) / 2 ^ α +
        2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by rfl

/-- Repaired error bound constant on `stripCube d N = [h, 1 - h] × [0, 1]^{d - 1}`. -/
@[nolint defsWithUnderscore]
noncomputable def stripErrorConst (d N : ℕ) (α c : ℝ) : ℝ :=
  ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) + 2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) *
    (c / (N : ℝ) ^ α)

theorem stripErrorConst_def : stripErrorConst = fun (d N : ℕ) (α c : ℝ) ↦
    ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) +
        2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by rfl

@[simp] theorem stripErrorConst_apply (d N : ℕ) (α c : ℝ) : stripErrorConst d N α c =
    ((3 / 2 : ℝ) ^ α + (d : ℝ) ^ (α / 2) +
        2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by rfl

private lemma rpow_one_sub_mul_rpow {x α : ℝ} (hx : 0 < x) : x ^ (1 - α) * x ^ α = x := by
  rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

private lemma errorConst_form_tendsto_zero (K₁ K₂ α c : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ ↦ (K₁ + K₂ / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α)) atTop (𝓝 0) := by
  have hpow1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  have hpow2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  have hsum : Tendsto
      (fun N : ℕ ↦ K₁ * c * (N : ℝ) ^ (-α) + K₂ * c * (N : ℝ) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using (hpow1.const_mul (K₁ * c)).add (hpow2.const_mul (K₂ * c))
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_inv : (N : ℝ) ^ (-1 : ℝ) = ((N : ℝ) ^ (1 - α))⁻¹ * ((N : ℝ) ^ α)⁻¹ := by
    rw [Real.rpow_neg_one]; conv_lhs => rw [← rpow_one_sub_mul_rpow (α := α) hNpos]
    rw [mul_inv]
  rw [Real.rpow_neg hNpos.le, hN_inv]; simp only [div_eq_mul_inv]; ring

/-! ### Euclidean distance bounds on `EuclideanSpace ℝ (Fin d)` -/

/-- Coordinatewise `ℓ^∞`-to-`ℓ^2` distance bound `dist x y ≤ √d * B` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem dist_le_sqrt_mul_of_coord_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hcoord : ∀ p : Fin d, |x p - y p| ≤ B) :
    dist x y ≤ Real.sqrt (d : ℝ) * B := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt
    ((Finset.sum_le_sum (g := fun _ : Fin d ↦ B ^ 2) fun p _ ↦ ?_).trans_eq (by simp))
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2

/-- Updating a single coordinate `p0` of `j` changes `hypercubeCenter N q j` by the 1D center
spacing `|centerCoord N q v - centerCoord N q (j p0)|`. -/
theorem dist_hypercubeCenter_update {d : ℕ} (N q : ℕ) (j : Fin d → ℤ) (p0 : Fin d) (v : ℤ) :
    dist (hypercubeCenter N q (Function.update j p0 v)) (hypercubeCenter N q j) =
      |centerCoord N q v - centerCoord N q (j p0)| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Finset.sum_eq_single p0]
  · simp only [PiLp.sub_apply, hypercubeCenter_apply, Function.update_self, Real.norm_eq_abs]
    exact Real.sqrt_sq (abs_nonneg _)
  · intro p _ hp; simp [hp]
  · intro hp0; exact absurd (Finset.mem_univ p0) hp0

/-- Diameter bound `dist x y ≤ √d` on `unitCube d` (Eq. (4.10)). -/
theorem dist_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    dist x y ≤ Real.sqrt (d : ℝ) := by
  have hx' := mem_unitCube_iff.mp hx; have hy' := mem_unitCube_iff.mp hy
  simpa only [mul_one] using dist_le_sqrt_mul_of_coord_le zero_le_one fun p ↦
    abs_le.mpr ⟨by linarith [(hx' p).1, (hy' p).2], by linarith [(hx' p).2, (hy' p).1]⟩

/-- Sharp Euclidean distance bound between consecutive row-major hypercube centers
(Eq. (4.9) repaired for relocated boundary centers). -/
theorem dist_hypercubeCenter_rowMajor_succ_le {d N q : ℕ} (hd : 1 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {k : ℕ} (hk : k + 1 < (N + 1) ^ d) :
    dist (hypercubeCenter N q (rowMajorTuple d N ⟨k, by omega⟩))
      (hypercubeCenter N q (rowMajorTuple d N ⟨k + 1, hk⟩)) ≤
      Real.sqrt (((d : ℝ) - 1) + ((3 / 2 : ℝ) * gridStep N) ^ 2) := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hd)
  rcases exists_rowMajor_carry (d := d) hk with ⟨p0, hp0_hi, _, hp0_eq, _⟩
  let j := rowMajorTuple d N ⟨k, by omega⟩; let j' := rowMajorTuple d N ⟨k + 1, hk⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  have hp0_step := centerCoord_succ_sub_bounds hN hq1 hqN
    (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩ p0).1 hp0_hi
  have hp0_sq : ‖(hypercubeCenter N q j - hypercubeCenter N q j') p0‖ ^ 2 ≤
      ((3 / 2 : ℝ) * gridStep N) ^ 2 := by
    rw [PiLp.sub_apply, hypercubeCenter_apply, hypercubeCenter_apply, Real.norm_eq_abs,
      abs_sub_comm]
    change |centerCoord N q (j' p0) - centerCoord N q (j p0)| ^ 2 ≤ _
    dsimp only [j, j']; rw [hp0_eq, abs_of_pos hp0_step.1]
    exact pow_le_pow_left₀ hp0_step.1.le hp0_step.2 2
  have hrest : (∑ r ∈ Finset.univ.erase p0,
      ‖(hypercubeCenter N q j - hypercubeCenter N q j') r‖ ^ 2) ≤ (d : ℝ) - 1 := by
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (1 : ℝ)) fun r _ ↦ ?_).trans_eq
      (by simp [hd_sub])
    have hb := corner_and_center_bounds hN hq1 hqN (rowMajorTuple_mem_Icc d N ⟨k, by omega⟩ r)
    have hb' := corner_and_center_bounds hN hq1 hqN (rowMajorTuple_mem_Icc d N ⟨k + 1, hk⟩ r)
    rw [PiLp.sub_apply, hypercubeCenter_apply, hypercubeCenter_apply, Real.norm_eq_abs]
    have habs : |centerCoord N q (j r) - centerCoord N q (j' r)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hb.1, hb.2.1, hb'.2.2.1, hb'.2.2.2],
        by linarith [hb.2.2.1, hb.2.2.2, hb'.1, hb'.2.1]⟩
    simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith

/-! ### Repaired Theorem 4.1 (`MainResult`): pointwise, `sSup`, and `Tendsto` forms -/

private lemma sqrt_rpow_eq {x α : ℝ} (hx : 0 ≤ x) : (Real.sqrt x) ^ α = x ^ (α / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, show (1 / 2 : ℝ) * α = α / 2 by ring]

private lemma gap_sum_rearrange {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (α c : ℝ) :
    (d : ℝ) * (2 * c * (d : ℝ) ^ (α / 2) / (N : ℝ)) =
      (2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hd_mul : (d : ℝ) * (d : ℝ) ^ (α / 2) = (d : ℝ) ^ (α / 2 + 1) := by
    rw [Real.rpow_add hd_pos (α / 2) 1, Real.rpow_one, mul_comm]
  calc (d : ℝ) * (2 * c * (d : ℝ) ^ (α / 2) / (N : ℝ))
      = (2 * ((d : ℝ) * (d : ℝ) ^ (α / 2)) * c) / ((N : ℝ) ^ (1 - α) * (N : ℝ) ^ α) := by
        rw [rpow_one_sub_mul_rpow (α := α) hN_pos, mul_div_assoc']; ring
    _ = (2 * (d : ℝ) ^ (α / 2 + 1) / (N : ℝ) ^ (1 - α)) * (c / (N : ℝ) ^ α) := by
        rw [hd_mul, div_mul_div_comm]

private lemma holder_abs_sub_le {d : ℕ} {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderOnWith c α f (unitCube d)) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) {B : ℝ} (hB : dist x y ≤ B) :
    |f x - f y| ≤ (c : ℝ) * B ^ (α : ℝ) := by
  simpa only [Real.dist_eq] using hf.dist_le_of_le hx hy hB

private lemma sub_one_mul_gridGap_le_inv {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) - 1) * gridGap N ≤ 1 / (N : ℝ) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hNδ : (N : ℝ) * gridGap N = 1 / (N : ℝ) := by rw [gridGap_apply]; field_simp [hNne]
  linarith [gridGap_pos hN]

private lemma gridStep_lt_one_of_two_le {N : ℕ} (hN : 2 ≤ N) : gridStep N < 1 := by
  rw [gridStep_apply, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
  exact_mod_cast (by omega : 1 < N)

private lemma center_mem_unitCube {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {j : Fin d → ℤ} (hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) :
    hypercubeCenter N q j ∈ unitCube d :=
  (hypercubeCenter_mem_unitCube hN hq1 hqN hj).2 (hypercubeCenter_mem_unitCube hN hq1 hqN hj).1

private lemma abs_sampleSeq_succ_sub {d N q : ℕ} (hN : 1 ≤ N)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {m : ℕ} (hm : m + 1 < (N + 1) ^ d) :
    |sampleSeq d N f q ⟨m + 1, hm⟩ - sampleSeq d N f q ⟨m, by omega⟩| =
      |f (hypercubeCenter N q (rowMajorTuple d N ⟨m + 1, hm⟩)) -
        f (hypercubeCenter N q (rowMajorTuple d N ⟨m, by omega⟩))| / (N : ℝ) := by
  rw [sampleSeq_apply, sampleSeq_apply, sampledVal_apply, sampledVal_apply, ← sub_div, abs_div,
    abs_of_pos (by exact_mod_cast hN : (0 : ℝ) < N)]

private lemma covered_level_error_le {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderOnWith c α f (unitCube d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx_strip : x ∈ stripCube d N) {j : Fin d → ℤ} (hj_act : ∀ p, j p ∈ activeIndexSet N q)
    (hx_cell : x ∈ hypercubeSet N q j) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrad : dist x (hypercubeCenter N q j) ≤ B / (N : ℝ))
    (hstep : ∀ v : ℤ, (v = j ⟨0, by omega⟩ - 1 ∨ v = j ⟨0, by omega⟩ + 1) →
      dist (hypercubeCenter N q (Function.update j ⟨0, by omega⟩ v))
        (hypercubeCenter N q j) ≤ A / (N : ℝ)) :
    |f x / (N : ℝ) - outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
        (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)| ≤
      ((c : ℝ) / (N : ℝ)) * ((A ^ (α : ℝ) + B ^ (α : ℝ)) / (N : ℝ) ^ (α : ℝ)) := by
  let p0 : Fin d := ⟨0, by omega⟩
  have hh0 := gridStep_pos (by omega : 1 ≤ N); have hh1 := gridStep_lt_one_of_two_le hN
  have hsep := ((mem_admissibleLambdaSet_iff d (gridStep N) (nuStar d (gridStep N))
    (lambdaStar d (gridStep N))).mp (lambdaStar_mem_admissibleLambdaSet hd hh0 hh1)).1
  have hmono := abscissaSeq_strictMono_star (q := q) hd hN hq1 hqN
  have hj : ∀ p, j p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1) :=
    fun p ↦ activeIndexSet_subset_Icc N q (hj_act p)
  have hx_unit := stripCube_subset_unitCube (by omega) hx_strip
  have hcj_unit := center_mem_unitCube hN hq1 hqN hj
  rcases index_mem_interior_of_mem_Icc_gridStep hN hq1 hqN (hj p0) ((mem_hypercubeSet_iff.mp
    hx_cell) p0) (by simpa [p0] using (mem_stripCube_iff.mp hx_strip) p0) with ⟨hj0_lo, hj0_hi⟩
  have hk_tuple := rowMajorTuple_rowMajorIndex (N := N) hj
  obtain ⟨v, hv_or, hv_icc, hob⟩ : ∃ v : ℤ, (v = j p0 - 1 ∨ v = j p0 + 1) ∧
      (∀ p, Function.update j p0 v p ∈ Icc (-1 : ℤ) ((N : ℤ) - 1)) ∧
      |f x / (N : ℝ) - outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
          (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)| ≤
        |f x - f (hypercubeCenter N q j)| / (N : ℝ) +
          |f (hypercubeCenter N q (Function.update j p0 v)) -
            f (hypercubeCenter N q j)| / (N : ℝ) := by
    rcases exists_same_row_piece_of_mem_hypercube hd hN (nuStar_pos hd hh0 hh1)
        (nuStar_lt_h hd hh0 hh1) hq1 hqN hsep hj hj0_lo hj0_hi hx_cell with
      ⟨_, hk_pos, ht_mem, hprev_eq⟩ | ⟨_, hk_succ, ht_mem, hnext_eq⟩
    · have hk_lt : (rowMajorIndex d N j - 1) + 1 < (N + 1) ^ d := by
        have := rowMajorIndex_lt hj; omega
      have hfin_k : (⟨(rowMajorIndex d N j - 1) + 1, hk_lt⟩ : Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N j, rowMajorIndex_lt hj⟩ := Fin.ext (by dsimp; omega)
      have hob := abs_div_sub_outerFun_le_right (by omega : 1 ≤ N) hmono f x hk_lt
        (by simpa only [hfin_k] using ht_mem)
      rw [abs_sampleSeq_succ_sub (by omega) f hk_lt, hfin_k, hk_tuple, hprev_eq,
        abs_sub_comm (f (hypercubeCenter N q j))] at hob
      exact ⟨j p0 - 1, Or.inl rfl, hprev_eq ▸ rowMajorTuple_mem_Icc d N _, hob⟩
    · have hob := abs_div_sub_outerFun_le_left (by omega : 1 ≤ N) hmono f x hk_succ ht_mem
      have hfin_k : (⟨rowMajorIndex d N j, by omega⟩ : Fin ((N + 1) ^ d)) =
          ⟨rowMajorIndex d N j, rowMajorIndex_lt hj⟩ := rfl
      rw [abs_sampleSeq_succ_sub (by omega) f hk_succ, hfin_k, hk_tuple, hnext_eq] at hob
      exact ⟨j p0 + 1, Or.inr rfl, hnext_eq ▸ rowMajorTuple_mem_Icc d N _, hob⟩
  have hrad_f : |f x - f (hypercubeCenter N q j)| ≤
      (c : ℝ) * (B ^ (α : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
    rw [← Real.div_rpow hB (Nat.cast_nonneg N)]; exact holder_abs_sub_le hf hx_unit hcj_unit hrad
  have hstep_f : |f (hypercubeCenter N q (Function.update j p0 v)) - f (hypercubeCenter N q j)| ≤
      (c : ℝ) * (A ^ (α : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
    rw [← Real.div_rpow hA (Nat.cast_nonneg N)]
    exact holder_abs_sub_le hf (center_mem_unitCube hN hq1 hqN hv_icc) hcj_unit (hstep v hv_or)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact hob.trans ((add_le_add (div_le_div_of_nonneg_right hrad_f hNpos.le)
    (div_le_div_of_nonneg_right hstep_f hNpos.le)).trans_eq (by ring))

private lemma gap_level_error_le {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HolderOnWith c α f (unitCube d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx_unit : x ∈ unitCube d) :
    |f x / (N : ℝ) - outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
        (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)| ≤
      2 * (c : ℝ) * (d : ℝ) ^ ((α : ℝ) / 2) / (N : ℝ) := by
  have hh0 := gridStep_pos (by omega : 1 ≤ N); have hh1 := gridStep_lt_one_of_two_le hN
  have hsum : ∑ p : Fin d, lambdaStar d (gridStep N) p = 1 := sum_lambdaStar_eq_one hd (gridStep N)
  have ht_icc : kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x ∈
      Icc 0 1 := by
    rw [← hsum]; exact kolmogorovMap_mem_Icc hN (nuStar_pos hd hh0 hh1).le
      (nuStar_lt_h hd hh0 hh1).le (fun p ↦ (lambdaStar_pos hd hh0 hh1 p).le) q
      (mem_unitCube_iff.mp hx_unit)
  rcases exists_abscissa_piece (ν := nuStar d (gridStep N)) (q := q) (by omega : 1 ≤ d)
    (by omega : 1 ≤ N) hsum ht_icc with ⟨ℓ, hℓ, ht_mem⟩
  have hob := abs_div_sub_outerFun_le_left (by omega : 1 ≤ N)
    (abscissaSeq_strictMono_star (q := q) hd hN hq1 hqN) f x hℓ ht_mem
  rw [abs_sampleSeq_succ_sub (by omega) f hℓ] at hob
  have hc0 := center_mem_unitCube hN hq1 hqN (rowMajorTuple_mem_Icc d N ⟨ℓ, by omega⟩)
  have hc1 := center_mem_unitCube hN hq1 hqN (rowMajorTuple_mem_Icc d N ⟨ℓ + 1, hℓ⟩)
  have h1 : |f x - f (hypercubeCenter N q (rowMajorTuple d N ⟨ℓ, by omega⟩))| ≤
      (c : ℝ) * (d : ℝ) ^ ((α : ℝ) / 2) := by
    rw [← sqrt_rpow_eq (Nat.cast_nonneg d)]
    exact holder_abs_sub_le hf hx_unit hc0 (dist_le_sqrt_of_mem_unitCube hx_unit hc0)
  have h2 : |f (hypercubeCenter N q (rowMajorTuple d N ⟨ℓ + 1, hℓ⟩)) -
      f (hypercubeCenter N q (rowMajorTuple d N ⟨ℓ, by omega⟩))| ≤
      (c : ℝ) * (d : ℝ) ^ ((α : ℝ) / 2) := by
    rw [← sqrt_rpow_eq (Nat.cast_nonneg d)]
    exact holder_abs_sub_le hf hc1 hc0 (dist_le_sqrt_of_mem_unitCube hc1 hc0)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact hob.trans ((add_le_add (div_le_div_of_nonneg_right h1 hNpos.le)
    (div_le_div_of_nonneg_right h2 hNpos.le)).trans_eq (by ring))

private lemma approxKST_error_of_cell_bounds {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {x : EuclideanSpace ℝ (Fin d)} (hx_strip : x ∈ stripCube d N) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B)
    (hrad : ∀ q, 1 ≤ q → q ≤ N → ∀ j : Fin d → ℤ, (∀ p, j p ∈ activeIndexSet N q) →
      x ∈ hypercubeSet N q j → dist x (hypercubeCenter N q j) ≤ B / (N : ℝ))
    (hstep : ∀ q, 1 ≤ q → q ≤ N → ∀ j : Fin d → ℤ, (∀ p, j p ∈ activeIndexSet N q) →
      x ∈ hypercubeSet N q j → ∀ v : ℤ, (v = j ⟨0, by omega⟩ - 1 ∨ v = j ⟨0, by omega⟩ + 1) →
        dist (hypercubeCenter N q (Function.update j ⟨0, by omega⟩ v))
          (hypercubeCenter N q j) ≤ A / (N : ℝ)) :
    |f x - approxKST d N f x| ≤ (A ^ (α : ℝ) + B ^ (α : ℝ) +
        2 * (d : ℝ) ^ ((α : ℝ) / 2 + 1) / (N : ℝ) ^ (1 - (α : ℝ))) *
      ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
  have hx_unit := stripCube_subset_unitCube (by omega) hx_strip
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let err : ℕ → ℝ := fun q ↦
    |f x / (N : ℝ) - outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
      (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)|
  have hfx_sum : f x - approxKST d N f x = ∑ q ∈ Finset.Icc 1 N,
      (f x / (N : ℝ) - outerFun d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) f q
        (kolmogorovMap N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) q x)) := by
    rw [approxKST_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_div_cancel₀ _ hNne]
  rcases exists_covering_levels hN hx_unit with ⟨Q, hQ_sub, hgap_card, _, hQ_cov⟩
  have hQ_card : (Q.card : ℝ) ≤ N := by
    have hle := Finset.card_le_card hQ_sub
    rw [Nat.card_Icc, show N + 1 - 1 = N by omega] at hle; exact_mod_cast hle
  let M : ℝ := ((c : ℝ) / (N : ℝ)) * ((A ^ (α : ℝ) + B ^ (α : ℝ)) / (N : ℝ) ^ (α : ℝ))
  have hM_nn : 0 ≤ M := mul_nonneg (div_nonneg c.coe_nonneg hNpos.le)
    (div_nonneg (add_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
      (Real.rpow_nonneg hNpos.le _))
  have hQ_sum : (∑ q ∈ Q, err q) ≤
      (A ^ (α : ℝ) + B ^ (α : ℝ)) * ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
    refine ((Finset.sum_le_sum (g := fun _ ↦ M) fun q hq ↦ ?_).trans_eq (by simp)).trans
      ((mul_le_mul_of_nonneg_right hQ_card hM_nn).trans_eq (by dsimp [M]; field_simp [hNne]))
    rcases Finset.mem_Icc.mp (hQ_sub hq) with ⟨hq1, hqN⟩
    rcases hQ_cov q hq with ⟨j, hj_act, hx_cell⟩
    exact covered_level_error_le hd hN hq1 hqN hf hx_strip hj_act hx_cell hA hB
      (hrad q hq1 hqN j hj_act hx_cell) (hstep q hq1 hqN j hj_act hx_cell)
  let G : ℝ := 2 * (c : ℝ) * (d : ℝ) ^ ((α : ℝ) / 2) / (N : ℝ)
  have hG_nn : 0 ≤ G := by dsimp [G]; positivity
  have hgap_card' : ((Finset.Icc 1 N \ Q).card : ℝ) ≤ d := by exact_mod_cast hgap_card
  have hgap_sum : (∑ q ∈ Finset.Icc 1 N \ Q, err q) ≤
      (2 * (d : ℝ) ^ ((α : ℝ) / 2 + 1) / (N : ℝ) ^ (1 - (α : ℝ))) *
        ((c : ℝ) / (N : ℝ) ^ (α : ℝ)) := by
    refine ((Finset.sum_le_sum (g := fun _ ↦ G) fun q hq ↦ ?_).trans_eq (by simp)).trans
      ((mul_le_mul_of_nonneg_right hgap_card' hG_nn).trans_eq
        (gap_sum_rearrange (by omega) (by omega) (α : ℝ) (c : ℝ)))
    rcases Finset.mem_Icc.mp (Finset.mem_sdiff.mp hq).1 with ⟨hq1, hqN⟩
    exact gap_level_error_le hd hN hq1 hqN hf hx_unit
  have htri : |f x - approxKST d N f x| ≤ (∑ q ∈ Q, err q) + ∑ q ∈ Finset.Icc 1 N \ Q, err q := by
    rw [hfx_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by rw [add_comm, Finset.sum_sdiff hQ_sub])
  linarith

private lemma dist_center_le_interior {d N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {x : EuclideanSpace ℝ (Fin d)} (hx_int : x ∈ interiorCube d N) {j : Fin d → ℤ}
    (hj_act : ∀ p, j p ∈ activeIndexSet N q) (hx_cell : x ∈ hypercubeSet N q j) :
    dist x (hypercubeCenter N q j) ≤ (Real.sqrt (d : ℝ) / 2) / (N : ℝ) := by
  have hx_int' := mem_interiorCube_iff.mp hx_int; have hx_cell' := mem_hypercubeSet_iff.mp hx_cell
  refine (dist_le_sqrt_mul_of_coord_le (B := (1 / (N : ℝ)) / 2) (by positivity) fun p ↦ ?_).trans_eq
    (by ring)
  rcases index_mem_interior_of_mem_Icc_gridStep hN hq1 hqN
    (activeIndexSet_subset_Icc N q (hj_act p)) (hx_cell' p) (hx_int' p) with ⟨hj0, hjN2⟩
  rw [hypercubeCenter_apply]
  linarith [abs_sub_centerCoord_le_interior hN hj0 hjN2 (hx_cell' p),
    sub_one_mul_gridGap_le_inv (by omega : 1 ≤ N)]

private lemma dist_step_le_strip {d N q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) {x : EuclideanSpace ℝ (Fin d)} (hx_strip : x ∈ stripCube d N)
    {j : Fin d → ℤ} (hj_act : ∀ p, j p ∈ activeIndexSet N q) (hx_cell : x ∈ hypercubeSet N q j)
    {v : ℤ} (hv : v = j ⟨0, by omega⟩ - 1 ∨ v = j ⟨0, by omega⟩ + 1) :
    dist (hypercubeCenter N q (Function.update j ⟨0, by omega⟩ v)) (hypercubeCenter N q j) ≤
      (3 / 2 : ℝ) / (N : ℝ) := by
  let p0 : Fin d := ⟨0, by omega⟩
  rcases index_mem_interior_of_mem_Icc_gridStep hN hq1 hqN
    (activeIndexSet_subset_Icc N q (hj_act p0)) ((mem_hypercubeSet_iff.mp hx_cell) p0)
    (by simpa [p0] using (mem_stripCube_iff.mp hx_strip) p0) with ⟨hj0, hjN2⟩
  rw [dist_hypercubeCenter_update, show (3 / 2 : ℝ) / (N : ℝ) = (3 / 2) * gridStep N by
    rw [gridStep_apply]; ring]
  rcases hv with rfl | rfl
  · have hb := centerCoord_succ_sub_bounds hN hq1 hqN (j := j p0 - 1) (by omega) (by omega)
    rw [sub_add_cancel] at hb; rw [abs_sub_comm, abs_of_pos hb.1]; exact hb.2
  · have hb := centerCoord_succ_sub_bounds hN hq1 hqN (j := j p0) (by omega) hjN2
    rw [abs_of_pos hb.1]; exact hb.2

/-- **Theorem 4.1 (`MainResult`, exact constant Eq. (4.2) on `exactInteriorCube`)**: for
`2 ≤ d`, `4 ≤ N`, and any `(c, α)`-Hölder function `f` on `unitCube d`, the pointwise error on
`exactInteriorCube d N = [2h, 1 - 2h] × [h, 1 - h]^{d - 1}` is bounded by
`exactMainErrorConst d N α c`. -/
theorem approxKST_error_exactInteriorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ exactInteriorCube d N) :
    |f x - approxKST d N f x| ≤ exactMainErrorConst d N (α : ℝ) (c : ℝ) := by
  have hx_int := exactInteriorCube_subset_interiorCube (by omega) hx
  have hx_strip := interiorCube_subset_stripCube (by omega) hx_int
  refine (approxKST_error_of_cell_bounds hd (by omega) hf hx_strip zero_le_one
    (by positivity : 0 ≤ Real.sqrt (d : ℝ) / 2)
    (fun q hq1 hqN j hj_act hx_cell ↦
      dist_center_le_interior (by omega) hq1 hqN hx_int hj_act hx_cell)
    (fun q hq1 hqN j hj_act hx_cell v hv ↦ ?_)).trans_eq ?_
  · let p0 : Fin d := ⟨0, by omega⟩
    rcases index_mem_strict_interior_of_mem_Icc_two_gridStep hN hq1 hqN
      (activeIndexSet_subset_Icc N q (hj_act p0)) ((mem_hypercubeSet_iff.mp hx_cell) p0)
      (by simpa [p0] using (mem_exactInteriorCube_iff.mp hx) p0) with ⟨hj1, hjN3⟩
    rw [dist_hypercubeCenter_update]
    rcases hv with rfl | rfl
    · have hsp := centerCoord_succ_sub_interior (N := N) (q := q) (j := j p0 - 1)
        (by omega) (by omega)
      rw [sub_add_cancel] at hsp
      rw [abs_sub_comm, hsp, gridStep_apply, abs_of_nonneg (by positivity)]
    · rw [centerCoord_succ_sub_interior (by omega) hjN3, gridStep_apply,
        abs_of_nonneg (by positivity)]
  · rw [exactMainErrorConst_apply, Real.one_rpow, Real.div_rpow (Real.sqrt_nonneg _) zero_le_two,
      sqrt_rpow_eq (Nat.cast_nonneg d)]

/-- **Theorem 4.1 (`MainResult`, repaired on `interiorCube`)**: for `2 ≤ d`, `2 ≤ N`, and any
`(c, α)`-Hölder function `f` on `unitCube d`, the pointwise error on
`interiorCube d N = [h, 1 - h]^d` is bounded by `interiorErrorConst d N α c`. -/
theorem approxKST_error_interiorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interiorCube d N) :
    |f x - approxKST d N f x| ≤ interiorErrorConst d N (α : ℝ) (c : ℝ) := by
  have hx_strip := interiorCube_subset_stripCube (by omega) hx
  refine (approxKST_error_of_cell_bounds hd hN hf hx_strip (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (by positivity : 0 ≤ Real.sqrt (d : ℝ) / 2)
    (fun q hq1 hqN j hj_act hx_cell ↦ dist_center_le_interior hN hq1 hqN hx hj_act hx_cell)
    (fun q hq1 hqN j hj_act hx_cell _ hv ↦
      dist_step_le_strip hd hN hq1 hqN hx_strip hj_act hx_cell hv)).trans_eq ?_
  rw [interiorErrorConst_apply, Real.div_rpow (Real.sqrt_nonneg _) zero_le_two,
    sqrt_rpow_eq (Nat.cast_nonneg d)]

/-- **Theorem 4.1 (`MainResult`, repaired on `stripCube`)**: for `2 ≤ d`, `2 ≤ N`, and any
`(c, α)`-Hölder function `f` on `unitCube d`, the pointwise error on
`stripCube d N = [h, 1 - h] × [0, 1]^{d - 1}` is bounded by `stripErrorConst d N α c`. -/
theorem approxKST_error_stripCube {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ stripCube d N) :
    |f x - approxKST d N f x| ≤ stripErrorConst d N (α : ℝ) (c : ℝ) := by
  refine (approxKST_error_of_cell_bounds hd hN hf hx (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (Real.sqrt_nonneg (d : ℝ)) (fun q hq1 hqN j hj_act hx_cell ↦ ?_)
    (fun q hq1 hqN j hj_act hx_cell _ hv ↦
      dist_step_le_strip hd hN hq1 hqN hx hj_act hx_cell hv)).trans_eq ?_
  · refine (dist_le_sqrt_mul_of_coord_le (B := 1 / (N : ℝ)) (by positivity) fun p ↦ ?_).trans_eq
      (by ring)
    rw [hypercubeCenter_apply]
    exact (abs_sub_centerCoord_le hN hq1 hqN (activeIndexSet_subset_Icc N q (hj_act p))
      ((mem_hypercubeSet_iff.mp hx_cell) p)).trans (sub_one_mul_gridGap_le_inv (by omega))
  · rw [stripErrorConst_apply, sqrt_rpow_eq (Nat.cast_nonneg d)]

private lemma supError_bounds_of_pointwise {d N : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hne : S.Nonempty)
    (hpt : ∀ x ∈ S, |f x - approxKST d N f x| ≤ B) :
    0 ≤ sSup ((fun x ↦ |f x - approxKST d N f x|) '' S) ∧
      sSup ((fun x ↦ |f x - approxKST d N f x|) '' S) ≤ B := by
  have hbdd : BddAbove ((fun x ↦ |f x - approxKST d N f x|) '' S) :=
    ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx⟩
  rcases hne with ⟨x₀, hx₀⟩
  refine ⟨(abs_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩),
    csSup_le ⟨|f x₀ - approxKST d N f x₀|, x₀, hx₀, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hpt x hx

/-- `L^∞` supremum error bound on `exactInteriorCube d N` (`4 ≤ N`, Eq. (4.2)). -/
theorem approxKST_supError_exactInteriorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    sSup ((fun x ↦ |f x - approxKST d N f x|) '' exactInteriorCube d N) ≤
      exactMainErrorConst d N (α : ℝ) (c : ℝ) :=
  (supError_bounds_of_pointwise (exactInteriorCube_nonempty hN)
    (fun _ hx ↦ approxKST_error_exactInteriorCube hd hN hf hx)).2

/-- `L^∞` supremum error bound on `interiorCube d N` (`2 ≤ N`). -/
theorem approxKST_supError_interiorCube {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    sSup ((fun x ↦ |f x - approxKST d N f x|) '' interiorCube d N) ≤
      interiorErrorConst d N (α : ℝ) (c : ℝ) :=
  (supError_bounds_of_pointwise (interiorCube_nonempty hN)
    (fun _ hx ↦ approxKST_error_interiorCube hd hN hf hx)).2

/-- `L^∞` supremum error bound on `stripCube d N` (`2 ≤ N`). -/
theorem approxKST_supError_stripCube {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    sSup ((fun x ↦ |f x - approxKST d N f x|) '' stripCube d N) ≤
      stripErrorConst d N (α : ℝ) (c : ℝ) :=
  (supError_bounds_of_pointwise
    ((interiorCube_nonempty hN).mono (interiorCube_subset_stripCube (by omega)))
    (fun _ hx ↦ approxKST_error_stripCube hd hN hf hx)).2

private lemma supError_tendsto_of_bounds {d N₀ : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin d))} {B : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hne : ∀ N ≥ N₀, (S N).Nonempty)
    (hpt : ∀ N ≥ N₀, ∀ x ∈ S N, |f x - approxKST d N f x| ≤ B N) :
    Tendsto (fun N ↦ sSup ((fun x ↦ |f x - approxKST d N f x|) '' S N)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (supError_bounds_of_pointwise (hne N hN) (hpt N hN)).1
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (supError_bounds_of_pointwise (hne N hN) (hpt N hN)).2

/-- Uniform `L^∞` convergence `sSup_{exactInteriorCube d N} |f - f_N| → 0` as `N → ∞`. -/
theorem approxKST_supError_tendsto_exactInteriorCube {d : ℕ} (hd : 2 ≤ d) {c α : NNReal}
    (hα0 : 0 < α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    Tendsto (fun N : ℕ ↦ sSup ((fun x ↦ |f x - approxKST d N f x|) '' exactInteriorCube d N))
      atTop (𝓝 0) :=
  supError_tendsto_of_bounds (N₀ := 4)
    (errorConst_form_tendsto_zero (1 + (d : ℝ) ^ ((α : ℝ) / 2) / 2 ^ (α : ℝ))
      (2 * (d : ℝ) ^ ((α : ℝ) / 2 + 1)) (α : ℝ) (c : ℝ) (NNReal.coe_pos.mpr hα0))
    (fun _ hN ↦ exactInteriorCube_nonempty hN)
    (fun _ hN _ hx ↦ approxKST_error_exactInteriorCube hd hN hf hx)

/-- Uniform `L^∞` convergence `sSup_{interiorCube d N} |f - f_N| → 0` as `N → ∞`. -/
theorem approxKST_supError_tendsto_interiorCube {d : ℕ} (hd : 2 ≤ d) {c α : NNReal}
    (hα0 : 0 < α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    Tendsto (fun N : ℕ ↦ sSup ((fun x ↦ |f x - approxKST d N f x|) '' interiorCube d N))
      atTop (𝓝 0) :=
  supError_tendsto_of_bounds (N₀ := 2)
    (errorConst_form_tendsto_zero
      ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2) / 2 ^ (α : ℝ))
      (2 * (d : ℝ) ^ ((α : ℝ) / 2 + 1)) (α : ℝ) (c : ℝ) (NNReal.coe_pos.mpr hα0))
    (fun _ hN ↦ interiorCube_nonempty hN)
    (fun _ hN _ hx ↦ approxKST_error_interiorCube hd hN hf hx)

/-- Uniform `L^∞` convergence `sSup_{stripCube d N} |f - f_N| → 0` as `N → ∞`. -/
theorem approxKST_supError_tendsto_stripCube {d : ℕ} (hd : 2 ≤ d) {c α : NNReal}
    (hα0 : 0 < α) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d)) :
    Tendsto (fun N : ℕ ↦ sSup ((fun x ↦ |f x - approxKST d N f x|) '' stripCube d N))
      atTop (𝓝 0) :=
  supError_tendsto_of_bounds (N₀ := 2)
    (errorConst_form_tendsto_zero ((3 / 2 : ℝ) ^ (α : ℝ) + (d : ℝ) ^ ((α : ℝ) / 2))
      (2 * (d : ℝ) ^ ((α : ℝ) / 2 + 1)) (α : ℝ) (c : ℝ) (NNReal.coe_pos.mpr hα0))
    (fun _ hN ↦ (interiorCube_nonempty hN).mono (interiorCube_subset_stripCube (by omega)))
    (fun _ hN _ hx ↦ approxKST_error_stripCube hd hN hf hx)

/-! ### Two-block network ansatz (Eqs. (4.14)–(4.15), Section 4.3) -/

private lemma isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hcl : IsClosed (unitCube d) := by
    rw [show unitCube d = ⋂ p : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x p) ⁻¹' Icc 0 1 by
      ext x; simp [mem_unitCube_iff]]
    exact isClosed_iInter fun p ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ p)
  exact Metric.isCompact_of_isClosed_isBounded hcl
    (Metric.isBounded_iff.mpr ⟨Real.sqrt d, fun _ hx _ hy ↦ dist_le_sqrt_of_mem_unitCube hx hy⟩)

/-- Two-block network superposition `f_N^Θ` (Eq. (4.14)). -/
@[nolint defsWithUnderscore]
noncomputable def twoBlockSuperposition (d N : ℕ) (lam : Fin d → ℝ) (gTil : ℕ → ℝ → ℝ)
    (psiTil : Fin d → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, gTil q (∑ p : Fin d, lam p * psiTil p (x p))

theorem twoBlockSuperposition_def (d N : ℕ) : twoBlockSuperposition d N = fun lam gTil psiTil x ↦
    ∑ q ∈ Finset.Icc 1 N, gTil q (∑ p : Fin d, lam p * psiTil p (x p)) := by rfl

@[simp] theorem twoBlockSuperposition_apply (d N : ℕ) (lam : Fin d → ℝ) (gTil : ℕ → ℝ → ℝ)
    (psiTil : Fin d → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoBlockSuperposition d N lam gTil psiTil x =
      ∑ q ∈ Finset.Icc 1 N, gTil q (∑ p : Fin d, lam p * psiTil p (x p)) := by rfl

/-- Pointwise error splitting for `twoBlockSuperposition` via `approxKST` (Eq. (4.15)). -/
theorem twoBlockSuperposition_error_le {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    (lam : Fin d → ℝ) (gTil : ℕ → ℝ → ℝ) (psiTil : Fin d → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ exactInteriorCube d N) :
    |f x - twoBlockSuperposition d N lam gTil psiTil x| ≤
      exactMainErrorConst d N (α : ℝ) (c : ℝ) +
        |approxKST d N f x - twoBlockSuperposition d N lam gTil psiTil x| := by
  have hmain := approxKST_error_exactInteriorCube hd hN hf hx
  have htri := abs_add_le (f x - approxKST d N f x)
    (approxKST d N f x - twoBlockSuperposition d N lam gTil psiTil x)
  rw [sub_add_sub_cancel] at htri; linarith

/-- `L^∞` supremum error decomposition for `twoBlockSuperposition` on `exactInteriorCube d N`
for continuous ansatz functions `gTil q` and `psiTil p` (Eqs. (4.14)–(4.15)). -/
theorem twoBlockSuperposition_supError_le {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {c α : NNReal} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HolderOnWith c α f (unitCube d))
    (lam : Fin d → ℝ) {gTil : ℕ → ℝ → ℝ} (hgTil : ∀ q ∈ Finset.Icc 1 N, Continuous (gTil q))
    {psiTil : Fin d → ℝ → ℝ} (hpsiTil : ∀ p : Fin d, ContinuousOn (psiTil p) (Icc 0 1)) :
    sSup ((fun x ↦ |f x - twoBlockSuperposition d N lam gTil psiTil x|) ''
        exactInteriorCube d N) ≤
      exactMainErrorConst d N (α : ℝ) (c : ℝ) +
        sSup ((fun x ↦ |approxKST d N f x - twoBlockSuperposition d N lam gTil psiTil x|) ''
          exactInteriorCube d N) := by
  have htwo_cont : ContinuousOn (twoBlockSuperposition d N lam gTil psiTil) (unitCube d) := by
    rw [twoBlockSuperposition_def]
    refine continuousOn_finsetSum _ fun q hq ↦ (hgTil q hq).comp_continuousOn ?_
    refine continuousOn_finsetSum _ fun p _ ↦ continuousOn_const.mul ?_
    exact (hpsiTil p).comp (PiLp.continuous_apply 2 _ p).continuousOn fun x hx ↦
      (mem_unitCube_iff.mp hx) p
  have hdiff_cont : ContinuousOn
      (fun x ↦ |approxKST d N f x - twoBlockSuperposition d N lam gTil psiTil x|) (unitCube d) :=
    continuous_abs.comp_continuousOn
      ((approxKST_contDiff (by omega) f).continuous.continuousOn.sub htwo_cont)
  have hsub : exactInteriorCube d N ⊆ unitCube d :=
    (exactInteriorCube_subset_interiorCube (by omega)).trans
      (interiorCube_subset_unitCube (by omega))
  have hbdd := ((isCompact_unitCube d).bddAbove_image hdiff_cont).mono (image_mono hsub)
  refine csSup_le ((exactInteriorCube_nonempty hN).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  linarith [twoBlockSuperposition_error_le hd hN hf lam gTil psiTil hx, le_csSup hbdd ⟨x, hx, rfl⟩]

/-! ### Singular `α`-Hölder benchmark (Eq. (4.13), Section 4.2) -/

/-- Singular shift coordinate `x_p^0 = 0.31 + 0.42 p / (d - 1)` (0-indexed `p : Fin d`) from
Eq. (4.13). -/
@[nolint defsWithUnderscore]
noncomputable def singularShift (d : ℕ) (p : Fin d) : ℝ :=
  (31 : ℝ) / 100 + ((42 : ℝ) / 100) * (p.1 : ℝ) / ((d : ℝ) - 1)

theorem singularShift_def (d : ℕ) : singularShift d = fun p : Fin d ↦
    (31 : ℝ) / 100 + ((42 : ℝ) / 100) * (p.1 : ℝ) / ((d : ℝ) - 1) := by rfl

@[simp] theorem singularShift_apply (d : ℕ) (p : Fin d) : singularShift d p =
    (31 : ℝ) / 100 + ((42 : ℝ) / 100) * (p.1 : ℝ) / ((d : ℝ) - 1) := by rfl

/-- For `2 ≤ d`, each singular center coordinate `singularShift d p` lies in `[0.31, 0.73]`
(inside `(0, 1)`, with `(d : ℝ) - 1 ≥ 1 > 0`). -/
theorem singularShift_mem_Icc {d : ℕ} (hd : 2 ≤ d) (p : Fin d) :
    singularShift d p ∈ Icc ((31 : ℝ) / 100) ((73 : ℝ) / 100) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hp_le : (p.1 : ℝ) ≤ (d : ℝ) - 1 := by
    linarith [show (p.1 : ℝ) + 1 ≤ d by exact_mod_cast p.2]
  rw [singularShift_apply]
  have hdiv : ((42 : ℝ) / 100) * (p.1 : ℝ) / ((d : ℝ) - 1) ≤ 42 / 100 := by
    rw [div_le_iff₀ hd1]; linarith
  exact ⟨le_add_of_nonneg_right (div_nonneg (by positivity) hd1.le), by linarith⟩

/-- Singular `α`-Hölder benchmark `f(x) = sin(∑_p |x_p - x_p^0|^α)` (Eq. (4.13)). -/
@[nolint defsWithUnderscore]
noncomputable def singularTestFun (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sin (∑ p : Fin d, |x p - singularShift d p| ^ α)

theorem singularTestFun_def (d : ℕ) : singularTestFun d = fun α x ↦
    Real.sin (∑ p : Fin d, |x p - singularShift d p| ^ α) := by rfl

@[simp] theorem singularTestFun_apply (d : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    singularTestFun d α x = Real.sin (∑ p : Fin d, |x p - singularShift d p| ^ α) := by rfl

private lemma rpow_sub_rpow_le {a b r : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : a ^ r - b ^ r ≤ (a - b) ^ r := by
  rcases eq_or_lt_of_le (hb0.trans hba) with ha0 | ha_pos
  · rw [← ha0, show b = 0 by linarith, sub_zero, Real.zero_rpow hr0.ne', sub_self]
  · let t : ℝ := b / a
    have ht0 : 0 ≤ t := div_nonneg hb0 ha_pos.le; have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hba
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.self_le_rpow_of_le_one ht0 ht1 hr1,
        Real.self_le_rpow_of_le_one h1t0 (by linarith) hr1] : 1 ≤ t ^ r + (1 - t) ^ r)
      (Real.rpow_nonneg ha_pos.le r)
    have hbt : b = t * a := (div_mul_cancel₀ b ha_pos.ne').symm
    have habt : a - b = (1 - t) * a := by rw [hbt]; ring
    rw [one_mul, add_mul, ← Real.mul_rpow ht0 ha_pos.le, ← Real.mul_rpow h1t0 ha_pos.le,
      ← hbt, ← habt] at hmul
    linarith

private lemma abs_rpow_sub_rpow_le {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : |u ^ r - v ^ r| ≤ |u - v| ^ r := by
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv hvu hr0.le)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]; exact rpow_sub_rpow_le hv hvu hr0 hr1
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hu huv hr0.le)),
      abs_of_nonneg (sub_nonneg.mpr huv)]; exact rpow_sub_rpow_le hu huv hr0 hr1

private lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (C := 1) (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one z) (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma abs_coord_sub_le_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (p : Fin d) :
    |x p - y p| ≤ dist x y := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (x p - y p))]
  refine Real.sqrt_le_sqrt ?_
  rw [show |x p - y p| ^ 2 = ‖(x - y) p‖ ^ 2 by rw [PiLp.sub_apply, Real.norm_eq_abs]]
  exact Finset.single_le_sum (f := fun q : Fin d ↦ ‖(x - y) q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)

/-- The singular benchmark `singularTestFun d α` is `(d, α)`-Hölder on `unitCube d` for
`0 < α ≤ 1` (Eq. (4.13)). -/
theorem singularTestFun_holderOnWith {d : ℕ} {α : NNReal} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HolderOnWith (d : NNReal) α (singularTestFun d (α : ℝ)) (unitCube d) := by
  have hr0 : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα0; have hr1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  intro x _ y _
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg (d : NNReal))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, singularTestFun_apply, singularTestFun_apply]
  refine (abs_sin_sub_sin_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ : Fin d ↦ dist x y ^ (α : ℝ)) fun p _ ↦ ?_).trans_eq (by simp))
  have h1 := abs_rpow_sub_rpow_le (abs_nonneg (x p - singularShift d p))
    (abs_nonneg (y p - singularShift d p)) hr0 hr1
  have h2 : |(|x p - singularShift d p| - |y p - singularShift d p|)| ≤ dist x y := by
    have htri := abs_abs_sub_abs_le_abs_sub (x p - singularShift d p) (y p - singularShift d p)
    rw [show (x p - singularShift d p) - (y p - singularShift d p) = x p - y p by ring] at htri
    exact htri.trans (abs_coord_sub_le_dist x y p)
  exact h1.trans (Real.rpow_le_rpow (abs_nonneg _) h2 hr0.le)

/-- Center point `(1/2, …, 1/2)` of `unitCube d`. -/
@[nolint defsWithUnderscore]
noncomputable def cubeMidpoint (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)

theorem cubeMidpoint_def (d : ℕ) :
    cubeMidpoint d = WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ) := by rfl

@[simp] theorem cubeMidpoint_apply (d : ℕ) (p : Fin d) : cubeMidpoint d p = 1 / 2 := by rfl

/-- The midpoint `(1/2, …, 1/2)` belongs to `exactInteriorCube d N` whenever `4 ≤ N`. -/
theorem cubeMidpoint_mem_exactInteriorCube {d N : ℕ} (hN : 4 ≤ N) :
    cubeMidpoint d ∈ exactInteriorCube d N := by
  refine mem_exactInteriorCube_iff.mpr fun p ↦ ?_
  have hh_le : gridStep N ≤ 1 / 4 := by
    rw [gridStep_apply]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hh_pos := gridStep_pos (by omega : 1 ≤ N)
  split_ifs <;> exact ⟨by simp only [cubeMidpoint_apply]; linarith,
    by simp only [cubeMidpoint_apply]; linarith⟩

/-- Concrete instantiation of Theorem 4.1 on `singularTestFun` (Eq. (4.13)), together
with explicit membership `cubeMidpoint d ∈ exactInteriorCube d N` for `4 ≤ N`. -/
theorem singularTestFun_approxKST_error {d N : ℕ} (hd : 2 ≤ d) (hN : 4 ≤ N)
    {α : NNReal} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    cubeMidpoint d ∈ exactInteriorCube d N ∧
      (∀ x ∈ exactInteriorCube d N,
        |singularTestFun d (α : ℝ) x - approxKST d N (singularTestFun d (α : ℝ)) x| ≤
          exactMainErrorConst d N (α : ℝ) (d : ℝ)) ∧
      (∀ x ∈ stripCube d N,
        |singularTestFun d (α : ℝ) x - approxKST d N (singularTestFun d (α : ℝ)) x| ≤
          stripErrorConst d N (α : ℝ) (d : ℝ)) := by
  have hf := singularTestFun_holderOnWith (d := d) hα0 hα1
  exact ⟨cubeMidpoint_mem_exactInteriorCube hN,
    fun _ hx ↦ by simpa using approxKST_error_exactInteriorCube hd hN hf hx,
    fun _ hx ↦ by simpa using approxKST_error_stripCube hd (by omega) hf hx⟩

end Papers.arxiv_2508_04392

end
