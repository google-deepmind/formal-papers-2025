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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Unrepaired Boundary and Ordering Claims

Concrete counterexamples on canonical carriers (`EuclideanSpace ℝ (Fin d)`, `HolderOnWith`,
`fullCornerSeq`, `sampleSeq`, `outerFun`, and `approxKST`) documenting the boundary-cell and
row-wrap hypotheses noted in `README.md#formalization-notes` for *Explicit Construction of
Approximate Kolmogorov Superpositions with C2 Smoothness* (`arXiv:2508.04392v2`) under standard
Lean axioms.

## Main declarations

* `fullCornerSeq_one_zero_eq_one`, `not_strictMono_fullCornerSeq_one`,
  `fullCornerSeq_last_end_eq`, `not_strictMono_fullCornerSeq_last`,
  `not_strictMono_fullCornerSeq_star`: endpoint coincidences in `fullCornerSeq` at `q = 1, N`
  (Eq. (3.12), Lemma 3.1).
* `firstCoordFun`, `firstCoordFun_contDiff`, `firstCoordFun_contDiffOn`,
  `firstCoordFun_holderOnWith`: smooth `1`-Lipschitz projection `x ↦ x 0` on `unitCube 2`.
* `counterexample_oscf2`: boundary hypercube point exceeding Eq. (4.4).
* `counterexample_bqjest_same_row`, `counterexample_bqjest_cross_row`, `counterexample_cqi_est`:
  adjacent sampled jumps and carry center distance exceeding Eq. (4.6) and Eq. (4.9).
* `approxKST_boundary_error_ge`, `counterexample_term1_44`, `counterexample_unpatched_theorem_4_1`,
  `bddAbove_approxKST_error_unitCube`, `not_tendsto_approxKST_sup_unitCube`: uniform `Ω(1)` error
  at `(0, gridStep N) ∈ unitCube 2` for `N ≥ 12`, refuting Eq. (4.7), unpatched
  Eq. (4.2) on `unitCube 2`, and uniform convergence on `unitCube 2` as `N → ∞`.
-/

public section

namespace Papers.arxiv_2508_04392

open Set
open scoped ContDiff

private lemma two_mul_pow_pos (d N : ℕ) : 2 ≤ 2 * (N + 1) ^ d := by
  have h1 : 1 ≤ (N + 1) ^ d := Nat.one_le_pow d (N + 1) (Nat.succ_pos N)
  omega

private lemma gridStep_lt_one_of_two_le {N : ℕ} (hN : 2 ≤ N) : gridStep N < 1 := by
  rw [gridStep_apply, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
  exact_mod_cast (by omega : 1 < N)

/-! ### Full-grid corner sequence endpoints (Eq. (3.12), Lemma 3.1) -/

/-- At level `q = 1`, the first two entries of `fullCornerSeq` both vanish for `1 ≤ N`. -/
theorem fullCornerSeq_one_zero_eq_one {d N : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin d → ℝ) :
    fullCornerSeq d N ν lam 1 ⟨0, by have := two_mul_pow_pos d N; omega⟩ = 0 ∧
      fullCornerSeq d N ν lam 1 ⟨1, by have := two_mul_pow_pos d N; omega⟩ = 0 := by
  have hnot : (-1 : ℤ) ≠ (N : ℤ) - 1 := by omega
  have hk0 : (⟨0 / 2, by have := two_mul_pow_pos d N; omega⟩ : Fin ((N + 1) ^ d)) =
      ⟨0, pow_pos (Nat.succ_pos N) d⟩ := Fin.ext rfl
  have hk1 : (⟨1 / 2, by have := two_mul_pow_pos d N; omega⟩ : Fin ((N + 1) ^ d)) =
      ⟨0, pow_pos (Nat.succ_pos N) d⟩ := Fin.ext rfl
  exact ⟨by simp [fullCornerSeq_apply, hk0, mappedLowerCorner_apply, innerFun_zero],
    by simp [fullCornerSeq_apply, hk1, mappedUpperCorner_apply, hnot, gridT_apply, innerFun_zero]⟩

/-- At level `q = 1`, `fullCornerSeq` on `[-1, N - 1]^d` is never strictly increasing (`1 ≤ N`). -/
theorem not_strictMono_fullCornerSeq_one {d N : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin d → ℝ) :
    ¬ StrictMono (fullCornerSeq d N ν lam 1) := by
  intro hmono
  rcases fullCornerSeq_one_zero_eq_one (d := d) hN ν lam with ⟨h0, h1⟩
  have hlt := hmono (show (⟨0, by have := two_mul_pow_pos d N; omega⟩ : Fin (2 * (N + 1) ^ d)) <
    ⟨1, by have := two_mul_pow_pos d N; omega⟩ from Nat.zero_lt_one)
  linarith

/-- At level `q = N`, the last two entries of `fullCornerSeq` both equal `∑ p, lam p` (`1 ≤ N`). -/
theorem fullCornerSeq_last_end_eq {d N : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin d → ℝ) :
    fullCornerSeq d N ν lam N
        ⟨2 * (N + 1) ^ d - 2, by have := two_mul_pow_pos d N; omega⟩ = ∑ p : Fin d, lam p ∧
      fullCornerSeq d N ν lam N
        ⟨2 * (N + 1) ^ d - 1, by have := two_mul_pow_pos d N; omega⟩ = ∑ p : Fin d, lam p := by
  have h2 : 2 ≤ 2 * (N + 1) ^ d := two_mul_pow_pos d N
  have hpow : 0 < (N + 1) ^ d := pow_pos (Nat.succ_pos N) d
  have hnot : (N : ℤ) - 1 ≠ -1 := by omega
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hk_even : (⟨(2 * (N + 1) ^ d - 2) / 2, by omega⟩ : Fin ((N + 1) ^ d)) =
      ⟨(N + 1) ^ d - 1, Nat.sub_lt hpow Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  have hk_odd : (⟨(2 * (N + 1) ^ d - 1) / 2, by omega⟩ : Fin ((N + 1) ^ d)) =
      ⟨(N + 1) ^ d - 1, Nat.sub_lt hpow Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
  have hpar0 : (2 * (N + 1) ^ d - 2) % 2 = 0 := by omega
  have hpar1 : (2 * (N + 1) ^ d - 1) % 2 ≠ 0 := by omega
  have hlo1 : lowerCornerCoord N N ((N : ℤ) - 1) = 1 := by
    simp only [lowerCornerCoord_apply, hnot, ↓reduceIte, gridTDelta_apply, gridT_apply,
      gridStep_apply, gridGap_apply]
    push_cast; field_simp [hNne]; ring
  exact ⟨by simp only [fullCornerSeq_apply, hpar0, ↓reduceIte, hk_even, mappedLowerCorner_apply,
      rowMajorTuple_last, hlo1, innerFun_one hN, mul_one],
    by simp only [fullCornerSeq_apply, hpar1, ↓reduceIte, hk_odd, mappedUpperCorner_apply,
      rowMajorTuple_last, upperCornerCoord_apply, innerFun_one hN, mul_one]⟩

/-- At level `q = N`, `fullCornerSeq` on `[-1, N - 1]^d` is never strictly increasing (`1 ≤ N`). -/
theorem not_strictMono_fullCornerSeq_last {d N : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin d → ℝ) :
    ¬ StrictMono (fullCornerSeq d N ν lam N) := by
  intro hmono
  have h2 : 2 ≤ 2 * (N + 1) ^ d := two_mul_pow_pos d N
  rcases fullCornerSeq_last_end_eq (d := d) hN ν lam with ⟨h0, h1⟩
  have hlt := hmono (show (⟨2 * (N + 1) ^ d - 2, by omega⟩ : Fin (2 * (N + 1) ^ d)) <
    ⟨2 * (N + 1) ^ d - 1, by omega⟩ by change 2 * (N + 1) ^ d - 2 < 2 * (N + 1) ^ d - 1; omega)
  linarith

/-- Under `nuStar` and `lambdaStar` (`2 ≤ d`, `2 ≤ N`), all separation hypotheses of Lemma 3.1 hold
while `fullCornerSeq` fails `StrictMono` at `q = 1` and `q = N`. -/
theorem not_strictMono_fullCornerSeq_star {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) :
    0 < nuStar d (gridStep N) ∧
      nuStar d (gridStep N) < gridStep N ∧
      lambdaStar d (gridStep N) ∈
        admissibleLambdaSet d (gridStep N) (nuStar d (gridStep N)) ∧
      ¬ StrictMono (fullCornerSeq d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) 1) ∧
      ¬ StrictMono (fullCornerSeq d N (nuStar d (gridStep N)) (lambdaStar d (gridStep N)) N) := by
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one_of_two_le hN
  exact ⟨nuStar_pos hd hh0 hh1, nuStar_lt_h hd hh0 hh1,
    lambdaStar_mem_admissibleLambdaSet hd hh0 hh1,
    not_strictMono_fullCornerSeq_one (by omega) _ _,
    not_strictMono_fullCornerSeq_last (by omega) _ _⟩

/-! ### Smooth Lipschitz test function and boundary oscillation (Eq. (4.4)) -/

/-- First-coordinate linear projection `x ↦ x 0` on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def firstCoordFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0

theorem firstCoordFun_def : firstCoordFun = fun (x : EuclideanSpace ℝ (Fin 2)) ↦ x 0 := by rfl

@[simp]
theorem firstCoordFun_apply (x : EuclideanSpace ℝ (Fin 2)) : firstCoordFun x = x 0 := by rfl

/-- `firstCoordFun` is `C^∞`-smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem firstCoordFun_contDiff : ContDiff ℝ ⊤ firstCoordFun := by
  have hfn : firstCoordFun =
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by ext x; rfl
  rw [hfn]
  exact ContinuousLinearMap.contDiff _

/-- `firstCoordFun` is `C^∞`-smooth on `unitCube 2`. -/
theorem firstCoordFun_contDiffOn : ContDiffOn ℝ ⊤ firstCoordFun (unitCube 2) :=
  firstCoordFun_contDiff.contDiffOn

/-- `firstCoordFun` is `1`-Hölder (`1`-Lipschitz with constant `1`) on `unitCube 2`. -/
theorem firstCoordFun_holderOnWith : HolderOnWith 1 1 firstCoordFun (unitCube 2) := by
  have hlip : LipschitzWith 1 firstCoordFun := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, firstCoordFun_apply,
      firstCoordFun_apply]
    simpa using PiLp.norm_apply_le (x - y) (0 : Fin 2)
  exact hlip.holderWith.holderOnWith _

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma two_rpow_half_lt_two : (2 : ℝ) ^ ((1 : ℝ) / 2) < 2 := by
  rw [← Real.sqrt_eq_rpow]
  exact sqrt_two_lt_two

/-- Counterexample to Eq. (4.4) at `d = 2, N = 2, q = 2, α = 1, c_α = 1`: an active relocated
boundary hypercube `C_2^{(-1, 0)}` contains a point `x ∈ unitCube 2` whose oscillation from the
relocated center `c_2^{(-1, 0)}` strictly exceeds `c_α (√d (N - 1) δ / 2)^α`. -/
theorem counterexample_oscf2 :
    HolderOnWith 1 1 firstCoordFun (unitCube 2) ∧
      ∃ (j : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)),
        (∀ p, j p ∈ activeIndexSet 2 2) ∧
          x ∈ hypercubeSet 2 2 j ∧
          x ∈ unitCube 2 ∧
          (1 : ℝ) * (Real.sqrt 2 * ((2 : ℝ) - 1) * gridGap 2 / 2) ^ (1 : ℝ) <
            |firstCoordFun x - firstCoordFun (hypercubeCenter 2 2 j)| := by
  refine ⟨firstCoordFun_holderOnWith, ?_⟩
  let j : Fin 2 → ℤ := fun p ↦ if p = 0 then -1 else 0
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun p ↦ if p = 0 then gridGap 2 else centerCoord 2 2 0
  have hj_act : ∀ p, j p ∈ activeIndexSet 2 2 := by
    intro p; fin_cases p <;> simp [j, activeIndexSet_apply]
  have hx_cell : x ∈ hypercubeSet 2 2 j := by
    rw [mem_hypercubeSet_iff]
    intro p; fin_cases p
    · simp only [x, j, lowerCornerCoord_apply, upperCornerCoord_apply, gridT_apply, gridGap_apply,
        mem_Icc]
      norm_num
    · have hb := corner_and_center_bounds (N := 2) (q := 2) (by decide) (by decide) le_rfl
        (j := 0) ⟨by omega, by omega⟩
      simpa [x, j] using And.intro hb.2.1 hb.2.2.1
  have hx_cube : x ∈ unitCube 2 :=
    (hypercubeCenter_mem_unitCube (d := 2) (by decide) (by decide) le_rfl
      (fun p ↦ activeIndexSet_subset_Icc 2 2 (hj_act p))).2 hx_cell
  refine ⟨j, x, hj_act, hx_cell, hx_cube, ?_⟩
  have hval : |firstCoordFun x - firstCoordFun (hypercubeCenter 2 2 j)| = 1 / 4 := by
    simp only [firstCoordFun_apply, hypercubeCenter_apply, x, j, ↓reduceIte, centerCoord_apply,
      gridGap_apply]
    norm_num
  rw [hval, Real.rpow_one, gridGap_apply]
  linarith [sqrt_two_lt_two]

/-! ### Adjacent sampled-data jumps (Eq. (4.6)) -/

/-- Same-row counterexample to Eq. (4.6) at `d = 2, q = N, k = 0`: for every `N ≥ 2`,
indices `0` and `1` lie in the same row (`j_2 = -1`) yet their sampled jump on `firstCoordFun`
equals `(3N - 1) / (2N³) > (1 / N) (N δ)`. -/
theorem counterexample_bqjest_same_row {N : ℕ} (hN : 2 ≤ N) :
    rowMajorTuple 2 N ⟨1, by nlinarith⟩ 1 = rowMajorTuple 2 N ⟨0, by nlinarith⟩ 1 ∧
      ((1 : ℝ) / (N : ℝ)) * ((N : ℝ) * gridGap N) <
        |sampleSeq 2 N firstCoordFun N ⟨1, by nlinarith⟩ -
          sampleSeq 2 N firstCoordFun N ⟨0, by nlinarith⟩| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hdiv1 : 1 / (N + 1) = 0 := Nat.div_eq_of_lt (by omega)
  have hmod1 : 1 % (N + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have hrow : rowMajorTuple 2 N ⟨1, by nlinarith⟩ 1 = rowMajorTuple 2 N ⟨0, by nlinarith⟩ 1 := by
    simp [rowMajorTuple_apply, hdiv1]
  have ht1 : rowMajorTuple 2 N ⟨1, by nlinarith⟩ 0 = 0 := by simp [rowMajorTuple_apply, hmod1]
  have hs0 : sampleSeq 2 N firstCoordFun N ⟨0, by nlinarith⟩ = 0 := by
    simp [sampleSeq_apply, sampledVal_apply]
  have hc0 : centerCoord N N 0 = (3 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 2) := by
    rw [centerCoord_eq_interior le_rfl (by omega), gridStep_apply, gridGap_apply]
    simp only [Int.cast_zero, zero_mul, zero_add]; field_simp [hNne]; ring
  have hs1 : sampleSeq 2 N firstCoordFun N ⟨1, by nlinarith⟩ =
      (3 * (N : ℝ) - 1) / (2 * (N : ℝ) ^ 3) := by
    simp only [sampleSeq_apply, sampledVal_apply, firstCoordFun_apply, hypercubeCenter_apply, ht1,
      hc0]
    field_simp [hNne]
  refine ⟨hrow, ?_⟩
  rw [hs1, hs0, sub_zero]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_pos (div_pos (by linarith) (by positivity)), gridGap_apply]
  have h1 : ((1 : ℝ) / (N : ℝ)) * ((N : ℝ) * (1 / (N : ℝ) ^ 2)) =
      (2 * (N : ℝ)) / (2 * (N : ℝ) ^ 3) := by field_simp [hNne]
  rw [h1]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma rowMajorTuple_two_at_N {N : ℕ} (hN : 1 ≤ N) :
    rowMajorTuple 2 N ⟨N, by nlinarith⟩ 0 = (N : ℤ) - 1 ∧
      rowMajorTuple 2 N ⟨N, by nlinarith⟩ 1 = -1 ∧
      rowMajorTuple 2 N ⟨N + 1, by nlinarith⟩ 0 = -1 ∧
      rowMajorTuple 2 N ⟨N + 1, by nlinarith⟩ 1 = 0 := by
  have hmodN : N % (N + 1) = N := Nat.mod_eq_of_lt (Nat.lt_succ_self N)
  have hdivN : N / (N + 1) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self N)
  have hdivN1 : (N + 1) / (N + 1) = 1 := Nat.div_self (Nat.succ_pos N)
  have hmod1 : 1 % (N + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  exact ⟨by simp [rowMajorTuple_apply, hmodN], by simp [rowMajorTuple_apply, hdivN],
    by simp [rowMajorTuple_apply], by simp [rowMajorTuple_apply, hdivN1, hmod1]⟩

private lemma sampleSeq_wrap_values {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    sampleSeq 2 N firstCoordFun q ⟨N, by nlinarith⟩ = 1 / (N : ℝ) ∧
      sampleSeq 2 N firstCoordFun q ⟨N + 1, by nlinarith⟩ = 0 := by
  have hnot : (N : ℤ) - 1 ≠ -1 := by omega
  rcases rowMajorTuple_two_at_N hN with ⟨htN0, _, htN1_0, _⟩
  refine ⟨?_, ?_⟩
  · rw [sampleSeq_apply, sampledVal_apply, firstCoordFun_apply, hypercubeCenter_apply, htN0]
    simp [hnot]
  · rw [sampleSeq_apply, sampledVal_apply, firstCoordFun_apply, hypercubeCenter_apply, htN1_0]
    simp

/-- Cross-row counterexample to Eq. (4.6) at `d = 2` between `k = N` (`(N - 1, -1)`) and
`k + 1 = N + 1` (`(-1, 0)`): for every `N ≥ 2` and level `q`, the adjacent sampled jump on
`firstCoordFun` equals `1 / N > (1 / N) (N δ)`. -/
theorem counterexample_bqjest_cross_row {N : ℕ} (hN : 2 ≤ N) (q : ℕ) :
    |sampleSeq 2 N firstCoordFun q ⟨N + 1, by nlinarith⟩ -
        sampleSeq 2 N firstCoordFun q ⟨N, by nlinarith⟩| = 1 / (N : ℝ) ∧
      ((1 : ℝ) / (N : ℝ)) * ((N : ℝ) * gridGap N) <
        |sampleSeq 2 N firstCoordFun q ⟨N + 1, by nlinarith⟩ -
          sampleSeq 2 N firstCoordFun q ⟨N, by nlinarith⟩| := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases sampleSeq_wrap_values (by omega : 1 ≤ N) q with ⟨hsN, hsN1⟩
  have habs : |sampleSeq 2 N firstCoordFun q ⟨N + 1, by nlinarith⟩ -
      sampleSeq 2 N firstCoordFun q ⟨N, by nlinarith⟩| = 1 / (N : ℝ) := by
    rw [hsN1, hsN, zero_sub, abs_neg, abs_of_pos (div_pos one_pos hNpos)]
  refine ⟨habs, ?_⟩
  rw [habs, gridGap_apply]
  have h1 : ((1 : ℝ) / (N : ℝ)) * ((N : ℝ) * (1 / (N : ℝ) ^ 2)) = 1 / (N : ℝ) ^ 2 := by
    field_simp [hNpos.ne']
  rw [h1, one_div_lt_one_div (pow_pos hNpos 2) hNpos]
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  nlinarith

/-! ### Boundary non-convergence and active-level error (Eq. (4.7), Eq. (4.2)) -/

private lemma shapeS_one_div_nine_gt : (1 / 288 : ℝ) < shapeS (1 / 9) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hderiv : ∀ z ∈ interior (Icc (1 / 12 : ℝ) (1 / 9)), (1 / 8 : ℝ) ≤ deriv shapeS z := by
    intro z hz
    rw [interior_Icc] at hz
    have hcos_le : Real.cos (2 * Real.pi * z) ≤ Real.cos (Real.pi / 6) :=
      Real.antitoneOn_cos ⟨by positivity, by linarith⟩
        ⟨by nlinarith [hz.1, hpi], by nlinarith [hz.2, hpi]⟩ (by nlinarith [hz.1, hpi])
    have hsqrt3 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [deriv_shapeS]
    rw [Real.cos_pi_div_six] at hcos_le
    linarith
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (1 / 12 : ℝ) (1 / 9))
    (shapeS_contDiff 1).continuous.continuousOn
    (fun z _ ↦ (hasDerivAt_shapeS z).differentiableAt.differentiableWithinAt)
    hderiv (1 / 12) ⟨le_rfl, by norm_num⟩ (1 / 9) ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hpos12 : 0 < shapeS (1 / 12) := by
    simpa only [shapeS_zero] using shapeS_strictMono (by norm_num : (0 : ℝ) < 1 / 12)
  linarith

private lemma kolmogorovMap_boundary_point {N : ℕ} (hN : 1 ≤ N) (ν : ℝ) (lam : Fin 2 → ℝ)
    (q : ℕ) :
    kolmogorovMap N ν lam q
      (WithLp.toLp 2 fun p : Fin 2 ↦ if p = 0 then (0 : ℝ) else gridStep N) =
      lam 1 * gridStep N := by
  have hstep : innerFun N ν q (gridStep N) = gridStep N := by
    rw [innerFun_eq_sub hN, add_comm (gridStep N), phi_add_gridStep]; ring
  rw [kolmogorovMap_apply, Fin.sum_univ_two]
  simp [innerFun_zero, hstep]

private lemma innerFun_centerCoord_zero_eq {N q : ℕ} {ν : ℝ} (hN : 2 ≤ N)
    (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    innerFun N ν q (centerCoord N q 0) =
      gridStep N + (gridStep N - ν) * (1 / 2 - shapeP (((N : ℝ) - q) / (N - 1))) := by
  have hhδ : gridStep N - gridGap N ≠ 0 := (sub_pos.mpr (gridGap_lt_gridStep hN)).ne'
  have hmem : (gridStep N + gridGap N) / 2 ∈ intervalSet N 0 := by
    rw [intervalSet_apply, gridTDelta_apply, gridT_add_one, gridT_apply]
    simp only [Int.cast_zero, zero_mul, zero_add]
    have hlt := gridGap_lt_gridStep hN
    exact ⟨by linarith, by linarith⟩
  have hphi_mid : phi N ν ((gridStep N + gridGap N) / 2) = (gridStep N + ν) / 2 := by
    rw [phi_eq_interval hN hmem]
    have harg : ((gridStep N + gridGap N) / 2 - gridTDelta N 0) /
        (gridStep N - gridGap N) = 1 / 2 := by
      rw [gridTDelta_apply, gridT_apply]
      simp only [Int.cast_zero, zero_mul, zero_add]; field_simp [hhδ]; ring
    rw [harg, shapeP_half, gridT_apply]
    simp only [Int.cast_zero, zero_mul, zero_add]; ring
  rw [centerCoord_eq_interior le_rfl (by omega), innerFun_eq_sub (by omega),
    phi_negShift_eq hN hq1 hqN]
  have hcancel : ((0 : ℤ) : ℝ) * gridStep N + (gridStep N + gridGap N) / 2 +
      ((q : ℝ) - 1) * gridGap N + (1 - (q : ℝ)) * gridGap N =
      (gridStep N + gridGap N) / 2 := by simp only [Int.cast_zero, zero_mul, zero_add]; ring
  rw [hcancel, hphi_mid]
  ring

private lemma lambdaStar_two_step_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    0 < lambdaStar 2 h 1 * h - lambdaStar 2 h 0 ∧
      lambdaStar 2 h 1 * h - lambdaStar 2 h 0 < (3 / 2) * (h - nuStar 2 h) ∧
      1 / 2 < lambdaStar 2 h 1 := by
  set ν := nuStar 2 h
  have hν0 : 0 < ν := nuStar_pos le_rfl hh0 hh1
  have hνh : ν < h := nuStar_lt_h le_rfl hh0 hh1
  have hν1 : 0 < ν + 1 := by linarith
  have hζ : ν + 1 - h ≠ 0 := by linarith
  have hsum : lambdaStar 2 h 0 + lambdaStar 2 h 1 = 1 := by
    simpa only [Fin.sum_univ_two] using sum_lambdaStar_eq_one le_rfl h
  have hlam1_gt : 1 / (ν + 1) < lambdaStar 2 h 1 := by
    have hrec := (tailSum_gt_recurrence (by decide : 0 < 2) hν0
      (lambdaStar_mem_admissibleLambdaSet le_rfl hh0 hh1)).2
    rwa [tailSum_last (by decide : 0 < 2)] at hrec
  have hhalf_lt : 1 / 2 < lambdaStar 2 h 1 :=
    (one_div_lt_one_div_of_lt hν1 (by linarith)).trans hlam1_gt
  have hpos_diff : 0 < lambdaStar 2 h 1 * h - lambdaStar 2 h 0 := by
    nlinarith [(div_lt_iff₀ hν1).mp hlam1_gt]
  have hlam1_eq : lambdaStar 2 h 1 = (1 / (ν + 1) + ν / h) / 2 := by
    rw [lambdaStar_apply]; simp only [Fin.val_one, Nat.not_lt.mpr le_rfl, ↓reduceIte]
    rw [tailSumStar_succ 2 h le_rfl, tailSumStar_one, qLower_last hν1.ne' hζ]
    field_simp [hh0.ne']; ring
  have hpoly : ν * (h + 1) - h = (1 + h) * ν * (h - ν) := by
    have hid := h_sub_nuStar_eq (d := 2) le_rfl hh0 hh1
    simp only [Nat.reduceSub, pow_one] at hid; linarith
  have hterm1 : (h + 1) / (ν + 1) - 1 < h - ν := by
    rw [show (h + 1) / (ν + 1) - 1 = (h - ν) / (ν + 1) by field_simp [hν1.ne']; ring]
    exact div_lt_self (by linarith) (by linarith)
  have hterm2 : ν * (h + 1) / h - 1 < 2 * (h - ν) := by
    rw [show ν * (h + 1) / h - 1 = (ν * (h + 1) - h) / h by field_simp [hh0.ne'], hpoly,
      show (1 + h) * ν * (h - ν) / h = (1 + h) * (ν / h) * (h - ν) by ring]
    have hprod_lt : (1 + h) * (ν / h) < 2 := by nlinarith [(div_lt_one hh0).mpr hνh]
    nlinarith
  have hdiff_eq : lambdaStar 2 h 1 * h - lambdaStar 2 h 0 =
      (((h + 1) / (ν + 1) - 1) + (ν * (h + 1) / h - 1)) / 2 := by
    rw [show lambdaStar 2 h 0 = 1 - lambdaStar 2 h 1 by linarith, hlam1_eq]
    field_simp [hν1.ne', hh0.ne']; ring
  exact ⟨hpos_diff, by linarith, hhalf_lt⟩

private lemma outerFun_firstCoordFun_mem_Icc {N q : ℕ} (hN : 2 ≤ N) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitCube 2) :
    outerFun 2 N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) firstCoordFun q
      (kolmogorovMap N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) q x) ∈
      Icc 0 (1 / (N : ℝ)) := by
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one_of_two_le hN
  set h := gridStep N; set ν := nuStar 2 h; set lam := lambdaStar 2 h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum : ∑ p : Fin 2, lam p = 1 := sum_lambdaStar_eq_one le_rfl h
  have ht01 : kolmogorovMap N ν lam q x ∈ Icc 0 1 := by
    rw [← hsum]
    exact kolmogorovMap_mem_Icc hN (nuStar_pos le_rfl hh0 hh1).le (nuStar_lt_h le_rfl hh0 hh1).le
      (fun p ↦ (lambdaStar_pos le_rfl hh0 hh1 p).le) q (mem_unitCube_iff.mp hx)
  have hmono := abscissaSeq_strictMono_star (d := 2) le_rfl hN hq1 hqN
  rcases exists_abscissa_piece (d := 2) (N := N) (q := q) (ν := ν) (by decide) (by omega) hsum
      ht01 with ⟨k, hk, hmem⟩
  rw [outerFun_eq_on_piece hmono firstCoordFun hk hmem]
  have hstep_pos :
      0 < abscissaSeq 2 N ν lam q ⟨k + 1, hk⟩ - abscissaSeq 2 N ν lam q ⟨k, by omega⟩ :=
    sub_pos.mpr (hmono (show (⟨k, by omega⟩ : Fin ((N + 1) ^ 2)) < ⟨k + 1, hk⟩ from
      Nat.lt_succ_self k))
  have hz := shapeS_mem_Icc ⟨div_nonneg (sub_nonneg.mpr hmem.1) hstep_pos.le,
    (div_le_one hstep_pos).mpr (sub_le_sub_right hmem.2 _)⟩
  have hs_mem : ∀ m : Fin ((N + 1) ^ 2), sampleSeq 2 N firstCoordFun q m ∈ Icc 0 (1 / (N : ℝ)) :=
    fun m ↦ by
      have hb := corner_and_center_bounds hN hq1 hqN (rowMajorTuple_mem_Icc 2 N m 0)
      simp only [sampleSeq_apply, sampledVal_apply, firstCoordFun_apply, hypercubeCenter_apply,
        mem_Icc]
      exact ⟨div_nonneg (hb.1.trans hb.2.1) hNpos.le,
        div_le_div_of_nonneg_right (hb.2.2.1.trans hb.2.2.2) hNpos.le⟩
  exact ⟨by nlinarith [hz.1, hz.2, (hs_mem ⟨k, by omega⟩).1, (hs_mem ⟨k + 1, hk⟩).1],
    by nlinarith [hz.1, hz.2, (hs_mem ⟨k, by omega⟩).2, (hs_mem ⟨k + 1, hk⟩).2]⟩

private lemma outerFun_boundary_point_ge {N q : ℕ} (hN : 12 ≤ N)
    (hq_lo : (3 * N + 4) / 4 ≤ q) (hqN : q ≤ N) :
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun p ↦ if p = 0 then (0 : ℝ) else gridStep N
    (1 / (N : ℝ)) * shapeS (1 / 9) ≤
      outerFun 2 N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) firstCoordFun q
        (kolmogorovMap N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) q x) := by
  intro x
  have hN2 : 2 ≤ N := by omega
  have hq1 : 1 ≤ q := by omega
  have hh0 : 0 < gridStep N := gridStep_pos (by omega)
  have hh1 : gridStep N < 1 := gridStep_lt_one_of_two_le hN2
  set h := gridStep N
  set ν := nuStar 2 h
  set lam := lambdaStar 2 h
  have hνh : ν < h := nuStar_lt_h le_rfl hh0 hh1
  have hnot : (N : ℤ) - 1 ≠ -1 := by omega
  rcases rowMajorTuple_two_at_N (by omega : 1 ≤ N) with ⟨htN0, htN1, htN1_0, htN1_1⟩
  have hτN : abscissaSeq 2 N ν lam q ⟨N, by nlinarith⟩ = lam 0 := by
    rw [abscissaSeq_apply, mappedCenter_apply, Fin.sum_univ_two, htN0, htN1]
    simp [hnot, innerFun_one (by omega : 1 ≤ N), innerFun_zero]
  have hτN1 : abscissaSeq 2 N ν lam q ⟨N + 1, by nlinarith⟩ =
      lam 1 * innerFun N ν q (centerCoord N q 0) := by
    rw [abscissaSeq_apply, mappedCenter_apply, Fin.sum_univ_two, htN1_0, htN1_1]
    simp [innerFun_zero]
  rcases sampleSeq_wrap_values (by omega : 1 ≤ N) q with ⟨hsN, hsN1⟩
  have ht_eq : kolmogorovMap N ν lam q x = lam 1 * h :=
    kolmogorovMap_boundary_point (by omega) ν lam q
  set u : ℝ := ((N : ℝ) - q) / (N - 1)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hu0 : 0 ≤ u := by
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
    exact div_nonneg (by linarith) hN1_pos.le
  have hu_le : u ≤ 1 / 4 := by
    have h4q : (3 : ℝ) * N + 1 ≤ 4 * q := by exact_mod_cast (by omega : 3 * N + 1 ≤ 4 * q)
    rw [div_le_iff₀ hN1_pos]; linarith
  have hP_le : shapeP u ≤ 53 / 512 := by
    have hle := shapeP_strictMonoOn.monotoneOn ⟨hu0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hu_le
    have hval : shapeP (1 / 4) = 53 / 512 := by rw [shapeP_apply]; norm_num
    linarith
  rcases lambdaStar_two_step_bounds hh0 hh1 with ⟨hA_pos, hA_lt, hlam1_gt⟩
  set A : ℝ := lam 1 * h - lam 0
  set B : ℝ := abscissaSeq 2 N ν lam q ⟨N + 1, by nlinarith⟩ - lam 1 * h
  have hB_eq : B = lam 1 * (h - ν) * (1 / 2 - shapeP u) := by
    dsimp [B]; rw [hτN1, innerFun_centerCoord_zero_eq hN2 hq1 hqN]; ring
  have hB_ge : (3 / 16) * (h - ν) ≤ B := by
    rw [hB_eq, show lam 1 * (h - ν) * (1 / 2 - shapeP u) =
      (lam 1 * (1 / 2 - shapeP u)) * (h - ν) by ring]
    have hprod : (3 / 16 : ℝ) ≤ lam 1 * (1 / 2 - shapeP u) := by
      have : (3 / 8 : ℝ) ≤ 1 / 2 - shapeP u := by linarith
      nlinarith [hlam1_gt]
    exact mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hνh.le)
  have hB_pos : 0 < B := by linarith [sub_pos.mpr hνh]
  have ht_mem : kolmogorovMap N ν lam q x ∈
      Icc (abscissaSeq 2 N ν lam q ⟨N, by nlinarith⟩)
        (abscissaSeq 2 N ν lam q ⟨N + 1, by nlinarith⟩) := by
    rw [ht_eq, hτN]; exact ⟨by linarith, by dsimp [B] at hB_pos; linarith⟩
  have hmono := abscissaSeq_strictMono_star (d := 2) le_rfl hN2 hq1 hqN
  rw [outerFun_eq_on_piece hmono firstCoordFun (by nlinarith) ht_mem, hsN, hsN1, ht_eq, hτN,
    show abscissaSeq 2 N ν lam q ⟨N + 1, by nlinarith⟩ - lam 0 = A + B by dsimp [A, B]; ring]
  have hrat_le : A / (A + B) ≤ 8 / 9 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hS_ge : shapeS (1 / 9) ≤ 1 - shapeS (A / (A + B)) := by
    rw [← shapeS_one_sub]; exact shapeS_strictMono.monotone (by linarith)
  rw [show 1 / (N : ℝ) + (0 - 1 / (N : ℝ)) * shapeS (A / (A + B)) =
      (1 / (N : ℝ)) * (1 - shapeS (A / (A + B))) by ring]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact mul_le_mul_of_nonneg_left hS_ge (by positivity)

/-- Uniform positive boundary error on `unitCube 2`: for every `N ≥ 12`, at
`x_N = (0, gridStep N) ∈ unitCube 2`, `|firstCoordFun x_N - approxKST 2 N firstCoordFun x_N|` is at
least `(1 / 6) * shapeS (1 / 9)`. -/
theorem approxKST_boundary_error_ge {N : ℕ} (hN : 12 ≤ N) :
    let x : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun p ↦ if p = 0 then (0 : ℝ) else gridStep N
    x ∈ unitCube 2 ∧
      (1 / 6 : ℝ) * shapeS (1 / 9) ≤ |firstCoordFun x - approxKST 2 N firstCoordFun x| := by
  intro x
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx_cube : x ∈ unitCube 2 := by
    rw [mem_unitCube_iff]
    intro p; fin_cases p
    · simp [x]
    · change gridStep N ∈ Icc 0 1
      rw [gridStep_apply, mem_Icc]
      exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N)) hNpos.le⟩
  set g : ℕ → ℝ := fun q ↦
    outerFun 2 N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) firstCoordFun q
      (kolmogorovMap N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) q x)
  let S : Finset ℕ := Finset.Icc ((3 * N + 4) / 4) N
  have hS_sub : S ⊆ Finset.Icc 1 N := fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega
  have hterm_nn : ∀ q ∈ Finset.Icc 1 N, 0 ≤ g q := fun q hq ↦
    (outerFun_firstCoordFun_mem_Icc (by omega) (Finset.mem_Icc.mp hq).1
      (Finset.mem_Icc.mp hq).2 hx_cube).1
  have hsum_ge : (S.card : ℝ) * ((1 / (N : ℝ)) * shapeS (1 / 9)) ≤ approxKST 2 N firstCoordFun x :=
    calc (S.card : ℝ) * ((1 / (N : ℝ)) * shapeS (1 / 9))
        = ∑ _q ∈ S, (1 / (N : ℝ)) * shapeS (1 / 9) := by simp
      _ ≤ ∑ q ∈ S, g q := Finset.sum_le_sum fun q hq ↦
          outerFun_boundary_point_ge hN (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
      _ ≤ ∑ q ∈ Finset.Icc 1 N, g q :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun q hq _ ↦ hterm_nn q hq)
      _ = approxKST 2 N firstCoordFun x := (approxKST_apply 2 N firstCoordFun x).symm
  have hcard : N ≤ 6 * S.card := by dsimp [S]; rw [Nat.card_Icc]; omega
  have hcard' : (1 / 6 : ℝ) ≤ (S.card : ℝ) * (1 / (N : ℝ)) := by
    have hcast : (N : ℝ) ≤ 6 * (S.card : ℝ) := by exact_mod_cast hcard
    rw [mul_one_div, le_div_iff₀ hNpos]; linarith
  have hS9_pos : 0 < shapeS (1 / 9) := by linarith [shapeS_one_div_nine_gt]
  have hf_zero : firstCoordFun x = 0 := by simp [firstCoordFun_apply, x]
  have happrox_ge : (1 / 6 : ℝ) * shapeS (1 / 9) ≤ approxKST 2 N firstCoordFun x := by
    linarith [mul_le_mul_of_nonneg_right hcard' hS9_pos.le]
  refine ⟨hx_cube, ?_⟩
  rw [hf_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  exact happrox_ge

/-- Counterexample to Eq. (4.7) on active covered levels: there exist `N ≥ 2` and
`x ∈ unitCube 2` admitting an active covering set `Q ⊆ Finset.Icc 1 N` of cardinality `≥ N - 2`
such that for *every* `Q ⊆ Finset.Icc 1 N` with `N - 2 ≤ Q.card`, the covered-level error sum on
`firstCoordFun` strictly exceeds the claimed bound in Eq. (4.7). -/
theorem counterexample_term1_44 :
    HolderOnWith 1 1 firstCoordFun (unitCube 2) ∧
      ∃ N : ℕ, 2 ≤ N ∧
        ∃ x ∈ unitCube 2,
          (∃ Q : Finset ℕ, Q ⊆ Finset.Icc 1 N ∧ N - 2 ≤ Q.card ∧
            ∀ q ∈ Q, ∃ j : Fin 2 → ℤ, (∀ p, j p ∈ activeIndexSet N q) ∧
              x ∈ hypercubeSet N q j) ∧
          ∀ Q : Finset ℕ, Q ⊆ Finset.Icc 1 N → N - 2 ≤ Q.card →
            ((1 : ℝ) * ((N : ℝ) - 2) / (N : ℝ)) *
                (1 + (2 : ℝ) ^ ((1 : ℝ) / 2) / 2 ^ (1 : ℝ)) *
                ((N : ℝ) * gridGap N) ^ (1 : ℝ) <
              ∑ q ∈ Q,
                |firstCoordFun x / (N : ℝ) -
                  outerFun 2 N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) firstCoordFun q
                    (kolmogorovMap N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) q x)| := by
  refine ⟨firstCoordFun_holderOnWith, 10000, by norm_num, ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun p ↦ if p = 0 then (0 : ℝ) else gridStep 10000
  have hx_cube : x ∈ unitCube 2 := (approxKST_boundary_error_ge (N := 10000) (by norm_num)).1
  rcases exists_covering_levels (d := 2) (N := 10000) (by norm_num) hx_cube with
    ⟨Q₀, hQ₀_sub, _, hQ₀_card, hQ₀_cov⟩
  refine ⟨x, hx_cube, ⟨Q₀, hQ₀_sub, hQ₀_card, hQ₀_cov⟩, fun Q hQ_sub hQ_card ↦ ?_⟩
  set err : ℕ → ℝ := fun q ↦
    |firstCoordFun x / ((10000 : ℕ) : ℝ) -
      outerFun 2 10000 (nuStar 2 (gridStep 10000)) (lambdaStar 2 (gridStep 10000)) firstCoordFun q
        (kolmogorovMap 10000 (nuStar 2 (gridStep 10000)) (lambdaStar 2 (gridStep 10000)) q x)|
  let S : Finset ℕ := Finset.Icc 7501 10000
  have hS_sub : S ⊆ Finset.Icc 1 10000 := fun q hq ↦ by rw [Finset.mem_Icc] at hq ⊢; omega
  have htot := Finset.card_sdiff_add_card_eq_card hQ_sub
  have hpartS := Finset.card_sdiff_add_card_inter S Q
  have h1 := Finset.card_le_card (Finset.sdiff_subset_sdiff hS_sub (Finset.Subset.refl Q))
  have hIcc_card : (Finset.Icc 1 10000).card = 10000 := by simp
  have hScard : S.card = 2500 := by simp [S]
  have hIQ_ge : 2498 ≤ (S ∩ Q).card := by omega
  have hf_zero : firstCoordFun x = 0 := by simp [firstCoordFun_apply, x]
  have hS9_gt := shapeS_one_div_nine_gt
  have hsum_ge : (2498 : ℝ) * ((1 / (10000 : ℝ)) * shapeS (1 / 9)) ≤ ∑ q ∈ Q, err q :=
    calc (2498 : ℝ) * ((1 / (10000 : ℝ)) * shapeS (1 / 9))
        ≤ ((S ∩ Q).card : ℝ) * ((1 / (10000 : ℝ)) * shapeS (1 / 9)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hIQ_ge)
            (mul_nonneg (by norm_num) (by linarith))
      _ = ∑ _q ∈ S ∩ Q, (1 / (10000 : ℝ)) * shapeS (1 / 9) := by simp
      _ ≤ ∑ q ∈ S ∩ Q, err q := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rcases Finset.mem_Icc.mp (Finset.mem_inter.mp hq).1 with ⟨hq_lo, hqN⟩
          have hge := outerFun_boundary_point_ge (N := 10000) (by norm_num) hq_lo hqN
          have hcast : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
          rw [hcast] at hge
          have hnn : 0 ≤ (1 / (10000 : ℝ)) * shapeS (1 / 9) :=
            mul_nonneg (by norm_num) (by linarith)
          dsimp [err]
          rw [hf_zero, zero_div, zero_sub, abs_neg, abs_of_nonneg (hnn.trans hge)]
          exact hge
      _ ≤ ∑ q ∈ Q, err q :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ ↦ abs_nonneg _)
  have hsqrt2 := two_rpow_half_lt_two
  have hrhs_lt : ((1 : ℝ) * (((10000 : ℕ) : ℝ) - 2) / ((10000 : ℕ) : ℝ)) *
      (1 + (2 : ℝ) ^ ((1 : ℝ) / 2) / 2 ^ (1 : ℝ)) *
      (((10000 : ℕ) : ℝ) * gridGap 10000) ^ (1 : ℝ) < 2 / 10000 := by
    rw [Real.rpow_one, Real.rpow_one, gridGap_apply]
    norm_num at hsqrt2 ⊢
    linarith
  linarith

/-- Counterexample to unpatched Theorem 4.1 (Eq. (4.2)) on `unitCube 2`: `firstCoordFun`
is continuous and `1`-Hölder on `unitCube 2` yet violates Eq. (4.2) at `N = 20000`. -/
theorem counterexample_unpatched_theorem_4_1 :
    HolderOnWith 1 1 firstCoordFun (unitCube 2) ∧
      ContinuousOn firstCoordFun (unitCube 2) ∧
      ∃ N : ℕ, 2 ≤ N ∧
        ∃ x ∈ unitCube 2,
          (1 + (2 : ℝ) ^ ((1 : ℝ) / 2) / 2 ^ (1 : ℝ) +
              2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) / (N : ℝ) ^ (1 - (1 : ℝ))) *
            ((1 : ℝ) / (N : ℝ) ^ (1 : ℝ)) <
            |firstCoordFun x - approxKST 2 N firstCoordFun x| := by
  refine ⟨firstCoordFun_holderOnWith, firstCoordFun_contDiffOn.continuousOn, 20000, by norm_num, ?_⟩
  rcases approxKST_boundary_error_ge (N := 20000) (by norm_num) with ⟨hx_cube, herr_ge⟩
  refine ⟨_, hx_cube, ?_⟩
  have hsqrt2 := two_rpow_half_lt_two
  have hpow32 : (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) < 4 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; linarith
  have hrhs_lt : (1 + (2 : ℝ) ^ ((1 : ℝ) / 2) / 2 ^ (1 : ℝ) +
      2 * (2 : ℝ) ^ ((1 : ℝ) / 2 + 1) / ((20000 : ℕ) : ℝ) ^ (1 - (1 : ℝ))) *
      ((1 : ℝ) / ((20000 : ℕ) : ℝ) ^ (1 : ℝ)) < 1 / 2000 := by
    rw [sub_self, Real.rpow_zero, Real.rpow_one, Real.rpow_one]
    norm_num at hsqrt2 hpow32 ⊢
    linarith
  linarith [shapeS_one_div_nine_gt]

/-- Pointwise error `|firstCoordFun x - approxKST 2 N firstCoordFun x|` is bounded above by `1` on
`unitCube 2` for every `N ≥ 2`. -/
theorem bddAbove_approxKST_error_unitCube {N : ℕ} (hN : 2 ≤ N) :
    BddAbove ((fun x ↦ |firstCoordFun x - approxKST 2 N firstCoordFun x|) '' unitCube 2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := mem_unitCube_iff.mp hx 0
  have h0 : 0 ≤ approxKST 2 N firstCoordFun x := by
    rw [approxKST_apply]
    exact Finset.sum_nonneg fun q hq ↦
      (outerFun_firstCoordFun_mem_Icc hN (Finset.mem_Icc.mp hq).1
        (Finset.mem_Icc.mp hq).2 hx).1
  have h1 : approxKST 2 N firstCoordFun x ≤ 1 := by
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [approxKST_apply]
    calc ∑ q ∈ Finset.Icc 1 N,
          outerFun 2 N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) firstCoordFun q
            (kolmogorovMap N (nuStar 2 (gridStep N)) (lambdaStar 2 (gridStep N)) q x)
        ≤ ∑ _q ∈ Finset.Icc 1 N, (1 / (N : ℝ)) := Finset.sum_le_sum fun q hq ↦
          (outerFun_firstCoordFun_mem_Icc hN (Finset.mem_Icc.mp hq).1
            (Finset.mem_Icc.mp hq).2 hx).2
      _ = 1 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          exact mul_one_div_cancel hNne
  rw [firstCoordFun_apply, abs_le]
  exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩

/-- Uniform convergence on `unitCube 2` fails: the supremum error
`sSup ((fun x ↦ |firstCoordFun x - approxKST 2 N firstCoordFun x|) '' unitCube 2)` does not tend to
`0` as `N → ∞`. -/
theorem not_tendsto_approxKST_sup_unitCube :
    ¬ Filter.Tendsto
      (fun N : ℕ ↦
        sSup ((fun x ↦ |firstCoordFun x - approxKST 2 N firstCoordFun x|) '' unitCube 2))
      Filter.atTop (nhds 0) := by
  intro htend
  have hc0 : 0 < (1 / 6 : ℝ) * shapeS (1 / 9) := by linarith [shapeS_one_div_nine_gt]
  rcases Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hc0)) with ⟨M, hM⟩
  let N : ℕ := max M 12
  have hlt := hM N (le_max_left M 12)
  rcases approxKST_boundary_error_ge (N := N) (le_max_right M 12) with ⟨hx_cube, herr_ge⟩
  have hsup_ge := herr_ge.trans
    (le_csSup (bddAbove_approxKST_error_unitCube (by omega)) ⟨_, hx_cube, rfl⟩)
  linarith

/-- Counterexample to Eq. (4.9) (`d = 2, N = 2, q = 1`, consecutive row-major indices
`k = 2` and `k + 1 = 3`): the carry transition from `(1, -1)` to `(-1, 0)` has center distance
`√(73 / 64) > √(2 - 1 + δ²) = √(17 / 16)`. -/
theorem counterexample_cqi_est :
    Real.sqrt (((2 : ℝ) - 1) + gridGap 2 ^ 2) <
      dist (hypercubeCenter 2 1 (rowMajorTuple 2 2 ⟨2, by norm_num⟩))
        (hypercubeCenter 2 1 (rowMajorTuple 2 2 ⟨3, by norm_num⟩)) := by
  let c2 := hypercubeCenter 2 1 (rowMajorTuple 2 2 ⟨2, by norm_num⟩)
  let c3 := hypercubeCenter 2 1 (rowMajorTuple 2 2 ⟨3, by norm_num⟩)
  have hc20 : c2 0 = 1 := by simp [c2, hypercubeCenter_apply, rowMajorTuple_apply]
  have hc21 : c2 1 = 0 := by simp [c2, hypercubeCenter_apply, rowMajorTuple_apply]
  have hc30 : c3 0 = 0 := by simp [c3, hypercubeCenter_apply, rowMajorTuple_apply]
  have hc31 : c3 1 = 3 / 8 := by
    have h0 : rowMajorTuple 2 2 ⟨3, by norm_num⟩ 1 = 0 := by norm_num [rowMajorTuple_apply]
    simp only [c3, hypercubeCenter_apply, h0]
    rw [centerCoord_eq_interior le_rfl le_rfl]
    norm_num [gridStep_apply, gridGap_apply]
  have hsq : dist c2 c3 ^ 2 = 73 / 64 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc20, hc21, hc30, hc31]
    norm_num
  have hlhs : ((2 : ℝ) - 1) + gridGap 2 ^ 2 = 17 / 16 := by
    norm_num [gridGap_apply]
  rw [hlhs]
  change Real.sqrt (17 / 16) < dist c2 c3
  rw [dist_eq_norm] at hsq ⊢
  rw [← Real.sqrt_sq (norm_nonneg (c2 - c3)), hsq]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2508_04392

end
