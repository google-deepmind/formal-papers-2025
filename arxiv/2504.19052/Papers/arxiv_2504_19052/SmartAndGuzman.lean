module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2504_19052.LatticeAndLLL

import PaperLib.NumberTheory.Real.Besicovitch

/-!
# Smart's Inhomogeneous Approximation Lemma and Guzmán–Sánchez–Luca Bounds

Formalization of the second half of Section 2.3 (Lemmas 2.2 and 2.3) of
Herbert Batte, *On the Largest Prime factor of the $k$-generalized Pell numbers*
(`arXiv:2504.19052v1`):

1. Smart's $k \times k$ approximation matrix `smartApproxMatrix`, target vector `smartTargetVec`,
   bounds `smartSumSq` and `smartHalfSum`, floor counterexample `lemma_2_6_floor_counterexample`,
   sharp repaired bounds `smart_lemma_vi_1_round` and `smart_lemma_vi_1_floor`, and multiplier
   bound `abs_inhomLinearForm_ge_of_mul_distInt`.
2. Guzmán–Sánchez–Luca bounds `lt_two_rpow_mul_log_rpow_of_div_log_rpow_lt`,
   `lt_two_pow_mul_log_pow_of_div_log_pow_lt`, and `lt_two_mul_log_of_div_log_lt`.

## Main declarations

- **Smart's approximation lattice, floor counterexample, repaired bounds, and multiplier
  inequality**:
  `smartApproxMatrix`, `smartTargetVec`, `smartSumSq`, `smartHalfSum`,
  `lemma_2_6_floor_counterexample`, `smart_lemma_vi_1_round`, `smart_lemma_vi_1_floor`,
  `smart_lemma_vi_1_round_of_lll`, `smart_lemma_vi_1_floor_of_lll`,
  `abs_inhomLinearForm_ge_of_mul_distInt`.
- **Guzmán–Sánchez–Luca bounds**: `lt_two_rpow_mul_log_rpow_of_div_log_rpow_lt`,
  `lt_two_pow_mul_log_pow_of_div_log_pow_lt`, `lt_two_mul_log_of_div_log_lt`.

## Source correspondence

Corresponds to Section 2.3 (lines 264–285) of `arXiv:2504.19052v1`:
- Lemma 2.2, inhomogeneous approximation-lattice reduction (lines 264–282):
  `smartApproxMatrix`, `smartTargetVec`, `smartSumSq`, `smartHalfSum`,
  `lemma_2_6_floor_counterexample`, `smart_lemma_vi_1_round`, `smart_lemma_vi_1_floor`,
  `smart_lemma_vi_1_round_of_lll`, `smart_lemma_vi_1_floor_of_lll`,
  `abs_inhomLinearForm_ge_of_mul_distInt`.
- Lemma 2.3, Guzmán–Sánchez–Luca bound (line 284):
  `lt_two_rpow_mul_log_rpow_of_div_log_rpow_lt`, `lt_two_pow_mul_log_pow_of_div_log_pow_lt`,
  `lt_two_mul_log_of_div_log_lt`.

## Formalization notes

In `arXiv:2504.19052v1` (Lemma 2.2, `main.tex` lines 269–282), Smart's Lemma VI.1 is
transcribed with floor-rounded entries $\lfloor C \eta_i \rfloor$ and $-\lfloor C \eta_0 \rfloor$
while retaining Smart's nearest-integer half-sum bound $T = (1 + \sum_{i=1}^k X_i)/2$ and weak
inequality $c_2^2 \ge T^2 + S$ (note also that at equality $c_2^2 = T^2 + S$, the argument
$\sqrt{c_2^2 - S} - T$ of $\log$ vanishes). Because $0 \le t - \lfloor t \rfloor < 1$ can approach
$1$ rather than $1/2$, the accumulated floor discrepancy can exceed $T$:
`lemma_2_6_floor_counterexample` exhibits a rank-$2$ configuration satisfying every standing and
local hypothesis of Section 2.3 (including $\mathbb{Q}$-linear independence of
$\eta_0, \eta_1, \eta_2$, an LLL-reduced basis $B$ of the floor lattice, and strict inequality
$T^2 + S < c_2^2$) for which neither disjunct holds. Both sharp repaired formulations are proved:
`smart_lemma_vi_1_round` (using nearest-integer rounding `round` with threshold $T$ and
$T^2 + S < c_2^2$) and `smart_lemma_vi_1_floor` (retaining floor rounding with threshold
$2 T = 1 + \sum_{i=1}^k X_i$ and $(2 T)^2 + S < c_2^2$).
-/

public section

namespace Papers.arxiv_2504_19052

open Finset Matrix ZLattice
open scoped Matrix

/-! ## Smart's Approximation Matrix, Floor Counterexample, and Repaired Reduction Bounds -/

/-- Smart's `k × k` inhomogeneous approximation matrix with `1` along the first `k - 1` diagonal
entries, `0` elsewhere in the top `k - 1` rows, and `(m j : ℝ)` across row `k - 1`. -/
@[expose] def smartApproxMatrix {k : ℕ} (m : Fin k → ℤ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦
    if i.1 + 1 < k then (if i = j then 1 else 0) else (m j : ℝ)

/-- Definitional expansion of `smartApproxMatrix`. -/
theorem smartApproxMatrix_def {k : ℕ} (m : Fin k → ℤ) :
    smartApproxMatrix m =
      Matrix.of fun i j : Fin k ↦
        if i.1 + 1 < k then (if i = j then 1 else 0) else (m j : ℝ) := rfl

@[simp, grind =]
theorem smartApproxMatrix_apply {k : ℕ} (m : Fin k → ℤ) (i j : Fin k) :
    smartApproxMatrix m i j =
      if i.1 + 1 < k then (if i = j then 1 else 0) else (m j : ℝ) := rfl

/-- Projection embedding `Fin k → Fin (k + 1)` relating `smartApproxMatrix` in `ℝ^k` to
`Real.approxLatticeGen` in `ℝ^{k+1}` by omitting coordinate `k - 1`. -/
def smartCoordProj {k : ℕ} (i : Fin k) : Fin (k + 1) :=
  if i.1 + 1 < k then Fin.castSucc i else Fin.last k

/-- Coordinatewise bridge between `smartApproxMatrix` and `Real.approxLatticeGen`. -/
theorem smartApproxMatrix_euclidColVec_eq_approxLatticeGen {k : ℕ} (m : Fin k → ℤ) (j i : Fin k) :
    euclidColVec (smartApproxMatrix m) j i =
      (Real.approxLatticeGen 1 (fun r : Fin k ↦ (m r : ℝ)) j).ofLp (smartCoordProj i) := by
  by_cases hi : i.1 + 1 < k
  · simp only [euclidColVec_apply, smartApproxMatrix_apply, smartCoordProj, hi, ↓reduceIte,
      Real.approxLatticeGen_ofLp_castSucc]
  · simp only [euclidColVec_apply, smartApproxMatrix_apply, smartCoordProj, hi, ↓reduceIte,
      Real.approxLatticeGen_ofLp_last, one_mul]

/-- Determinant of `smartApproxMatrix`: for `1 ≤ k`, `(smartApproxMatrix m).det` equals
the bottom-right entry `m ⟨k - 1, _⟩`. -/
theorem det_smartApproxMatrix {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℤ) :
    (smartApproxMatrix m).det = (m ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : ℝ) := by
  have hlow : (smartApproxMatrix m).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hi_lt : i.1 + 1 < k := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij') j.2
    simp [hi_lt, Fin.ne_of_val_ne hij'.ne]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
  have hprod : ∏ i ∈ Finset.univ.erase last, smartApproxMatrix m i i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hne : i.1 ≠ k - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hi_lt : i.1 + 1 < k := by have := i.2; omega
      simp [hi_lt]
  have hlast : smartApproxMatrix m last last = (m last : ℝ) := by
    have hnlt : ¬ (last.1 + 1 < k) := by dsimp [last]; omega
    simp [hnlt]
  rw [hprod, mul_one, hlast]

/-- Smart's inhomogeneous target vector `(0, …, 0, -m₀)` in `EuclideanSpace ℝ (Fin k)` (`k ≥ 1`).
-/
@[expose]
noncomputable def smartTargetVec {k : ℕ} (hk : 1 ≤ k) (m₀ : ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦
    if i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ then -(m₀ : ℝ) else 0

/-- Definitional expansion of `smartTargetVec`. -/
theorem smartTargetVec_def {k : ℕ} (hk : 1 ≤ k) (m₀ : ℤ) :
    smartTargetVec hk m₀ =
      WithLp.toLp 2 fun i : Fin k ↦
        if i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ then -(m₀ : ℝ) else 0 := rfl

@[simp, grind =]
theorem smartTargetVec_apply {k : ℕ} (hk : 1 ≤ k) (m₀ : ℤ) (i : Fin k) :
    smartTargetVec hk m₀ i =
      if i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ then -(m₀ : ℝ) else 0 := rfl

/-- Coordinatewise bridge between `smartTargetVec` and `Real.approxTargetVec`. -/
theorem smartTargetVec_eq_approxTargetVec {k : ℕ} (hk : 1 ≤ k) (m₀ : ℤ) (i : Fin k) :
    smartTargetVec hk m₀ i = (Real.approxTargetVec 1 (m₀ : ℝ)).ofLp (smartCoordProj i) := by
  by_cases hi : i.1 + 1 < k
  · have hne : i ≠ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    simp only [smartTargetVec_apply, hne, smartCoordProj, hi, ↓reduceIte,
      Real.approxTargetVec_ofLp_castSucc]
  · have heq : i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [smartCoordProj]; simp only [hi, ↓reduceIte, Real.approxTargetVec_ofLp_last, one_mul]
    rw [smartTargetVec_apply]; simp only [heq, ↓reduceIte]

/-- Sum of squared coordinate bounds `S = ∑_{i < k - 1} X_i²` in Smart's approximation reduction. -/
@[expose] def smartSumSq {k : ℕ} (X : Fin k → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), X i ^ 2

/-- Definitional expansion of `smartSumSq`. -/
theorem smartSumSq_def {k : ℕ} (X : Fin k → ℝ) :
    smartSumSq X = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), X i ^ 2 := rfl

/-- `smartSumSq X` is always nonnegative. -/
theorem smartSumSq_nonneg {k : ℕ} (X : Fin k → ℝ) : 0 ≤ smartSumSq X :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a uniform bound `X₀` on `Fin (n + 1)`, `smartSumSq` agrees with `Real.smartS n X₀`. -/
theorem smartSumSq_const (n : ℕ) (X₀ : ℝ) :
    smartSumSq (fun _ : Fin (n + 1) ↦ X₀) = Real.smartS n X₀ := by
  rw [smartSumSq_def, Real.smartS_def, Finset.sum_const, nsmul_eq_mul]; congr 1
  have heq : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 + 1 < n + 1) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.succ_lt_succ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Half-sum bound `T = (1 + ∑_i X_i) / 2` in Smart's nearest-integer approximation reduction. -/
@[expose] noncomputable def smartHalfSum {k : ℕ} (X : Fin k → ℝ) : ℝ := (1 + ∑ i : Fin k, X i) / 2

/-- Definitional expansion of `smartHalfSum`. -/
theorem smartHalfSum_def {k : ℕ} (X : Fin k → ℝ) : smartHalfSum X = (1 + ∑ i : Fin k, X i) / 2 :=
  rfl

/-- For a uniform bound `X₀` on `Fin k`, `smartHalfSum` agrees with `Real.smartT k X₀`. -/
theorem smartHalfSum_const (k : ℕ) (X₀ : ℝ) :
    smartHalfSum (fun _ : Fin k ↦ X₀) = Real.smartT k X₀ := by
  rw [smartHalfSum_def, Real.smartT_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Exact squared Euclidean distance from an integer combination of columns of `smartApproxMatrix m`
to `smartTargetVec hk m₀`. -/
theorem norm_sum_smul_smartApproxMatrix_sub_sq {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℤ) (m₀ : ℤ)
    (x : Fin k → ℤ) :
    ‖(∑ j : Fin k, (x j : ℝ) • euclidColVec (smartApproxMatrix m) j) - smartTargetVec hk m₀‖ ^ 2 =
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), (x i : ℝ) ^ 2) +
        ((m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ)) ^ 2 := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let v := (∑ j : Fin k, (x j : ℝ) • euclidColVec (smartApproxMatrix m) j) - smartTargetVec hk m₀
  have hcoord : ∀ i : Fin k,
      v i = if i.1 + 1 < k then (x i : ℝ) else (m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ) :=
    fun i ↦ by
      dsimp [v]; rw [sum_smul_euclidColVec]
      change (smartApproxMatrix m *ᵥ fun j ↦ (x j : ℝ)) i - smartTargetVec hk m₀ i = _
      by_cases hi : i.1 + 1 < k
      · have hne : i ≠ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [smartTargetVec_apply]
        simp only [hne, hi, ↓reduceIte, sub_zero, Matrix.mulVec, dotProduct]
        rw [Fintype.sum_eq_single i (fun j hj ↦ by
          rw [smartApproxMatrix_apply]; simp only [hi, hj.symm, ↓reduceIte, zero_mul])]
        rw [smartApproxMatrix_apply]; simp only [hi, ↓reduceIte, one_mul]
      · have heq : i = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext (by have := i.2; dsimp; omega)
        have ht : smartTargetVec hk m₀ i = -(m₀ : ℝ) := by
          rw [smartTargetVec_apply]; simp only [heq, ↓reduceIte]
        simp only [hi, ↓reduceIte, ht, sub_neg_eq_add]
        rw [add_comm]; congr 1
        change ∑ j : Fin k, smartApproxMatrix m i j * (x j : ℝ) = _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smartApproxMatrix_apply]; simp only [hi, ↓reduceIte, mul_comm]
  have herase : Finset.univ.erase last = Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun hne ↦ by have hv : i.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h); have := i.2; omega,
      fun hi h ↦ by subst h; dsimp [last] at hi; omega⟩
  change ‖v‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase Finset.univ (fun i : Fin k ↦ ‖v i‖ ^ 2) (Finset.mem_univ last),
    herase, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i.1 + 1 < k := (Finset.mem_filter.mp hi).2
    rw [hcoord i]; simp only [hi', ↓reduceIte, Real.norm_eq_abs, sq_abs]
  · have hnlt : ¬ (last.1 + 1 < k) := by dsimp [last]; omega
    rw [hcoord last]; simp only [hnlt, ↓reduceIte, Real.norm_eq_abs, sq_abs]

private lemma sum_mul_eq_last_of_forall_lt_zero {k : ℕ} (hk : 1 ≤ k) (m x : Fin k → ℤ)
    (hall : ∀ i : Fin k, i.1 + 1 < k → x i = 0) :
    ∑ j : Fin k, (x j : ℝ) * (m j : ℝ) =
      (x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : ℝ) *
        (m ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : ℝ) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  refine Finset.sum_eq_single last (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ last) h)
  have hj_lt : j.1 + 1 < k := by
    have hne : j.1 ≠ k - 1 := fun hv ↦ hj (Fin.ext hv)
    have := j.2; omega
  rw [hall j hj_lt, Int.cast_zero, zero_mul]

/-- Equality criterion characterizing when a lattice point of `smartApproxMatrix m` coincides with
`smartTargetVec hk m₀`. -/
theorem sum_smul_smartApproxMatrix_eq_smartTargetVec_iff {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℤ)
    (m₀ : ℤ) (x : Fin k → ℤ) :
    (∑ j : Fin k, (x j : ℝ) • euclidColVec (smartApproxMatrix m) j) = smartTargetVec hk m₀ ↔
      (∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        m₀ + x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * m ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = 0 := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff,
    norm_sum_smul_smartApproxMatrix_sub_sq hk m m₀ x]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), (x i : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h0
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), (x i : ℝ) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ))]
    have h2 : (m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hall : ∀ i : Fin k, i.1 + 1 < k → x i = 0 := fun i hi ↦ by
      have hxi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact_mod_cast sq_eq_zero_iff.mp hxi
    rw [sum_mul_eq_last_of_forall_lt_zero hk m x hall] at h2
    exact ⟨hall, by exact_mod_cast h2⟩
  · rintro ⟨hall, hlast⟩
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), (x i : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hall i (Finset.mem_filter.mp hi).2, Int.cast_zero, sq, zero_mul]
    have h2 : (m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ) = 0 := by
      rw [sum_mul_eq_last_of_forall_lt_zero hk m x hall]; exact_mod_cast hlast
    rw [h1, h2]; ring

private lemma smart_reduction_core {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℤ} {m₀ : ℤ}
    {η X : Fin k → ℝ} {x : Fin k → ℤ} {η₀ C c₂ c₃ c₄ H E : ℝ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (herr : |((m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ)) -
      C * (η₀ + ∑ i : Fin k, (x i : ℝ) * η i)| ≤ E)
    (hdist : c₂ ≤ latticeDist (euclidColLattice (smartApproxMatrix m)) (smartTargetVec hk m₀))
    (hE_lt : E ^ 2 + smartSumSq X < c₂ ^ 2) :
    ((∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        m₀ + x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ * m ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = 0) ∨
      H ≤ (1 / c₄) *
        (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartSumSq X) - E)) := by
  let v := ∑ j : Fin k, (x j : ℝ) • euclidColVec (smartApproxMatrix m) j
  by_cases hv_eq : v = smartTargetVec hk m₀
  · exact Or.inl ((sum_smul_smartApproxMatrix_eq_smartTargetVec_iff hk m m₀ x).mp hv_eq)
  · right
    have hc₂_sq : c₂ ^ 2 ≤ ‖v - smartTargetVec hk m₀‖ ^ 2 :=
      pow_le_pow_left₀ hc₂ (hdist.trans (latticeDist_le_norm_sub ⟨x, rfl⟩ hv_eq)) 2
    rw [norm_sum_smul_smartApproxMatrix_sub_sq hk m m₀ x] at hc₂_sq
    have hsum_sq_le :
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 + 1 < k), (x i : ℝ) ^ 2 ≤ smartSumSq X := by
      rw [smartSumSq_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs (x i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    let A := (m₀ : ℝ) + ∑ j : Fin k, (x j : ℝ) * (m j : ℝ)
    let Λ := η₀ + ∑ j : Fin k, (x j : ℝ) * η j
    have hsqrt_le : Real.sqrt (c₂ ^ 2 - smartSumSq X) ≤ |A| :=
      (Real.sqrt_le_sqrt (by linarith : c₂ ^ 2 - smartSumSq X ≤ A ^ 2)).trans_eq
        (Real.sqrt_sq_eq_abs A)
    have hA_le : |A| ≤ C * c₃ * Real.exp (-c₄ * H) + E := by
      calc |A| = |C * Λ + (A - C * Λ)| := by ring_nf
        _ ≤ |C * Λ| + |A - C * Λ| := abs_add_le _ _
        _ = C * |Λ| + |A - C * Λ| := by rw [abs_mul, abs_of_pos hC]
        _ ≤ C * (c₃ * Real.exp (-c₄ * H)) + E :=
            add_le_add (mul_le_mul_of_nonneg_left hlin hC.le) herr
        _ = C * c₃ * Real.exp (-c₄ * H) + E := by ring
    have hE_lt_sqrt : E < Real.sqrt (c₂ ^ 2 - smartSumSq X) := by
      rw [← Real.sqrt_sq ((abs_nonneg _).trans herr)]
      exact Real.sqrt_lt_sqrt (sq_nonneg E) (by linarith)
    have hlog := Real.log_le_log (sub_pos.mpr hE_lt_sqrt) (by linarith :
      Real.sqrt (c₂ ^ 2 - smartSumSq X) - E ≤ C * c₃ * Real.exp (-c₄ * H))
    rw [Real.log_mul (mul_pos hC hc₃).ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
    rw [one_div_mul_eq_div, le_div_iff₀ hc₄]; linarith

private lemma abs_inhom_rounding_error_le {k : ℕ} {m : Fin k → ℤ} {m₀ : ℤ}
    {η X : Fin k → ℝ} {x : Fin k → ℤ} {η₀ C δ : ℝ}
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hm₀ : |C * η₀ - (m₀ : ℝ)| ≤ δ) (hm : ∀ i : Fin k, |C * η i - (m i : ℝ)| ≤ δ) :
    |((m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ)) -
        C * (η₀ + ∑ i : Fin k, (x i : ℝ) * η i)| ≤
      δ * (1 + ∑ i : Fin k, X i) := by
  have hrew : ((m₀ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (m i : ℝ)) -
      C * (η₀ + ∑ i : Fin k, (x i : ℝ) * η i) =
      ((m₀ : ℝ) - C * η₀) + ∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i) := by
    rw [mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  calc |((m₀ : ℝ) - C * η₀) + ∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i)|
      ≤ |(m₀ : ℝ) - C * η₀| + |∑ i : Fin k, (x i : ℝ) * ((m i : ℝ) - C * η i)| := abs_add_le _ _
    _ ≤ δ + ∑ i : Fin k, |(x i : ℝ) * ((m i : ℝ) - C * η i)| :=
        add_le_add (by rw [abs_sub_comm]; exact hm₀) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ δ + ∑ i : Fin k, X i * δ := add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul (hx i) (hm i) (abs_nonneg _) ((abs_nonneg _).trans (hx i)))
    _ = δ * (1 + ∑ i : Fin k, X i) := by rw [← Finset.sum_mul]; ring

/-- **Smart's Inhomogeneous Approximation Lattice Reduction (Nearest-Integer Form)**: with
`m_i = round (C * η_i)` and `m₀ = round (C * η₀)`, if `c₂ ≥ 0` bounds the lattice distance to
`smartTargetVec hk (round (C * η₀))` and `smartHalfSum X ^ 2 + smartSumSq X < c₂ ^ 2`, then either
`x_i = 0` for all `i < k - 1` and `round (C * η₀) + x_{k-1} * round (C * η_{k-1}) = 0`, or
`H ≤ (1 / c₄) * (log (C * c₃) - log (√(c₂² - smartSumSq X) - smartHalfSum X))`. -/
theorem smart_lemma_vi_1_round {k : ℕ} (hk : 1 ≤ k) {η X : Fin k → ℝ} {x : Fin k → ℤ}
    {η₀ C c₂ c₃ c₄ H : ℝ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hdist : c₂ ≤ latticeDist
      (euclidColLattice (smartApproxMatrix fun i ↦ round (C * η i)))
      (smartTargetVec hk (round (C * η₀))))
    (hT_lt : smartHalfSum X ^ 2 + smartSumSq X < c₂ ^ 2) :
    ((∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        round (C * η₀) + x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ *
          round (C * η ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) = 0) ∨
      H ≤ (1 / c₄) *
        (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartSumSq X) - smartHalfSum X)) := by
  have herr : |((round (C * η₀) : ℝ) + ∑ i : Fin k, (x i : ℝ) * (round (C * η i) : ℝ)) -
      C * (η₀ + ∑ i : Fin k, (x i : ℝ) * η i)| ≤ smartHalfSum X :=
    (abs_inhom_rounding_error_le hx (abs_sub_round _) (fun i ↦ abs_sub_round _)).trans_eq
      (by rw [smartHalfSum_def]; ring)
  exact smart_reduction_core hk hC hc₂ hc₃ hc₄ hx hlin herr hdist hT_lt

/-- **Smart's Inhomogeneous Approximation Lattice Reduction (Floor-Rounded Form)**: with
`m_i = ⌊C * η_i⌋` and `m₀ = ⌊C * η₀⌋`, each rounding error is bounded by `1`, so under
`(2 * smartHalfSum X) ^ 2 + smartSumSq X < c₂ ^ 2` either `x_i = 0` for all `i < k - 1` and
`⌊C * η₀⌋ + x_{k-1} * ⌊C * η_{k-1}⌋ = 0`, or
`H ≤ (1 / c₄) * (log (C * c₃) - log (√(c₂² - smartSumSq X) - 2 * smartHalfSum X))`. -/
theorem smart_lemma_vi_1_floor {k : ℕ} (hk : 1 ≤ k) {η X : Fin k → ℝ} {x : Fin k → ℤ}
    {η₀ C c₂ c₃ c₄ H : ℝ}
    (hC : 0 < C) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hdist : c₂ ≤ latticeDist
      (euclidColLattice (smartApproxMatrix fun i ↦ ⌊C * η i⌋))
      (smartTargetVec hk ⌊C * η₀⌋))
    (hT_lt : (2 * smartHalfSum X) ^ 2 + smartSumSq X < c₂ ^ 2) :
    ((∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        ⌊C * η₀⌋ + x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ *
          ⌊C * η ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩⌋ = 0) ∨
      H ≤ (1 / c₄) *
        (Real.log (C * c₃) -
          Real.log (Real.sqrt (c₂ ^ 2 - smartSumSq X) - 2 * smartHalfSum X)) := by
  have hfloor : ∀ t : ℝ, |t - (⌊t⌋ : ℝ)| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]; linarith [Int.lt_floor_add_one t]
  have herr : |((⌊C * η₀⌋ : ℝ) + ∑ i : Fin k, (x i : ℝ) * (⌊C * η i⌋ : ℝ)) -
      C * (η₀ + ∑ i : Fin k, (x i : ℝ) * η i)| ≤ 2 * smartHalfSum X :=
    (abs_inhom_rounding_error_le hx (hfloor _) (fun i ↦ hfloor _)).trans_eq
      (by rw [smartHalfSum_def]; ring)
  exact smart_reduction_core hk hC hc₂ hc₃ hc₄ hx hlin herr hdist hT_lt

/-- LLL-basis specialization of `smart_lemma_vi_1_round` with `c₂ = lllC2 hk B y` for any
full-rank basis `B` of the nearest-integer approximation lattice. -/
theorem smart_lemma_vi_1_round_of_lll {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    {η X : Fin k → ℝ} {x : Fin k → ℤ} {η₀ C c₃ c₄ H : ℝ} (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hB : LinearIndependent ℝ (euclidColVec B))
    (hL : (euclidColLattice B) = (euclidColLattice (smartApproxMatrix fun i ↦ round (C * η i))))
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hT_lt : smartHalfSum X ^ 2 + smartSumSq X <
      lllC2 hk B (smartTargetVec hk (round (C * η₀))) ^ 2) :
    ((∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        (x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : ℝ) =
          -(round (C * η₀) : ℝ) / (round (C * η ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : ℝ)) ∨
      H ≤ (1 / c₄) * (Real.log (C * c₃) - Real.log
        (Real.sqrt (lllC2 hk B (smartTargetVec hk (round (C * η₀))) ^ 2 - smartSumSq X) -
          smartHalfSum X)) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let y := smartTargetVec hk (round (C * η₀))
  have hm_ne : (round (C * η last) : ℝ) ≠ 0 := by
    have hdet_pos := abs_det_eq_of_euclidColLattice_eq hB hL ▸
      abs_det_pos_of_linearIndependent_euclidColVec hB
    rw [det_smartApproxMatrix hk] at hdet_pos; exact abs_pos.mp hdet_pos
  have hdist : lllC2 hk B y ≤
      latticeDist (euclidColLattice (smartApproxMatrix fun i ↦ round (C * η i))) y := by
    rw [← hL]; exact lllC2_le_latticeDist hk hB y
  rcases smart_lemma_vi_1_round hk hC (lllC2_nonneg hk hB y) hc₃ hc₄ hx hlin hdist hT_lt with
    ⟨hall, hlast⟩ | hH
  · refine Or.inl ⟨hall, (eq_div_iff hm_ne).mpr ?_⟩
    have hreal : (round (C * η₀) : ℝ) + (x last : ℝ) * (round (C * η last) : ℝ) = 0 := by
      exact_mod_cast hlast
    linarith
  · exact Or.inr hH

/-- LLL-basis specialization of `smart_lemma_vi_1_floor` with `c₂ = lllC2 hk B y` for any
full-rank basis `B` of the floor-rounded approximation lattice. -/
theorem smart_lemma_vi_1_floor_of_lll {k : ℕ} (hk : 1 ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    {η X : Fin k → ℝ} {x : Fin k → ℤ} {η₀ C c₃ c₄ H : ℝ} (hC : 0 < C) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄)
    (hB : LinearIndependent ℝ (euclidColVec B))
    (hL : (euclidColLattice B) = (euclidColLattice (smartApproxMatrix fun i ↦ ⌊C * η i⌋)))
    (hx : ∀ i : Fin k, |(x i : ℝ)| ≤ X i)
    (hlin : |η₀ + ∑ i : Fin k, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H))
    (hT_lt : (2 * smartHalfSum X) ^ 2 + smartSumSq X <
      lllC2 hk B (smartTargetVec hk ⌊C * η₀⌋) ^ 2) :
    ((∀ i : Fin k, i.1 + 1 < k → x i = 0) ∧
        (x ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : ℝ) =
          -(⌊C * η₀⌋ : ℝ) / (⌊C * η ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩⌋ : ℝ)) ∨
      H ≤ (1 / c₄) * (Real.log (C * c₃) - Real.log
        (Real.sqrt (lllC2 hk B (smartTargetVec hk ⌊C * η₀⌋) ^ 2 - smartSumSq X) -
          2 * smartHalfSum X)) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  let y := smartTargetVec hk ⌊C * η₀⌋
  have hm_ne : (⌊C * η last⌋ : ℝ) ≠ 0 := by
    have hdet_pos := abs_det_eq_of_euclidColLattice_eq hB hL ▸
      abs_det_pos_of_linearIndependent_euclidColVec hB
    rw [det_smartApproxMatrix hk] at hdet_pos; exact abs_pos.mp hdet_pos
  have hdist : lllC2 hk B y ≤
      latticeDist (euclidColLattice (smartApproxMatrix fun i ↦ ⌊C * η i⌋)) y := by
    rw [← hL]; exact lllC2_le_latticeDist hk hB y
  rcases smart_lemma_vi_1_floor hk hC (lllC2_nonneg hk hB y) hc₃ hc₄ hx hlin hdist hT_lt with
    ⟨hall, hlast⟩ | hH
  · refine Or.inl ⟨hall, (eq_div_iff hm_ne).mpr ?_⟩
    have hreal : (⌊C * η₀⌋ : ℝ) + (x last : ℝ) * (⌊C * η last⌋ : ℝ) = 0 := by exact_mod_cast hlast
    linarith
  · exact Or.inr hH

private lemma linearIndependent_counterexample_eta :
    LinearIndependent ℚ
      ![(1 - Real.sqrt 2 / 1000 : ℝ), 3 - Real.sqrt 3 / 1000, -4 - Real.sqrt 5 / 1000] := by
  have hsq : ∀ i : Fin 4, Squarefree (![1, 2, 3, 5] i) := fun i ↦ by
    fin_cases i
    · exact squarefree_one
    · exact Nat.prime_two.squarefree
    · exact Nat.prime_three.squarefree
    · exact (by decide : Nat.Prime 5).squarefree
  have hli := Real.linearIndependent_sqrt_of_squarefree (l := ![1, 2, 3, 5]) (by decide) hsq
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro q hq
  rw [Fin.sum_univ_three] at hq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hq
  have hcomb :
      (q 0 + 3 * q 1 - 4 * q 2) • √((![1, 2, 3, 5] : Fin 4 → ℕ) 0 : ℝ) +
        (-q 0 / 1000) • √((![1, 2, 3, 5] : Fin 4 → ℕ) 1 : ℝ) +
        (-q 1 / 1000) • √((![1, 2, 3, 5] : Fin 4 → ℕ) 2 : ℝ) +
        (-q 2 / 1000) • √((![1, 2, 3, 5] : Fin 4 → ℕ) 3 : ℝ) = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one,
      Real.sqrt_one, Nat.cast_ofNat, Rat.smul_def] at hq ⊢
    push_cast; linarith
  let g : Fin 4 → ℚ := ![q 0 + 3 * q 1 - 4 * q 2, -q 0 / 1000, -q 1 / 1000, -q 2 / 1000]
  have hg : ∑ j : Fin 4, g j • √((![1, 2, 3, 5] : Fin 4 → ℕ) j : ℝ) = 0 := by
    rw [Fin.sum_univ_four]; simpa [g, add_assoc] using hcomb
  have h1 := hli g hg 1; have h2 := hli g hg 2; have h3 := hli g hg 3
  simp only [g, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  intro i; fin_cases i <;> dsimp at * <;> linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog := Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) < Real.exp 1)
  rwa [Real.log_exp] at hlog

private lemma exp_neg_five_gt : (27 : ℝ) / 5000 < Real.exp (-5 : ℝ) := by
  have hstep := Real.add_one_lt_exp (by norm_num : (-(1 / 20 : ℝ)) ≠ 0)
  have h19 : (19 / 20 : ℝ) < Real.exp (-(1 / 20 : ℝ)) := by linarith
  have heq : Real.exp (-5 : ℝ) = Real.exp (-(1 / 20 : ℝ)) ^ 100 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq]
  exact (by norm_num : (27 : ℝ) / 5000 < (19 / 20 : ℝ) ^ 100).trans
    (pow_lt_pow_left₀ h19 (by norm_num) (by decide))

/-- Counterexample to the literal floor-rounded version of Smart's reduction with nearest-integer
threshold `T = smartHalfSum X`: all standing and local assumptions hold in dimension `k = 2`
(including `ℚ`-linear independence of `η₀, η 0, η 1`, an LLL-reduced basis `B` of the floor
lattice, and strict `smartHalfSum X ^ 2 + smartSumSq X < c₂ ^ 2`), yet both disjuncts of the
literal conclusion fail (`x 0 ≠ 0` and `H > (1 / c₄) * (log (C * c₃) - log (√(c₂² - S) - T))`). -/
theorem lemma_2_6_floor_counterexample :
    let C : ℝ := 1
    let X : Fin 2 → ℝ := ![1, 1]
    let x : Fin 2 → ℤ := ![1, 1]
    let η₀ : ℝ := 1 - Real.sqrt 2 / 1000
    let η : Fin 2 → ℝ := ![3 - Real.sqrt 3 / 1000, -4 - Real.sqrt 5 / 1000]
    let c₃ : ℝ := 1
    let c₄ : ℝ := 1
    let H : ℝ := 5
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then 1 else 2)
    let y : EuclideanSpace ℝ (Fin 2) := smartTargetVec (by decide) ⌊C * η₀⌋
    let c₂ : ℝ := lllC2 (by decide) B y
    0 < C ∧ 0 < c₃ ∧ 0 < c₄ ∧ (∀ i : Fin 2, |(x i : ℝ)| ≤ X i) ∧
      LinearIndependent ℚ ![η₀, η 0, η 1] ∧
      |η₀ + ∑ i : Fin 2, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H) ∧
      LinearIndependent ℝ (euclidColVec B) ∧
      (euclidColLattice B) = (euclidColLattice (smartApproxMatrix fun i : Fin 2 ↦ ⌊C * η i⌋)) ∧
      IsLovaszReduced (3 / 4) (euclidColVec B) ∧ 0 < c₂ ∧
      c₂ ≤ latticeDist (euclidColLattice (smartApproxMatrix fun i : Fin 2 ↦ ⌊C * η i⌋)) y ∧
      smartHalfSum X ^ 2 + smartSumSq X < c₂ ^ 2 ∧
      0 < Real.sqrt (c₂ ^ 2 - smartSumSq X) - smartHalfSum X ∧ x 0 ≠ 0 ∧
      ¬ (H ≤ (1 / c₄) *
        (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartSumSq X) - smartHalfSum X))) := by
  intro C X x η₀ η c₃ c₄ H B y c₂
  have hsqrt2_lt : Real.sqrt 2 < 71 / 50 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 50) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 87 / 50 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 87 / 50) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 112 / 50 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 112 / 50) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hf₀ : ⌊C * η₀⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by dsimp [C, η₀]; linarith, by dsimp [C, η₀]; linarith⟩
  have hf₁ : ⌊C * η 0⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by dsimp [C, η]; linarith, by dsimp [C, η]; linarith⟩
  have hf₂ : ⌊C * η 1⌋ = -5 :=
    Int.floor_eq_iff.mpr ⟨by dsimp [C, η]; linarith, by dsimp [C, η]; linarith⟩
  have hlin : |η₀ + ∑ i : Fin 2, (x i : ℝ) * η i| ≤ c₃ * Real.exp (-c₄ * H) := by
    rw [Fin.sum_univ_two]
    have hval : η₀ + ((x 0 : ℝ) * η 0 + (x 1 : ℝ) * η 1) =
        -(Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5) / 1000 := by dsimp [η₀, η, x]; ring
    rw [hval, neg_div, abs_neg, abs_of_pos (by positivity)]
    have hnum : (Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 5) / 1000 < 27 / 5000 := by linarith
    have hrhs : c₃ * Real.exp (-c₄ * H) = Real.exp (-5 : ℝ) := by dsimp [c₃, c₄, H]; ring_nf
    rw [hrhs]; exact hnum.le.trans exp_neg_five_gt.le
  have hB_li : LinearIndependent ℝ (euclidColVec B) :=
    linearIndependent_euclidColVec_iff_det_ne_zero.mpr
      (by rw [Matrix.det_fin_two]; simp [B]; norm_num)
  let U_val : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -2 else 1) else (if j = 0 then -1 else 0)
  let U_inv : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else -2)
  let U : GL (Fin 2) ℤ := ⟨U_val, U_inv,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [U_val, U_inv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [U_val, U_inv, Matrix.mul_apply]⟩
  have hAU : (smartApproxMatrix fun i : Fin 2 ↦ ⌊C * η i⌋) *
      (U : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_val, B, Matrix.mul_apply, Fin.sum_univ_two, hf₁, hf₂]; norm_num
  have hL : (euclidColLattice B) =
      (euclidColLattice (smartApproxMatrix fun i : Fin 2 ↦ ⌊C * η i⌋)) := by
    rw [← hAU, euclidColLattice_mul_map_gl_eq]
  have horth :
      Pairwise (fun i j : Fin 2 ↦ inner ℝ ((euclidColVec B) i) ((euclidColVec B) j) = 0) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, B]
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, B]
    · exact absurd rfl hij
  have hnorm_sq : ∀ j : Fin 2, ‖(euclidColVec B) j‖ ^ 2 = 5 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> simp [B] <;> norm_num
  have hnorm : ∀ j : Fin 2, ‖(euclidColVec B) j‖ = Real.sqrt 5 := fun j ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq j]
  have hlov : IsLovaszReduced (3 / 4) (euclidColVec B) :=
    (isLovaszReduced_iff_isLLLReducedBasisWith (3 / 4) (euclidColVec B)).mpr
      (InnerProductSpace.isLLLReducedBasisWith_of_orthogonal horth fun i hi ↦ by
        rw [hnorm_sq i, hnorm_sq ⟨i.1 + 1, hi⟩]; norm_num)
  have hy_mem : y ∈ (euclidColLattice B) := by
    have hy0 : y = 0 := by ext i; fin_cases i <;> simp [y, hf₀]
    rw [hy0]; exact (euclidColLattice B).zero_mem
  have hgso_eq : gsoVec (euclidColVec B) = (euclidColVec B) := funext fun j ↦ by
    rw [gsoVec_def]; exact congrFun (InnerProductSpace.gramSchmidt_of_orthogonal ℝ horth) j
  have hc₂_eq : c₂ = Real.sqrt 5 := by
    change lllC2 (by decide) B y = Real.sqrt 5
    rw [lllC2_eq_sigma_mul_inf_gsoVec (by decide) hB_li y, lllSigma_of_mem hy_mem, one_mul]
    exact le_antisymm
      ((Finset.inf'_le (fun j : Fin 2 ↦ ‖gsoVec (euclidColVec B) j‖)
        (Finset.mem_univ 0)).trans_eq (by rw [hgso_eq, hnorm 0]))
      (Finset.le_inf' _ _ fun j _ ↦ by rw [hgso_eq, hnorm j])
  have hc₂_sq : c₂ ^ 2 = 5 := by rw [hc₂_eq, Real.sq_sqrt (by norm_num)]
  have hS : smartSumSq X = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ i.1 + 1 < 2) = {0} := by decide
    rw [smartSumSq_def, hfilt, Finset.sum_singleton]; dsimp [X]; norm_num
  have hT : smartHalfSum X = 3 / 2 := by
    rw [smartHalfSum_def, Fin.sum_univ_two]; dsimp [X]; norm_num
  have hpos_arg : 0 < Real.sqrt (c₂ ^ 2 - smartSumSq X) - smartHalfSum X := by
    rw [hc₂_sq, hS, hT, show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hnot_H : ¬ (H ≤ (1 / c₄) *
      (Real.log (C * c₃) - Real.log (Real.sqrt (c₂ ^ 2 - smartSumSq X) - smartHalfSum X))) := by
    rw [hc₂_sq, hS, hT, show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [C, c₃, c₄, H]
    rw [mul_one, Real.log_one, zero_sub, one_div_one, one_mul,
      show (2 : ℝ) - 3 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith [log_two_lt_one]
  have hdist :
      c₂ ≤ latticeDist (euclidColLattice (smartApproxMatrix fun i : Fin 2 ↦ ⌊C * η i⌋)) y := by
    rw [← hL]; exact lllC2_le_latticeDist (by decide) hB_li y
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, linearIndependent_counterexample_eta, hlin,
    hB_li, hL, hlov, by rw [hc₂_eq]; exact hsqrt5_pos, hdist,
    by rw [hc₂_sq, hS, hT]; norm_num, hpos_arg, by decide, hnot_H⟩
  intro i; fin_cases i <;> simp [x, X]


/-! ## Simultaneous-Approximation Multiplier Bound and Guzmán–Sánchez–Luca Bounds -/


/-- Simultaneous-approximation multiplier bound: for any natural multiplier `q : ℕ`, inhomogeneous
shift `η₀ : ℝ`, finite family `η : ι → ℝ`, and integer coefficients `x : ι → ℤ`,
`Real.distInt (q * η₀) - ∑ i, |x i| * Real.distInt (q * η i) ≤ q * |η₀ + ∑ i, x i * η i|`. -/
theorem abs_inhomLinearForm_ge_of_mul_distInt {ι : Type*} [Fintype ι] (q : ℕ) (η₀ : ℝ)
    (η : ι → ℝ) (x : ι → ℤ) :
    Real.distInt ((q : ℝ) * η₀) - ∑ i : ι, |(x i : ℝ)| * Real.distInt ((q : ℝ) * η i) ≤
      (q : ℝ) * |η₀ + ∑ i : ι, (x i : ℝ) * η i| := by
  let p : ι → ℤ := fun i ↦ round ((q : ℝ) * η i)
  let N : ℤ := -∑ i : ι, x i * p i
  have h1 : Real.distInt ((q : ℝ) * η₀) ≤ |(q : ℝ) * η₀ + ∑ i : ι, (x i : ℝ) * (p i : ℝ)| :=
    (Real.distInt_le_abs_sub_int ((q : ℝ) * η₀) N).trans_eq
      (by congr 1; dsimp [N]; push_cast; ring)
  have hrew : (q : ℝ) * η₀ + ∑ i : ι, (x i : ℝ) * (p i : ℝ) =
      (q : ℝ) * (η₀ + ∑ i : ι, (x i : ℝ) * η i) -
        ∑ i : ι, (x i : ℝ) * ((q : ℝ) * η i - (p i : ℝ)) := by
    have hsum : ∑ i : ι, (x i : ℝ) * ((q : ℝ) * η i - (p i : ℝ)) =
        (∑ i : ι, (q : ℝ) * ((x i : ℝ) * η i)) - ∑ i : ι, (x i : ℝ) * (p i : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_add, Finset.mul_sum, hsum]; ring
  have h2 : |(q : ℝ) * η₀ + ∑ i : ι, (x i : ℝ) * (p i : ℝ)| ≤
      (q : ℝ) * |η₀ + ∑ i : ι, (x i : ℝ) * η i| +
        ∑ i : ι, |(x i : ℝ)| * Real.distInt ((q : ℝ) * η i) := by
    rw [hrew]
    calc |(q : ℝ) * (η₀ + ∑ i : ι, (x i : ℝ) * η i) -
            ∑ i : ι, (x i : ℝ) * ((q : ℝ) * η i - (p i : ℝ))|
        ≤ |(q : ℝ) * (η₀ + ∑ i : ι, (x i : ℝ) * η i)| +
            |∑ i : ι, (x i : ℝ) * ((q : ℝ) * η i - (p i : ℝ))| := abs_sub _ _
      _ ≤ (q : ℝ) * |η₀ + ∑ i : ι, (x i : ℝ) * η i| +
            ∑ i : ι, |(x i : ℝ) * ((q : ℝ) * η i - (p i : ℝ))| :=
          add_le_add (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)])
            (Finset.abs_sum_le_sum_abs _ _)
      _ = (q : ℝ) * |η₀ + ∑ i : ι, (x i : ℝ) * η i| +
            ∑ i : ι, |(x i : ℝ)| * Real.distInt ((q : ℝ) * η i) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, Real.distInt_def]
  linarith

private lemma log_lt_half_of_pos {s : ℝ} (hs : 0 < s) : Real.log s < s / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hs)
  have h2 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog2 : Real.log 2 < 1 := by
    have h := Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) < Real.exp 1)
    rwa [Real.log_exp] at h
  rw [Real.log_div hs.ne' two_ne_zero] at h1
  linarith

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hhalf : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith
  have heq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [heq]; nlinarith

/-- **Guzmán–Sánchez–Luca Logarithmic Ratio Bound (Real Exponent Form)**: if `1 ≤ m`,
`(4 * m ^ 2) ^ m < T`, `1 < x`, and `x / (Real.log x) ^ m < T`, then
`x < 2 ^ m * T * (Real.log T) ^ m`. -/
theorem lt_two_rpow_mul_log_rpow_of_div_log_rpow_lt {m T x : ℝ}
    (hm : 1 ≤ m) (hT : (4 * m ^ 2) ^ m < T) (hx : 1 < x) (hdiv : x / (Real.log x) ^ m < T) :
    x < (2 : ℝ) ^ m * T * (Real.log T) ^ m := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have h4_rpow_le : (4 : ℝ) ^ m ≤ (4 * m ^ 2) ^ m :=
    Real.rpow_le_rpow (by norm_num) (by nlinarith) hm_pos.le
  have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hm
  have h4_lt_T : 4 < T := (h4_le.trans h4_rpow_le).trans_lt hT
  have hT_pos : 0 < T := by positivity
  have h1_lt_logT : 1 < Real.log T := by
    have h := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_four.trans h4_lt_T)
    rwa [Real.log_exp] at h
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans h1_lt_logT
  let u : ℝ := T ^ (1 / m)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hT_pos _
  have h4m2_lt_u : 4 * m ^ 2 < u := by
    have h := Real.rpow_lt_rpow (by positivity) hT (one_div_pos.mpr hm_pos)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h
  have h2m_lt_sqrt : 2 * m < Real.sqrt u :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * m) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have h2logT_lt_u : 2 * Real.log T < u := by
    have hlog_u : Real.log u = (1 / m) * Real.log T := Real.log_rpow hT_pos (1 / m)
    have hlog_sqrt : Real.log u = 2 * Real.log (Real.sqrt u) := by
      conv_lhs => rw [← Real.sq_sqrt hu_pos.le, Real.log_pow, Nat.cast_ofNat]
    have hlt_half := log_lt_half_of_pos (Real.sqrt_pos.mpr hu_pos)
    have hmul1 : 2 * m * Real.log u < 2 * m * Real.sqrt u := by rw [hlog_sqrt]; nlinarith
    have hmul2 : 2 * m * Real.sqrt u < u :=
      (mul_lt_mul_of_pos_right h2m_lt_sqrt (Real.sqrt_pos.mpr hu_pos)).trans_eq
        (Real.mul_self_sqrt hu_pos.le)
    have h2m_log : 2 * m * Real.log u = 2 * Real.log T := by rw [hlog_u]; field_simp [hm_pos.ne']
    linarith
  let y : ℝ := (2 : ℝ) ^ m * T * (Real.log T) ^ m
  have hy_pos : 0 < y := by positivity
  have hlogy_eq : Real.log y = m * Real.log 2 + Real.log T + m * Real.log (Real.log T) := by
    dsimp [y]; rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hT_pos.ne', Real.log_rpow (by norm_num), Real.log_rpow hlogT_pos]
  have hlogy_lt : Real.log y < 2 * Real.log T := by
    have hlog_lt := Real.log_lt_log (by positivity) h2logT_lt_u
    rw [Real.log_mul two_ne_zero hlogT_pos.ne', Real.log_rpow hT_pos] at hlog_lt
    have hm_mul := mul_lt_mul_of_pos_left hlog_lt hm_pos
    have hrhs : m * (1 / m * Real.log T) = Real.log T := by field_simp [hm_pos.ne']
    rw [mul_add, hrhs] at hm_mul; linarith [hlogy_eq]
  have hm_lt_logy : m < Real.log y := by
    have h1_lt_log4 : 1 < Real.log 4 :=
      Real.log_exp 1 ▸ Real.log_lt_log (Real.exp_pos 1) exp_one_lt_four
    have hm_lt_logT : m < Real.log T := by
      have hlog := Real.log_lt_log (by positivity) (h4_rpow_le.trans_lt hT)
      rw [Real.log_rpow (by norm_num)] at hlog; nlinarith
    nlinarith [hlogy_eq, Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.log_pos h1_lt_logT]
  by_contra! hxy
  have hlogy_pos : 0 < Real.log y := hm_pos.trans hm_lt_logy
  have hlogy_le_logx : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hxy
  have hlogx_pos : 0 < Real.log x := hlogy_pos.trans_le hlogy_le_logx
  have hmono : Real.log y - m * Real.log (Real.log y) ≤
      Real.log x - m * Real.log (Real.log x) := by
    have hquot := Real.log_le_sub_one_of_pos (div_pos hlogx_pos hlogy_pos)
    rw [Real.log_div hlogx_pos.ne' hlogy_pos.ne', div_sub_one hlogy_pos.ne'] at hquot
    have hm_mul := mul_le_mul_of_nonneg_left hquot hm_pos.le
    have hfrac : m * ((Real.log x - Real.log y) / Real.log y) ≤ Real.log x - Real.log y := by
      rw [← mul_div_assoc, div_le_iff₀ hlogy_pos]; nlinarith
    linarith
  have hlow : Real.log T < Real.log y - m * Real.log (Real.log y) := by
    have hlog_lt := Real.log_lt_log hlogy_pos hlogy_lt
    rw [Real.log_mul two_ne_zero hlogT_pos.ne'] at hlog_lt
    have hm_mul := mul_lt_mul_of_pos_left hlog_lt hm_pos
    rw [mul_add] at hm_mul; linarith [hlogy_eq]
  have hupp : Real.log x - m * Real.log (Real.log x) < Real.log T := by
    have hx_lt := (div_lt_iff₀ (Real.rpow_pos_of_pos hlogx_pos m)).mp hdiv
    have hlog_lt := Real.log_lt_log (zero_lt_one.trans hx) hx_lt
    rw [Real.log_mul hT_pos.ne' (Real.rpow_pos_of_pos hlogx_pos m).ne',
      Real.log_rpow hlogx_pos] at hlog_lt
    linarith
  linarith

/-- **Guzmán–Sánchez–Luca Logarithmic Ratio Bound (Natural Exponent Form)**: for `m : ℕ` with
`1 ≤ m`, `(4 * m ^ 2) ^ m < T`, `1 < x`, and `x / (Real.log x) ^ m < T`, one has
`x < 2 ^ m * T * (Real.log T) ^ m`. -/
theorem lt_two_pow_mul_log_pow_of_div_log_pow_lt {m : ℕ} {T x : ℝ}
    (hm : 1 ≤ m) (hT : (4 * (m : ℝ) ^ 2) ^ m < T) (hx : 1 < x)
    (hdiv : x / (Real.log x) ^ m < T) :
    x < (2 : ℝ) ^ m * T * (Real.log T) ^ m := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hT_real : (4 * (m : ℝ) ^ 2) ^ (m : ℝ) < T := by rwa [Real.rpow_natCast]
  have hdiv_real : x / (Real.log x) ^ (m : ℝ) < T := by rwa [Real.rpow_natCast]
  simpa only [Real.rpow_natCast] using
    lt_two_rpow_mul_log_rpow_of_div_log_rpow_lt hm_real hT_real hx hdiv_real

/-- **Guzmán–Sánchez–Luca Logarithmic Ratio Bound (`m = 1` Form)**: if `4 < T`, `1 < x`, and
`x / Real.log x < T`, then `x < 2 * T * Real.log T`. -/
theorem lt_two_mul_log_of_div_log_lt {T x : ℝ}
    (hT : 4 < T) (hx : 1 < x) (hdiv : x / Real.log x < T) :
    x < 2 * T * Real.log T := by
  simpa using lt_two_pow_mul_log_pow_of_div_log_pow_lt (m := 1) le_rfl (by simpa using hT) hx
    (by simpa using hdiv)

end Papers.arxiv_2504_19052
