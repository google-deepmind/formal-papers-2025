module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Lager, Gilles Mordant, Amit Moscovich,
   "Quantifying the noise sensitivity of the Wasserstein metric for images", arXiv:2510.01015
   (v3), https://arxiv.org/abs/2510.01015. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01015.Defs

/-!
# Multiscale Dyadic Partition on `TorusGrid`

Formalizes the canonical nested multiscale dyadic partition on the cyclic $n \times n$ pixel grid
`Papers.arxiv_2510_01015.TorusGrid n`, its finite cell representation, scale-dependent diameter
bounds, and Cauchy–Schwarz cardinality estimates for Lager, Mordant, and Moscovich
(`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`).

## Main declarations

- **1D and 2D dyadic cells**: `Papers.arxiv_2510_01015.dyadicCell1D`,
  `Papers.arxiv_2510_01015.torusDyadicCell`, `Papers.arxiv_2510_01015.torusDyadicCellFinset`,
  `Papers.arxiv_2510_01015.mem_torusDyadicCellFinset`,
  `Papers.arxiv_2510_01015.coe_torusDyadicCellFinset`.
- **Scale radius and multiscale partition**: `Papers.arxiv_2510_01015.torusDyadicRadius`,
  `Papers.arxiv_2510_01015.isMultiscalePartition_torusDyadicCell`,
  `Papers.arxiv_2510_01015.torusDyadicRadius_clog_eq_zero`,
  `Papers.arxiv_2510_01015.torusDyadicRadius_le_two_pow`,
  `Papers.arxiv_2510_01015.torusDyadicRadius_clog_sub_one_le`,
  `Papers.arxiv_2510_01015.torusDyadicRadius_eight_one_gt_quarter_sqrt_two`.
- **Cell cardinality sum bound**:
  `Papers.arxiv_2510_01015.sum_sqrt_card_torusDyadicCellFinset_le`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 3 and Appendix A (`ICML_camera_ready_for_arxiv.tex:591-1386`): `dyadicCell1D`,
    `torusDyadicCell`, `torusDyadicRadius`, `isMultiscalePartition_torusDyadicCell`, and
    `sum_sqrt_card_torusDyadicCellFinset_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory Set
open scoped ENNReal NNReal

private lemma torusGrid_dist_le_aux (n : ℕ) (x y : TorusGrid n) : dist x y ≤ √2 / 2 := by
  rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  have h0 : dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ≤ 1 / 2 := by
    simpa [dist_eq_norm] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
  have h1 : dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ≤ 1 / 2 := by
    simpa [dist_eq_norm] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
  have hsq :
      dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ^ 2 +
        dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ^ 2 ≤ 1 / 2 := by
    nlinarith [dist_nonneg (x := x.toTorus.ofLp 0) (y := y.toTorus.ofLp 0),
      dist_nonneg (x := x.toTorus.ofLp 1) (y := y.toTorus.ofLp 1)]
  calc
    √(dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ^ 2 +
        dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ^ 2) ≤ √(1 / 2) :=
      Real.sqrt_le_sqrt hsq
    _ = √2 / 2 := by
      rw [show (1 / 2 : ℝ) = (√2 / 2) ^ 2 by ring_nf; norm_num, Real.sqrt_sq (by positivity)]

private lemma dist_torusGridCoord_le (n : ℕ) (i j : Fin n) :
    dist (torusGridCoord n i) (torusGridCoord n j) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| / (n : ℝ) := by
  rw [torusGridCoord_def, torusGridCoord_def, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    UnitAddCircle.norm_eq, ← sub_div]
  have hle := round_le (((i.1 : ℝ) - (j.1 : ℝ)) / (n : ℝ)) 0
  rwa [Int.cast_zero, sub_zero, abs_div, Nat.abs_cast] at hle

/-- The `a`-th 1D dyadic cell at scale `k` inside `Fin n`:
`{ i : Fin n | a.1 * n ≤ i.1 * 2 ^ k ∧ i.1 * 2 ^ k < (a.1 + 1) * n }`. -/
@[expose, nolint defsWithUnderscore]
def dyadicCell1D (n k : ℕ) (a : Fin (2 ^ k)) : Set (Fin n) :=
  { i : Fin n | a.1 * n ≤ i.1 * 2 ^ k ∧ i.1 * 2 ^ k < (a.1 + 1) * n }

/-- Definitional equation for `Papers.arxiv_2510_01015.dyadicCell1D`. -/
theorem dyadicCell1D_def (n k : ℕ) (a : Fin (2 ^ k)) :
    dyadicCell1D n k a =
      { i : Fin n | a.1 * n ≤ i.1 * 2 ^ k ∧ i.1 * 2 ^ k < (a.1 + 1) * n } := rfl

/-- Membership characterization for `Papers.arxiv_2510_01015.dyadicCell1D`. -/
@[simp, grind =]
theorem mem_dyadicCell1D (n k : ℕ) (a : Fin (2 ^ k)) (i : Fin n) :
    i ∈ dyadicCell1D n k a ↔ a.1 * n ≤ i.1 * 2 ^ k ∧ i.1 * 2 ^ k < (a.1 + 1) * n := Iff.rfl

private lemma pairwise_disjoint_dyadicCell1D (n k : ℕ) :
    Pairwise (Disjoint on dyadicCell1D n k) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro i ha hb
  rw [mem_dyadicCell1D] at ha hb
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · have hle : (a.1 + 1) * n ≤ b.1 * n := Nat.mul_le_mul_right n hlt
    omega
  · have hle : (b.1 + 1) * n ≤ a.1 * n := Nat.mul_le_mul_right n hlt
    omega

private lemma iUnion_dyadicCell1D_eq_univ (n k : ℕ) :
    (⋃ a : Fin (2 ^ k), dyadicCell1D n k a) = Set.univ := by
  ext i; simp only [mem_iUnion, mem_dyadicCell1D, mem_univ, iff_true]
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : i.1 * 2 ^ k < n * 2 ^ k := Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos zero_lt_two k)
  refine ⟨⟨(i.1 * 2 ^ k) / n, Nat.div_lt_of_lt_mul hlt⟩,
    Nat.mul_comm _ _ ▸ Nat.div_mul_le_self (i.1 * 2 ^ k) n, ?_⟩
  rw [add_mul, one_mul, mul_comm ((i.1 * 2 ^ k) / n) n]; exact Nat.lt_mul_div_succ _ hn

private lemma nested_dyadicCell1D (n k : ℕ) (a' : Fin (2 ^ (k + 1))) (a : Fin (2 ^ k)) :
    dyadicCell1D n (k + 1) a' ⊆ dyadicCell1D n k a ∨
      Disjoint (dyadicCell1D n (k + 1) a') (dyadicCell1D n k a) := by
  let b : Fin (2 ^ k) := ⟨a'.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact a'.isLt)⟩
  have hsub : dyadicCell1D n (k + 1) a' ⊆ dyadicCell1D n k b := by
    intro i hi; rw [mem_dyadicCell1D] at hi ⊢
    rw [show i.1 * 2 ^ (k + 1) = 2 * (i.1 * 2 ^ k) by rw [pow_succ]; ring] at hi
    have hlow : 2 * b.1 ≤ a'.1 := by simpa [b, Nat.mul_comm] using Nat.div_mul_le_self a'.1 2
    have hhi : a'.1 + 1 ≤ 2 * (b.1 + 1) := by
      have := Nat.lt_mul_div_succ a'.1 zero_lt_two; dsimp [b]; omega
    have h1 := (Nat.mul_le_mul_right n hlow).trans hi.1
    have h2 := hi.2.trans_le (Nat.mul_le_mul_right n hhi)
    rw [show 2 * b.1 * n = 2 * (b.1 * n) by ring] at h1
    rw [show 2 * (b.1 + 1) * n = 2 * ((b.1 + 1) * n) by ring] at h2
    exact ⟨by omega, by omega⟩
  by_cases hab : a = b
  · exact Or.inl (hab ▸ hsub)
  · exact Or.inr ((pairwise_disjoint_dyadicCell1D n k (Ne.symm hab)).mono_left hsub)

private lemma abs_sub_le_of_mem_dyadicCell1D {n k : ℕ} {a : Fin (2 ^ k)} {i j : Fin n}
    (hi : i ∈ dyadicCell1D n k a) (hj : j ∈ dyadicCell1D n k a) :
    |(i.1 : ℝ) - (j.1 : ℝ)| ≤ (((n - 1) / 2 ^ k : ℕ) : ℝ) := by
  have hdiff_nat (u v : Fin n) (hu : u ∈ dyadicCell1D n k a) (hv : v ∈ dyadicCell1D n k a) :
      u.1 - v.1 ≤ (n - 1) / 2 ^ k := by
    rw [mem_dyadicCell1D] at hu hv
    refine (Nat.le_div_iff_mul_le (pow_pos zero_lt_two k)).2 ?_
    have hmul : (u.1 - v.1) * 2 ^ k < n := by
      rw [Nat.sub_mul]
      have hsub1 : a.1 * n ≤ v.1 * 2 ^ k := hv.1
      have hsub2 : u.1 * 2 ^ k < a.1 * n + n := by simpa [add_mul, one_mul] using hu.2
      omega
    omega
  rcases le_total i.1 j.1 with hij | hji
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hij)), ← Nat.cast_sub hij]
    exact Nat.cast_le.2 (hdiff_nat j i hj hi)
  · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hji)), ← Nat.cast_sub hji]
    exact Nat.cast_le.2 (hdiff_nat i j hi hj)

/-- The 2D dyadic cell at level `k` indexed by `p : Fin (2 ^ k) × Fin (2 ^ k)` in
`Papers.arxiv_2510_01015.TorusGrid n`. -/
@[expose, nolint defsWithUnderscore]
def torusDyadicCell (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) : Set (TorusGrid n) :=
  { x : TorusGrid n |
    ((torusGridEquiv n).symm x).1 ∈ dyadicCell1D n k p.1 ∧
      ((torusGridEquiv n).symm x).2 ∈ dyadicCell1D n k p.2 }

/-- Definitional equation for `Papers.arxiv_2510_01015.torusDyadicCell`. -/
theorem torusDyadicCell_def (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    torusDyadicCell n k p =
      { x : TorusGrid n |
        ((torusGridEquiv n).symm x).1 ∈ dyadicCell1D n k p.1 ∧
          ((torusGridEquiv n).symm x).2 ∈ dyadicCell1D n k p.2 } := rfl

/-- Membership characterization for `Papers.arxiv_2510_01015.torusDyadicCell`. -/
@[simp, grind =]
theorem mem_torusDyadicCell (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) (x : TorusGrid n) :
    x ∈ torusDyadicCell n k p ↔
      ((torusGridEquiv n).symm x).1 ∈ dyadicCell1D n k p.1 ∧
        ((torusGridEquiv n).symm x).2 ∈ dyadicCell1D n k p.2 := by rfl

/-- Finite set representation of `Papers.arxiv_2510_01015.torusDyadicCell n k p`. -/
@[expose, nolint defsWithUnderscore]
def torusDyadicCellFinset (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    Finset (TorusGrid n) := by
  classical exact Finset.univ.filter (· ∈ torusDyadicCell n k p)

/-- Membership in `Papers.arxiv_2510_01015.torusDyadicCellFinset` equals membership in
`Papers.arxiv_2510_01015.torusDyadicCell`. -/
@[simp]
theorem mem_torusDyadicCellFinset (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) (x : TorusGrid n) :
    x ∈ torusDyadicCellFinset n k p ↔ x ∈ torusDyadicCell n k p := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))

/-- Coercion of `Papers.arxiv_2510_01015.torusDyadicCellFinset n k p` to
`Set (TorusGrid n)`. -/
@[simp]
theorem coe_torusDyadicCellFinset (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (torusDyadicCellFinset n k p : Set (TorusGrid n)) = torusDyadicCell n k p := by
  ext x; simp

/-- Scale-`k` cell diameter bound for `Papers.arxiv_2510_01015.torusDyadicCell n k p`. -/
@[expose, nolint defsWithUnderscore]
def torusDyadicRadius (n k : ℕ) : ℝ :=
  if k = 0 then √2 / 2 else √2 * (((n - 1) / 2 ^ k : ℕ) : ℝ) / n

/-- Definitional equation for `Papers.arxiv_2510_01015.torusDyadicRadius`. -/
theorem torusDyadicRadius_def (n k : ℕ) :
    torusDyadicRadius n k =
      if k = 0 then √2 / 2 else √2 * (((n - 1) / 2 ^ k : ℕ) : ℝ) / n := rfl

/-- At level `0`, `Papers.arxiv_2510_01015.torusDyadicRadius n 0` equals `√2 / 2`. -/
@[simp, grind =]
theorem torusDyadicRadius_zero (n : ℕ) : torusDyadicRadius n 0 = √2 / 2 := ite_eq_left rfl

/-- `Papers.arxiv_2510_01015.torusDyadicRadius n k` is nonnegative for all `n` and `k`. -/
theorem torusDyadicRadius_nonneg (n k : ℕ) : 0 ≤ torusDyadicRadius n k := by
  rw [torusDyadicRadius_def]; split_ifs <;> positivity

/-- For `2 ≤ n`, the multiscale dyadic partition on `Papers.arxiv_2510_01015.TorusGrid n` of
depth `Nat.clog 2 n` satisfies `MeasureTheory.IsMultiscalePartition`. -/
theorem isMultiscalePartition_torusDyadicCell {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.IsMultiscalePartition (Nat.clog 2 n)
      (fun k ↦ Fin (2 ^ k) × Fin (2 ^ k)) (torusDyadicCell n) (torusDyadicRadius n) where
  measurable_cell k _ p := (torusDyadicCell n k p).toFinite.measurableSet
  pairwise_disjoint k _ p q hpq := by
    rw [Function.onFun, Set.disjoint_left]; intro x hxp hxq
    rw [mem_torusDyadicCell] at hxp hxq
    have h1 : p.1 = q.1 := by
      by_contra hne; exact (pairwise_disjoint_dyadicCell1D n k hne).notMem_of_mem_left hxp.1 hxq.1
    have h2 : p.2 = q.2 := by
      by_contra hne; exact (pairwise_disjoint_dyadicCell1D n k hne).notMem_of_mem_left hxp.2 hxq.2
    exact hpq (Prod.ext h1 h2)
  iUnion_eq_univ k _ := by
    ext x; simp only [mem_iUnion, mem_torusDyadicCell, mem_univ, iff_true]
    have h1 : ((torusGridEquiv n).symm x).1 ∈ ⋃ a : Fin (2 ^ k), dyadicCell1D n k a := by
      rw [iUnion_dyadicCell1D_eq_univ]; exact mem_univ _
    have h2 : ((torusGridEquiv n).symm x).2 ∈ ⋃ a : Fin (2 ^ k), dyadicCell1D n k a := by
      rw [iUnion_dyadicCell1D_eq_univ]; exact mem_univ _
    obtain ⟨a₁, ha₁⟩ := mem_iUnion.1 h1; obtain ⟨a₂, ha₂⟩ := mem_iUnion.1 h2
    exact ⟨(a₁, a₂), ha₁, ha₂⟩
  level_zero_unique := ⟨⟨⟨(⟨0, by decide⟩, ⟨0, by decide⟩)⟩, fun p ↦
    Prod.ext (Fin.ext (by have := p.1.isLt; simp only [pow_zero] at this; omega))
      (Fin.ext (by have := p.2.isLt; simp only [pow_zero] at this; omega))⟩⟩
  r_nonneg k _ := torusDyadicRadius_nonneg n k
  diam_le k _ p := by
    by_cases hk0 : k = 0
    · subst hk0; rw [torusDyadicRadius_zero]
      exact Metric.ediam_le_of_forall_dist_le fun x _ y _ ↦ torusGrid_dist_le_aux n x y
    · rw [torusDyadicRadius_def, ite_eq_right hk0]
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ ?_
      rw [mem_torusDyadicCell] at hx hy
      set u := (torusGridEquiv n).symm x; set v := (torusGridEquiv n).symm y
      let D : ℝ := (((n - 1) / 2 ^ k : ℕ) : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      have hcoord0 : dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ≤ D / (n : ℝ) := by
        rw [← (congrArg (fun z : UnitTorus2 ↦ z.ofLp 0) (torusGridPoint_symm_torusGridEquiv n x)),
          ← (congrArg (fun z : UnitTorus2 ↦ z.ofLp 0) (torusGridPoint_symm_torusGridEquiv n y))]
        exact (dist_torusGridCoord_le n u.1 v.1).trans
          (div_le_div_of_nonneg_right (abs_sub_le_of_mem_dyadicCell1D hx.1 hy.1) hn_pos.le)
      have hcoord1 : dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ≤ D / (n : ℝ) := by
        rw [← (congrArg (fun z : UnitTorus2 ↦ z.ofLp 1) (torusGridPoint_symm_torusGridEquiv n x)),
          ← (congrArg (fun z : UnitTorus2 ↦ z.ofLp 1) (torusGridPoint_symm_torusGridEquiv n y))]
        exact (dist_torusGridCoord_le n u.2 v.2).trans
          (div_le_div_of_nonneg_right (abs_sub_le_of_mem_dyadicCell1D hx.2 hy.2) hn_pos.le)
      have hd0 : 0 ≤ dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) := dist_nonneg
      have hd1 : 0 ≤ dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) := dist_nonneg
      have hrhs : (√2 * D / (n : ℝ)) ^ 2 = (D / (n : ℝ)) ^ 2 + (D / (n : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hsq : dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ^ 2 +
          dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ^ 2 ≤ (√2 * D / (n : ℝ)) ^ 2 := by
        calc dist (x.toTorus.ofLp 0) (y.toTorus.ofLp 0) ^ 2 +
                dist (x.toTorus.ofLp 1) (y.toTorus.ofLp 1) ^ 2
              ≤ (D / (n : ℝ)) ^ 2 + (D / (n : ℝ)) ^ 2 := by gcongr
          _ = (√2 * D / (n : ℝ)) ^ 2 := hrhs.symm
      rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  nested k _ p' p := by
    rcases nested_dyadicCell1D n k p'.1 p.1 with h1 | h1
    · rcases nested_dyadicCell1D n k p'.2 p.2 with h2 | h2
      · exact Or.inl fun x hx ↦ ⟨h1 hx.1, h2 hx.2⟩
      · exact Or.inr (Set.disjoint_left.2 fun x hx1 hx2 ↦ h2.notMem_of_mem_left hx1.2 hx2.2)
    · exact Or.inr (Set.disjoint_left.2 fun x hx1 hx2 ↦ h1.notMem_of_mem_left hx1.1 hx2.1)

/-- At level `kStar = Nat.clog 2 n` (`2 ≤ n`), every cell is at most a singleton so the scale
radius vanishes. -/
theorem torusDyadicRadius_clog_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    torusDyadicRadius n (Nat.clog 2 n) = 0 := by
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hdiv : (n - 1) / 2 ^ Nat.clog 2 n = 0 := Nat.div_eq_of_lt (by omega)
  rw [torusDyadicRadius_def, ite_eq_right hclog_pos.ne', hdiv, Nat.cast_zero, mul_zero, zero_div]

/-- For every `n` and `k`, `Papers.arxiv_2510_01015.torusDyadicRadius n k ≤ √2 / 2 ^ k`. -/
theorem torusDyadicRadius_le_two_pow (n k : ℕ) :
    torusDyadicRadius n k ≤ √2 / (2 ^ k : ℝ) := by
  rw [torusDyadicRadius_def]
  split_ifs with hk
  · subst hk; rw [pow_zero, div_one]; have := Real.sqrt_nonneg 2; linarith
  · by_cases hn0 : n = 0
    · subst hn0; simp only [Nat.cast_zero, div_zero]; positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
      have h2_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
      have hreal : (((n - 1) / 2 ^ k : ℕ) : ℝ) * (2 ^ k : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.div_mul_le_self (n - 1) (2 ^ k)).trans (Nat.sub_le n 1)
      have hdiv : (((n - 1) / 2 ^ k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (2 ^ k : ℝ) :=
        (div_le_div_iff₀ hn_pos h2_pos).2 (by simpa [one_mul] using hreal)
      calc √2 * (((n - 1) / 2 ^ k : ℕ) : ℝ) / (n : ℝ)
            = √2 * ((((n - 1) / 2 ^ k : ℕ) : ℝ) / (n : ℝ)) := by ring
        _ ≤ √2 * (1 / (2 ^ k : ℝ)) := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg 2)
        _ = √2 / (2 ^ k : ℝ) := by ring

/-- At the penultimate scale `Nat.clog 2 n - 1` (`2 ≤ n`, including all non-powers-of-two where
`Nat.log 2 n = Nat.clog 2 n - 1`),
`Papers.arxiv_2510_01015.torusDyadicRadius n (Nat.clog 2 n - 1)` is at most `√2 / n`. -/
theorem torusDyadicRadius_clog_sub_one_le {n : ℕ} (hn : 2 ≤ n) :
    torusDyadicRadius n (Nat.clog 2 n - 1) ≤ √2 / (n : ℝ) := by
  by_cases hn2 : n = 2
  · subst hn2; have hclog : Nat.clog 2 2 = 1 := by decide
    rw [hclog, Nat.sub_self, torusDyadicRadius_zero, Nat.cast_ofNat]
  · have hclog2 : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
    have hk_ne : Nat.clog 2 n - 1 ≠ 0 := by omega
    have hle_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have hpow_eq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hdiv_lt : (n - 1) / 2 ^ (Nat.clog 2 n - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hreal_le : (((n - 1) / 2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : (n - 1) / 2 ^ (Nat.clog 2 n - 1) ≤ 1)
    rw [torusDyadicRadius_def, ite_eq_right hk_ne]
    calc √2 * (((n - 1) / 2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) / (n : ℝ)
          ≤ √2 * 1 / (n : ℝ) := by gcongr
      _ = √2 / (n : ℝ) := by rw [mul_one]

/-- Sharpness witness: `Papers.arxiv_2510_01015.torusDyadicRadius 8 1` strictly exceeds `√2 / 4`,
confirming that `Papers.arxiv_2510_01015.torusDyadicRadius_le_two_pow` cannot be tightened to
`√2 / 2 ^ (k + 1)`. -/
theorem torusDyadicRadius_eight_one_gt_quarter_sqrt_two :
    √2 / 4 < torusDyadicRadius 8 1 := by
  rw [torusDyadicRadius_def, ite_eq_right one_ne_zero]
  have hdiv : (8 - 1) / 2 ^ 1 = 3 := by decide
  rw [hdiv]; have hpos : 0 < √2 := Real.sqrt_pos.2 (by norm_num); norm_num; linarith

private noncomputable def dyadicCell1DFinset (n k : ℕ) (a : Fin (2 ^ k)) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (· ∈ dyadicCell1D n k a)

private lemma mem_dyadicCell1DFinset (n k : ℕ) (a : Fin (2 ^ k)) (i : Fin n) :
    i ∈ dyadicCell1DFinset n k a ↔ i ∈ dyadicCell1D n k a := by
  classical simp [dyadicCell1DFinset]

private lemma card_torusDyadicCellFinset (n k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    (torusDyadicCellFinset n k p).card =
      (dyadicCell1DFinset n k p.1).card * (dyadicCell1DFinset n k p.2).card := by
  classical
  have hcard : (torusDyadicCellFinset n k p).card =
      ((dyadicCell1DFinset n k p.1) ×ˢ (dyadicCell1DFinset n k p.2)).card := by
    refine Finset.card_bij (fun x _ ↦ (torusGridEquiv n).symm x) ?_ ?_ ?_
    · intro x hx; rw [mem_torusDyadicCellFinset, mem_torusDyadicCell] at hx
      rwa [Finset.mem_product, mem_dyadicCell1DFinset, mem_dyadicCell1DFinset]
    · intro x _ y _ hxy; exact (torusGridEquiv n).symm.injective hxy
    · intro y hy; rw [Finset.mem_product, mem_dyadicCell1DFinset, mem_dyadicCell1DFinset] at hy
      refine ⟨torusGridEquiv n y, ?_, (torusGridEquiv n).symm_apply_apply y⟩
      rwa [mem_torusDyadicCellFinset, mem_torusDyadicCell, (torusGridEquiv n).symm_apply_apply]
  rw [hcard, Finset.card_product]

private lemma sum_card_dyadicCell1DFinset (n k : ℕ) :
    ∑ a : Fin (2 ^ k), (dyadicCell1DFinset n k a).card = n := by
  classical
  have hpart : (Finset.univ : Finset (Fin n)) =
      Finset.biUnion Finset.univ (fun a : Fin (2 ^ k) ↦ dyadicCell1DFinset n k a) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, mem_dyadicCell1DFinset,
      true_iff]
    exact mem_iUnion.1 (by rw [iUnion_dyadicCell1D_eq_univ]; exact mem_univ i)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ k)))
      (fun a ↦ dyadicCell1DFinset n k a) := by
    intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro i ha hb; rw [mem_dyadicCell1DFinset] at ha hb
    exact (pairwise_disjoint_dyadicCell1D n k hab).notMem_of_mem_left ha hb
  calc ∑ a : Fin (2 ^ k), (dyadicCell1DFinset n k a).card
        = (Finset.biUnion Finset.univ (fun a : Fin (2 ^ k) ↦ dyadicCell1DFinset n k a)).card :=
      (Finset.card_biUnion hdisj).symm
    _ = n := by rw [← hpart, Finset.card_univ, Fintype.card_fin]

/-- Cauchy–Schwarz and total-cardinality bound on the sum of square roots of level-`k` cell
cardinalities: `∑ p, √|(torusDyadicCell n k p)| ≤ min (2 ^ k) n * n`. -/
theorem sum_sqrt_card_torusDyadicCellFinset_le (n k : ℕ) :
    ∑ p : Fin (2 ^ k) × Fin (2 ^ k), √((torusDyadicCellFinset n k p).card : ℝ) ≤
      min ((2 ^ k : ℕ) : ℝ) (n : ℝ) * (n : ℝ) := by
  let f : Fin (2 ^ k) → ℝ := fun a ↦ √((dyadicCell1DFinset n k a).card : ℝ)
  have hfactor : ∑ p : Fin (2 ^ k) × Fin (2 ^ k), √((torusDyadicCellFinset n k p).card : ℝ) =
      (∑ a : Fin (2 ^ k), f a) ^ 2 := by
    have hterm (p : Fin (2 ^ k) × Fin (2 ^ k)) :
        √((torusDyadicCellFinset n k p).card : ℝ) = f p.1 * f p.2 := by
      rw [card_torusDyadicCellFinset, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    simp_rw [hterm]; rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sq]
  have hsum_card : ∑ a : Fin (2 ^ k), ((dyadicCell1DFinset n k a).card : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_card_dyadicCell1DFinset n k
  have hcs : (∑ a : Fin (2 ^ k), f a) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) * (n : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 ^ k))) (fun _ ↦ 1) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    have hsq : ∑ a : Fin (2 ^ k), f a ^ 2 = (n : ℝ) := by
      simp_rw [show ∀ a, f a ^ 2 = ((dyadicCell1DFinset n k a).card : ℝ) from
        fun a ↦ Real.sq_sqrt (Nat.cast_nonneg _), hsum_card]
    rwa [hsq] at h
  have hle_n : ∑ a : Fin (2 ^ k), f a ≤ (n : ℝ) := by
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq hsum_card
    have hm : ((dyadicCell1DFinset n k a).card : ℝ) ≤
        ((dyadicCell1DFinset n k a).card : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (dyadicCell1DFinset n k a).card
    exact (Real.sqrt_le_sqrt hm).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hsq_n : (∑ a : Fin (2 ^ k), f a) ^ 2 ≤ (n : ℝ) * (n : ℝ) := by
    have hS : 0 ≤ ∑ a : Fin (2 ^ k), f a := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    rw [sq]; exact mul_self_le_mul_self hS hle_n
  rw [hfactor, min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]; exact le_min hcs hsq_n

end Papers.arxiv_2510_01015
