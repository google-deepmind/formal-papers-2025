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
# Cyclic 2-Torus Pixel Grid Geometry and Discrete Split Measures

Proves metric diameter and separation bounds on the cyclic $n \times n$ pixel grid
`Papers.arxiv_2510_01015.TorusGrid n` inside the flat unit 2-torus
`Papers.arxiv_2510_01015.UnitTorus2`, together with mass, Jordan decomposition, and signed
Wasserstein distance identities for discrete nonnegative and Mainini signed-split measures on
$G_n$ from Lager, Mordant, and Moscovich (`arXiv:2510.01015v3`, `ICML_camera_ready_for_arxiv.tex`).

## Main declarations

- **Ambient 2-torus and coordinate injectivity**: `dist_le_half_sqrt_two_unitTorus2`,
  `torusGridCoord_inj`, `torusGridPoint_inj`, `torusGridCoord_one_div_le_dist_of_ne`.
- **Metric geometry and diameter bounds on `TorusGrid n`**: `torusGrid_dist_le`,
  `torusGrid_one_div_le_dist_of_ne`, `torusGrid_diam_le`, `torusGrid_diam_eq_of_even`,
  `torusGrid_diam_eq_of_pow_two`, and the odd-grid sharpness witness `torusGrid_three_diam_lt`.
- **Discrete and signed-split grid measures**: `gridMeasure_univ`, `gridMeasure_univ_of_nonneg`,
  `isFiniteMeasure_gridMeasure`, `instIsFiniteMeasureGridMeasure`,
  `isProbabilityMeasure_gridMeasure`, `gridMeasure_eq_posPart`, `gridMeasure_neg_eq_negPart`,
  `toSignedMeasure_gridMeasure`, `splitPosMass_nonneg`, `splitNegMass_nonneg`,
  `instIsFiniteMeasureSplitPosPartMeasure`, `instIsFiniteMeasureSplitNegPartMeasure`,
  `splitPosPartMeasure_univ`, `splitNegPartMeasure_univ`, `splitPosMass_sub_splitNegMass`,
  `splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff`,
  `splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal`,
  `toSignedMeasure_splitPosPartMeasure_sub_splitNegPartMeasure`, `splitPosMass_add_splitNegMass`,
  `splitPosPartMeasure_univ_add_splitNegPartMeasure_univ`,
  `signedWassersteinEDist_discreteSignedMeasure`, and `signedWassersteinDist_discreteSignedMeasure`.

## Source correspondence

- `ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`):
  - Section 2:
    `gridMeasure_eq_posPart`, `gridMeasure_neg_eq_negPart`, `splitPosPartMeasure_univ`,
    `splitNegPartMeasure_univ`, `splitPosMass_sub_splitNegMass`, `splitPosMass_add_splitNegMass`,
    and `signedWassersteinEDist_discreteSignedMeasure`.
  - Section 3 and Appendix A (`ICML_camera_ready_for_arxiv.tex:591-1386`): `torusGrid_dist_le`,
    `torusGrid_one_div_le_dist_of_ne`, `torusGrid_diam_le`, `torusGrid_diam_eq_of_even`, and
    `torusGrid_diam_eq_of_pow_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_01015

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Ambient 2-torus distance bound and coordinate injectivity -/

section TorusAmbient

/-- Any two points on `UnitTorus2` are at distance at most `√2 / 2`. -/
theorem dist_le_half_sqrt_two_unitTorus2 (p q : UnitTorus2) : dist p q ≤ √2 / 2 := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  have h0 : dist (p.ofLp 0) (q.ofLp 0) ≤ 1 / 2 := by
    simpa [dist_eq_norm] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
  have h1 : dist (p.ofLp 1) (q.ofLp 1) ≤ 1 / 2 := by
    simpa [dist_eq_norm] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
  have hsq : dist (p.ofLp 0) (q.ofLp 0) ^ 2 + dist (p.ofLp 1) (q.ofLp 1) ^ 2 ≤ 1 / 2 := by
    nlinarith [dist_nonneg (x := p.ofLp 0) (y := q.ofLp 0),
      dist_nonneg (x := p.ofLp 1) (y := q.ofLp 1)]
  calc
    √(dist (p.ofLp 0) (q.ofLp 0) ^ 2 + dist (p.ofLp 1) (q.ofLp 1) ^ 2) ≤ √(1 / 2) :=
      Real.sqrt_le_sqrt hsq
    _ = √2 / 2 := by
      rw [show (1 / 2 : ℝ) = (√2 / 2) ^ 2 by ring_nf; norm_num, Real.sqrt_sq (by positivity)]

/-- Injectivity equivalence for `torusGridCoord`. -/
@[simp, grind =]
theorem torusGridCoord_inj (n : ℕ) {i j : Fin n} :
    torusGridCoord n i = torusGridCoord n j ↔ i = j :=
  (torusGridCoord_injective n).eq_iff

/-- Injectivity equivalence for `torusGridPoint`. -/
@[simp, grind =]
theorem torusGridPoint_inj (n : ℕ) {x y : Fin n × Fin n} :
    torusGridPoint n x = torusGridPoint n y ↔ x = y :=
  (torusGridPoint_injective n).eq_iff

/-- Distinct 1D grid coordinates on `UnitAddCircle` are separated by distance at least `1 / n`. -/
theorem torusGridCoord_one_div_le_dist_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 / (n : ℝ) ≤ dist (torusGridCoord n i) (torusGridCoord n j) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [torusGridCoord_def, torusGridCoord_def, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    UnitAddCircle.norm_eq]
  set z : ℤ := round ((i.1 : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ))
  set k : ℤ := (i.1 : ℤ) - (j.1 : ℤ) - z * (n : ℤ)
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hi : i.1 < n := i.isLt
    have hj : j.1 < n := j.isLt
    have hdiff : (i.1 : ℤ) - (j.1 : ℤ) = z * (n : ℤ) := by omega
    have hlt1 : (i.1 : ℤ) - (j.1 : ℤ) < (n : ℤ) := by omega
    have hlt2 : -((n : ℤ)) < (i.1 : ℤ) - (j.1 : ℤ) := by omega
    have hz0 : z = 0 := by nlinarith
    have hij' : i.1 = j.1 := by rw [hz0, zero_mul] at hdiff; omega
    exact hij (Fin.ext hij')
  have h1_le : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast hk_abs
  have heq : (i.1 : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ) - (z : ℝ) = (k : ℝ) / (n : ℝ) := by
    simp only [k, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [hn_pos.ne']
  rw [heq, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right h1_le hn_pos.le

end TorusAmbient

/-! ### 2. Metric geometry and diameter on `TorusGrid` -/

section Geometry

/-- Every pair of pixels on `TorusGrid n` has distance at most `√2 / 2`. -/
theorem torusGrid_dist_le (n : ℕ) (x y : TorusGrid n) : dist x y ≤ √2 / 2 :=
  dist_le_half_sqrt_two_unitTorus2 x.toTorus y.toTorus

/-- Distinct pixels on the cyclic `n × n` torus grid `TorusGrid n` are separated by distance at
least `1 / n`. -/
theorem torusGrid_one_div_le_dist_of_ne {n : ℕ} {x y : TorusGrid n} (hxy : x ≠ y) :
    1 / (n : ℝ) ≤ dist x y := by
  obtain ⟨u, rfl⟩ := (torusGridEquiv n).surjective x
  obtain ⟨v, rfl⟩ := (torusGridEquiv n).surjective y
  have huv : u ≠ v := fun h ↦ hxy (by rw [h])
  have hne : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := by
    by_contra h
    push Not at h
    exact huv (Prod.ext h.1 h.2)
  rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two, toTorus_torusGridEquiv,
    toTorus_torusGridEquiv, torusGridPoint_apply_zero, torusGridPoint_apply_zero,
    torusGridPoint_apply_one, torusGridPoint_apply_one]
  rcases hne with h1 | h2
  · calc 1 / (n : ℝ) ≤ dist (torusGridCoord n u.1) (torusGridCoord n v.1) :=
          torusGridCoord_one_div_le_dist_of_ne h1
      _ ≤ √(dist (torusGridCoord n u.1) (torusGridCoord n v.1) ^ 2 +
            dist (torusGridCoord n u.2) (torusGridCoord n v.2) ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · calc 1 / (n : ℝ) ≤ dist (torusGridCoord n u.2) (torusGridCoord n v.2) :=
          torusGridCoord_one_div_le_dist_of_ne h2
      _ ≤ √(dist (torusGridCoord n u.1) (torusGridCoord n v.1) ^ 2 +
            dist (torusGridCoord n u.2) (torusGridCoord n v.2) ^ 2) :=
          Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- The diameter of `TorusGrid n` is at most `√2 / 2`. -/
theorem torusGrid_diam_le (n : ℕ) : Metric.diam (Set.univ : Set (TorusGrid n)) ≤ √2 / 2 :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ torusGrid_dist_le n x y

/-- For any positive even `n`, `TorusGrid n` attains exact diameter `√2 / 2`. -/
theorem torusGrid_diam_eq_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Metric.diam (Set.univ : Set (TorusGrid n)) = √2 / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  let p : TorusGrid (m + m) := torusGridEquiv (m + m) (⟨0, hn⟩, ⟨0, hn⟩)
  let q : TorusGrid (m + m) := torusGridEquiv (m + m) (⟨m, by omega⟩, ⟨m, by omega⟩)
  have hhalf : dist (torusGridCoord (m + m) ⟨0, hn⟩) (torusGridCoord (m + m) ⟨m, by omega⟩) =
      1 / 2 := by
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hdiv : ((m : ℝ) / ((m + m : ℕ) : ℝ)) = 1 / 2 := by rw [Nat.cast_add]; field_simp; ring
    rw [torusGridCoord_def, torusGridCoord_def, Nat.cast_zero, zero_div, hdiv, dist_eq_norm]
    simpa [one_div] using AddCircle.norm_half_period_eq (1 : ℝ)
  have hpq : dist p q = √2 / 2 := by
    have h0 : dist (p.toTorus.ofLp 0) (q.toTorus.ofLp 0) = 1 / 2 := hhalf
    have h1 : dist (p.toTorus.ofLp 1) (q.toTorus.ofLp 1) = 1 / 2 := hhalf
    rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two, h0, h1,
      show (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = (√2 / 2) ^ 2 by ring_nf; norm_num,
      Real.sqrt_sq (by positivity)]
  refine le_antisymm (torusGrid_diam_le (m + m)) ?_
  calc √2 / 2 = dist p q := hpq.symm
    _ ≤ Metric.diam (Set.univ : Set (TorusGrid (m + m))) :=
        Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (mem_univ p) (mem_univ q)

/-- For every `1 ≤ η`, the power-of-two grid `TorusGrid (2 ^ η)` has exact diameter `√2 / 2`. -/
theorem torusGrid_diam_eq_of_pow_two {η : ℕ} (hη : 1 ≤ η) :
    Metric.diam (Set.univ : Set (TorusGrid (2 ^ η))) = √2 / 2 := by
  have heven : Even (2 ^ η) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hη
    exact ⟨2 ^ m, by rw [pow_add, pow_one, mul_two]⟩
  exact torusGrid_diam_eq_of_even (pow_pos (by norm_num) η) heven

/-- Sharpness witness: on the odd grid `TorusGrid 3`, the diameter is strictly smaller than
`√2 / 2`. -/
theorem torusGrid_three_diam_lt : Metric.diam (Set.univ : Set (TorusGrid 3)) < √2 / 2 := by
  have hcoord (a b : Fin 3) : dist (torusGridCoord 3 a) (torusGridCoord 3 b) ≤ 1 / 3 := by
    fin_cases a <;> fin_cases b <;> simp only [torusGridCoord_def, dist_eq_norm,
      ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] <;> norm_num
  have hdiam : Metric.diam (Set.univ : Set (TorusGrid 3)) ≤ √2 / 3 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    obtain ⟨u, rfl⟩ := (torusGridEquiv 3).surjective x
    obtain ⟨v, rfl⟩ := (torusGridEquiv 3).surjective y
    rw [torusGrid_dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_two]
    have h0 := hcoord u.1 v.1; have h1 := hcoord u.2 v.2
    have hn0 : 0 ≤ dist (torusGridCoord 3 u.1) (torusGridCoord 3 v.1) := dist_nonneg
    have hn1 : 0 ≤ dist (torusGridCoord 3 u.2) (torusGridCoord 3 v.2) := dist_nonneg
    have hsq : dist (torusGridCoord 3 u.1) (torusGridCoord 3 v.1) ^ 2 +
        dist (torusGridCoord 3 u.2) (torusGridCoord 3 v.2) ^ 2 ≤ (√2 / 3) ^ 2 := by
      calc dist (torusGridCoord 3 u.1) (torusGridCoord 3 v.1) ^ 2 +
              dist (torusGridCoord 3 u.2) (torusGridCoord 3 v.2) ^ 2
            ≤ (1 / 3) ^ 2 + (1 / 3) ^ 2 := by gcongr
        _ = (√2 / 3) ^ 2 := by ring_nf; norm_num
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hpos : 0 < √2 := Real.sqrt_pos.2 (by norm_num); linarith

end Geometry

/-! ### 3. Discrete nonnegative and signed-split measures on `TorusGrid` -/

section GridMeasures

/-- Total mass of `gridMeasure μ`. -/
theorem gridMeasure_univ {n : ℕ} (μ : TorusGrid n → ℝ) :
    gridMeasure μ Set.univ = ∑ x : TorusGrid n, ENNReal.ofReal (μ x) := by simp

/-- Total mass of `gridMeasure μ` when `μ` is everywhere nonnegative. -/
theorem gridMeasure_univ_of_nonneg {n : ℕ} {μ : TorusGrid n → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) :
    gridMeasure μ Set.univ = ENNReal.ofReal (∑ x : TorusGrid n, μ x) := by
  rw [gridMeasure_univ, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnonneg x]

/-- Every `gridMeasure μ` is a finite measure. -/
theorem isFiniteMeasure_gridMeasure {n : ℕ} (μ : TorusGrid n → ℝ) :
    IsFiniteMeasure (gridMeasure μ) :=
  ⟨by rw [gridMeasure_univ]; exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- Typeclass instance registering finiteness of `gridMeasure μ`. -/
instance instIsFiniteMeasureGridMeasure {n : ℕ} (μ : TorusGrid n → ℝ) :
    IsFiniteMeasure (gridMeasure μ) := isFiniteMeasure_gridMeasure μ

/-- If `μ` is nonnegative and sums to `1`, `gridMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_gridMeasure {n : ℕ} {μ : TorusGrid n → ℝ}
    (hnonneg : ∀ x, 0 ≤ μ x) (hsum : ∑ x : TorusGrid n, μ x = 1) :
    IsProbabilityMeasure (gridMeasure μ) :=
  ⟨by rw [gridMeasure_univ_of_nonneg hnonneg, hsum, ENNReal.ofReal_one]⟩

private lemma ofReal_eq_ofReal_max_zero (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
  rcases le_total r 0 with hr | hr <;> simp [ENNReal.ofReal_of_nonpos, hr]

/-- `gridMeasure μ` equals the positive Jordan part of `MeasureTheory.discreteSignedMeasure μ`. -/
theorem gridMeasure_eq_posPart {n : ℕ} (μ : TorusGrid n → ℝ) :
    gridMeasure μ = (discreteSignedMeasure μ).toJordanDecomposition.posPart := by
  rw [gridMeasure_def, discreteSignedMeasure_posPart]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [ofReal_eq_ofReal_max_zero]

/-- `gridMeasure (-μ)` equals the negative Jordan part of
`MeasureTheory.discreteSignedMeasure μ`. -/
theorem gridMeasure_neg_eq_negPart {n : ℕ} (μ : TorusGrid n → ℝ) :
    gridMeasure (-μ) = (discreteSignedMeasure μ).toJordanDecomposition.negPart := by
  rw [gridMeasure_def, discreteSignedMeasure_negPart]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Pi.neg_apply, ofReal_eq_ofReal_max_zero]

private lemma gridMeasure_toReal_apply {n : ℕ} (μ : TorusGrid n → ℝ) (s : Set (TorusGrid n)) :
    (gridMeasure μ s).toReal = ∑ x : TorusGrid n, s.indicator (fun y ↦ max (μ y) 0) x := by
  classical
  rw [gridMeasure_apply, ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ofReal_eq_ofReal_max_zero,
      ENNReal.toReal_ofReal (le_max_right _ _)]
  · simp [hx]

/-- When `μ` is everywhere nonnegative, `(gridMeasure μ).toSignedMeasure` equals
`MeasureTheory.discreteSignedMeasure μ`. -/
theorem toSignedMeasure_gridMeasure {n : ℕ} {μ : TorusGrid n → ℝ} (hnonneg : ∀ x, 0 ≤ μ x) :
    (gridMeasure μ).toSignedMeasure = discreteSignedMeasure μ := by
  classical
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, discreteSignedMeasure_apply, measureReal_def,
    gridMeasure_toReal_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, hnonneg]

/-- `splitPosMass μ ν` is nonnegative. -/
theorem splitPosMass_nonneg {n : ℕ} (μ ν : TorusGrid n → ℝ) : 0 ≤ splitPosMass μ ν :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- `splitNegMass μ ν` is nonnegative. -/
theorem splitNegMass_nonneg {n : ℕ} (μ ν : TorusGrid n → ℝ) : 0 ≤ splitNegMass μ ν :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- Typeclass instance registering finiteness of `splitPosPartMeasure μ ν`. -/
instance instIsFiniteMeasureSplitPosPartMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    IsFiniteMeasure (splitPosPartMeasure μ ν) := by
  rw [splitPosPartMeasure_def]; infer_instance

/-- Typeclass instance registering finiteness of `splitNegPartMeasure μ ν`. -/
instance instIsFiniteMeasureSplitNegPartMeasure {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    IsFiniteMeasure (splitNegPartMeasure μ ν) := by
  rw [splitNegPartMeasure_def]; infer_instance

/-- Total mass of `splitPosPartMeasure μ ν`. -/
theorem splitPosPartMeasure_univ {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosPartMeasure μ ν Set.univ = ENNReal.ofReal (splitPosMass μ ν) := by
  rw [splitPosPartMeasure_apply, gridMeasure_univ, gridMeasure_univ, splitPosMass_def,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.neg_apply, ofReal_eq_ofReal_max_zero (μ x), ofReal_eq_ofReal_max_zero (-ν x),
    ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]

/-- Total mass of `splitNegPartMeasure μ ν`. -/
theorem splitNegPartMeasure_univ {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitNegPartMeasure μ ν Set.univ = ENNReal.ofReal (splitNegMass μ ν) :=
  splitPosPartMeasure_univ ν μ

/-- Difference of the split total masses equals the total signed discrepancy `∑ x, (μ x - ν x)`. -/
theorem splitPosMass_sub_splitNegMass {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosMass μ ν - splitNegMass μ ν = ∑ x : TorusGrid n, (μ x - ν x) := by
  rw [splitPosMass_def, splitNegMass_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases le_total (μ x) 0 with hμ | hμ <;> rcases le_total (ν x) 0 with hν | hν <;>
    simp [hμ, hν] <;> ring

/-- Equal split total mass is equivalent to equal sum of pixel weights. -/
theorem splitPosPartMeasure_univ_eq_splitNegPartMeasure_univ_iff {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosPartMeasure μ ν Set.univ = splitNegPartMeasure μ ν Set.univ ↔
      ∑ x : TorusGrid n, μ x = ∑ x : TorusGrid n, ν x := by
  rw [splitPosPartMeasure_univ, splitNegPartMeasure_univ,
    ENNReal.ofReal_eq_ofReal_iff (splitPosMass_nonneg μ ν) (splitNegMass_nonneg μ ν)]
  have hsub := splitPosMass_sub_splitNegMass μ ν
  rw [Finset.sum_sub_distrib] at hsub
  constructor <;> intro h <;> linarith

/-- Cellwise signed discrepancy identity `(S_{μ, ν}(s)).toReal - (T_{μ, ν}(s)).toReal`. -/
theorem splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal {n : ℕ} (μ ν : TorusGrid n → ℝ)
    (s : Set (TorusGrid n)) :
    (splitPosPartMeasure μ ν s).toReal - (splitNegPartMeasure μ ν s).toReal =
      ∑ x : TorusGrid n, s.indicator (μ - ν) x := by
  classical
  rw [splitPosPartMeasure_apply, splitNegPartMeasure_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    gridMeasure_toReal_apply, gridMeasure_toReal_apply, gridMeasure_toReal_apply,
    gridMeasure_toReal_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_apply, hx, ↓reduceIte, Pi.sub_apply, Pi.neg_apply]
    rcases le_total (μ x) 0 with hμ | hμ <;> rcases le_total (ν x) 0 with hν | hν <;>
      simp [hμ, hν] <;> ring
  · simp [hx]

/-- Signed-measure difference of the split measures recovers `discreteSignedMeasure μ -
discreteSignedMeasure ν`. -/
theorem toSignedMeasure_splitPosPartMeasure_sub_splitNegPartMeasure {n : ℕ}
    (μ ν : TorusGrid n → ℝ) :
    (splitPosPartMeasure μ ν).toSignedMeasure - (splitNegPartMeasure μ ν).toSignedMeasure =
      discreteSignedMeasure μ - discreteSignedMeasure ν := by
  ext s hs
  rw [_root_.sub_apply, _root_.sub_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs, measureReal_def, measureReal_def,
    splitPosPartMeasure_toReal_sub_splitNegPartMeasure_toReal, discreteSignedMeasure_apply,
    discreteSignedMeasure_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Sum of the split total masses equals `∑ x, (|μ x| + |ν x|)`. -/
theorem splitPosMass_add_splitNegMass {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosMass μ ν + splitNegMass μ ν = ∑ x : TorusGrid n, (|μ x| + |ν x|) := by
  rw [splitPosMass_def, splitNegMass_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases le_total (μ x) 0 with hμ | hμ <;> rcases le_total (ν x) 0 with hν | hν <;>
    simp [abs_of_nonpos, abs_of_nonneg, hμ, hν] <;> ring

/-- Sum of the total masses of `splitPosPartMeasure` and `splitNegPartMeasure`. -/
theorem splitPosPartMeasure_univ_add_splitNegPartMeasure_univ {n : ℕ} (μ ν : TorusGrid n → ℝ) :
    splitPosPartMeasure μ ν Set.univ + splitNegPartMeasure μ ν Set.univ =
      ENNReal.ofReal (∑ x : TorusGrid n, (|μ x| + |ν x|)) := by
  rw [splitPosPartMeasure_univ, splitNegPartMeasure_univ,
    ← ENNReal.ofReal_add (splitPosMass_nonneg μ ν) (splitNegMass_nonneg μ ν),
    splitPosMass_add_splitNegMass]

/-- The Mainini signed `p`-Wasserstein cost between two discrete signed measures on `TorusGrid n`
equals `TauCeti.wassersteinEDist` between their split measures. -/
theorem signedWassersteinEDist_discreteSignedMeasure {n : ℕ} (p : ℝ≥0∞)
    (μ ν : TorusGrid n → ℝ) :
    signedWassersteinEDist p (discreteSignedMeasure μ) (discreteSignedMeasure ν) =
      TauCeti.wassersteinEDist p (splitPosPartMeasure μ ν) (splitNegPartMeasure μ ν) := by
  rw [signedWassersteinEDist_def, splitPosPartMeasure_def, splitNegPartMeasure_def,
    gridMeasure_eq_posPart μ, gridMeasure_neg_eq_negPart ν,
    gridMeasure_eq_posPart ν, gridMeasure_neg_eq_negPart μ]

/-- Real-valued form of `signedWassersteinEDist_discreteSignedMeasure`. -/
theorem signedWassersteinDist_discreteSignedMeasure {n : ℕ} (p : ℝ≥0∞)
    (μ ν : TorusGrid n → ℝ) :
    signedWassersteinDist p (discreteSignedMeasure μ) (discreteSignedMeasure ν) =
      (TauCeti.wassersteinEDist p (splitPosPartMeasure μ ν) (splitNegPartMeasure μ ν)).toReal := by
  rw [signedWassersteinDist_def, signedWassersteinEDist_discreteSignedMeasure]

end GridMeasures

end Papers.arxiv_2510_01015
