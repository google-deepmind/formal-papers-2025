module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.Hexagon

/-!
# 20-Term Hexagon Reconstruction (`\eqref{hexagon_reconstruction}`)

Formalizes the 20-term reconstruction formula (`\eqref{hexagon_reconstruction}`,
`Arxiv_1.tex:1802-1820`) for the $n = 6$ conformal integral and the equilateral-orbit multiplicity
discrepancy of Alkalaev and Mandrygin (`arXiv:2507.01904v2`) under standard Lean axioms:

1. `nonRepeatingReconstructionSum_six_eq`: explicit 20-term expansion of the non-repeating sum
   over $R_6$ grouped by the four $\mathbb{Z}_6$-orbits of sizes $6 + 6 + 6 + 2$.
2. `naiveHexagonCyclicSum`, `naiveHexagonCyclicSum_eq_nonRepeating_add`, and
   `naiveHexagonCyclicSum_ne_nonRepeating_of_sum_ne_zero`: proof that the ordinary equality
   printed on the first line of `\eqref{hexagon_reconstruction}` (instead of
   $\overset{\mathrm{nr}}{=}$) overcounts the equilateral orbit
   $\{\langle 135 \rangle, \langle 246 \rangle\}$ by a factor of $3$.
3. `disproof_seriesBasisAtZero` and `disproof_basisFunction_boundary`:
   non-totalized counterexample at strictly positive conformal weights with zero Gamma poles on
   the leading $y = 0$ specialization, plus a direct `basisFunction` counterexample on the
   $a_2 = a_4 = a_6 = 0$ reduction boundary.
-/

public section

namespace Papers.arxiv_2507_01904

open Finset Polynomial SpecialFunctions

/-! ### Private Helpers -/

private theorem fin6_cases (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨_ | _ | _ | _ | _ | _ | _, _⟩ <;> first
    | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega

private theorem legFactor_six_eq {D : ℕ} (t : OrderedTriple 6) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) (c0 c1 c2 : Finset (Fin 6))
    (h0 : openChamber t 0 = c0) (h1 : openChamber t 1 = c1) (h2 : openChamber t 2 = c2) :
    legFactor t a x =
      (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
        (sqDist x t.j t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
        (sqDist x t.k t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
        ((∏ p ∈ c0, (sqDist x t.i p) ^ (-a p)) *
          (∏ p ∈ c1, (sqDist x t.j p) ^ (-a p)) *
          (∏ p ∈ c2, (sqDist x t.k p) ^ (-a p))) := by
  rw [legFactor_apply, h0, h1, h2]; ring

private theorem sum_range_six_hex_three (f : OrderedTriple 6 → ℝ) :
    ∑ l ∈ Finset.range 6, (f (cycAction l t_6_123) + f (cycAction l t_6_124) +
      f (cycAction l t_6_125)) =
    (f t_6_123 + f t_6_234 + f t_6_345 + f t_6_456 + f t_6_156 + f t_6_126) +
      (f t_6_124 + f t_6_235 + f t_6_346 + f t_6_145 + f t_6_256 + f t_6_136) +
      (f t_6_125 + f t_6_236 + f t_6_134 + f t_6_245 + f t_6_356 + f t_6_146) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cycAction_zero,
    cycAction_one_t_6_123, cycAction_two_t_6_123, cycAction_three_t_6_123,
    cycAction_four_t_6_123, cycAction_five_t_6_123,
    cycAction_one_t_6_124, cycAction_two_t_6_124, cycAction_three_t_6_124,
    cycAction_four_t_6_124, cycAction_five_t_6_124,
    cycAction_one_t_6_125, cycAction_two_t_6_125, cycAction_three_t_6_125,
    cycAction_four_t_6_125, cycAction_five_t_6_125]
  ring

private theorem sum_range_six_hex_masters (f : OrderedTriple 6 → ℝ) :
    ∑ l ∈ Finset.range 6, (f (cycAction l t_6_123) + f (cycAction l t_6_124) +
      f (cycAction l t_6_125) + f (cycAction l t_6_135)) =
    (f t_6_123 + f t_6_234 + f t_6_345 + f t_6_456 + f t_6_156 + f t_6_126) +
      (f t_6_124 + f t_6_235 + f t_6_346 + f t_6_145 + f t_6_256 + f t_6_136) +
      (f t_6_125 + f t_6_236 + f t_6_134 + f t_6_245 + f t_6_356 + f t_6_146) +
      3 * (f t_6_135 + f t_6_246) := by
  have h12345 : ∑ l ∈ Finset.range 6, (f (cycAction l t_6_123) + f (cycAction l t_6_124) +
      f (cycAction l t_6_125) + f (cycAction l t_6_135)) =
      (∑ l ∈ Finset.range 6, (f (cycAction l t_6_123) + f (cycAction l t_6_124) +
        f (cycAction l t_6_125))) + ∑ l ∈ Finset.range 6, f (cycAction l t_6_135) := by
    rw [← Finset.sum_add_distrib]
  rw [h12345, sum_range_six_hex_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cycAction_zero,
    cycAction_one_t_6_135, cycAction_two_t_6_135, cycAction_three_t_6_135,
    cycAction_four_t_6_135, cycAction_five_t_6_135]
  ring

private theorem master_six_ne :
    t_6_123 ≠ t_6_124 ∧ t_6_123 ≠ t_6_125 ∧ t_6_123 ≠ t_6_135 ∧
      t_6_124 ≠ t_6_125 ∧ t_6_124 ≠ t_6_135 ∧ t_6_125 ≠ t_6_135 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hk := congrArg OrderedTriple.k h; rw [t_6_123_k,
    t_6_124_k] at hk; exact absurd hk (by decide)
  · have hk := congrArg OrderedTriple.k h; rw [t_6_123_k,
    t_6_125_k] at hk; exact absurd hk (by decide)
  · have hj := congrArg OrderedTriple.j h; rw [t_6_123_j,
    t_6_135_j] at hj; exact absurd hj (by decide)
  · have hk := congrArg OrderedTriple.k h; rw [t_6_124_k,
    t_6_125_k] at hk; exact absurd hk (by decide)
  · have hj := congrArg OrderedTriple.j h; rw [t_6_124_j,
    t_6_135_j] at hj; exact absurd hj (by decide)
  · have hj := congrArg OrderedTriple.j h; rw [t_6_125_j,
    t_6_135_j] at hj; exact absurd hj (by decide)

/-! ### 20-Term Hexagon Reconstruction (`\eqref{hexagon_reconstruction}`) -/

section HexagonReconstruction

/-- Explicit 20-term expansion of `nonRepeatingReconstructionSum D 6 a x` grouped by the four
$\mathbb{Z}_6$-orbits of sizes $6 + 6 + 6 + 2$ (`\eqref{hexagon_reconstruction}`). -/
theorem nonRepeatingReconstructionSum_six_eq (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSum D 6 a x =
      (basisFunction D t_6_123 a x + basisFunction D t_6_234 a x +
          basisFunction D t_6_345 a x + basisFunction D t_6_456 a x +
          basisFunction D t_6_156 a x + basisFunction D t_6_126 a x) +
        (basisFunction D t_6_124 a x + basisFunction D t_6_235 a x +
          basisFunction D t_6_346 a x + basisFunction D t_6_145 a x +
          basisFunction D t_6_256 a x + basisFunction D t_6_136 a x) +
        (basisFunction D t_6_125 a x + basisFunction D t_6_236 a x +
          basisFunction D t_6_134 a x + basisFunction D t_6_245 a x +
          basisFunction D t_6_356 a x + basisFunction D t_6_146 a x) +
        (basisFunction D t_6_135 a x + basisFunction D t_6_246 a x) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := master_six_ne
  rw [nonRepeatingReconstructionSum_apply, masterTripleSet_six,
    Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34,
    nonRepeatingOrbitSum_of_not_equilateral D not_isEquilateral_t_6_123,
    nonRepeatingOrbitSum_of_not_equilateral D not_isEquilateral_t_6_124,
    nonRepeatingOrbitSum_of_not_equilateral D not_isEquilateral_t_6_125,
    nonRepeatingOrbitSum_equilateral D isEquilateral_t_6_135]
  have h123 : (∑ m ∈ Finset.range 6, basisFunction D (cycAction m t_6_123) a x) +
      (∑ m ∈ Finset.range 6, basisFunction D (cycAction m t_6_124) a x) +
      (∑ m ∈ Finset.range 6, basisFunction D (cycAction m t_6_125) a x) =
      ∑ l ∈ Finset.range 6, (basisFunction D (cycAction l t_6_123) a x +
        basisFunction D (cycAction l t_6_124) a x +
        basisFunction D (cycAction l t_6_125) a x) := by
    simp only [Finset.sum_add_distrib]
  rw [← add_assoc, ← add_assoc, h123,
    sum_range_six_hex_three (fun t ↦ basisFunction D t a x)]
  simp only [show (6 / 3 : ℕ) = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, cycAction_zero, cycAction_one_t_6_135]

/-- Naive 6-fold cyclic sum printed in the first line of `\eqref{hexagon_reconstruction}`
(uses ordinary `=` instead of the non-repeating sum $\overset{\mathrm{nr}}{=}$). -/
noncomputable def naiveHexagonCyclicSum (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ l ∈ Finset.range 6,
    (basisFunction D (cycAction l t_6_123) a x + basisFunction D (cycAction l t_6_124) a x +
      basisFunction D (cycAction l t_6_125) a x + basisFunction D (cycAction l t_6_135) a x)

theorem naiveHexagonCyclicSum_def (D : ℕ) :
    naiveHexagonCyclicSum D = fun a x ↦ ∑ l ∈ Finset.range 6,
      (basisFunction D (cycAction l t_6_123) a x + basisFunction D (cycAction l t_6_124) a x +
        basisFunction D (cycAction l t_6_125) a x + basisFunction D (cycAction l t_6_135) a x) := by
  with_unfolding_all rfl

@[simp] theorem naiveHexagonCyclicSum_apply (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    naiveHexagonCyclicSum D a x = ∑ l ∈ Finset.range 6,
      (basisFunction D (cycAction l t_6_123) a x + basisFunction D (cycAction l t_6_124) a x +
        basisFunction D (cycAction l t_6_125) a x + basisFunction D (cycAction l t_6_135) a x) := by
  with_unfolding_all rfl

/-- Exact discrepancy identity: the naive 6-fold cyclic sum exceeds the 20-term
non-repeating sum by twice the equilateral orbit sum. -/
theorem naiveHexagonCyclicSum_eq_nonRepeating_add (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    naiveHexagonCyclicSum D a x =
      nonRepeatingReconstructionSum D 6 a x +
        2 * (basisFunction D t_6_135 a x + basisFunction D t_6_246 a x) := by
  rw [naiveHexagonCyclicSum_apply, nonRepeatingReconstructionSum_six_eq,
    sum_range_six_hex_masters (fun t ↦ basisFunction D t a x)]
  ring

/-- Strict inequality whenever the equilateral orbit sum is nonzero. -/
theorem naiveHexagonCyclicSum_ne_nonRepeating_of_sum_ne_zero (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D))
    (h : basisFunction D t_6_135 a x + basisFunction D t_6_246 a x ≠ 0) :
    naiveHexagonCyclicSum D a x ≠ nonRepeatingReconstructionSum D 6 a x := by
  rw [naiveHexagonCyclicSum_eq_nonRepeating_add]; intro heq; apply h; linarith

/-- Leading (`y = 0`) specialization of a basis function, where `polygonalFunction D t a 0 = 1`. -/
noncomputable def seriesBasisAtZero (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunction (D : ℝ) t a 0

theorem seriesBasisAtZero_def (D : ℕ) {n : ℕ} (t : OrderedTriple n) :
    seriesBasisAtZero D t = fun a x ↦
      triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunction (D : ℝ) t a 0 := by
  with_unfolding_all rfl

@[simp] theorem seriesBasisAtZero_apply (D : ℕ) {n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    seriesBasisAtZero D t a x =
      triangleFactor (D : ℝ) a t * legFactor t a x * polygonalFunction (D : ℝ) t a 0 := by
  with_unfolding_all rfl

theorem seriesBasisAtZero_eq_triangleFactor_mul_legFactor (D : ℕ) {n : ℕ} (t : OrderedTriple n)
    (a : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    seriesBasisAtZero D t a x = triangleFactor (D : ℝ) a t * legFactor t a x := by
  rw [seriesBasisAtZero_apply, polygonalFunction_zero, mul_one]

/-- Naive 6-fold cyclic sum of `seriesBasisAtZero` over the four hexagon master triples. -/
noncomputable def naiveHexagonCyclicSumAtZero (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ l ∈ Finset.range 6,
    (seriesBasisAtZero D (cycAction l t_6_123) a x +
      seriesBasisAtZero D (cycAction l t_6_124) a x +
      seriesBasisAtZero D (cycAction l t_6_125) a x +
      seriesBasisAtZero D (cycAction l t_6_135) a x)

theorem naiveHexagonCyclicSumAtZero_def (D : ℕ) :
    naiveHexagonCyclicSumAtZero D = fun a x ↦ ∑ l ∈ Finset.range 6,
      (seriesBasisAtZero D (cycAction l t_6_123) a x +
        seriesBasisAtZero D (cycAction l t_6_124) a x +
        seriesBasisAtZero D (cycAction l t_6_125) a x +
        seriesBasisAtZero D (cycAction l t_6_135) a x) := by
  with_unfolding_all rfl

@[simp] theorem naiveHexagonCyclicSumAtZero_apply (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    naiveHexagonCyclicSumAtZero D a x = ∑ l ∈ Finset.range 6,
      (seriesBasisAtZero D (cycAction l t_6_123) a x +
        seriesBasisAtZero D (cycAction l t_6_124) a x +
        seriesBasisAtZero D (cycAction l t_6_125) a x +
        seriesBasisAtZero D (cycAction l t_6_135) a x) := by
  with_unfolding_all rfl

/-- Non-repeating 20-term sum of `seriesBasisAtZero` over all ordered triples in $R_6$. -/
noncomputable def nonRepeatingReconstructionSumAtZero (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ t : OrderedTriple 6, seriesBasisAtZero D t a x

theorem nonRepeatingReconstructionSumAtZero_def (D : ℕ) :
    nonRepeatingReconstructionSumAtZero D = fun a x ↦
      ∑ t : OrderedTriple 6, seriesBasisAtZero D t a x := by
  with_unfolding_all rfl

@[simp] theorem nonRepeatingReconstructionSumAtZero_apply (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    nonRepeatingReconstructionSumAtZero D a x =
      ∑ t : OrderedTriple 6, seriesBasisAtZero D t a x := by
  with_unfolding_all rfl

/-- Exact discrepancy identity on the leading `y = 0` specialization. -/
theorem naiveHexagonCyclicSumAtZero_eq_nonRepeating_add (D : ℕ) (a : Fin 6 → ℝ)
    (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    naiveHexagonCyclicSumAtZero D a x =
      nonRepeatingReconstructionSumAtZero D a x +
        2 * (seriesBasisAtZero D t_6_135 a x + seriesBasisAtZero D t_6_246 a x) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := master_six_ne
  have horb_sum (t : OrderedTriple 6) (ht : ¬ IsEquilateral t) :
      ∑ s ∈ cycOrbitFinset t, seriesBasisAtZero D s a x =
        ∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t) a x := by
    rw [cycOrbitFinset_def, Finset.sum_image]
    exact Finset.injOn_of_card_image_eq (by
      rw [← cycOrbitFinset_def, card_cycOrbitFinset,
        card_orbit_cycAction_of_three_dvd_ne (by decide) ht, Finset.card_range])
  have horb_135 : ∑ s ∈ cycOrbitFinset t_6_135, seriesBasisAtZero D s a x =
      seriesBasisAtZero D t_6_135 a x + seriesBasisAtZero D t_6_246 a x := by
    have hset : cycOrbitFinset t_6_135 = {t_6_135, t_6_246} := by
      rw [cycOrbitFinset_def, show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
      simp only [Finset.image_insert, Finset.image_singleton, cycAction_zero,
        cycAction_one_t_6_135, cycAction_two_t_6_135, cycAction_three_t_6_135,
        cycAction_four_t_6_135, cycAction_five_t_6_135]
      ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hne : t_6_135 ≠ t_6_246 := fun h ↦ by
      have hi := congrArg OrderedTriple.i h; rw [t_6_135_i, t_6_246_i] at hi; revert hi; decide
    rw [hset, Finset.sum_pair hne]
  have h123 : (∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t_6_123) a x) +
      ((∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t_6_124) a x) +
        (∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t_6_125) a x)) =
      ∑ l ∈ Finset.range 6, (seriesBasisAtZero D (cycAction l t_6_123) a x +
        seriesBasisAtZero D (cycAction l t_6_124) a x +
        seriesBasisAtZero D (cycAction l t_6_125) a x) := by
    simp only [Finset.sum_add_distrib, add_assoc]
  rw [naiveHexagonCyclicSumAtZero_apply, nonRepeatingReconstructionSumAtZero_apply,
    cycOrbitFinset_biUnion_eq_univ.symm, Finset.sum_biUnion cycOrbitFinset_pairwiseDisjoint,
    masterTripleSet_six, Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34,
    horb_sum _ not_isEquilateral_t_6_123, horb_sum _ not_isEquilateral_t_6_124,
    horb_sum _ not_isEquilateral_t_6_125, horb_135,
    sum_range_six_hex_masters (fun t ↦ seriesBasisAtZero D t a x),
    ← add_assoc (∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t_6_124) a x),
    ← add_assoc (∑ m ∈ Finset.range 6, seriesBasisAtZero D (cycAction m t_6_123) a x),
    h123, sum_range_six_hex_three (fun t ↦ seriesBasisAtZero D t a x)]
  ring

private theorem sbv12_val (k : Fin 6) :
    (![1, 2, 1, 2, 1, 2] : Fin 6 → ℝ) k = if k.1 % 2 = 0 then 1 else 2 := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem sbv11_val (k : Fin 6) :
    (![1, 1, 1, 1, 1, 1] : Fin 6 → ℝ) k = 1 := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private noncomputable def scaledBasisVec (r : Fin 6 → ℝ) (i : Fin 6) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun k : Fin 6 ↦ if k = i then r i else 0)

private theorem sqDist_scaledBasisVec_of_ne {r : Fin 6 → ℝ} {i j : Fin 6} (hij : i ≠ j) :
    sqDist (scaledBasisVec r) i j = r i ^ 2 + r j ^ 2 := by
  rw [sqDist_apply, EuclideanSpace.norm_sq_eq]
  have hterm (k : Fin 6) :
      ‖(scaledBasisVec r i - scaledBasisVec r j) k‖ ^ 2 =
      (if k = i then r i ^ 2 else 0) + (if k = j then r j ^ 2 else 0) := by
    change ‖(if k = i then r i else 0) - (if k = j then r j else 0)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · ring
    · ring
    · ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem injective_scaledBasisVec_of_ne_zero {r : Fin 6 → ℝ} (hr : ∀ k, r k ≠ 0) :
    Function.Injective (scaledBasisVec r) := by
  intro i j h
  have hi : (scaledBasisVec r i) i = (scaledBasisVec r j) i := congrArg (fun v ↦ v i) h
  change (if i = i then r i else 0) = (if i = j then r j else 0) at hi
  by_cases hij : i = j
  · exact hij
  · simp only [hij, ↓reduceIte] at hi; exact absurd hi (hr i)

private theorem cycIntervalSum_six_step2 (a : Fin 6 → ℝ) :
    cycIntervalSum a 0 2 = a 0 + a 1 + a 2 ∧ cycIntervalSum a 2 4 = a 2 + a 3 + a 4 ∧
    cycIntervalSum a 4 0 = a 4 + a 5 + a 0 ∧ cycIntervalSum a 1 3 = a 1 + a 2 + a 3 ∧
    cycIntervalSum a 3 5 = a 3 + a 4 + a 5 ∧ cycIntervalSum a 5 1 = a 5 + a 0 + a 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cycIntervalSum_of_le a (by decide), show Finset.Icc (0 : Fin 6) 2 = {0, 1, 2} by decide]
    simp [add_assoc]
  · rw [cycIntervalSum_of_le a (by decide), show Finset.Icc (2 : Fin 6) 4 = {2, 3, 4} by decide]
    simp [add_assoc]
  · rw [cycIntervalSum_of_lt a (by decide), show Finset.Ici (4 : Fin 6) = {4, 5} by decide,
      show Finset.Iic (0 : Fin 6) = {0} by decide]; simp [add_assoc]
  · rw [cycIntervalSum_of_le a (by decide), show Finset.Icc (1 : Fin 6) 3 = {1, 2, 3} by decide]
    simp [add_assoc]
  · rw [cycIntervalSum_of_le a (by decide), show Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} by decide]
    simp [add_assoc]
  · rw [cycIntervalSum_of_lt a (by decide), show Finset.Ici (5 : Fin 6) = {5} by decide,
      show Finset.Iic (1 : Fin 6) = {0, 1} by decide]; simp [add_assoc]

private theorem legFactor_t_6_246 (D : ℕ) (a : Fin 6 → ℝ) (x : Fin 6 → EuclideanSpace ℝ (Fin D)) :
    legFactor t_6_246 a x =
      (sqDist x 1 3) ^ cycIntervalDualSum (D : ℝ) a 1 3 *
        (sqDist x 3 5) ^ cycIntervalDualSum (D : ℝ) a 3 5 *
        (sqDist x 5 1) ^ cycIntervalDualSum (D : ℝ) a 5 1 *
        (sqDist x 1 4) ^ (-a 4) * (sqDist x 3 0) ^ (-a 0) * (sqDist x 5 2) ^ (-a 2) := by
  have hc0 : openChamber t_6_246 0 = {4} := by
    ext p; rw [mem_openChamber_zero_iff, t_6_246_j, t_6_246_k]
    rcases fin6_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc1 : openChamber t_6_246 1 = {0} := by
    ext p; rw [mem_openChamber_one_iff, t_6_246_k, t_6_246_i]
    rcases fin6_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc2 : openChamber t_6_246 2 = {2} := by
    ext p; rw [mem_openChamber_two_iff, t_6_246_i, t_6_246_j]
    rcases fin6_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [legFactor_six_eq t_6_246 a x {4} {0} {2} hc0 hc1 hc2,
    t_6_246_i, t_6_246_j, t_6_246_k, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_singleton]; ring

private theorem rpow_cube_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e1 e2 : ℝ) :
    a ^ e1 * a ^ e1 * a ^ e1 * b ^ e2 * b ^ e2 * b ^ e2 = a ^ (3 * e1) * b ^ (3 * e2) := by
  have ha3 : a ^ e1 * a ^ e1 * a ^ e1 = a ^ (3 * e1) := by
    rw [← Real.rpow_add ha, ← Real.rpow_add ha, show e1 + e1 + e1 = 3 * e1 by ring]
  have hb3 : b ^ e2 * b ^ e2 * b ^ e2 = b ^ (3 * e2) := by
    rw [← Real.rpow_add hb, ← Real.rpow_add hb, show e2 + e2 + e2 = 3 * e2 by ring]
  rw [← ha3, ← hb3]; ring

private theorem gap_ne_zero_hex135 :
    (8 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (5 : ℝ) ^ (-(3 / 2 : ℝ))) +
      (-8 : ℝ) * ((8 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (-(9 / 2 : ℝ))) ≠ 0 := by
  intro heq
  have hmul := congrArg (fun z : ℝ ↦ (2 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (9 / 2 : ℝ) * z) heq
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h5a : (5 : ℝ) ^ (9 / 2 : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ)) = 125 := by
    rw [← Real.rpow_add (by norm_num), show (9 / 2 : ℝ) + -(3 / 2 : ℝ) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]; norm_num
  have h5b : (5 : ℝ) ^ (9 / 2 : ℝ) * (5 : ℝ) ^ (-(9 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have h16 : (2 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 8 = 4 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have h488 : (488 : ℝ) = 0 := by
    calc (488 : ℝ) = 8 * 1 * 125 - 8 * 64 * 1 := by norm_num
      _ = 8 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ))) *
            ((5 : ℝ) ^ (9 / 2 : ℝ) * (5 : ℝ) ^ (-(3 / 2 : ℝ))) -
          8 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ (3 / 2 : ℝ)) *
            ((5 : ℝ) ^ (9 / 2 : ℝ) * (5 : ℝ) ^ (-(9 / 2 : ℝ))) := by
          rw [h2, h5a, h16, h5b]
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (9 / 2 : ℝ) *
            ((8 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (5 : ℝ) ^ (-(3 / 2 : ℝ))) +
              (-8 : ℝ) * ((8 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (-(9 / 2 : ℝ)))) := by ring
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (9 / 2 : ℝ) * 0 := hmul
      _ = 0 := mul_zero _
  norm_num at h488

/-- Non-totalized counterexample to the printed 6-fold cyclic equality of
`\eqref{hexagon_reconstruction}` on the leading `y = 0` specialization at $D = 6$,
$\mathbf{a} = (\frac{3}{2}, \frac{1}{2}, \frac{3}{2}, \frac{1}{2}, \frac{3}{2}, \frac{1}{2})$,
with strictly positive conformal weights, injective external points separating $\{0, 2, 4\}$ from
$\{1, 3, 5\}$, and zero Gamma poles on both equilateral triples (disproof + non-vacuity). -/
theorem disproof_seriesBasisAtZero :
    let a : Fin 6 → ℝ := ![3 / 2, 1 / 2, 3 / 2, 1 / 2, 3 / 2, 1 / 2]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 6) :=
      WithLp.toLp 2 ∘ fun i k : Fin 6 ↦ if k = i then (![1, 2, 1, 2, 1, 2] : Fin 6 → ℝ) i else 0
    IsConformalWeights (D := 6) a ∧ (∀ i, 0 < a i) ∧ (∀ i, a i < (6 : ℝ) / 2) ∧
      Function.Injective x ∧ (∀ i j, i ≠ j → 0 < sqDist x i j) ∧
      (∀ k : ℕ, -cycIntervalDualSum (6 : ℝ) a 0 2 ≠ -(k : ℝ) ∧
        -cycIntervalDualSum (6 : ℝ) a 2 4 ≠ -(k : ℝ) ∧
        -cycIntervalDualSum (6 : ℝ) a 4 0 ≠ -(k : ℝ) ∧
        -cycIntervalDualSum (6 : ℝ) a 1 3 ≠ -(k : ℝ) ∧
        -cycIntervalDualSum (6 : ℝ) a 3 5 ≠ -(k : ℝ) ∧
        -cycIntervalDualSum (6 : ℝ) a 5 1 ≠ -(k : ℝ)) ∧
      naiveHexagonCyclicSumAtZero 6 a x ≠ nonRepeatingReconstructionSumAtZero 6 a x := by
  intro a x
  have hx_eq : x = scaledBasisVec ![1, 2, 1, 2, 1, 2] := rfl
  rw [hx_eq]
  have hconf : IsConformalWeights (D := 6) a := by
    rw [isConformalWeights_iff, Fin.sum_univ_six]; norm_num [a]
  have hpos : ∀ i : Fin 6, 0 < a i := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [a]
  have hlt : ∀ i : Fin 6, a i < (6 : ℝ) / 2 := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [a]
  have hinj : Function.Injective (scaledBasisVec ![1, 2, 1, 2, 1, 2]) :=
    injective_scaledBasisVec_of_ne_zero (fun k ↦ by
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have hdist : ∀ i j : Fin 6, i ≠ j → 0 < sqDist (scaledBasisVec ![1, 2, 1, 2, 1, 2]) i j :=
    fun i j hij ↦ sqDist_pos_of_ne (fun h ↦ hij (hinj h))
  obtain ⟨hs02, hs24, hs40, hs13, hs35, hs51⟩ := cycIntervalSum_six_step2 a
  have hd02 : cycIntervalDualSum (6 : ℝ) a 0 2 = -(1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs02]; norm_num [a]
  have hd24 : cycIntervalDualSum (6 : ℝ) a 2 4 = -(1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs24]; norm_num [a]
  have hd40 : cycIntervalDualSum (6 : ℝ) a 4 0 = -(1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs40]; norm_num [a]
  have hd13 : cycIntervalDualSum (6 : ℝ) a 1 3 = (1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs13]; norm_num [a]
  have hd35 : cycIntervalDualSum (6 : ℝ) a 3 5 = (1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs35]; norm_num [a]
  have hd51 : cycIntervalDualSum (6 : ℝ) a 5 1 = (1 / 2 : ℝ) := by
    rw [cycIntervalDualSum_apply, hs51]; norm_num [a]
  have hno_pole : ∀ k : ℕ, -cycIntervalDualSum (6 : ℝ) a 0 2 ≠ -(k : ℝ) ∧
      -cycIntervalDualSum (6 : ℝ) a 2 4 ≠ -(k : ℝ) ∧
      -cycIntervalDualSum (6 : ℝ) a 4 0 ≠ -(k : ℝ) ∧
      -cycIntervalDualSum (6 : ℝ) a 1 3 ≠ -(k : ℝ) ∧
      -cycIntervalDualSum (6 : ℝ) a 3 5 ≠ -(k : ℝ) ∧
      -cycIntervalDualSum (6 : ℝ) a 5 1 ≠ -(k : ℝ) := fun k ↦ by
    rw [hd02, hd24, hd40, hd13, hd35, hd51]
    have hp1 : (1 / 2 : ℝ) ≠ -(k : ℝ) := fun h ↦ by
      have : (2 * k : ℕ) + 1 = 0 := by exact_mod_cast (by linarith : (2 * k : ℝ) + 1 = 0)
      omega
    have hn1 : -(1 / 2 : ℝ) ≠ -(k : ℝ) := fun h ↦ by
      have : (2 * k : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
      omega
    exact ⟨by simpa using hp1, by simpa using hp1, by simpa using hp1, hn1, hn1, hn1⟩
  have hGne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hGm12 : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.Gamma (1 / 2 : ℝ) := by
    have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
    rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num] at h; linarith
  have hS135 : triangleFactor (6 : ℝ) a t_6_135 = 8 := by
    rw [triangleFactor_hex_135, hd02, hd24, hd40]
    have ha0 : a 0 = 3 / 2 := rfl; have ha2 : a 2 = 3 / 2 := rfl; have ha4 : a 4 = 3 / 2 := rfl
    rw [ha0, ha2, ha4, neg_neg, hG32]; field_simp [hGne]; ring
  have hS246 : triangleFactor (6 : ℝ) a t_6_246 = -8 := by
    rw [triangleFactor_def, t_6_246_i, t_6_246_j, t_6_246_k, hd13, hd35, hd51]
    have ha1 : a 1 = 1 / 2 := rfl; have ha3 : a 3 = 1 / 2 := rfl; have ha5 : a 5 = 1 / 2 := rfl
    rw [ha1, ha3, ha5, hGm12]; field_simp [hGne]; ring
  have hV135 : legFactor t_6_135 a (scaledBasisVec ![1, 2, 1, 2, 1, 2]) =
      (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (5 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [legFactor_hex_135]; norm_num only [Nat.cast_ofNat]
    rw [hd02, hd24, hd40,
      sqDist_scaledBasisVec_of_ne (by decide : (0 : Fin 6) ≠ 2),
      sqDist_scaledBasisVec_of_ne (by decide : (2 : Fin 6) ≠ 4),
      sqDist_scaledBasisVec_of_ne (by decide : (4 : Fin 6) ≠ 0),
      sqDist_scaledBasisVec_of_ne (by decide : (0 : Fin 6) ≠ 3),
      sqDist_scaledBasisVec_of_ne (by decide : (2 : Fin 6) ≠ 5),
      sqDist_scaledBasisVec_of_ne (by decide : (1 : Fin 6) ≠ 4)]
    have ha1 : a 1 = 1 / 2 := rfl; have ha3 : a 3 = 1 / 2 := rfl; have ha5 : a 5 = 1 / 2 := rfl
    rw [ha1, ha3, ha5]; simp only [sbv12_val]
    convert rpow_cube_pair (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5)
      (-(1 / 2)) (-(1 / 2)) using 2 <;> norm_num
  have hV246 : legFactor t_6_246 a (scaledBasisVec ![1, 2, 1, 2, 1, 2]) =
      (8 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (-(9 / 2 : ℝ)) := by
    rw [legFactor_t_6_246]; norm_num only [Nat.cast_ofNat]
    rw [hd13, hd35, hd51,
      sqDist_scaledBasisVec_of_ne (by decide : (1 : Fin 6) ≠ 3),
      sqDist_scaledBasisVec_of_ne (by decide : (3 : Fin 6) ≠ 5),
      sqDist_scaledBasisVec_of_ne (by decide : (5 : Fin 6) ≠ 1),
      sqDist_scaledBasisVec_of_ne (by decide : (1 : Fin 6) ≠ 4),
      sqDist_scaledBasisVec_of_ne (by decide : (3 : Fin 6) ≠ 0),
      sqDist_scaledBasisVec_of_ne (by decide : (5 : Fin 6) ≠ 2)]
    have ha0 : a 0 = 3 / 2 := rfl; have ha2 : a 2 = 3 / 2 := rfl; have ha4 : a 4 = 3 / 2 := rfl
    rw [ha0, ha2, ha4]; simp only [sbv12_val]
    convert rpow_cube_pair (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 5)
      (1 / 2) (-(3 / 2)) using 2 <;> norm_num
  have hne_sum : seriesBasisAtZero 6 t_6_135 a (scaledBasisVec ![1, 2, 1, 2, 1, 2]) +
      seriesBasisAtZero 6 t_6_246 a (scaledBasisVec ![1, 2, 1, 2, 1, 2]) ≠ 0 := by
    rw [seriesBasisAtZero_eq_triangleFactor_mul_legFactor,
      seriesBasisAtZero_eq_triangleFactor_mul_legFactor]
    norm_num only [Nat.cast_ofNat]; rw [hS135, hS246, hV135, hV246]
    exact gap_ne_zero_hex135
  refine ⟨hconf, hpos, hlt, hinj, hdist, hno_pole, ?_⟩
  rw [naiveHexagonCyclicSumAtZero_eq_nonRepeating_add]; intro heq; apply hne_sum; linarith

/-- Direct `basisFunction` counterexample to the printed 6-fold cyclic equality of
`\eqref{hexagon_reconstruction}` at $D = 6$, $\mathbf{a} = (2, 0, 2, 0, 2, 0)$, and orthonormal
basis points $x_i = e_i$. Note that this direct `basisFunction` witness lies on the
$a_2 = a_4 = a_6 = 0$ reduction boundary (where the 9-fold series for $\langle 135 \rangle$
collapses identically to $1$ and `triangleFactor` vanishes on $\langle 246 \rangle$), whereas
`disproof_seriesBasisAtZero` establishes the leading $y = 0$ discrepancy at
strictly positive conformal weights with zero Gamma poles. -/
theorem disproof_basisFunction_boundary :
    let a : Fin 6 → ℝ := ![2, 0, 2, 0, 2, 0]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 6) :=
      WithLp.toLp 2 ∘ fun i k : Fin 6 ↦ if k = i then (1 : ℝ) else 0
    IsConformalWeights (D := 6) a ∧ (∀ i, 0 ≤ a i) ∧ Function.Injective x ∧
      basisFunction 6 t_6_135 a x = 1 / 8 ∧ basisFunction 6 t_6_246 a x = 0 ∧
      naiveHexagonCyclicSum 6 a x ≠ nonRepeatingReconstructionSum 6 6 a x := by
  intro a x
  have hx_eq : x = scaledBasisVec ![1, 1, 1, 1, 1, 1] := by
    ext i k; simp [x, scaledBasisVec, sbv11_val]
  rw [hx_eq]
  have hconf : IsConformalWeights (D := 6) a := by
    rw [isConformalWeights_iff, Fin.sum_univ_six]; norm_num [a]
  have hnn : ∀ i : Fin 6, 0 ≤ a i := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [a]
  have hinj : Function.Injective (scaledBasisVec ![1, 1, 1, 1, 1, 1]) :=
    injective_scaledBasisVec_of_ne_zero (fun k ↦ by
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  obtain ⟨hs02, hs24, hs40, _, _, _⟩ := cycIntervalSum_six_step2 a
  have hd02 : cycIntervalDualSum (6 : ℝ) a 0 2 = -1 := by
    rw [cycIntervalDualSum_apply, hs02]; norm_num [a]
  have hd24 : cycIntervalDualSum (6 : ℝ) a 2 4 = -1 := by
    rw [cycIntervalDualSum_apply, hs24]; norm_num [a]
  have hd40 : cycIntervalDualSum (6 : ℝ) a 4 0 = -1 := by
    rw [cycIntervalDualSum_apply, hs40]; norm_num [a]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hS135 : triangleFactor (6 : ℝ) a t_6_135 = 1 := by
    rw [triangleFactor_hex_135, hd02, hd24, hd40]
    have ha0 : a 0 = 2 := rfl; have ha2 : a 2 = 2 := rfl; have ha4 : a 4 = 2 := rfl
    rw [ha0, ha2, ha4, neg_neg, hG2, Real.Gamma_one]; norm_num
  have hV135 : legFactor t_6_135 a (scaledBasisVec ![1, 1, 1, 1, 1, 1]) = 1 / 8 := by
    rw [legFactor_hex_135]; norm_num only [Nat.cast_ofNat]
    rw [hd02, hd24, hd40,
      sqDist_scaledBasisVec_of_ne (by decide : (0 : Fin 6) ≠ 2),
      sqDist_scaledBasisVec_of_ne (by decide : (2 : Fin 6) ≠ 4),
      sqDist_scaledBasisVec_of_ne (by decide : (4 : Fin 6) ≠ 0)]
    have ha1 : a 1 = 0 := rfl; have ha3 : a 3 = 0 := rfl; have ha5 : a 5 = 0 := rfl
    rw [ha1, ha3, ha5]; norm_num
  have hH135 : polygonalFunctionEval 6 t_6_135 a (scaledBasisVec ![1, 1, 1, 1, 1, 1]) = 1 := by
    rw [polygonalFunctionEval_apply, polygonalFunction_apply,
      tsum_eq_single 0 (fun m hm ↦ ?_), polygonalTerm_zero]
    have hex : ∃ p : Fin (algCrossRatios 6 t_6_135).length, m p ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    rcases hex with ⟨p, hp⟩
    have hmem : (algCrossRatios 6 t_6_135)[p] ∈ algCrossRatios 6 t_6_135 := by
      simpa only [Fin.getElem_fin] using List.getElem_mem p.isLt
    have hne_sdiff : ((algCrossRatios 6 t_6_135)[p].vertices \ t_6_135.toFinset).Nonempty := by
      rw [← Finset.card_pos]
      rcases card_vertices_sdiff_toFinset_of_mem_algCrossRatios hmem with h1 | h2 <;> omega
    rcases hne_sdiff with ⟨l, hl⟩
    have hl_mem : l ∈ Finset.univ \ t_6_135.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, (Finset.mem_sdiff.mp hl).2⟩
    have hl_a0 : a l = 0 := by
      have hlt : l ∉ t_6_135.toFinset := (Finset.mem_sdiff.mp hl).2
      rw [OrderedTriple.mem_toFinset, t_6_135_i, t_6_135_j, t_6_135_k] at hlt
      rcases fin6_cases l with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [a]
    have hexp_pos : 0 < polygonalVertexExp t_6_135 l m := by
      rw [polygonalVertexExp_apply]
      have hterm : 0 < if l ∈ (algCrossRatios 6 t_6_135)[p].vertices then m p else 0 := by
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_sdiff.mp hl).1 hn]; omega
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun q ↦ if l ∈ (algCrossRatios 6 t_6_135)[q].vertices
          then m q else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p))
    have hpoch0 : (ascPochhammer ℝ (polygonalVertexExp t_6_135 l m)).eval (a l) = 0 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hexp_pos.ne'
      rw [hk, hl_a0, ascPochhammer_succ_left]; simp
    have hprod0 : (∏ u ∈ Finset.univ \ t_6_135.toFinset,
        (-1 : ℝ) ^ polygonalVertexExp t_6_135 u m *
          (ascPochhammer ℝ (polygonalVertexExp t_6_135 u m)).eval (a u)) = 0 :=
      Finset.prod_eq_zero hl_mem (by rw [hpoch0, mul_zero])
    rw [polygonalTerm_apply, polygonalCoeff_apply, hprod0, zero_div, zero_mul]
  have hB135 : basisFunction 6 t_6_135 a (scaledBasisVec ![1, 1, 1, 1, 1, 1]) = 1 / 8 := by
    rw [basisFunction_apply]; norm_num only [Nat.cast_ofNat]; rw [hS135, hV135, hH135]; norm_num
  have hB246 : basisFunction 6 t_6_246 a (scaledBasisVec ![1, 1, 1, 1, 1, 1]) = 0 := by
    have ha1 : a 1 = 0 := rfl
    rw [basisFunction_apply, triangleFactor_def, t_6_246_i, ha1, Real.Gamma_zero, zero_mul,
      zero_mul, div_zero, zero_mul, zero_mul]
  refine ⟨hconf, hnn, hinj, hB135, hB246,
    naiveHexagonCyclicSum_ne_nonRepeating_of_sum_ne_zero 6 a _ ?_⟩
  rw [hB135, hB246]; norm_num

end HexagonReconstruction

end Papers.arxiv_2507_01904
