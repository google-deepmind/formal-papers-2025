module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_14526.PlanarCircleConfig

/-!
# Counterexample to the Symmetric Embracing Exchange Strengthening

This module formalizes the impossibility and refutation theorems for Section 3 of Bérczi and Nádor
(*A note on embracing exchange sequences in oriented matroids*, arXiv:2511.14526v2) together with
two source discrepancy witnesses from Sections 1.1 and 3. Building on
`Papers.arxiv_2511_14526.PlanarCircleConfig`, we prove the repaired general planar impossibility
theorem for cyclic 6-point unit-circle configurations, construct a rational Pythagorean refutation
showing `¬ SymmetricEmbracingStrengtheningOnAffine.{0, 0, 0}` and
`¬ SymmetricEmbracingStrengthening.{0}`, and exhibit compiling disproof witnesses for both source
statement discrepancies.

## Main declarations (in `namespace Papers.arxiv_2511_14526`)

- `IsExample32CircleConfig.eq_mid_of_isEmbracingSymmExchangeStep`,
  `IsExample32CircleConfig.eq_start_of_isEmbracingSymmExchangeStep_mid`,
  `IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq`,
  `IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq_of_interior`:
  repaired planar theorem under `u ≠ -v ∧ y ≠ -z` (automatic for interior `0`).
- `pythagoreanCounterexampleA`, `pythagoreanCounterexampleB`,
  `pythagoreanCounterexample_no_seq`, `not_symmetricEmbracingStrengtheningOnAffine`,
  `not_symmetricEmbracingStrengthening`: rational Pythagorean refutation.
- `erratum1_satisfies_literal_hypotheses`, `erratum1_step_wx`,
  `erratum1_three_step_seq`: Example 3.2 literal-statement disproof witness.
- `symmDiff_ncard_ne_one_of_isBase`,
  `erratum2_no_symmDiff_ncard_eq_one_seq`: Section 1.1 symmetric-difference discrepancy proof and
  rank-`1` witness.

## Source correspondence

Source file: `simplex.tex`:

- Section 1.1 (line 220):
  `symmDiff_ncard_ne_one_of_isBase`, `erratum2_no_symmDiff_ncard_eq_one_seq`.
- Section 3 (Example 3.2, lines 311–313):
  `IsExample32CircleConfig.eq_mid_of_isEmbracingSymmExchangeStep`,
  `IsExample32CircleConfig.eq_start_of_isEmbracingSymmExchangeStep_mid`,
  `IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq`,
  `IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq_of_interior`,
  `pythagoreanCounterexample_no_seq`, `not_symmetricEmbracingStrengtheningOnAffine`,
  `not_symmetricEmbracingStrengthening`.

## Formalization Notes

1. Example 3.2 (Section 3, lines 311–313): The literal wording assumes only that
   `A = {u, v, w}` and `B = {x, y, z}` are `0`-embracing simplices in clockwise order
   `u, x, y, v, w, z` on the unit circle with `-w` between `u` and `x`, omitting `u ≠ -v ∧ y ≠ -z`
   (automatic for interior `0`). For `u = (3/5, 4/5)`, `x = (12/13, -5/13)`,
   `y = (5/13, -12/13)`, `v = (-3/5, -4/5) = -u`, `w = (-1, 0)`, and `z = (-5/13, 12/13) = -y`,
   every literal condition holds yet `(w ↔ x)` is valid (`erratum1_step_wx`) and
   `(w ↔ x) → (u ↔ z) → (v ↔ y)` reaches `(B, A)` (`erratum1_three_step_seq`).
2. Section 1.1 (line 220): The definition of an `e`-embracing exchange sequence writes
   `|T_i \triangle T_{i-1}| = 1` instead of `2`. For any two bases `B₁, B₂` of a matroid `N`,
   `(symmDiff B₁ B₂).ncard = 2 * (B₁ \ B₂).ncard ≠ 1` (`symmDiff_ncard_ne_one_of_isBase`),
   witnessed in rank `1` on `Fin 3` (`erratum2_no_symmDiff_ncard_eq_one_seq`).
-/

public section

namespace Papers.arxiv_2511_14526

open Set OrientedMatroid

/-! ### 1. Repaired General Planar Uniqueness and Impossibility Theorem -/

section RepairedPlanarTheorem

private lemma insert_sdiff_first {α : Type*} {p₁ p₂ p₃ q : α} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) :
    insert q (({p₁, p₂, p₃} : Set α) \ {p₁}) = {q, p₂, p₃} := by
  ext a; by_cases ha : a = q <;> by_cases h1 : a = p₁ <;> by_cases h2 : a = p₂ <;>
    by_cases h3 : a = p₃ <;> simp_all

private lemma insert_sdiff_second {α : Type*} {p₁ p₂ p₃ q : α} (h12 : p₁ ≠ p₂) (h23 : p₂ ≠ p₃) :
    insert q (({p₁, p₂, p₃} : Set α) \ {p₂}) = {p₁, q, p₃} := by
  ext a; by_cases ha : a = q <;> by_cases h1 : a = p₁ <;> by_cases h2 : a = p₂ <;>
    by_cases h3 : a = p₃ <;> simp_all

private lemma insert_sdiff_third {α : Type*} {p₁ p₂ p₃ q : α} (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    insert q (({p₁, p₂, p₃} : Set α) \ {p₃}) = {p₁, p₂, q} := by
  ext a; by_cases ha : a = q <;> by_cases h1 : a = p₁ <;> by_cases h2 : a = p₂ <;>
    by_cases h3 : a = p₃ <;> simp_all

private lemma kill_embracing_arc {E : Set (EuclideanSpace ℝ (Fin 2))} {hE : E.Finite}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hemb : IsEmbracing (affineSignedMatroid ℝ id E hE) 0 S)
    {α β γ : ℝ} (hEq : S = {circlePoint α, circlePoint β, circlePoint γ})
    (hab : β < α) (hbc : γ < β) (hac : α - 2 * Real.pi < γ) (hlt : α - γ < Real.pi) :
    False := by
  have hconv : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ S := by
    simpa using ((affineSignedMatroid_isEmbracing_iff hE).mp hemb).2.2
  rw [hEq, zero_mem_convexHull_circleTriple_iff hab hbc hac] at hconv
  linarith [hconv.2.2]

private lemma example32_angle_gaps {θ : Fin 6 → ℝ}
    (hanti : StrictAnti θ) (h2pi : θ 0 - 2 * Real.pi < θ 5)
    (hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ {circlePoint (θ 0), circlePoint (θ 3), circlePoint (θ 4)})
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ {circlePoint (θ 1), circlePoint (θ 2), circlePoint (θ 5)})
    (huv_neg : circlePoint (θ 0) ≠ -circlePoint (θ 3))
    (hyz_neg : circlePoint (θ 2) ≠ -circlePoint (θ 5)) :
    θ 0 - θ 3 < Real.pi ∧ θ 2 - θ 5 < Real.pi ∧ Real.pi ≤ θ 1 - θ 5 := by
  have h03 := hanti (by decide : (0 : Fin 6) < 3); have h34 := hanti (by decide : (3 : Fin 6) < 4)
  have h45 := hanti (by decide : (4 : Fin 6) < 5); have h01 := hanti (by decide : (0 : Fin 6) < 1)
  have h12 := hanti (by decide : (1 : Fin 6) < 2); have h25 := hanti (by decide : (2 : Fin 6) < 5)
  have h03_le := ((zero_mem_convexHull_circleTriple_iff h03 h34 (by linarith)).mp hA0).1
  have h03_ne : θ 0 - θ 3 ≠ Real.pi := fun heq ↦ huv_neg <|
    (circlePoint_eq_neg_iff h03 (by linarith)).mpr heq
  have hB := (zero_mem_convexHull_circleTriple_iff h12 h25 (by linarith)).mp hB0
  have h25_ne : θ 2 - θ 5 ≠ Real.pi := fun heq ↦ hyz_neg <|
    (circlePoint_eq_neg_iff h25 (by linarith)).mpr heq
  exact ⟨lt_of_le_of_ne h03_le h03_ne, lt_of_le_of_ne hB.2.1 h25_ne, hB.2.2⟩

/-- **Repaired planar theorem (first exchange uniqueness)**: under
`IsExample32CircleConfig u x y v w z`, `0 ∈ convexHull ℝ {u, v, w}`, `0 ∈ convexHull ℝ {x, y, z}`,
and `u ≠ -v ∧ y ≠ -z`, `(v ↔ y)` is the unique `0`-embracing symmetric exchange step from
`({u, v, w}, {x, y, z})`, yielding `({u, y, w}, {x, v, z})`. -/
theorem IsExample32CircleConfig.eq_mid_of_isEmbracingSymmExchangeStep
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {u, v, w})
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {x, y, z})
    (huv_neg : u ≠ -v) (hyz_neg : y ≠ -z)
    (hE : Set.Finite (insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z}))) :
    let E := insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z})
    let M := affineSignedMatroid ℝ id E hE
    IsEmbracingSymmExchangeStep M 0 {u, v, w} {x, y, z} {u, y, w} {x, v, z} ∧
      ∀ {A₁ B₁ : Set (EuclideanSpace ℝ (Fin 2))},
        IsEmbracingSymmExchangeStep M 0 {u, v, w} {x, y, z} A₁ B₁ →
          A₁ = {u, y, w} ∧ B₁ = {x, v, z} := by
  intro E M
  obtain ⟨θ, rfl, rfl, rfl, rfl, rfl, rfl, hanti, h2pi, h14, h40⟩ := hcfg
  obtain ⟨h03_lt, h25_lt, h15_ge⟩ := example32_angle_gaps hanti h2pi hA0 hB0 huv_neg hyz_neg
  have hne : ∀ {i j : Fin 6}, i < j → circlePoint (θ i) ≠ circlePoint (θ j) :=
    example32_ne_of_lt hanti h2pi
  have h01 := hanti (by decide : (0 : Fin 6) < 1); have h12 := hanti (by decide : (1 : Fin 6) < 2)
  have h23 := hanti (by decide : (2 : Fin 6) < 3); have h34 := hanti (by decide : (3 : Fin 6) < 4)
  have h45 := hanti (by decide : (4 : Fin 6) < 5)
  obtain ⟨hbA', -⟩ := example32_isBase_of_lt hanti h2pi hE (by decide : (0 : Fin 6) < 2)
    (by decide : (2 : Fin 6) < 4) (by rintro a (rfl | rfl | rfl) <;> simp)
  obtain ⟨hbB', -⟩ := example32_isBase_of_lt hanti h2pi hE (by decide : (1 : Fin 6) < 3)
    (by decide : (3 : Fin 6) < 5) (by rintro a (rfl | rfl | rfl) <;> simp)
  have hA'0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ {circlePoint (θ 0), circlePoint (θ 2), circlePoint (θ 4)} :=
    (zero_mem_convexHull_circleTriple_iff (by linarith) (by linarith) (by linarith)).mpr
      ⟨by linarith, by linarith, by linarith⟩
  have hB'0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ {circlePoint (θ 1), circlePoint (θ 3), circlePoint (θ 5)} :=
    (zero_mem_convexHull_circleTriple_iff (by linarith) (by linarith) (by linarith)).mpr
      ⟨by linarith, by linarith, h15_ge⟩
  have h0_mem : ∀ {i j k : Fin 6}, (0 : EuclideanSpace ℝ (Fin 2)) ∈
      E \ {circlePoint (θ i), circlePoint (θ j), circlePoint (θ k)} := fun {i j k} ↦
    ⟨mem_insert 0 _, by rintro (h | h | h); exacts
      [circlePoint_ne_zero (θ i) h.symm, circlePoint_ne_zero (θ j) h.symm,
        circlePoint_ne_zero (θ k) h.symm]⟩
  have hembA' : IsEmbracing M 0 {circlePoint (θ 0), circlePoint (θ 2), circlePoint (θ 4)} :=
    (affineSignedMatroid_isEmbracing_iff hE).mpr ⟨hbA', h0_mem, by simpa using hA'0⟩
  have hembB' : IsEmbracing M 0 {circlePoint (θ 1), circlePoint (θ 3), circlePoint (θ 5)} :=
    (affineSignedMatroid_isEmbracing_iff hE).mpr ⟨hbB', h0_mem, by simpa using hB'0⟩
  have huv := hne (by decide : (0 : Fin 6) < 3); have hvw := hne (by decide : (3 : Fin 6) < 4)
  have huw := hne (by decide : (0 : Fin 6) < 4); have hxy := hne (by decide : (1 : Fin 6) < 2)
  have hxz := hne (by decide : (1 : Fin 6) < 5); have hyz := hne (by decide : (2 : Fin 6) < 5)
  have hvalid : IsEmbracingSymmExchangeStep M 0
      {circlePoint (θ 0), circlePoint (θ 3), circlePoint (θ 4)}
      {circlePoint (θ 1), circlePoint (θ 2), circlePoint (θ 5)}
      {circlePoint (θ 0), circlePoint (θ 2), circlePoint (θ 4)}
      {circlePoint (θ 1), circlePoint (θ 3), circlePoint (θ 5)} := by
    rw [isEmbracingSymmExchangeStep_iff]; refine ⟨?_, hembA', hembB'⟩
    rw [Matroid.isSymmExchangeStep_iff]
    refine ⟨circlePoint (θ 3), ⟨by simp, by simp [(hne (by decide : (1 : Fin 6) < 3)).symm,
        (hne (by decide : (2 : Fin 6) < 3)).symm, hne (by decide : (3 : Fin 6) < 5)]⟩,
      circlePoint (θ 2), ⟨by simp, by simp [(hne (by decide : (0 : Fin 6) < 2)).symm,
        hne (by decide : (2 : Fin 6) < 3), hne (by decide : (2 : Fin 6) < 4)]⟩,
      (insert_sdiff_second huv hvw).symm, (insert_sdiff_second hxy hyz).symm, hbA', hbB'⟩
  refine ⟨hvalid, fun {A₁ B₁} hstep ↦ ?_⟩
  rw [isEmbracingSymmExchangeStep_iff, Matroid.isSymmExchangeStep_iff] at hstep
  obtain ⟨⟨a, ha, b, hb, rfl, rfl, -, -⟩, hemb1, hemb2⟩ := hstep
  rcases ha.1 with rfl | rfl | rfl <;> rcases hb.1 with rfl | rfl | rfl
  · exact (kill_embracing_arc hemb1 (insert_sdiff_first huv huw)
      (by linarith) h34 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1 (insert_sdiff_first huv huw)
      h23 h34 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb2
      (by rw [insert_sdiff_third hxz hyz, Set.pair_comm, Set.insert_comm])
      h01 h12 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb2
      (by rw [insert_sdiff_first hxy hxz, Set.insert_comm])
      h23 (by linarith) (by linarith) (by linarith)).elim
  · exact ⟨insert_sdiff_second huv hvw, insert_sdiff_second hxy hyz⟩
  · exact (kill_embracing_arc hemb2 (insert_sdiff_third hxz hyz)
      h12 h23 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1
      (by rw [insert_sdiff_third huw hvw, Set.pair_comm])
      h01 (by linarith) (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1
      (by rw [insert_sdiff_third huw hvw, Set.pair_comm])
      (by linarith) h23 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb2 (insert_sdiff_third hxz hyz)
      h12 (by linarith) (by linarith) (by linarith)).elim

/-- **Repaired planar theorem (second exchange uniqueness)**: under the same conditions as
`IsExample32CircleConfig.eq_mid_of_isEmbracingSymmExchangeStep`, the unique `0`-embracing symmetric
exchange step from `({u, y, w}, {x, v, z})` returns to `({u, v, w}, {x, y, z})`. -/
theorem IsExample32CircleConfig.eq_start_of_isEmbracingSymmExchangeStep_mid
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {u, v, w})
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {x, y, z})
    (huv_neg : u ≠ -v) (hyz_neg : y ≠ -z)
    (hE : Set.Finite (insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z}))) :
    let E := insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z})
    let M := affineSignedMatroid ℝ id E hE
    IsEmbracingSymmExchangeStep M 0 {u, y, w} {x, v, z} {u, v, w} {x, y, z} ∧
      ∀ {A₂ B₂ : Set (EuclideanSpace ℝ (Fin 2))},
        IsEmbracingSymmExchangeStep M 0 {u, y, w} {x, v, z} A₂ B₂ →
          A₂ = {u, v, w} ∧ B₂ = {x, y, z} := by
  intro E M
  have hemb := hcfg.embracing_bases hA0 hB0 hE
  have hmid := hcfg.eq_mid_of_isEmbracingSymmExchangeStep hA0 hB0 huv_neg hyz_neg hE
  refine ⟨hmid.1.symm hemb.2.2.1 hemb.2.2.2, fun {A₂ B₂} hstep ↦ ?_⟩
  obtain ⟨θ, rfl, rfl, rfl, rfl, rfl, rfl, hanti, h2pi, h14, h40⟩ := hcfg
  obtain ⟨h03_lt, h25_lt, _⟩ := example32_angle_gaps hanti h2pi hA0 hB0 huv_neg hyz_neg
  have hne : ∀ {i j : Fin 6}, i < j → circlePoint (θ i) ≠ circlePoint (θ j) :=
    example32_ne_of_lt hanti h2pi
  have h01 := hanti (by decide : (0 : Fin 6) < 1); have h12 := hanti (by decide : (1 : Fin 6) < 2)
  have h23 := hanti (by decide : (2 : Fin 6) < 3); have h34 := hanti (by decide : (3 : Fin 6) < 4)
  have h45 := hanti (by decide : (4 : Fin 6) < 5)
  have huy := hne (by decide : (0 : Fin 6) < 2); have huw := hne (by decide : (0 : Fin 6) < 4)
  have hyw := hne (by decide : (2 : Fin 6) < 4); have hxv := hne (by decide : (1 : Fin 6) < 3)
  have hxz := hne (by decide : (1 : Fin 6) < 5); have hvz := hne (by decide : (3 : Fin 6) < 5)
  rw [isEmbracingSymmExchangeStep_iff, Matroid.isSymmExchangeStep_iff] at hstep
  obtain ⟨⟨a, ha, b, hb, rfl, rfl, -, -⟩, hemb1, hemb2⟩ := hstep
  rcases ha.1 with rfl | rfl | rfl <;> rcases hb.1 with rfl | rfl | rfl
  · exact (kill_embracing_arc hemb1 (insert_sdiff_first huy huw)
      h12 (by linarith) (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1 (by rw [insert_sdiff_first huy huw, Set.insert_comm])
      h23 h34 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1
      (by rw [insert_sdiff_first huy huw, Set.insert_comm, Set.pair_comm])
      (by linarith) h45 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb2 (insert_sdiff_first hxv hxz)
      h23 (by linarith) (by linarith) (by linarith)).elim
  · exact ⟨insert_sdiff_second huy hyw, insert_sdiff_second hxv hvz⟩
  · exact (kill_embracing_arc hemb2 (by rw [insert_sdiff_third hxz hvz, Set.pair_comm])
      h12 h23 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1 (by rw [insert_sdiff_third huw hyw, Set.pair_comm])
      h01 h12 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb1 (insert_sdiff_third huw hyw)
      (by linarith) h23 (by linarith) (by linarith)).elim
  · exact (kill_embracing_arc hemb2 (insert_sdiff_third hxz hvz)
      (by linarith) h34 (by linarith) (by linarith)).elim

/-- **Repaired general planar theorem for Example 3.2**: under
`IsExample32CircleConfig u x y v w z`, `0 ∈ convexHull ℝ {u, v, w}`, `0 ∈ convexHull ℝ {x, y, z}`,
and `u ≠ -v ∧ y ≠ -z`, NO `0`-embracing symmetric exchange sequence of ANY finite length transforms
`({u, v, w}, {x, y, z})` into `({x, y, z}, {u, v, w})`. -/
theorem IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {u, v, w})
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {x, y, z})
    (huv_neg : u ≠ -v) (hyz_neg : y ≠ -z)
    (hE : Set.Finite (insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z}))) :
    let E := insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z})
    let M := affineSignedMatroid ℝ id E hE
    ¬ ∃ (q : ℕ) (P : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))),
        IsEmbracingSymmExchangeSeq M 0 {u, v, w} {x, y, z} {x, y, z} {u, v, w} P := by
  intro E M ⟨q, P, hP⟩
  have hinv : ∀ k (hk : k ≤ q),
      (P ⟨k, Nat.lt_succ_of_le hk⟩ = ({u, v, w}, {x, y, z}) ∨
        P ⟨k, Nat.lt_succ_of_le hk⟩ = ({u, y, w}, {x, v, z})) := by
    intro k; induction k with
    | zero => intro hk; exact Or.inl hP.isSymmExchangeSeq.head_eq
    | succ m ih =>
      intro hk; have hstep := hP.step ⟨m, hk⟩
      rcases ih (Nat.le_of_lt hk) with hAB | hA'B'
      · right; have hstep' : IsEmbracingSymmExchangeStep M 0 {u, v, w} {x, y, z}
            (P (⟨m, hk⟩ : Fin q).succ).1 (P (⟨m, hk⟩ : Fin q).succ).2 := by
          simpa [Fin.castSucc, hAB] using hstep
        obtain ⟨hl, hr⟩ :=
          (hcfg.eq_mid_of_isEmbracingSymmExchangeStep hA0 hB0 huv_neg hyz_neg hE).2 hstep'
        exact Prod.ext hl hr
      · left; have hstep' : IsEmbracingSymmExchangeStep M 0 {u, y, w} {x, v, z}
            (P (⟨m, hk⟩ : Fin q).succ).1 (P (⟨m, hk⟩ : Fin q).succ).2 := by
          simpa [Fin.castSucc, hA'B'] using hstep
        obtain ⟨hl, hr⟩ :=
          (hcfg.eq_start_of_isEmbracingSymmExchangeStep_mid hA0 hB0 huv_neg hyz_neg hE).2 hstep'
        exact Prod.ext hl hr
  have hlast := hinv q le_rfl; change P (Fin.last q) = _ ∨ P (Fin.last q) = _ at hlast
  rw [hP.isSymmExchangeSeq.last_eq] at hlast
  obtain ⟨θ, rfl, rfl, rfl, rfl, rfl, rfl, hanti, h2pi, -, -⟩ := hcfg
  have hne : ∀ {i j : Fin 6}, i < j → circlePoint (θ i) ≠ circlePoint (θ j) :=
    example32_ne_of_lt hanti h2pi
  rcases hlast with hEq | hEq
  · have hfst := congr_arg Prod.fst hEq; dsimp only at hfst
    have hx_in : circlePoint (θ 1) ∈
        ({circlePoint (θ 0), circlePoint (θ 3), circlePoint (θ 4)} : Set _) := by
      have : circlePoint (θ 1) ∈ ({circlePoint (θ 1), circlePoint (θ 2), circlePoint (θ 5)} :
          Set _) := by simp
      rwa [hfst] at this
    simp [(hne (by decide : (0 : Fin 6) < 1)).symm,
      hne (by decide : (1 : Fin 6) < 3), hne (by decide : (1 : Fin 6) < 4)] at hx_in
  · have hfst := congr_arg Prod.fst hEq; dsimp only at hfst
    have hx_in : circlePoint (θ 1) ∈
        ({circlePoint (θ 0), circlePoint (θ 2), circlePoint (θ 4)} : Set _) := by
      have : circlePoint (θ 1) ∈ ({circlePoint (θ 1), circlePoint (θ 2), circlePoint (θ 5)} :
          Set _) := by simp
      rwa [hfst] at this
    simp [(hne (by decide : (0 : Fin 6) < 1)).symm,
      hne (by decide : (1 : Fin 6) < 2), hne (by decide : (1 : Fin 6) < 4)] at hx_in

/-- Interior-hypothesis form of
`IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq`. -/
theorem IsExample32CircleConfig.not_exists_isEmbracingSymmExchangeSeq_of_interior
    {u x y v w z : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsExample32CircleConfig u x y v w z)
    (hAint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {u, v, w}))
    (hBint : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ {x, y, z}))
    (hE : Set.Finite (insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z}))) :
    let E := insert (0 : EuclideanSpace ℝ (Fin 2)) ({u, v, w} ∪ {x, y, z})
    let M := affineSignedMatroid ℝ id E hE
    ¬ ∃ (q : ℕ) (P : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))),
        IsEmbracingSymmExchangeSeq M 0 {u, v, w} {x, y, z} {x, y, z} {u, v, w} P := by
  obtain ⟨huv, hyz⟩ := hcfg.ne_neg_of_mem_interior hAint hBint
  exact hcfg.not_exists_isEmbracingSymmExchangeSeq
    (interior_subset hAint) (interior_subset hBint) huv hyz hE

end RepairedPlanarTheorem

/-! ### 2. Concrete Rational Pythagorean Refutation -/

section PythagoreanRefutation

private lemma circlePoint_arccos_eq (x y : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy : 0 ≤ y)
    (hsq : x ^ 2 + y ^ 2 = 1) : circlePoint (Real.arccos x) = WithLp.toLp 2 ![x, y] := by
  ext i; match i with
  | 0 => simp [Real.cos_arccos hx1 hx2]
  | 1 =>
    simp only [circlePoint_one, Real.sin_arccos, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]

private lemma circlePoint_neg_arcsin_eq (x y : ℝ) (hx : 0 ≤ x) (hy1 : -1 ≤ y) (hy2 : y ≤ 1)
    (hsq : x ^ 2 + y ^ 2 = 1) :
    circlePoint (-Real.arcsin y) = WithLp.toLp 2 ![x, -y] := by
  ext i; match i with
  | 0 =>
    simp only [circlePoint_zero, Real.cos_neg, Real.cos_arcsin, Matrix.cons_val_zero]
    rw [show 1 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq hx]
  | 1 => simp [Real.sin_arcsin hy1 hy2]

private lemma circlePoint_sub_pi (φ : ℝ) : circlePoint (φ - Real.pi) = -circlePoint φ := by
  ext i; match i with | 0 => simp [Real.cos_sub_pi] | 1 => simp [Real.sin_sub_pi]

private lemma strictAnti_fin6 (f : Fin 6 → ℝ) (h01 : f 1 < f 0) (h12 : f 2 < f 1)
    (h23 : f 3 < f 2) (h34 : f 4 < f 3) (h45 : f 5 < f 4) : StrictAnti f := by
  have step : ∀ k : Fin 5, f k.succ < f k.castSucc := fun k ↦ by fin_cases k <;> assumption
  intro i j hij
  have hrec : ∀ d : ℕ, (hjd : i.1 + d + 1 < 6) → f ⟨i.1 + d + 1, hjd⟩ < f i := fun d hjd ↦ by
    induction d with
    | zero => exact step ⟨i.1, by omega⟩
    | succ d ih => exact (step ⟨i.1 + d + 1, by omega⟩).trans (ih (by omega))
  rw [show j = ⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ from Fin.ext (by simp; omega)]
  exact hrec (j.1 - i.1 - 1) (by omega)

/-- First vertex `u = (5/13, 12/13)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 13, 12 / 13]
/-- Second vertex `x = (12/13, -5/13)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12 / 13, -5 / 13]
/-- Third vertex `y = (5/13, -12/13)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 13, -12 / 13]
/-- Fourth vertex `v = (0, -1)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
/-- Fifth vertex `w = (-1, 0)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythW : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
/-- Sixth vertex `z = (-4/5, 3/5)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythZ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4 / 5, 3 / 5]

/-- Left simplex `A = {pythU, pythV, pythW}` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythagoreanCounterexampleA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pythU, pythV, pythW}

/-- Right simplex `B = {pythX, pythY, pythZ}` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythagoreanCounterexampleB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {pythX, pythY, pythZ}

/-- Ground set `insert 0 (A ∪ B)` of the rational Pythagorean counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def pythagoreanCounterexampleGround : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert 0 (pythagoreanCounterexampleA ∪ pythagoreanCounterexampleB)

/-- Finiteness of `pythagoreanCounterexampleGround`. -/
lemma pythagoreanCounterexampleGround_finite : pythagoreanCounterexampleGround.Finite :=
  (((((Set.finite_singleton _).insert _).insert _).union
    (((Set.finite_singleton _).insert _).insert _)).insert 0)

/-- The six rational Pythagorean points satisfy `IsExample32CircleConfig`. -/
theorem pythagoreanCounterexample_isCircleConfig :
    IsExample32CircleConfig pythU pythX pythY pythV pythW pythZ := by
  let θ : Fin 6 → ℝ := ![Real.arccos (5 / 13), -Real.arcsin (5 / 13), -Real.arcsin (12 / 13),
    -(Real.pi / 2), -Real.pi, -Real.arcsin (3 / 5) - Real.pi]
  have h0_pos := Real.arccos_pos.mpr (by norm_num : (5 / 13 : ℝ) < 1)
  have h0_lt := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 5 / 13)
  have ha1_pos := Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 5 / 13)
  have ha2_lt := Real.arcsin_lt_pi_div_two.mpr (by norm_num : (12 / 13 : ℝ) < 1)
  have ha12 : Real.arcsin (5 / 13) < Real.arcsin (12 / 13) :=
    Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have ha3_pos := Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 3 / 5)
  have ha3_lt := Real.arcsin_lt_pi_div_two.mpr (by norm_num : (3 / 5 : ℝ) < 1)
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (circlePoint_arccos_eq (5 / 13) (12 / 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  · change pythX = circlePoint (-Real.arcsin (5 / 13))
    rw [circlePoint_neg_arcsin_eq (12 / 13) (5 / 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ext i; match i with | 0 => rfl | 1 => norm_num [pythX]
  · change pythY = circlePoint (-Real.arcsin (12 / 13))
    rw [circlePoint_neg_arcsin_eq (5 / 13) (12 / 13)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ext i; match i with | 0 => rfl | 1 => norm_num [pythY]
  · ext i; match i with | 0 => simp [pythV, θ] | 1 => simp [pythV, θ]
  · ext i; match i with | 0 => simp [pythW, θ] | 1 => simp [pythW, θ]
  · change pythZ = circlePoint (-Real.arcsin (3 / 5) - Real.pi)
    rw [circlePoint_sub_pi, circlePoint_neg_arcsin_eq (4 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ext i; match i with | 0 => norm_num [pythZ] | 1 => norm_num [pythZ]
  · exact strictAnti_fin6 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
      (by dsimp [θ]; linarith) (by dsimp [θ]; linarith [Real.pi_pos]) (by dsimp [θ]; linarith)
  · dsimp [θ]; linarith
  · dsimp [θ]; linarith
  · dsimp [θ]; linarith

/-- Explicit positive convex combinations place `0` in the interiors of both
`convexHull ℝ pythagoreanCounterexampleA` and `convexHull ℝ pythagoreanCounterexampleB`. -/
theorem pythagoreanCounterexample_mem_interior :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ pythagoreanCounterexampleA) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ pythagoreanCounterexampleB) := by
  have hdetA : det2 (pythV - pythU) (pythW - pythU) ≠ 0 := by
    simp only [det2_def, pythU, pythV, pythW, PiLp.sub_apply]; norm_num
  have hdetB : det2 (pythY - pythX) (pythZ - pythX) ≠ 0 := by
    simp only [det2_def, pythX, pythY, pythZ, PiLp.sub_apply]; norm_num
  have hA := mem_interior_convexHull_of_pos_comb hdetA (w₁ := 13 / 30) (w₂ := 2 / 5) (w₃ := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by ext i; match i with | 0 | 1 => simp [pythU, pythV, pythW]; norm_num)
  have hB := mem_interior_convexHull_of_pos_comb hdetB (w₁ := 429 / 1232) (w₂ := 208 / 1232)
    (w₃ := 595 / 1232) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by ext i; match i with | 0 | 1 => simp [pythX, pythY, pythZ]; norm_num)
  exact ⟨hA.2, hB.2⟩

/-- In the rational Pythagorean oriented matroid `M`, `pythagoreanCounterexampleA` and
`pythagoreanCounterexampleB` are disjoint `0`-embracing bases of rank `3`, and NO
`0`-embracing symmetric exchange sequence of ANY finite length transforms `(A, B)` to `(B, A)`. -/
theorem pythagoreanCounterexample_no_seq :
    let M := affineSignedMatroid ℝ id pythagoreanCounterexampleGround
      pythagoreanCounterexampleGround_finite
    M.toMatroid.rank = 3 ∧
      Disjoint pythagoreanCounterexampleA pythagoreanCounterexampleB ∧
      IsEmbracing M 0 pythagoreanCounterexampleA ∧
      IsEmbracing M 0 pythagoreanCounterexampleB ∧
      ¬ ∃ (q : ℕ) (P : Fin (q + 1) →
          Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2))),
          IsEmbracingSymmExchangeSeq M 0 pythagoreanCounterexampleA pythagoreanCounterexampleB
            pythagoreanCounterexampleB pythagoreanCounterexampleA P := by
  have hcfg := pythagoreanCounterexample_isCircleConfig
  have hint := pythagoreanCounterexample_mem_interior
  have hemb := hcfg.embracing_bases (interior_subset hint.1)
    (interior_subset hint.2) pythagoreanCounterexampleGround_finite
  have hno := hcfg.not_exists_isEmbracingSymmExchangeSeq_of_interior
    hint.1 hint.2 pythagoreanCounterexampleGround_finite
  exact ⟨hemb.1, hemb.2.1, hemb.2.2.1, hemb.2.2.2, hno⟩

/-- **Refutation of the affine-disjoint symmetric embracing strengthening**:
`¬ SymmetricEmbracingStrengtheningOnAffine.{0, 0, 0}`. -/
theorem not_symmetricEmbracingStrengtheningOnAffine :
    ¬ SymmetricEmbracingStrengtheningOnAffine.{0, 0, 0} := by
  intro h; have hres := pythagoreanCounterexample_no_seq
  obtain ⟨q, P, -, hP⟩ := h (EuclideanSpace ℝ (Fin 2)) ℝ (EuclideanSpace ℝ (Fin 2)) id
    pythagoreanCounterexampleGround pythagoreanCounterexampleGround_finite 0
    pythagoreanCounterexampleA pythagoreanCounterexampleB hres.2.2.1 hres.2.2.2.1 hres.2.1
  exact hres.2.2.2.2 ⟨q, P, hP⟩

/-- **Refutation of the symmetric embracing strengthening**:
`¬ SymmetricEmbracingStrengthening.{0}`. -/
theorem not_symmetricEmbracingStrengthening :
    ¬ SymmetricEmbracingStrengthening.{0} :=
  fun h ↦ not_symmetricEmbracingStrengtheningOnAffine h.symmetricEmbracingStrengtheningOnAffine

end PythagoreanRefutation

/-! ### 3. Compiling Errata Disproof Witnesses -/

section Erratum1Witness

/-- First vertex `u = (3/5, 4/5)` of the Erratum 1 witness (`v = -u`). -/
@[nolint defsWithUnderscore]
noncomputable def erratum1U : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
/-- Second vertex `x = (12/13, -5/13)` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1X : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![12 / 13, -5 / 13]
/-- Third vertex `y = (5/13, -12/13)` of the Erratum 1 witness (`z = -y`). -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 13, -12 / 13]
/-- Fourth vertex `v = (-3/5, -4/5) = -erratum1U` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1V : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 5, -4 / 5]
/-- Fifth vertex `w = (-1, 0)` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
/-- Sixth vertex `z = (-5/13, 12/13) = -erratum1Y` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5 / 13, 12 / 13]

/-- Left simplex `A = {erratum1U, erratum1V, erratum1W}` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1A : Set (EuclideanSpace ℝ (Fin 2)) := {erratum1U, erratum1V, erratum1W}
/-- Right simplex `B = {erratum1X, erratum1Y, erratum1Z}` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1B : Set (EuclideanSpace ℝ (Fin 2)) := {erratum1X, erratum1Y, erratum1Z}

/-- Ground set `insert 0 (erratum1A ∪ erratum1B)` of the Erratum 1 witness. -/
@[nolint defsWithUnderscore]
noncomputable def erratum1Ground : Set (EuclideanSpace ℝ (Fin 2)) :=
  insert 0 (erratum1A ∪ erratum1B)

/-- Finiteness of `erratum1Ground`. -/
lemma erratum1Ground_finite : erratum1Ground.Finite :=
  (((((Set.finite_singleton _).insert _).insert _).union
    (((Set.finite_singleton _).insert _).insert _)).insert 0)

private lemma convexHull_zero_of_weights {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (w : Fin 3 → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hw_comb : ∑ i, w i • ![p₁, p₂, p₃] i = 0) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ {p₁, p₂, p₃} :=
  mem_convexHull_of_exists_fintype w ![p₁, p₂, p₃] hw_nn hw_sum
    (fun i ↦ by fin_cases i <;> simp) hw_comb

/-- The six Erratum 1 points satisfy all geometric hypotheses literally stated in Example 3.2,
including `IsExample32CircleConfig` and `0 ∈ convexHull ℝ A ∧ 0 ∈ convexHull ℝ B`. -/
theorem erratum1_satisfies_literal_hypotheses :
    let M := affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite
    IsExample32CircleConfig erratum1U erratum1X erratum1Y erratum1V erratum1W erratum1Z ∧
      M.toMatroid.rank = 3 ∧
      Disjoint erratum1A erratum1B ∧
      IsEmbracing M 0 erratum1A ∧
      IsEmbracing M 0 erratum1B := by
  let θ : Fin 6 → ℝ := ![Real.arccos (3 / 5), -Real.arcsin (5 / 13), -Real.arcsin (12 / 13),
    Real.arccos (3 / 5) - Real.pi, -Real.pi, -Real.arcsin (12 / 13) - Real.pi]
  have h0_pos := Real.arccos_pos.mpr (by norm_num : (3 / 5 : ℝ) < 1)
  have h0_lt := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 3 / 5)
  have ha1_pos := Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 5 / 13)
  have ha2_lt := Real.arcsin_lt_pi_div_two.mpr (by norm_num : (12 / 13 : ℝ) < 1)
  have ha12 : Real.arcsin (5 / 13) < Real.arcsin (12 / 13) :=
    Real.arcsin_lt_arcsin (by norm_num) (by norm_num) (by norm_num)
  have hcfg : IsExample32CircleConfig
      erratum1U erratum1X erratum1Y erratum1V erratum1W erratum1Z := by
    refine ⟨θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (circlePoint_arccos_eq (3 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
    · change erratum1X = circlePoint (-Real.arcsin (5 / 13))
      rw [circlePoint_neg_arcsin_eq (12 / 13) (5 / 13)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ext i; match i with | 0 => rfl | 1 => norm_num [erratum1X]
    · change erratum1Y = circlePoint (-Real.arcsin (12 / 13))
      rw [circlePoint_neg_arcsin_eq (5 / 13) (12 / 13)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ext i; match i with | 0 => rfl | 1 => norm_num [erratum1Y]
    · change erratum1V = circlePoint (Real.arccos (3 / 5) - Real.pi)
      rw [circlePoint_sub_pi, circlePoint_arccos_eq (3 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ext i; match i with | 0 => norm_num [erratum1V] | 1 => norm_num [erratum1V]
    · ext i; match i with | 0 => simp [erratum1W, θ] | 1 => simp [erratum1W, θ]
    · change erratum1Z = circlePoint (-Real.arcsin (12 / 13) - Real.pi)
      rw [circlePoint_sub_pi, circlePoint_neg_arcsin_eq (5 / 13) (12 / 13)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      ext i; match i with | 0 => norm_num [erratum1Z] | 1 => norm_num [erratum1Z]
    · exact strictAnti_fin6 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
        (by dsimp [θ]; linarith) (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    · dsimp [θ]; linarith
    · dsimp [θ]; linarith
    · dsimp [θ]; linarith
  have hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ erratum1A :=
    convexHull_zero_of_weights ![1 / 2, 1 / 2, 0] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1U, erratum1V, erratum1W]; norm_num)
  have hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ erratum1B :=
    convexHull_zero_of_weights ![0, 1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1X, erratum1Y, erratum1Z]; norm_num)
  have hemb := hcfg.embracing_bases hA0 hB0 erratum1Ground_finite
  exact ⟨hcfg, hemb.1, hemb.2.1, hemb.2.2.1, hemb.2.2.2⟩

private lemma erratum1_ne_of_zero {p q : EuclideanSpace ℝ (Fin 2)} (h : p 0 ≠ q 0) : p ≠ q :=
  fun hpq ↦ h (congr_arg (· 0) hpq)

private lemma erratum1_mem_ground {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p = erratum1U ∨ p = erratum1X ∨ p = erratum1Y ∨ p = erratum1V ∨
      p = erratum1W ∨ p = erratum1Z) : p ∈ erratum1Ground ∧ p ≠ 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [erratum1Ground, erratum1A, erratum1B]
  · have h0 := congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [erratum1U, erratum1X, erratum1Y, erratum1V, erratum1W, erratum1Z] at h0

private lemma erratum1_triple_isEmbracing_of_comb {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ = erratum1U ∨ p₁ = erratum1X ∨ p₁ = erratum1Y ∨ p₁ = erratum1V ∨
      p₁ = erratum1W ∨ p₁ = erratum1Z)
    (hp₂ : p₂ = erratum1U ∨ p₂ = erratum1X ∨ p₂ = erratum1Y ∨ p₂ = erratum1V ∨
      p₂ = erratum1W ∨ p₂ = erratum1Z)
    (hp₃ : p₃ = erratum1U ∨ p₃ = erratum1X ∨ p₃ = erratum1Y ∨ p₃ = erratum1V ∨
      p₃ = erratum1W ∨ p₃ = erratum1Z)
    (hdet : det2 (p₂ - p₁) (p₃ - p₁) ≠ 0) (w : Fin 3 → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hw_comb : ∑ i, w i • ![p₁, p₂, p₃] i = 0) :
    IsEmbracing (affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite)
      0 {p₁, p₂, p₃} :=
  have g₁ := erratum1_mem_ground hp₁; have g₂ := erratum1_mem_ground hp₂
  have g₃ := erratum1_mem_ground hp₃
  (affineSignedMatroid_isEmbracing_iff erratum1Ground_finite).mpr
    ⟨(plane_triple_isBase_of_subset erratum1Ground_finite
        (by rintro a (rfl | rfl | rfl); exacts [g₁.1, g₂.1, g₃.1]) hdet).1,
      ⟨mem_insert 0 _, by rintro (h | h | h); exacts [g₁.2 h.symm, g₂.2 h.symm, g₃.2 h.symm]⟩,
      by simpa using convexHull_zero_of_weights w hw_nn hw_sum hw_comb⟩

/-- **Erratum 1 disproof of uniqueness**: on the Erratum 1 configuration, `(w ↔ x)` is a valid
`0`-embracing symmetric exchange step `(erratum1A, erratum1B) ↦ ({u, v, x}, {w, y, z})` distinct
from `(v ↔ y)`. -/
theorem erratum1_step_wx :
    let M := affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite
    IsEmbracingSymmExchangeStep M 0 erratum1A erratum1B
        {erratum1U, erratum1V, erratum1X} {erratum1W, erratum1Y, erratum1Z} ∧
      ({erratum1U, erratum1V, erratum1X} : Set _) ≠ {erratum1U, erratum1Y, erratum1W} := by
  have hembA₁ : IsEmbracing (affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite) 0
      {erratum1U, erratum1V, erratum1X} :=
    erratum1_triple_isEmbracing_of_comb (by simp) (by simp) (by simp)
      (by simp only [det2_def, erratum1U, erratum1V, erratum1X, PiLp.sub_apply]; norm_num)
      ![1 / 2, 1 / 2, 0] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1U, erratum1V, erratum1X]; norm_num)
  have hembB₁ : IsEmbracing (affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite) 0
      {erratum1W, erratum1Y, erratum1Z} :=
    erratum1_triple_isEmbracing_of_comb (by simp) (by simp) (by simp)
      (by simp only [det2_def, erratum1W, erratum1Y, erratum1Z, PiLp.sub_apply]; norm_num)
      ![0, 1 / 2, 1 / 2] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1W, erratum1Y, erratum1Z]; norm_num)
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [isEmbracingSymmExchangeStep_iff]; refine ⟨?_, hembA₁, hembB₁⟩
    rw [Matroid.isSymmExchangeStep_iff]
    refine ⟨erratum1W, ⟨by simp [erratum1A], ?_⟩, erratum1X, ⟨by simp [erratum1B], ?_⟩,
      (insert_sdiff_third (erratum1_ne_of_zero (by norm_num [erratum1U, erratum1W]))
        (erratum1_ne_of_zero (by norm_num [erratum1V, erratum1W]))).symm,
      (insert_sdiff_first (erratum1_ne_of_zero (by norm_num [erratum1X, erratum1Y]))
        (erratum1_ne_of_zero (by norm_num [erratum1X, erratum1Z]))).symm,
      hembA₁.isBase, hembB₁.isBase⟩
    · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
        norm_num [erratum1W, erratum1X, erratum1Y, erratum1Z]) h
    · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
        norm_num [erratum1X, erratum1U, erratum1V, erratum1W]) h
  · have hx_in : erratum1X ∈ ({erratum1U, erratum1Y, erratum1W} : Set _) := by rw [← heq]; simp
    rcases hx_in with h | h | h <;> exact erratum1_ne_of_zero (by
      norm_num [erratum1X, erratum1U, erratum1Y, erratum1W]) h

/-- **Erratum 1 disproof of non-reachability**: the explicit 3-step `0`-embracing symmetric
exchange sequence `(w ↔ x) → (u ↔ z) → (v ↔ y)` transforms `(erratum1A, erratum1B)` into
`(erratum1B, erratum1A)` in `3 ≤ rank = 3` steps. -/
theorem erratum1_three_step_seq :
    let M := affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite
    let P : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) × Set (EuclideanSpace ℝ (Fin 2)) := ![
      (erratum1A, erratum1B),
      ({erratum1U, erratum1V, erratum1X}, {erratum1W, erratum1Y, erratum1Z}),
      ({erratum1Z, erratum1V, erratum1X}, {erratum1W, erratum1Y, erratum1U}),
      (erratum1B, erratum1A)
    ]
    IsEmbracingSymmExchangeSeq M 0 erratum1A erratum1B erratum1B erratum1A P := by
  have hembA₂ : IsEmbracing (affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite) 0
      {erratum1Z, erratum1V, erratum1X} :=
    erratum1_triple_isEmbracing_of_comb (by simp) (by simp) (by simp)
      (by simp only [det2_def, erratum1Z, erratum1V, erratum1X, PiLp.sub_apply]; norm_num)
      ![117 / 306, 85 / 306, 104 / 306] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1Z, erratum1V, erratum1X]; norm_num)
  have hembB₂ : IsEmbracing (affineSignedMatroid ℝ id erratum1Ground erratum1Ground_finite) 0
      {erratum1W, erratum1Y, erratum1U} :=
    erratum1_triple_isEmbracing_of_comb (by simp) (by simp) (by simp)
      (by simp only [det2_def, erratum1W, erratum1Y, erratum1U, PiLp.sub_apply]; norm_num)
      ![14 / 42, 13 / 42, 15 / 42] (fun i ↦ by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num) (by ext j; match j with
        | 0 | 1 => simp [Fin.sum_univ_three, erratum1W, erratum1Y, erratum1U]; norm_num)
  have hstep1 := erratum1_step_wx.1; have hlits := erratum1_satisfies_literal_hypotheses
  rw [isEmbracingSymmExchangeSeq_iff, Matroid.isSymmExchangeSeq_iff]
  refine ⟨⟨rfl, rfl, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · fin_cases i
    · exact hstep1.isSymmExchangeStep
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [Matroid.isSymmExchangeStep_iff]
      refine ⟨erratum1U, ⟨by simp, ?_⟩, erratum1Z, ⟨by simp, ?_⟩,
        (insert_sdiff_first (erratum1_ne_of_zero (by norm_num [erratum1U, erratum1V]))
          (erratum1_ne_of_zero (by norm_num [erratum1U, erratum1X]))).symm,
        (insert_sdiff_third (erratum1_ne_of_zero (by norm_num [erratum1W, erratum1Z]))
          (erratum1_ne_of_zero (by norm_num [erratum1Y, erratum1Z]))).symm,
        hembA₂.isBase, hembB₂.isBase⟩
      · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
          norm_num [erratum1U, erratum1W, erratum1Y, erratum1Z]) h
      · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
          norm_num [erratum1Z, erratum1U, erratum1V, erratum1X]) h
    · dsimp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Matroid.isSymmExchangeStep_iff]
      refine ⟨erratum1V, ⟨by simp, ?_⟩, erratum1Y, ⟨by simp, ?_⟩, ?_, ?_,
        hlits.2.2.2.2.isBase, hlits.2.2.2.1.isBase⟩
      · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
          norm_num [erratum1V, erratum1W, erratum1Y, erratum1U]) h
      · rintro (h | h | h) <;> exact erratum1_ne_of_zero (by
          norm_num [erratum1Y, erratum1Z, erratum1V, erratum1X]) h
      · change erratum1B = insert erratum1Y ({erratum1Z, erratum1V, erratum1X} \ {erratum1V})
        rw [insert_sdiff_second (erratum1_ne_of_zero (by norm_num [erratum1Z, erratum1V]))
          (erratum1_ne_of_zero (by norm_num [erratum1V, erratum1X])),
          Set.insert_comm, Set.pair_comm, Set.insert_comm]; rfl
      · change erratum1A = insert erratum1V ({erratum1W, erratum1Y, erratum1U} \ {erratum1Y})
        rw [insert_sdiff_second (erratum1_ne_of_zero (by norm_num [erratum1W, erratum1Y]))
          (erratum1_ne_of_zero (by norm_num [erratum1Y, erratum1U])),
          Set.insert_comm, Set.pair_comm, Set.insert_comm]; rfl
  · fin_cases i
    · exact ⟨hlits.2.2.2.1, hlits.2.2.2.2⟩
    · exact ⟨hstep1.isEmbracing_left, hstep1.isEmbracing_right⟩
    · exact ⟨hembA₂, hembB₂⟩
    · exact ⟨hlits.2.2.2.2, hlits.2.2.2.1⟩

end Erratum1Witness

section Erratum2Witness

private lemma symmDiff_ncard_eq_two_mul_sdiff {α : Type*} {N : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : N.IsBase B₁) (hB₂ : N.IsBase B₂) :
    (symmDiff B₁ B₂).ncard = 2 * (B₁ \ B₂).ncard := by
  by_cases hfin₁ : (B₁ \ B₂).Finite
  · have hfin₂ : (B₂ \ B₁).Finite := (hB₁.finite_sdiff_iff hB₂).mp hfin₁
    have hdisj : Disjoint (B₁ \ B₂) (B₂ \ B₁) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1
    rw [Set.symmDiff_def, Set.ncard_union_eq hdisj hfin₁ hfin₂, hB₁.ncard_sdiff_eq hB₂]; ring
  · have hinf : ¬ (symmDiff B₁ B₂).Finite := fun hfin ↦
      hfin₁ (hfin.subset (Set.symmDiff_def B₁ B₂ ▸ Set.subset_union_left))
    rw [Set.Infinite.ncard hinf, Set.Infinite.ncard hfin₁, mul_zero]

/-- No two bases `B₁, B₂` of any matroid `N` can have `(symmDiff B₁ B₂).ncard = 1`. -/
theorem symmDiff_ncard_ne_one_of_isBase {α : Type*} {N : Matroid α} {B₁ B₂ : Set α}
    (hB₁ : N.IsBase B₁) (hB₂ : N.IsBase B₂) : (symmDiff B₁ B₂).ncard ≠ 1 := by
  rw [symmDiff_ncard_eq_two_mul_sdiff hB₁ hB₂]; omega

/-- **Erratum 2 witness**: in the rank-`1` oriented matroid `vectorSignedMatroid ℝ ![1, 1, 1] univ`
on `Fin 3`, `{0}` and `{1}` are distinct `2`-embracing bases, yet no finite sequence of bases
connecting `{0}` to `{1}` can satisfy `(symmDiff (T i.castSucc) (T i.succ)).ncard = 1`. -/
theorem erratum2_no_symmDiff_ncard_eq_one_seq :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let M := vectorSignedMatroid ℝ w Set.univ Set.finite_univ
    M.toMatroid.rank = 1 ∧ IsEmbracing M 2 {0} ∧ IsEmbracing M 2 {1} ∧
      ¬ ∃ (q : ℕ) (T : Fin (q + 1) → Set (Fin 3)),
          T 0 = {0} ∧ T (Fin.last q) = {1} ∧
          (∀ i : Fin (q + 1), M.toMatroid.IsBase (T i)) ∧
          ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 1 := by
  intro w M
  have hspan : Submodule.span ℝ (w '' Set.univ) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro r; rw [show r = r • w 0 by simp [w]]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, Set.mem_univ 0, rfl⟩)
  have hrank : M.toMatroid.rank = 1 := by
    rw [show M = vectorSignedMatroid ℝ w Set.univ Set.finite_univ from rfl,
      vectorSignedMatroid_toMatroid_eq, Matroid.vectorMatroid_rank_eq_finrank, hspan,
      finrank_top, Module.finrank_self]
  have hbase : ∀ k : Fin 3, M.toMatroid.IsBase ({k} : Set (Fin 3)) := fun k ↦ by
    have hli : LinearIndepOn ℝ w ({k} : Set (Fin 3)) := by
      rw [linearIndepOn_singleton_iff]; fin_cases k <;> simp [w]
    have hind : M.toMatroid.Indep ({k} : Set (Fin 3)) := by
      rw [show M = vectorSignedMatroid ℝ w Set.univ Set.finite_univ from rfl,
        vectorSignedMatroid_toMatroid_eq, Matroid.vectorMatroid_indep_iff_linearIndepOn]
      exact ⟨Set.subset_univ _, hli⟩
    exact hind.isBase_of_eRk_ge (Set.finite_singleton k) <| by
      rw [← M.toMatroid.cast_rank_eq, hrank, hind.eRk_eq_encard, Set.encard_singleton,
        Nat.cast_one]
  have hemb : ∀ k : Fin 3, k ≠ 2 → IsEmbracing M 2 ({k} : Set (Fin 3)) := fun k hk ↦ by
    rw [show M = vectorSignedMatroid ℝ w Set.univ Set.finite_univ from rfl,
      vectorSignedMatroid_isEmbracing_iff]
    refine ⟨(vectorSignedMatroid_toMatroid_eq ℝ w Set.univ Set.finite_univ) ▸ hbase k,
      ⟨Set.mem_univ 2, fun h ↦ hk (Set.mem_singleton_iff.mp h).symm⟩, ?_⟩
    have hw_eq : w 2 = w k := by fin_cases k <;> simp [w]
    rw [SetLike.mem_coe, hw_eq]; exact PointedCone.subset_hull ⟨k, rfl, rfl⟩
  refine ⟨hrank, hemb 0 (by decide), hemb 1 (by decide), ?_⟩
  rintro ⟨q, T, hT0, hTlast, hTbase, hTsymm⟩
  cases q with
  | zero =>
    have h01 : ({0} : Set (Fin 3)) = {1} := by rw [← hT0, ← hTlast]; rfl
    have hmem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h01 ▸ Set.mem_singleton 0
    simp at hmem
  | succ m => exact symmDiff_ncard_ne_one_of_isBase (hTbase 0) (hTbase 1) (hTsymm 0)

end Erratum2Witness

end Papers.arxiv_2511_14526
