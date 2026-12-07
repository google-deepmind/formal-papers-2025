module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kołaczek, Vladimir Müller, "Real
   linear operators and numerical ranges", arXiv:2508.04347 (v1),
   https://arxiv.org/abs/2508.04347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04347.HilbertConvexity

/-!
# Two-Dimensional Numerical Range Examples on `ℂ²` (Examples 6.13, 6.14, 7.1, and 7.2)

This module formalizes the two-dimensional Hilbert-space examples from Sections 6 and 7 of
Damian Kołaczek and Vladimir Müller, *Real linear operators and numerical ranges*
(`arXiv:2508.04347v1`):
* **Example 6.13** (`example613Operator`): `Φ(α e₁ + β e₂) = α e₁ + (conj β / 2) e₂` has
  `W(Φ) = ⋃_{0 ≤ t ≤ 1} {z ∈ ℂ : |z - t| ≤ (1 - t) / 2} = conv({z ∈ ℂ : |z| ≤ 1/2} ∪ {1})`,
  which is not an elliptical disc (`not_ellipticalDisc_hilbertNumericalRange_example613Operator`).
* **Example 6.14** (`example614Operator`): `Φ(x₁, x₂) = (λ₁ x₁ + η₁ conj x₁, λ₂ x₂ + η₂ conj x₂)`
  has `W(Φ) = conv((λ₁ + closedBall 0 ‖η₁‖) ∪ (λ₂ + closedBall 0 ‖η₂‖))`.
* **Section 7 (inner convex-hull sampling bound)**:
  `convexHull_iUnion_sphere_subset_hilbertNumericalRange` proves
  `conv(⋃_{x ∈ S} {z ∈ ℂ : |z - ⟨Tx, x⟩| = |⟨Ax, x⟩|}) ⊆ W(T + A)` for any set `S` of unit vectors.
* **Example 7.1** (`example71Operator`): `Φ₁(x₁, x₂) = (x₁ + conj x₁, -x₂ + conj x₁)` with
  `2, -1 ∈ W(Φ₁)`.
* **Example 7.2** (`example72Operator`): `Φ₂(x₁, x₂) = (x₂, -x₁ + x₂ + conj x₂)` satisfies
  `min(Re W(Φ₂)) = 0`, `{Im ⟨Φ₂ x, x⟩ : ‖x‖ = 1, Re ⟨Φ₂ x, x⟩ = 0} = [-1, 1]`, and
  `[-i, i] ⊆ ∂W(Φ₂)`.
-/

public section

namespace Papers.arxiv_2508_04347

section Examples2D

/-- The two-dimensional complex Hilbert space `ℂ²` realized as `EuclideanSpace ℂ (Fin 2)`. -/
abbrev Hilb2 := EuclideanSpace ℂ (Fin 2)

private lemma rank_hilb2 : (2 : Cardinal) ≤ Module.rank ℂ Hilb2 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- Construct the vector `(a, b) ∈ ℂ²` in `Hilb2`. -/
noncomputable def mkHilb2 (a b : ℂ) : Hilb2 :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp]
lemma mkHilb2_apply_zero (a b : ℂ) : mkHilb2 a b 0 = a := by
  simp [mkHilb2]

@[simp]
lemma mkHilb2_apply_one (a b : ℂ) : mkHilb2 a b 1 = b := by
  simp [mkHilb2]

private lemma hilb2_norm_sq (x : Hilb2) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma hilb2_inner (x y : Hilb2) :
    inner ℂ x y = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

/-- Multiplication by `c ∈ ℂ` as an `ℝ`-linear endomorphism of `ℂ`. -/
noncomputable def cMulReal (c : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := c * z
  map_add' z₁ z₂ := mul_add c z₁ z₂
  map_smul' r z := by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring

/-- Conjugate-multiplication `z ↦ c * conj z` as an `ℝ`-linear endomorphism of `ℂ`. -/
noncomputable def cConjMulReal (c : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := c * star z
  map_add' z₁ z₂ := by simp [mul_add]
  map_smul' r z := by
    simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
      RingHom.id_apply]
    ring

/-- Assemble a `2 × 2` block of `ℝ`-linear maps `ℂ →ₗ[ℝ] ℂ` into a continuous `ℝ`-linear operator
on `Hilb2`. -/
noncomputable def mkRealLin2 (g₀ h₀ g₁ h₁ : ℂ →ₗ[ℝ] ℂ) : Hilb2 →L[ℝ] Hilb2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkHilb2 (g₀ (x 0) + h₀ (x 1)) (g₁ (x 0) + h₁ (x 1))
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [mkHilb2, map_add, add_add_add_comm]
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp [mkHilb2, -Complex.real_smul, map_smul, smul_add] }

/-- **Example 6.13** operator `Φ : ℂ² → ℂ²` defined by
`Φ(α e₁ + β e₂) = α e₁ + (conj β / 2) e₂`. -/
noncomputable def example613Operator : Hilb2 →L[ℝ] Hilb2 :=
  mkRealLin2 (cMulReal 1) 0 0 (cConjMulReal (1 / 2))

/-- **Example 6.13 (disk union formula)**:
`W(Φ) = ⋃_{0 ≤ t ≤ 1} {z ∈ ℂ : |z - t| ≤ (1 - t) / 2}`. -/
theorem hilbertNumericalRange_example613Operator_eq_iUnion :
    hilbertNumericalRange example613Operator =
      ⋃ t ∈ Set.Icc (0 : ℝ) 1, Metric.closedBall ((t : ℝ) : ℂ) ((1 - t) / 2) := by
  ext z
  rw [mem_hilbertNumericalRange_iff, Set.mem_iUnion₂]
  constructor
  · rintro ⟨x, hx_norm, rfl⟩
    have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      rw [← hilb2_norm_sq, hx_norm, one_pow]
    let t : ℝ := ‖x 0‖ ^ 2
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [sq_nonneg ‖x 1‖]⟩
    refine ⟨t, ht, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hinner : inner ℂ x (example613Operator x) - ((t : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (star (x 1)) ^ 2 := by
      rw [hilb2_inner]
      have h0 : example613Operator x 0 = x 0 := by
        simp [example613Operator, mkRealLin2, cMulReal]
      have h1 : example613Operator x 1 = (1 / 2 : ℂ) * star (x 1) := by
        simp [example613Operator, mkRealLin2, cConjMulReal]
      have hx0_sq : star (x 0) * x 0 = ((t : ℝ) : ℂ) := by
        dsimp only [t]
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h0, h1, hx0_sq]
      ring
    rw [hinner, norm_mul, norm_pow, norm_star, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  · rintro ⟨t, ht, hz⟩
    let T613_lm : Hilb2 →ₗ[ℂ] Hilb2 :=
      { toFun := fun x ↦ mkHilb2 (x 0) 0
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mkHilb2]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mkHilb2] }
    let T613 : Hilb2 →L[ℂ] Hilb2 :=
      { toLinearMap := T613_lm
        cont := T613_lm.continuous_of_finiteDimensional }
    let A613_lm : Hilb2 →ₛₗ[starRingEnd ℂ] Hilb2 :=
      { toFun := fun x ↦ mkHilb2 0 ((1 / 2 : ℂ) * star (x 1))
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mkHilb2, mul_add]
        map_smul' := fun c x ↦ by
          ext i
          fin_cases i <;> simp [mkHilb2, star_mul', mul_left_comm] }
    let A613_real : Hilb2 →ₗ[ℝ] Hilb2 :=
      { toFun := A613_lm
        map_add' := A613_lm.map_add
        map_smul' := fun r x ↦ by
          simpa [Complex.real_smul] using map_smulₛₗ A613_lm ((r : ℝ) : ℂ) x }
    let A613 : Hilb2 →L⋆[ℂ] Hilb2 :=
      { toLinearMap := A613_lm
        cont := A613_real.continuous_of_finiteDimensional }
    have h613_eq : example613Operator =
        T613.restrictScalars ℝ + antilinearToReal A613 := by
      ext x i
      fin_cases i <;>
        simp [example613Operator, mkRealLin2, cMulReal, cConjMulReal, T613, T613_lm, A613,
          A613_lm, antilinearToReal_apply]
    let x : Hilb2 := mkHilb2 ((Real.sqrt t : ℝ) : ℂ) ((Real.sqrt (1 - t) : ℝ) : ℂ)
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [hilb2_norm_sq]
        simp only [x, mkHilb2_apply_zero, mkHilb2_apply_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht.1,
          Real.sq_sqrt (sub_nonneg.mpr ht.2)]
        ring
      nlinarith [norm_nonneg x]
    have hTx : inner ℂ x (T613 x) = ((t : ℝ) : ℂ) := by
      rw [hilb2_inner]
      simp only [x, T613, T613_lm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        mkHilb2_apply_zero, mkHilb2_apply_one, Complex.star_def, Complex.conj_ofReal,
        mul_zero, add_zero]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.1]
    have hAx : ‖inner ℂ x (A613 x)‖ = (1 - t) / 2 := by
      rw [hilb2_inner]
      simp only [x, A613, A613_lm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        mkHilb2_apply_zero, mkHilb2_apply_one, Complex.star_def, Complex.conj_ofReal,
        mul_zero, zero_add]
      have hmul : (((Real.sqrt (1 - t) : ℝ) : ℂ)) *
          ((1 / 2 : ℂ) * (((Real.sqrt (1 - t) : ℝ) : ℂ))) =
          (((1 - t) / 2 : ℝ) : ℂ) := by
        have h1 : (((Real.sqrt (1 - t) : ℝ) : ℂ)) * (((Real.sqrt (1 - t) : ℝ) : ℂ)) =
            ((1 - t : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr ht.2)]
        calc (((Real.sqrt (1 - t) : ℝ) : ℂ)) *
                ((1 / 2 : ℂ) * (((Real.sqrt (1 - t) : ℝ) : ℂ)))
            = (1 / 2 : ℂ) * ((((Real.sqrt (1 - t) : ℝ) : ℂ)) *
                (((Real.sqrt (1 - t) : ℝ) : ℂ))) := by ring
          _ = (1 / 2 : ℂ) * ((1 - t : ℝ) : ℂ) := by rw [h1]
          _ = (((1 - t) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hmul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    rw [h613_eq]
    have hball := closedBall_subset_hilbertNumericalRange_add rank_hilb2 T613 A613 hx_norm
    rw [hTx, hAx] at hball
    exact hball hz

/-- **Example 6.13 (convex hull formula)**:
`W(Φ) = conv({z ∈ ℂ : |z| ≤ 1/2} ∪ {1})`. -/
theorem hilbertNumericalRange_example613Operator_eq_convexHull :
    hilbertNumericalRange example613Operator =
      convexHull ℝ (Metric.closedBall (0 : ℂ) (1 / 2) ∪ {(1 : ℂ)}) := by
  refine le_antisymm ?_ ?_
  · rw [hilbertNumericalRange_example613Operator_eq_iUnion]
    rintro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨t, ht, hz_ball⟩ := hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz_ball
    by_cases ht1 : t = 1
    · subst ht1
      simp only [sub_self, zero_div, norm_le_zero_iff, sub_eq_zero] at hz_ball
      rw [hz_ball]
      exact subset_convexHull ℝ _ (Or.inr (Set.mem_singleton _))
    · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      let w : ℂ := ((1 - t)⁻¹ : ℝ) • (z - ((t : ℝ) : ℂ))
      have hw_mem : w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le),
          inv_mul_le_iff₀ h1t_pos]
        linarith
      have hz_comb : (1 - t) • w + t • (1 : ℂ) = z := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, Complex.real_smul, mul_one]
        exact sub_add_cancel z ((t : ℝ) : ℂ)
      rw [← hz_comb]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (Or.inl hw_mem))
        (subset_convexHull ℝ _ (Or.inr (Set.mem_singleton _)))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  · refine convexHull_min ?_ (convex_hilbertNumericalRange rank_hilb2 example613Operator)
    rintro z (hz_ball | hz_one)
    · rw [hilbertNumericalRange_example613Operator_eq_iUnion, Set.mem_iUnion₂]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using hz_ball
    · rw [Set.mem_singleton_iff] at hz_one
      rw [hz_one, hilbertNumericalRange_example613Operator_eq_iUnion, Set.mem_iUnion₂]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp

private lemma mem_hilbertNumericalRange_example613Operator_iff (z : ℂ) :
    z ∈ hilbertNumericalRange example613Operator ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖z - ((t : ℝ) : ℂ)‖ ≤ (1 - t) / 2 := by
  rw [hilbertNumericalRange_example613Operator_eq_iUnion, Set.mem_iUnion₂]
  simp only [Metric.mem_closedBall, dist_eq_norm, exists_prop]

/-- **Example 6.13 (non-symmetry)** (`main.tex:1422`): `W(Φ)` has no center of central symmetry. -/
theorem not_centrally_symmetric_hilbertNumericalRange_example613Operator :
    ¬ ∃ c : ℂ, ∀ z ∈ hilbertNumericalRange example613Operator,
      2 * c - z ∈ hilbertNumericalRange example613Operator := by
  rintro ⟨c, hc⟩
  have hre_bounds : ∀ z ∈ hilbertNumericalRange example613Operator,
      -(1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 1 := by
    intro z hz
    obtain ⟨t, ht, hdist⟩ := (mem_hilbertNumericalRange_example613Operator_iff z).mp hz
    have hre : |z.re - t| ≤ (1 - t) / 2 := by
      calc |z.re - t| = |(z - ((t : ℝ) : ℂ)).re| := by simp
        _ ≤ ‖z - ((t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ (1 - t) / 2 := hdist
    obtain ⟨hlo, hhi⟩ := abs_le.mp hre
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmin_eq : ∀ z ∈ hilbertNumericalRange example613Operator,
      z.re = -(1 / 2 : ℝ) → z = (-(1 / 2 : ℝ) : ℂ) := by
    intro z hz hre_eq
    obtain ⟨t, ht, hdist⟩ := (mem_hilbertNumericalRange_example613Operator_iff z).mp hz
    have hre : -(1 - t) / 2 ≤ z.re - t := by
      have h1 : |z.re - t| ≤ (1 - t) / 2 := by
        calc |z.re - t| = |(z - ((t : ℝ) : ℂ)).re| := by simp
          _ ≤ ‖z - ((t : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ (1 - t) / 2 := hdist
      linarith [(abs_le.mp h1).1]
    have ht0 : t = 0 := by linarith [ht.1]
    subst ht0
    rw [sub_zero, Complex.ofReal_zero, sub_zero] at hdist
    have hnorm_sq : z.re ^ 2 + z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsq_le : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq_le
      exact hsq_le
    have him0 : z.im = 0 := by
      rw [hre_eq] at hnorm_sq
      nlinarith
    apply Complex.ext
    · simpa using hre_eq
    · simpa using him0
  have h1_mem : (1 : ℂ) ∈ hilbertNumericalRange example613Operator := by
    rw [mem_hilbertNumericalRange_example613Operator_iff]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hneg_half_mem : (-(1 / 2 : ℝ) : ℂ) ∈ hilbertNumericalRange example613Operator := by
    rw [mem_hilbertNumericalRange_example613Operator_iff]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hI_half_mem : ((1 / 2 : ℝ) : ℂ) * Complex.I ∈
      hilbertNumericalRange example613Operator := by
    rw [mem_hilbertNumericalRange_example613Operator_iff]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp
  have h_low := (hre_bounds _ (hc 1 h1_mem)).1
  have h_high := (hre_bounds _ (hc (-(1 / 2 : ℝ) : ℂ) hneg_half_mem)).2
  have hcre : c.re = 1 / 4 := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re, Complex.ofReal_re, Complex.neg_re] at h_low h_high
    linarith
  have h2c_sub_1_re : (2 * c - 1).re = -(1 / 2 : ℝ) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.one_re, hcre]
    norm_num
  have hc_eq : c = (1 / 4 : ℂ) := by
    have h2c1 := hmin_eq (2 * c - 1) (hc 1 h1_mem) h2c_sub_1_re
    have hc2 : 2 * c = (1 / 2 : ℂ) := by
      calc 2 * c = (2 * c - 1) + 1 := by ring
        _ = (-(1 / 2 : ℝ) : ℂ) + 1 := by rw [h2c1]
        _ = (1 / 2 : ℂ) := by push_cast; norm_num
    linear_combination hc2 / 2
  have hz0_mem := hc (((1 / 2 : ℝ) : ℂ) * Complex.I) hI_half_mem
  rw [hc_eq, mem_hilbertNumericalRange_example613Operator_iff] at hz0_mem
  obtain ⟨t, ht, hdist⟩ := hz0_mem
  have him : |((2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((t : ℝ) : ℂ)).im| ≤
      (1 - t) / 2 := by
    calc |((2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((t : ℝ) : ℂ)).im|
        ≤ ‖(2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((t : ℝ) : ℂ)‖ :=
          Complex.abs_im_le_norm _
      _ ≤ (1 - t) / 2 := hdist
  have him_val : ((2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((t : ℝ) : ℂ)).im =
      -(1 / 2 : ℝ) := by
    simp
  rw [him_val, abs_neg, abs_of_nonneg (by norm_num)] at him
  have ht0 : t = 0 := by linarith [ht.1]
  subst ht0
  have hsq : ‖(2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    have h1 : ‖(2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      simpa using hdist
    nlinarith [norm_nonneg
      ((2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((0 : ℝ) : ℂ))]
  have hnorm_sq_eq :
      ‖(2 * (1 / 4 : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)‖ ^ 2 =
        1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  linarith

/-- **Example 6.13 (not an elliptical disc)** (`main.tex:1422`): `W(Φ)` is neither a foci-sum
elliptical disc `{z ∈ ℂ | ‖z - f₁‖ + ‖z - f₂‖ ≤ r}` nor an affine image
`{c + L u | ‖u‖ ≤ 1}` (covering possibly degenerate elliptical discs, line segments, and points). -/
theorem not_ellipticalDisc_hilbertNumericalRange_example613Operator :
    (¬ ∃ f₁ f₂ : ℂ, ∃ r : ℝ,
        hilbertNumericalRange example613Operator =
          {z : ℂ | ‖z - f₁‖ + ‖z - f₂‖ ≤ r}) ∧
      (¬ ∃ (c : ℂ) (L : ℂ →ₗ[ℝ] ℂ),
        hilbertNumericalRange example613Operator =
          (fun u ↦ c + L u) '' Metric.closedBall (0 : ℂ) 1) := by
  constructor
  · rintro ⟨f₁, f₂, r, heq⟩
    apply not_centrally_symmetric_hilbertNumericalRange_example613Operator
    refine ⟨(f₁ + f₂) / 2, fun z hz ↦ ?_⟩
    rw [heq] at hz ⊢
    change ‖2 * ((f₁ + f₂) / 2) - z - f₁‖ + ‖2 * ((f₁ + f₂) / 2) - z - f₂‖ ≤ r
    have h1 : 2 * ((f₁ + f₂) / 2) - z - f₁ = -(z - f₂) := by ring
    have h2 : 2 * ((f₁ + f₂) / 2) - z - f₂ = -(z - f₁) := by ring
    rw [h1, h2, norm_neg, norm_neg, add_comm]
    exact hz
  · rintro ⟨c, L, heq⟩
    apply not_centrally_symmetric_hilbertNumericalRange_example613Operator
    refine ⟨c, fun z hz ↦ ?_⟩
    rw [heq] at hz ⊢
    rcases hz with ⟨u, hu, rfl⟩
    refine ⟨-u, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hu
    · dsimp only
      rw [map_neg]
      ring

/-- **Example 6.14** operator `Φ : ℂ² → ℂ²` defined by
`Φ(x₁, x₂) = (λ₁ x₁ + η₁ conj x₁, λ₂ x₂ + η₂ conj x₂)`. -/
noncomputable def example614Operator (lam₁ lam₂ eta₁ eta₂ : ℂ) : Hilb2 →L[ℝ] Hilb2 :=
  mkRealLin2 (cMulReal lam₁ + cConjMulReal eta₁) 0 0 (cMulReal lam₂ + cConjMulReal eta₂)

/-- **Example 6.14**: `W(Φ) = conv((λ₁ + closedBall 0 ‖η₁‖) ∪ (λ₂ + closedBall 0 ‖η₂‖))`. -/
theorem hilbertNumericalRange_example614Operator (lam₁ lam₂ eta₁ eta₂ : ℂ) :
    hilbertNumericalRange (example614Operator lam₁ lam₂ eta₁ eta₂) =
      convexHull ℝ
        (Metric.closedBall lam₁ ‖eta₁‖ ∪ Metric.closedBall lam₂ ‖eta₂‖) := by
  let Φ := example614Operator lam₁ lam₂ eta₁ eta₂
  refine le_antisymm ?_ ?_
  · rintro z hz
    rw [mem_hilbertNumericalRange_iff] at hz
    obtain ⟨x, hx_norm, rfl⟩ := hz
    have hsq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      rw [← hilb2_norm_sq, hx_norm, one_pow]
    let t : ℝ := ‖x 0‖ ^ 2
    have ht0 : 0 ≤ t := sq_nonneg _
    have ht1 : t ≤ 1 := by nlinarith [sq_nonneg ‖x 1‖]
    have h1t : ‖x 1‖ ^ 2 = 1 - t := by linarith
    have hinner : inner ℂ x (Φ x) =
        lam₁ * ((t : ℝ) : ℂ) + eta₁ * (star (x 0)) ^ 2 +
          lam₂ * (((1 - t : ℝ) : ℂ)) + eta₂ * (star (x 1)) ^ 2 := by
      rw [hilb2_inner]
      have h0 : Φ x 0 = lam₁ * x 0 + eta₁ * star (x 0) := by
        simp [Φ, example614Operator, mkRealLin2, cMulReal, cConjMulReal]
      have h1 : Φ x 1 = lam₂ * x 1 + eta₂ * star (x 1) := by
        simp [Φ, example614Operator, mkRealLin2, cMulReal, cConjMulReal]
      have hx0_sq : star (x 0) * x 0 = ((t : ℝ) : ℂ) := by
        dsimp only [t]
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hx1_sq : star (x 1) * x 1 = (((1 - t : ℝ) : ℂ)) := by
        rw [← h1t, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h0, h1]
      calc star (x 0) * (lam₁ * x 0 + eta₁ * star (x 0)) +
              star (x 1) * (lam₂ * x 1 + eta₂ * star (x 1))
          = lam₁ * (star (x 0) * x 0) + eta₁ * (star (x 0)) ^ 2 +
              lam₂ * (star (x 1) * x 1) + eta₂ * (star (x 1)) ^ 2 := by ring
        _ = lam₁ * ((t : ℝ) : ℂ) + eta₁ * (star (x 0)) ^ 2 +
              lam₂ * (((1 - t : ℝ) : ℂ)) + eta₂ * (star (x 1)) ^ 2 := by
            rw [hx0_sq, hx1_sq]
    by_cases ht_one : t = 1
    · have hx1_zero : x 1 = 0 := by
        have h : ‖x 1‖ ^ 2 = 0 := by linarith
        rw [sq_eq_zero_iff, norm_eq_zero] at h
        exact h
      have hz_eq : inner ℂ x (Φ x) = lam₁ + eta₁ * (star (x 0)) ^ 2 := by
        rw [hinner, ht_one, hx1_zero]
        simp
      have hmem1 : inner ℂ x (Φ x) ∈ Metric.closedBall lam₁ ‖eta₁‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hz_eq, add_sub_cancel_left,
          norm_mul, norm_pow, norm_star]
        have hx0_norm : ‖x 0‖ ^ 2 = 1 := by linarith
        rw [hx0_norm, mul_one]
      exact subset_convexHull ℝ _ (Or.inl hmem1)
    by_cases ht_zero : t = 0
    · have hx0_zero : x 0 = 0 := by
        have h : ‖x 0‖ ^ 2 = 0 := by linarith
        rw [sq_eq_zero_iff, norm_eq_zero] at h
        exact h
      have hz_eq : inner ℂ x (Φ x) = lam₂ + eta₂ * (star (x 1)) ^ 2 := by
        rw [hinner, ht_zero, hx0_zero]
        simp
      have hmem2 : inner ℂ x (Φ x) ∈ Metric.closedBall lam₂ ‖eta₂‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, hz_eq, add_sub_cancel_left,
          norm_mul, norm_pow, norm_star]
        have hx1_norm : ‖x 1‖ ^ 2 = 1 := by linarith
        rw [hx1_norm, mul_one]
      exact subset_convexHull ℝ _ (Or.inr hmem2)
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
    let w₁ : ℂ := lam₁ + eta₁ * ((star (x 0)) ^ 2 / ((t : ℝ) : ℂ))
    let w₂ : ℂ := lam₂ + eta₂ * ((star (x 1)) ^ 2 / (((1 - t : ℝ) : ℂ)))
    have hw₁_mem : w₁ ∈ Metric.closedBall lam₁ ‖eta₁‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [w₁]
      rw [add_sub_cancel_left, norm_mul, norm_div, norm_pow, norm_star,
        Complex.norm_real, Real.norm_of_nonneg ht0, div_self ht_pos.ne', mul_one]
    have hw₂_mem : w₂ ∈ Metric.closedBall lam₂ ‖eta₂‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp only [w₂]
      rw [add_sub_cancel_left, norm_mul, norm_div, norm_pow, norm_star,
        Complex.norm_real, Real.norm_of_nonneg h1t_pos.le, h1t, div_self h1t_pos.ne', mul_one]
    have hz_comb : t • w₁ + (1 - t) • w₂ = inner ℂ x (Φ x) := by
      dsimp only [w₁, w₂]
      rw [Complex.real_smul, Complex.real_smul, hinner]
      have ht_nz : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have h1t_nz : (((1 - t : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr h1t_pos.ne'
      field_simp [ht_nz, h1t_nz]
      push_cast
      ring
    rw [← hz_comb]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Or.inl hw₁_mem))
      (subset_convexHull ℝ _ (Or.inr hw₂_mem))
      ht0 h1t_pos.le (add_sub_cancel t 1)
  · refine convexHull_min ?_ (convex_hilbertNumericalRange rank_hilb2 Φ)
    let T614_lm : Hilb2 →ₗ[ℂ] Hilb2 :=
      { toFun := fun x ↦ mkHilb2 (lam₁ * x 0) (lam₂ * x 1)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mkHilb2, mul_add]
        map_smul' := fun c x ↦ by
          ext i
          fin_cases i <;> simp [mkHilb2, mul_left_comm] }
    let T614 : Hilb2 →L[ℂ] Hilb2 :=
      { toLinearMap := T614_lm
        cont := T614_lm.continuous_of_finiteDimensional }
    let A614_lm : Hilb2 →ₛₗ[starRingEnd ℂ] Hilb2 :=
      { toFun := fun x ↦ mkHilb2 (eta₁ * star (x 0)) (eta₂ * star (x 1))
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mkHilb2, mul_add]
        map_smul' := fun c x ↦ by
          ext i
          fin_cases i <;> simp [mkHilb2, star_mul', mul_left_comm] }
    let A614_real : Hilb2 →ₗ[ℝ] Hilb2 :=
      { toFun := A614_lm
        map_add' := A614_lm.map_add
        map_smul' := fun r x ↦ by
          simpa [Complex.real_smul] using map_smulₛₗ A614_lm ((r : ℝ) : ℂ) x }
    let A614 : Hilb2 →L⋆[ℂ] Hilb2 :=
      { toLinearMap := A614_lm
        cont := A614_real.continuous_of_finiteDimensional }
    have h614_eq : Φ = T614.restrictScalars ℝ + antilinearToReal A614 := by
      ext x i
      fin_cases i <;>
        simp [Φ, example614Operator, mkRealLin2, cMulReal, cConjMulReal, T614, T614_lm, A614,
          A614_lm, antilinearToReal_apply]
    change Metric.closedBall lam₁ ‖eta₁‖ ∪ Metric.closedBall lam₂ ‖eta₂‖ ⊆
      hilbertNumericalRange Φ
    rw [h614_eq]
    rintro z (hz1 | hz2)
    · let e₀ : Hilb2 := mkHilb2 1 0
      have he₀_norm : ‖e₀‖ = 1 := by
        have hsq : ‖e₀‖ ^ 2 = 1 := by simp [e₀, hilb2_norm_sq]
        nlinarith [norm_nonneg e₀]
      have hTe₀ : inner ℂ e₀ (T614 e₀) = lam₁ := by
        rw [hilb2_inner]
        simp [e₀, T614, T614_lm]
      have hAe₀ : ‖inner ℂ e₀ (A614 e₀)‖ = ‖eta₁‖ := by
        rw [hilb2_inner]
        simp [e₀, A614, A614_lm]
      have hball := closedBall_subset_hilbertNumericalRange_add rank_hilb2 T614 A614 he₀_norm
      rw [hTe₀, hAe₀] at hball
      exact hball hz1
    · let e₁ : Hilb2 := mkHilb2 0 1
      have he₁_norm : ‖e₁‖ = 1 := by
        have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, hilb2_norm_sq]
        nlinarith [norm_nonneg e₁]
      have hTe₁ : inner ℂ e₁ (T614 e₁) = lam₂ := by
        rw [hilb2_inner]
        simp [e₁, T614, T614_lm]
      have hAe₁ : ‖inner ℂ e₁ (A614 e₁)‖ = ‖eta₂‖ := by
        rw [hilb2_inner]
        simp [e₁, A614, A614_lm]
      have hball := closedBall_subset_hilbertNumericalRange_add rank_hilb2 T614 A614 he₁_norm
      rw [hTe₁, hAe₁] at hball
      exact hball hz2

/-- **Section 7 (inner convex-hull sampling bound)**: for any finite or arbitrary subset `S` of
unit vectors in a complex Hilbert space `H` with `dim_ℂ H ≥ 2` and `Φ = T + A`,
`conv(⋃_{x ∈ S} {z ∈ ℂ : |z - ⟨Tx, x⟩| = |⟨Ax, x⟩|}) ⊆ W(T + A)`. -/
theorem convexHull_iUnion_sphere_subset_hilbertNumericalRange
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hdim : 2 ≤ Module.rank ℂ H)
    (T : H →L[ℂ] H) (A : H →L⋆[ℂ] H) (S : Set H) (hS : ∀ x ∈ S, ‖x‖ = 1) :
    convexHull ℝ
        (⋃ x ∈ S, Metric.sphere (inner ℂ x (T x)) ‖inner ℂ x (A x)‖) ⊆
      hilbertNumericalRange (T.restrictScalars ℝ + antilinearToReal A) := by
  refine convexHull_min ?_
    (convex_hilbertNumericalRange hdim (T.restrictScalars ℝ + antilinearToReal A))
  rintro z hz
  rw [Set.mem_iUnion₂] at hz
  obtain ⟨x, hxS, hz_sph⟩ := hz
  exact closedBall_subset_hilbertNumericalRange_add hdim T A (hS x hxS)
    (Metric.sphere_subset_closedBall hz_sph)

/-- **Example 7.1** operator `Φ₁ : ℂ² → ℂ²` defined by
`Φ₁(x₁, x₂) = (x₁ + conj x₁, -x₂ + conj x₁)`. -/
noncomputable def example71Operator : Hilb2 →L[ℝ] Hilb2 :=
  mkRealLin2 (cMulReal 1 + cConjMulReal 1) 0 (cConjMulReal 1) (cMulReal (-1))

lemma inner_example71Operator (x : Hilb2) :
    inner ℂ x (example71Operator x) =
      star (x 0) * x 0 + (star (x 0)) ^ 2 - star (x 1) * x 1 + star (x 1) * star (x 0) := by
  rw [hilb2_inner]
  have h0 : example71Operator x 0 = x 0 + star (x 0) := by
    simp [example71Operator, mkRealLin2, cMulReal, cConjMulReal]
  have h1 : example71Operator x 1 = -x 1 + star (x 0) := by
    simp [example71Operator, mkRealLin2, cMulReal, cConjMulReal]
    ring
  rw [h0, h1]
  ring

theorem two_mem_hilbertNumericalRange_example71Operator :
    (2 : ℂ) ∈ hilbertNumericalRange example71Operator := by
  refine ⟨mkHilb2 1 0, ?_, ?_⟩
  · have hsq : ‖mkHilb2 1 0‖ ^ 2 = 1 := by simp [hilb2_norm_sq]
    nlinarith [norm_nonneg (mkHilb2 1 0)]
  · rw [inner_example71Operator]
    simp
    norm_num

theorem neg_one_mem_hilbertNumericalRange_example71Operator :
    (-1 : ℂ) ∈ hilbertNumericalRange example71Operator := by
  refine ⟨mkHilb2 0 1, ?_, ?_⟩
  · have hsq : ‖mkHilb2 0 1‖ ^ 2 = 1 := by simp [hilb2_norm_sq]
    nlinarith [norm_nonneg (mkHilb2 0 1)]
  · rw [inner_example71Operator]
    simp

/-- **Example 7.2** operator `Φ₂ : ℂ² → ℂ²` defined by
`Φ₂(x₁, x₂) = (x₂, -x₁ + x₂ + conj x₂)`. -/
noncomputable def example72Operator : Hilb2 →L[ℝ] Hilb2 :=
  mkRealLin2 0 (cMulReal 1) (cMulReal (-1)) (cMulReal 1 + cConjMulReal 1)

lemma inner_example72Operator_re (x : Hilb2) :
    (inner ℂ x (example72Operator x)).re = 2 * (x 1).re ^ 2 := by
  rw [hilb2_inner]
  have h0 : example72Operator x 0 = x 1 := by
    simp [example72Operator, mkRealLin2, cMulReal]
  have h1 : example72Operator x 1 = -x 0 + x 1 + star (x 1) := by
    simp [example72Operator, mkRealLin2, cMulReal, cConjMulReal]
    ring
  rw [h0, h1]
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

/-- **Example 7.2 (half-plane bound)**: `Re(z) ≥ 0` for all `z ∈ W(Φ₂)`. -/
theorem hilbertNumericalRange_example72Operator_re_nonneg :
    ∀ z ∈ hilbertNumericalRange example72Operator, 0 ≤ z.re := by
  rintro z ⟨x, _, rfl⟩
  rw [inner_example72Operator_re]
  positivity

private lemma exists_unit_inner_example72Operator_eq_mul_I {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ x : Hilb2, ‖x‖ = 1 ∧ inner ℂ x (example72Operator x) = ((y : ℝ) : ℂ) * Complex.I := by
  have hcont : Continuous fun θ : ℝ ↦ Real.sin (2 * θ) := by fun_prop
  have h_iv := intermediate_value_Icc
    (a := -Real.pi / 4) (b := Real.pi / 4) (by linarith [Real.pi_pos]) hcont.continuousOn
  have hleft : Real.sin (2 * (-Real.pi / 4)) = -1 := by
    have h1 : 2 * (-Real.pi / 4) = -(Real.pi / 2) := by ring
    rw [h1, Real.sin_neg, Real.sin_pi_div_two]
  have hright : Real.sin (2 * (Real.pi / 4)) = 1 := by
    have h1 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h1, Real.sin_pi_div_two]
  rw [hleft, hright] at h_iv
  obtain ⟨θ, _, hθ⟩ := h_iv hy
  let x : Hilb2 := mkHilb2 ((Real.cos θ : ℝ) : ℂ) (((Real.sin θ : ℝ) : ℂ) * Complex.I)
  refine ⟨x, ?_, ?_⟩
  · have hsq : ‖x‖ ^ 2 = 1 := by
      rw [hilb2_norm_sq]
      simp only [x, mkHilb2_apply_zero, mkHilb2_apply_one, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg x]
  · apply Complex.ext
    · rw [inner_example72Operator_re]
      simp [x]
    · rw [hilb2_inner]
      have h0 : example72Operator x 0 = x 1 := by
        simp [example72Operator, mkRealLin2, cMulReal]
      have h1 : example72Operator x 1 = -x 0 + x 1 + star (x 1) := by
        simp [example72Operator, mkRealLin2, cMulReal, cConjMulReal]
        ring
      rw [h0, h1]
      simp only [x, mkHilb2_apply_zero, mkHilb2_apply_one, Complex.star_def, map_mul,
        Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        mul_one, mul_zero, add_zero, zero_add, zero_mul, neg_zero]
      have hsin2 : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
      linarith

/-- **Example 7.2 (imaginary boundary segment containment)**:
`{i t : t ∈ [-1, 1]} ⊆ W(Φ₂)`. -/
theorem imag_segment_subset_hilbertNumericalRange_example72Operator :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ((y : ℝ) : ℂ) * Complex.I ∈ hilbertNumericalRange example72Operator := by
  intro y hy
  obtain ⟨x, hx_norm, hx_inner⟩ := exists_unit_inner_example72Operator_eq_mul_I hy
  exact ⟨x, hx_norm, hx_inner⟩

/-- **Example 7.2 (minimum real part)** (`main.tex:1570`): `min (Re W(Φ₂)) = 0`. -/
theorem isLeast_re_hilbertNumericalRange_example72Operator :
    IsLeast (Complex.re '' hilbertNumericalRange example72Operator) 0 := by
  have h0 : (0 : ℂ) ∈ hilbertNumericalRange example72Operator := by
    simpa using imag_segment_subset_hilbertNumericalRange_example72Operator 0 (by norm_num)
  refine ⟨⟨0, h0, by simp⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hilbertNumericalRange_example72Operator_re_nonneg z hz

/-- **Example 7.2 (imaginary slice equality)** (`main.tex:1572-1575`):
`{Im ⟨Φ₂ x, x⟩ : ‖x‖ = 1, Re ⟨Φ₂ x, x⟩ = 0} = [-1, 1]`. -/
theorem im_inner_example72Operator_eq_Icc :
    {y : ℝ | ∃ x : Hilb2, ‖x‖ = 1 ∧ (inner ℂ x (example72Operator x)).re = 0 ∧
      (inner ℂ x (example72Operator x)).im = y} = Set.Icc (-1 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨x, hx_norm, hre, rfl⟩
    have hre_sq : 2 * (x 1).re ^ 2 = 0 := by
      rw [← inner_example72Operator_re, hre]
    have hx1_re : (x 1).re = 0 := by nlinarith
    have hnorm_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      rw [← hilb2_norm_sq, hx_norm, one_pow]
    have him_eq : (inner ℂ x (example72Operator x)).im = 2 * (x 0).re * (x 1).im := by
      rw [hilb2_inner]
      have h0 : example72Operator x 0 = x 1 := by
        simp [example72Operator, mkRealLin2, cMulReal]
      have h1 : example72Operator x 1 = -x 0 + x 1 + star (x 1) := by
        simp [example72Operator, mkRealLin2, cMulReal, cConjMulReal]
        ring
      rw [h0, h1]
      simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, hx1_re]
      ring
    have hx0_sq : (x 0).re ^ 2 ≤ ‖x 0‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      linarith [sq_nonneg (x 0).im]
    have hx1_sq : (x 1).im ^ 2 = ‖x 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hx1_re]
      simp [sq]
    rw [him_eq]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg ((x 0).re + (x 1).im)]
    · nlinarith [sq_nonneg ((x 0).re - (x 1).im)]
  · intro hy
    obtain ⟨x, hx_norm, hx_inner⟩ := exists_unit_inner_example72Operator_eq_mul_I hy
    refine ⟨x, hx_norm, ?_, ?_⟩ <;> simp [hx_inner]

/-- **Example 7.2 (boundary line segment)**:
`{i t : t ∈ [-1, 1]} ⊆ ∂W(Φ₂)`. -/
theorem imag_segment_subset_frontier_hilbertNumericalRange_example72Operator :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ((y : ℝ) : ℂ) * Complex.I ∈ frontier (hilbertNumericalRange example72Operator) := by
  intro y hy
  refine ⟨subset_closure (imag_segment_subset_hilbertNumericalRange_example72Operator y hy),
    fun hint ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hint
  let w : ℂ := ((-δ / 2 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I
  have hw_dist : dist w (((y : ℝ) : ℂ) * Complex.I) < δ := by
    rw [dist_eq_norm]
    have hsub : w - ((y : ℝ) : ℂ) * Complex.I = ((-δ / 2 : ℝ) : ℂ) := by
      dsimp only [w]
      ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hw_mem : w ∈ hilbertNumericalRange example72Operator := hδ_sub hw_dist
  have hw_re := hilbertNumericalRange_example72Operator_re_nonneg w hw_mem
  have hw_re_neg : w.re < 0 := by
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    linarith
  linarith

end Examples2D
end Papers.arxiv_2508_04347
