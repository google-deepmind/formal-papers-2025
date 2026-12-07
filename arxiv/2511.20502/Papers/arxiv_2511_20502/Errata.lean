module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Jové, Mateo Mencía, "On the
   convergence of boundary points for hyperbolic inner functions", arXiv:2511.20502,
   https://arxiv.org/abs/2511.20502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20502.BoundaryConvergence

import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Concrete Hyperbolic Inner Function Witnesses and Source Discrepancy Counterexamples

Provides explicit hyperbolic Blaschke automorphisms `blaschkeExample` (`z ↦ (1 + 3 z) / (3 + z)`,
Denjoy–Wolff point `1`, multiplier `1 / 2`) and `blaschkeFifth` (`z ↦ (2 + 3 z) / (3 + 2 z)`,
Denjoy–Wolff point `1`, multiplier `1 / 5`) establishing joint non-vacuity of the main theorems
in `Papers/arxiv_2511_20502/` (`theoremA_nonvacuous`, `theoremA_blaschkeExample`) and formalizing
Lean counterexamples (`erratum1_cotasPlus_delta_range`, `erratum2_lemmahyp2_little_o_direction`,
`erratum3_section44_constant_reuse`, `erratum4_wolff_horocycle_exponent`,
`erratum5_stolzAngle_cos_two_alpha_empty`) for the five minor discrepancies recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2511_20502

/-! ### Explicit Hyperbolic Blaschke Witness `z ↦ (1 + 3 z) / (3 + z)` -/

/-- Hyperbolic disk automorphism `f(z) = (1 + 3 z) / (3 + z)` with Denjoy–Wolff point `p = 1`
and multiplier `f'(1) = 1 / 2`. -/
@[expose] def blaschkeExample (z : ℂ) : ℂ :=
  (1 + 3 * z) / (3 + z)

/-- Hyperbolic disk automorphism `f₂(z) = (2 + 3 z) / (3 + 2 z)` with Denjoy–Wolff point `p = 1`
and multiplier `f₂'(1) = 1 / 5 < 1 / 2`. -/
@[expose] def blaschkeFifth (z : ℂ) : ℂ :=
  (2 + 3 * z) / (3 + 2 * z)

private lemma three_add_ne_zero_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : (3 : ℂ) + z ≠ 0 := by
  intro h0
  have h1 : ‖(3 : ℂ)‖ - ‖-z‖ ≤ ‖(3 : ℂ) - (-z)‖ := norm_sub_norm_le _ _
  rw [sub_neg_eq_add, h0, norm_zero, norm_neg, Complex.norm_ofNat] at h1
  linarith

theorem blaschkeExample_differentiableOn :
    DifferentiableOn ℂ blaschkeExample (ball (0 : ℂ) 1) := by
  refine ((differentiableOn_const 1).add ((differentiableOn_const 3).mul differentiableOn_id)).div
    ((differentiableOn_const 3).add differentiableOn_id) fun z hz ↦ ?_
  exact three_add_ne_zero_of_norm_le_one (mem_ball_zero_iff.mp hz).le

theorem blaschkeExample_mapsTo :
    MapsTo blaschkeExample (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 : ℂ) - starRingEnd ℂ (-1 / 3 : ℂ) * z = (3 + z) / 3 := by
    simp only [map_div₀, map_neg, map_one, map_ofNat]
    field_simp [h3]
    ring
  have h2 : z - (-1 / 3 : ℂ) = (1 + 3 * z) / 3 := by
    field_simp [h3]
    ring
  have heq : ‖blaschkeExample z‖ = TauCeti.pseudoHyperbolicExpr z (-1 / 3) := by
    rw [TauCeti.pseudoHyperbolicExpr_def]
    dsimp [blaschkeExample]
    rw [h1, h2, div_div_div_cancel_right₀ h3]
  rw [heq]
  exact (TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one
    (mem_ball_zero_iff.mp hz) (by norm_num)).2

theorem blaschkeExample_isInnerFunction : Complex.IsInnerFunction blaschkeExample := by
  refine Complex.isInnerFunction_of_continuousOn_closedBall
    blaschkeExample_differentiableOn blaschkeExample_mapsTo ?_ ?_
  · refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_const.add continuousOn_id) fun z hz ↦ ?_
    exact three_add_ne_zero_of_norm_le_one (mem_closedBall_zero_iff.mp hz)
  · intro z hz
    have hz1 : ‖z‖ = 1 := Complex.mem_unitCircleSet_iff.mp hz
    have hzc : z * starRingEnd ℂ z = 1 := by rw [mul_comm, Complex.conj_mul', hz1]; norm_num
    have hden : (3 : ℂ) + z ≠ 0 := three_add_ne_zero_of_norm_le_one hz1.le
    rw [Complex.mem_unitCircleSet_iff]
    dsimp [blaschkeExample]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
    have hsq : Complex.normSq ((1 : ℂ) + 3 * z) = Complex.normSq ((3 : ℂ) + z) := by
      rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self]
      simp only [map_add, map_one, map_mul, map_ofNat]
      calc (1 + 3 * starRingEnd ℂ z) * (1 + 3 * z)
          = 1 + 3 * z + 3 * starRingEnd ℂ z + 9 * (z * starRingEnd ℂ z) := by ring
        _ = 1 + 3 * z + 3 * starRingEnd ℂ z + 9 * 1 := by rw [hzc]
        _ = 9 + 3 * z + 3 * starRingEnd ℂ z + (z * starRingEnd ℂ z) := by rw [hzc]; ring
        _ = (3 + starRingEnd ℂ z) * (3 + z) := by ring
    have hsq_norm : ‖(1 : ℂ) + 3 * z‖ ^ 2 = ‖(3 : ℂ) + z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
    nlinarith [norm_nonneg ((1 : ℂ) + 3 * z), norm_nonneg ((3 : ℂ) + z)]

theorem blaschkeExample_iterate (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    blaschkeExample^[n] z =
      ((2 : ℂ) ^ n * (1 + z) - (1 - z)) / ((2 : ℂ) ^ n * (1 + z) + (1 - z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h2]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    set A : ℂ := (2 : ℂ) ^ n * (1 + z)
    set B : ℂ := 1 - z
    have hAB_ne : A + B ≠ 0 := by
      intro h0
      have heq : (((2 : ℝ) ^ n - 1 : ℝ) : ℂ) * z = -(((2 : ℝ) ^ n + 1 : ℝ) : ℂ) := by
        dsimp only [A, B] at h0
        push_cast
        linear_combination h0
      have hnorm := congrArg norm heq
      have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg (by linarith),
        Complex.norm_of_nonneg (by linarith)] at hnorm
      nlinarith
    have hden_ne : 3 + (A - B) / (A + B) ≠ 0 :=
      three_add_ne_zero_of_norm_le_one
        (mem_ball_zero_iff.mp (by rw [← ih]; exact blaschkeExample_mapsTo.iterate n hz)).le
    dsimp [blaschkeExample]
    rw [pow_succ', mul_assoc]
    change (1 + 3 * ((A - B) / (A + B))) / (3 + (A - B) / (A + B)) =
      (2 * A - B) / (2 * A + B)
    have hnum_eq : 1 + 3 * ((A - B) / (A + B)) = (2 * (2 * A - B)) / (A + B) := by
      field_simp [hAB_ne]; ring
    have hden_eq : 3 + (A - B) / (A + B) = (2 * (2 * A + B)) / (A + B) := by
      field_simp [hAB_ne]; ring
    have h2AB : 2 * A + B ≠ 0 := by
      intro h0
      have hden0 : 3 + (A - B) / (A + B) = 0 := by rw [hden_eq, h0, mul_zero, zero_div]
      exact hden_ne hden0
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hAB_ne]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h2]

theorem blaschkeExample_iterate_zero (n : ℕ) :
    blaschkeExample^[n] 0 = (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) : ℝ) := by
  rw [blaschkeExample_iterate 0 (mem_ball_self one_pos) n]
  push_cast
  ring

private lemma hasAngularDerivAt_one_of_hasDerivAt {g : ℂ → ℂ} {α : ℝ}
    (hg1 : g 1 = 1) (hderiv : HasDerivAt g (α : ℂ) 1) :
    Complex.HasAngularDerivAt g 1 1 (α : ℂ) := by
  rw [Complex.hasAngularDerivAt_iff]
  refine ⟨norm_one, norm_one, Complex.hasNontangentialLimit_iff.mpr fun M _ ↦ ?_⟩
  have hslope : Tendsto (fun z : ℂ ↦ (g z - g 1) / (z - 1))
      (𝓝[≠] (1 : ℂ)) (𝓝 (α : ℂ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun z ↦ slope_def_field _ _ _
  have hsub : 𝓝[Complex.stolzRegion (1 : ℂ) M] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) := by
    refine nhdsWithin_mono (1 : ℂ) fun z hz h0 ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.mem_stolzRegion_iff.mp hz).1
    rw [Set.mem_singleton_iff.mp h0, norm_one] at hz1
    linarith
  refine (hslope.mono_left hsub).congr fun z ↦ ?_
  rw [hg1, ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma blaschkeExample_hasAngularDerivAt :
    Complex.HasAngularDerivAt blaschkeExample 1 1 ((1 / 2 : ℝ) : ℂ) := by
  have h1 : blaschkeExample 1 = 1 := by dsimp [blaschkeExample]; norm_num
  have hderiv : HasDerivAt blaschkeExample ((1 / 2 : ℝ) : ℂ) 1 := by
    have hnum : HasDerivAt (fun z : ℂ ↦ 1 + 3 * z) 3 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (3 : ℂ) |>.const_add (1 : ℂ)
    have hden : HasDerivAt (fun z : ℂ ↦ 3 + z) 1 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_add (3 : ℂ)
    exact (hnum.div hden (by norm_num)).congr_deriv (by push_cast; norm_num)
  exact hasAngularDerivAt_one_of_hasDerivAt h1 hderiv

theorem blaschkeExample_isHyperbolic : IsHyperbolic blaschkeExample 1 := by
  have hp : (1 : ℂ) ∈ Complex.unitCircleSet := by simp [Complex.mem_unitCircleSet_iff]
  have hdw : IsDenjoyWolffPoint blaschkeExample 1 := by
    refine ⟨sphere_subset_closedBall hp, fun z hz ↦ ?_⟩
    have hconv : Tendsto (fun n : ℕ ↦
        ((2 : ℂ) ^ n * (1 + z) - (1 - z)) / ((2 : ℂ) ^ n * (1 + z) + (1 - z)))
        atTop (𝓝 1) := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1pz : (1 : ℂ) + z ≠ 0 := by
        intro h0
        have : z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one] at hz1
        linarith
      have hpow : Tendsto (fun n : ℕ ↦ ((1 - z) / (1 + z)) * ((1 / 2 : ℂ) ^ n)) atTop (𝓝 0) := by
        have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hhalf).const_mul ((1 - z) / (1 + z))
      have hnum : Tendsto (fun n : ℕ ↦ (1 : ℂ) - ((1 - z) / (1 + z)) * ((1 / 2 : ℂ) ^ n))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hpow
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((1 - z) / (1 + z)) * ((1 / 2 : ℂ) ^ n))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hpow
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr fun n ↦ ?_
      dsimp only [Pi.div_apply]
      have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hhalf_n : (1 / 2 : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by rw [one_div, inv_pow]
      rw [hhalf_n]
      field_simp [h2n, h1pz]
    exact hconv.congr fun n ↦ (blaschkeExample_iterate z hz n).symm
  exact ⟨blaschkeExample_differentiableOn, blaschkeExample_mapsTo, hp, hdw, 1 / 2,
    by norm_num, by norm_num, blaschkeExample_hasAngularDerivAt⟩

theorem blaschkeExample_boundaryDeriv : boundaryDeriv blaschkeExample 1 = 1 / 2 :=
  boundaryDeriv_eq blaschkeExample_hasAngularDerivAt

/-- Joint non-vacuity witness for `theoremA`, witnessed by `blaschkeExample` at Denjoy–Wolff
point `1` with multiplier `1 / 2`. -/
theorem theoremA_nonvacuous :
    ∃ f : ℂ → ℂ, ∃ p : ℂ,
      IsHyperbolic f p ∧ Complex.IsInnerFunction f ∧ boundaryDeriv f p = 1 / 2 :=
  ⟨blaschkeExample, 1, blaschkeExample_isHyperbolic, blaschkeExample_isInnerFunction,
    blaschkeExample_boundaryDeriv⟩

/-- Explicit specialization of `theoremA` to `blaschkeExample` at Denjoy–Wolff point `1` and
multiplier `1 / 2`. -/
theorem theoremA_blaschkeExample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ᶠ n : ℕ in atTop,
      (Complex.innerRadialMap blaschkeExample)^[n] ζ ∈
        openAnnulus 1 ((1 / 2 : ℝ) ^ ((1 + ε) * (n : ℝ)))
          ((1 / 2 : ℝ) ^ ((1 - ε) * (n : ℝ))) ∩ Complex.unitCircleSet := by
  have h := theoremA blaschkeExample_isHyperbolic blaschkeExample_isInnerFunction hε0 hε1
  rwa [blaschkeExample_boundaryDeriv] at h

/-! ### Explicit Hyperbolic Blaschke Witness `z ↦ (2 + 3 z) / (3 + 2 z)` -/

private lemma three_add_two_mul_ne_zero_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (3 : ℂ) + 2 * z ≠ 0 := by
  intro h0
  have h1 : ‖(3 : ℂ)‖ - ‖-(2 * z)‖ ≤ ‖(3 : ℂ) - (-(2 * z))‖ := norm_sub_norm_le _ _
  rw [sub_neg_eq_add, h0, norm_zero, norm_neg, Complex.norm_ofNat, norm_mul,
    Complex.norm_ofNat] at h1
  linarith

theorem blaschkeFifth_differentiableOn :
    DifferentiableOn ℂ blaschkeFifth (ball (0 : ℂ) 1) := by
  refine ((differentiableOn_const 2).add ((differentiableOn_const 3).mul differentiableOn_id)).div
    ((differentiableOn_const 3).add ((differentiableOn_const 2).mul differentiableOn_id))
    fun z hz ↦ ?_
  exact three_add_two_mul_ne_zero_of_norm_le_one (mem_ball_zero_iff.mp hz).le

theorem blaschkeFifth_mapsTo :
    MapsTo blaschkeFifth (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h1 : (1 : ℂ) - starRingEnd ℂ (-2 / 3 : ℂ) * z = (3 + 2 * z) / 3 := by
    simp only [map_div₀, map_neg, map_ofNat]
    field_simp [h3]
    ring
  have h2 : z - (-2 / 3 : ℂ) = (2 + 3 * z) / 3 := by
    field_simp [h3]
    ring
  have heq : ‖blaschkeFifth z‖ = TauCeti.pseudoHyperbolicExpr z (-2 / 3) := by
    rw [TauCeti.pseudoHyperbolicExpr_def]
    dsimp [blaschkeFifth]
    rw [h1, h2, div_div_div_cancel_right₀ h3]
  rw [heq]
  exact (TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one
    (mem_ball_zero_iff.mp hz) (by norm_num)).2

theorem blaschkeFifth_iterate (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    blaschkeFifth^[n] z =
      ((5 : ℂ) ^ n * (1 + z) - (1 - z)) / ((5 : ℂ) ^ n * (1 + z) + (1 - z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h2]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    set A : ℂ := (5 : ℂ) ^ n * (1 + z)
    set B : ℂ := 1 - z
    have hAB_ne : A + B ≠ 0 := by
      intro h0
      have heq : (((5 : ℝ) ^ n - 1 : ℝ) : ℂ) * z = -(((5 : ℝ) ^ n + 1 : ℝ) : ℂ) := by
        dsimp only [A, B] at h0
        push_cast
        linear_combination h0
      have hnorm := congrArg norm heq
      have h5n1 : (1 : ℝ) ≤ (5 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg (by linarith),
        Complex.norm_of_nonneg (by linarith)] at hnorm
      nlinarith
    have hden_ne : 3 + 2 * ((A - B) / (A + B)) ≠ 0 :=
      three_add_two_mul_ne_zero_of_norm_le_one
        (mem_ball_zero_iff.mp (by rw [← ih]; exact blaschkeFifth_mapsTo.iterate n hz)).le
    dsimp [blaschkeFifth]
    rw [pow_succ', mul_assoc]
    change (2 + 3 * ((A - B) / (A + B))) / (3 + 2 * ((A - B) / (A + B))) =
      (5 * A - B) / (5 * A + B)
    have hnum_eq : 2 + 3 * ((A - B) / (A + B)) = (5 * A - B) / (A + B) := by
      field_simp [hAB_ne]; ring
    have hden_eq : 3 + 2 * ((A - B) / (A + B)) = (5 * A + B) / (A + B) := by
      field_simp [hAB_ne]; ring
    have h5AB : 5 * A + B ≠ 0 := by
      intro h0
      have hden0 : 3 + 2 * ((A - B) / (A + B)) = 0 := by rw [hden_eq, h0, zero_div]
      exact hden_ne hden0
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hAB_ne]

theorem blaschkeFifth_iterate_zero (n : ℕ) :
    blaschkeFifth^[n] 0 = (((5 : ℝ) ^ n - 1) / ((5 : ℝ) ^ n + 1) : ℝ) := by
  rw [blaschkeFifth_iterate 0 (mem_ball_self one_pos) n]
  push_cast
  ring

private lemma blaschkeFifth_hasAngularDerivAt :
    Complex.HasAngularDerivAt blaschkeFifth 1 1 ((1 / 5 : ℝ) : ℂ) := by
  have h1 : blaschkeFifth 1 = 1 := by dsimp [blaschkeFifth]; norm_num
  have hderiv : HasDerivAt blaschkeFifth ((1 / 5 : ℝ) : ℂ) 1 := by
    have hnum : HasDerivAt (fun z : ℂ ↦ 2 + 3 * z) 3 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (3 : ℂ) |>.const_add (2 : ℂ)
    have hden : HasDerivAt (fun z : ℂ ↦ 3 + 2 * z) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ) |>.const_add (3 : ℂ)
    exact (hnum.div hden (by norm_num)).congr_deriv (by push_cast; norm_num)
  exact hasAngularDerivAt_one_of_hasDerivAt h1 hderiv

theorem blaschkeFifth_isHyperbolic : IsHyperbolic blaschkeFifth 1 := by
  have hp : (1 : ℂ) ∈ Complex.unitCircleSet := by simp [Complex.mem_unitCircleSet_iff]
  have hdw : IsDenjoyWolffPoint blaschkeFifth 1 := by
    refine ⟨sphere_subset_closedBall hp, fun z hz ↦ ?_⟩
    have hconv : Tendsto (fun n : ℕ ↦
        ((5 : ℂ) ^ n * (1 + z) - (1 - z)) / ((5 : ℂ) ^ n * (1 + z) + (1 - z)))
        atTop (𝓝 1) := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1pz : (1 : ℂ) + z ≠ 0 := by
        intro h0
        have : z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one] at hz1
        linarith
      have hpow : Tendsto (fun n : ℕ ↦ ((1 - z) / (1 + z)) * ((1 / 5 : ℂ) ^ n)) atTop (𝓝 0) := by
        have hfifth : ‖(1 / 5 : ℂ)‖ < 1 := by norm_num
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hfifth).const_mul ((1 - z) / (1 + z))
      have hnum : Tendsto (fun n : ℕ ↦ (1 : ℂ) - ((1 - z) / (1 + z)) * ((1 / 5 : ℂ) ^ n))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hpow
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℂ) + ((1 - z) / (1 + z)) * ((1 / 5 : ℂ) ^ n))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hpow
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr fun n ↦ ?_
      dsimp only [Pi.div_apply]
      have h5n : (5 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hfifth_n : (1 / 5 : ℂ) ^ n = ((5 : ℂ) ^ n)⁻¹ := by rw [one_div, inv_pow]
      rw [hfifth_n]
      field_simp [h5n, h1pz]
    exact hconv.congr fun n ↦ (blaschkeFifth_iterate z hz n).symm
  exact ⟨blaschkeFifth_differentiableOn, blaschkeFifth_mapsTo, hp, hdw, 1 / 5,
    by norm_num, by norm_num, blaschkeFifth_hasAngularDerivAt⟩

theorem blaschkeFifth_boundaryDeriv : boundaryDeriv blaschkeFifth 1 = 1 / 5 :=
  boundaryDeriv_eq blaschkeFifth_hasAngularDerivAt

/-! ### Source Discrepancy Counterexamples (`README.md#formalization-notes`) -/

/-- **Erratum 1 (`main.tex:212–214`, Lemma 4.1)**: on `blaschkeFifth`
(`f₂(z) = (2 + 3 z) / (3 + 2 z)`), `α = f₂'(1) = 1 / 5`, so `δ = 1 / 2 > 0` satisfies
`δ > α`, yet `(α - δ)^n = (-3 / 10)^n` alternates sign and grows strictly faster in magnitude
than `|f₂^[n] 0 - 1| = 2 / (5^n + 1)`, so the lower bound `(1 / C) (α - δ)^n ≤ |f₂^[n] 0 - 1|`
fails infinitely often for every `C ≥ 1`. -/
theorem erratum1_cotasPlus_delta_range (C : ℝ) (hC : 1 ≤ C) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (1 / C) * ((1 / 5 : ℝ) - (1 / 2 : ℝ)) ^ n ≤ ‖blaschkeFifth^[n] 0 - 1‖ := by
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htend : Tendsto (fun k : ℕ ↦ (3 / 2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (2 * C))
  let M : ℕ := max N K
  let m : ℕ := 2 * M
  have hm_ge_N : N ≤ m := le_trans (le_max_left N K) (by dsimp [m]; omega)
  have hm_ge_K : K ≤ m := le_trans (le_max_right N K) (by dsimp [m]; omega)
  have h := hN m hm_ge_N
  rw [blaschkeFifth_iterate_zero m] at h
  have h32_gt : 2 * C < (3 / 2 : ℝ) ^ m := hK m hm_ge_K
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ m := pow_pos (by norm_num) m
  have hnorm : ‖(((((5 : ℝ) ^ m - 1) / ((5 : ℝ) ^ m + 1) : ℝ) : ℂ) - 1)‖ =
      2 / ((5 : ℝ) ^ m + 1) := by
    have hden_c : ((5 : ℂ) ^ m + 1) ≠ 0 := by exact_mod_cast (by linarith : (5 : ℝ) ^ m + 1 ≠ 0)
    have heq : ((((5 : ℝ) ^ m - 1) / ((5 : ℝ) ^ m + 1) : ℝ) : ℂ) - 1 =
        (((-2 : ℝ) / ((5 : ℝ) ^ m + 1) : ℝ) : ℂ) := by
      push_cast
      field_simp [hden_c]
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos zero_lt_two, abs_of_pos (by linarith)]
  rw [hnorm] at h
  have heven_pow : ((1 / 5 : ℝ) - (1 / 2 : ℝ)) ^ m = (3 / 10 : ℝ) ^ m := by
    have hbase : (1 / 5 : ℝ) - (1 / 2 : ℝ) = -(3 / 10 : ℝ) := by norm_num
    rw [hbase]
    dsimp [m]
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [heven_pow] at h
  have hC_pos : 0 < C := by linarith
  have hmul1 : (3 / 10 : ℝ) ^ m ≤ C * (2 / ((5 : ℝ) ^ m + 1)) := by
    have h1 := (inv_mul_le_iff₀ hC_pos).mp (by simpa [one_div] using h)
    linarith
  have hle_div : (3 / 10 : ℝ) ^ m ≤ (2 * C) / ((5 : ℝ) ^ m + 1) := by
    calc (3 / 10 : ℝ) ^ m ≤ C * (2 / ((5 : ℝ) ^ m + 1)) := hmul1
      _ = (2 * C) / ((5 : ℝ) ^ m + 1) := by ring
  have hmul2 : ((5 : ℝ) ^ m + 1) * (3 / 10 : ℝ) ^ m ≤ 2 * C := by
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < (5 : ℝ) ^ m + 1)).mp hle_div
    linarith
  have hprod_eq : (5 : ℝ) ^ m * (3 / 10 : ℝ) ^ m = (3 / 2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  have h310_pos : 0 < (3 / 10 : ℝ) ^ m := pow_pos (by norm_num) m
  nlinarith

/-- **Erratum 2 (`main.tex:309`, Lemma 4.3 proof)**: for `blaschkeExample`
(`|1 - blaschkeExample^[n] 0| = 2 / (2^n + 1)`) and `r_n = (1 / 4)^n`, we have
`r_n / |1 - blaschkeExample^[n] 0| → 0`, whereas `|1 - blaschkeExample^[n] 0| / r_n → +∞`
(contrary to `|\gamma_n| = o(r_n)` written at `main.tex:309`). -/
theorem erratum2_lemmahyp2_little_o_direction :
    Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) / ‖(1 : ℂ) - blaschkeExample^[n] 0‖) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ ↦ ‖(1 : ℂ) - blaschkeExample^[n] 0‖ / ((1 / 4 : ℝ) ^ n))
        atTop (𝓝 0) := by
  have hnorm : ∀ n : ℕ, ‖(1 : ℂ) - blaschkeExample^[n] 0‖ = 2 / ((2 : ℝ) ^ n + 1) := by
    intro n
    rw [blaschkeExample_iterate_zero n]
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hden_c : ((2 : ℂ) ^ n + 1) ≠ 0 := by exact_mod_cast (by linarith : (2 : ℝ) ^ n + 1 ≠ 0)
    have heq : (1 : ℂ) - ((((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) : ℝ) : ℂ) =
        ((2 / ((2 : ℝ) ^ n + 1) : ℝ) : ℂ) := by
      push_cast
      field_simp [hden_c]
      ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two (by linarith))]
  refine ⟨?_, ?_⟩
  · have heq : (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) / ‖(1 : ℂ) - blaschkeExample^[n] 0‖) =
        fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n + (1 / 4 : ℝ) ^ n) / 2 := by
      ext n
      rw [hnorm n]
      have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      have h4n : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      have hhalf2 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      field_simp [h2n]
      rw [h4n]
      linear_combination ((1 / 2 : ℝ) ^ n) * hhalf2
    rw [heq]
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (h1.add h2).div_const 2
  · intro hlim
    have hge : ∀ n : ℕ, 1 ≤ ‖(1 : ℂ) - blaschkeExample^[n] 0‖ / ((1 / 4 : ℝ) ^ n) := by
      intro n
      rw [hnorm n]
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
      have h4_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ n := pow_pos (by norm_num) n
      rw [one_le_div h4_pos]
      have h4_le : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      have hprod : ((2 : ℝ) ^ n + 1) * ((1 / 4 : ℝ) ^ n) ≤ 2 := by
        have h1 : (2 : ℝ) ^ n * ((1 / 4 : ℝ) ^ n) = (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
    linarith

/-- **Erratum 3 (`main.tex:438, 458`, Section 4.4 constant reuse)**: for `blaschkeExample`
(`α = 1 / 2`) and `ε = 1 / 2`, the lower-bound constant `C = 1 / 10 > 0` satisfies
`|1 - blaschkeExample^[n] 0| ≥ C α^{(1 + ε/3)n}` for all `n`, yet
`1 - |blaschkeExample^[n] 0|^2 ≤ 4 C α^n` fails for all `n ≥ 4`. -/
theorem erratum3_section44_constant_reuse (n : ℕ) (hn : 4 ≤ n) :
    (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (1 + (1 / 2 : ℝ) / 3)) ^ n ≤
      ‖(1 : ℂ) - blaschkeExample^[n] 0‖ ∧
    ¬ (1 - ‖blaschkeExample^[n] 0‖ ^ 2 ≤ 4 * (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hnorm_val : blaschkeExample^[n] 0 = (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) : ℝ) :=
    blaschkeExample_iterate_zero n
  have hnorm1 : ‖(1 : ℂ) - blaschkeExample^[n] 0‖ = 2 / ((2 : ℝ) ^ n + 1) := by
    rw [hnorm_val]
    have hden_c : ((2 : ℂ) ^ n + 1) ≠ 0 := by exact_mod_cast (by linarith : (2 : ℝ) ^ n + 1 ≠ 0)
    have heq : (1 : ℂ) - ((((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) : ℝ) : ℂ) =
        ((2 / ((2 : ℝ) ^ n + 1) : ℝ) : ℂ) := by
      push_cast
      field_simp [hden_c]
      ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_two (by linarith))]
  have hnorm0 : ‖blaschkeExample^[n] 0‖ = ((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1) := by
    rw [hnorm_val, Complex.norm_real, Real.norm_of_nonneg]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
    exact div_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hnorm1]
    have hbase : ((1 / 2 : ℝ) ^ (1 + (1 / 2 : ℝ) / 3)) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      calc (1 / 2 : ℝ) ^ (1 + (1 / 2 : ℝ) / 3)
          ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 1 / 2 := Real.rpow_one _
    have hhalf : (1 / 2 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) := by simp [one_div, inv_pow]
    have hcmp : (1 / 10 : ℝ) * (1 / ((2 : ℝ) ^ n)) ≤ 2 / ((2 : ℝ) ^ n + 1) := by
      have h1 : (1 / 10 : ℝ) * (1 / ((2 : ℝ) ^ n)) = 1 / (10 * (2 : ℝ) ^ n) := by ring
      rw [h1, div_le_div_iff₀ (by positivity) (by linarith)]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      linarith
    nlinarith
  · rw [hnorm0]
    have h2n_ge : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn
      linarith
    have hhalf : (1 / 2 : ℝ) ^ n = 1 / ((2 : ℝ) ^ n) := by simp [one_div, inv_pow]
    rw [hhalf]
    intro hle
    have h1 : 1 - (((2 : ℝ) ^ n - 1) / ((2 : ℝ) ^ n + 1)) ^ 2 =
        4 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1) ^ 2 := by
      field_simp [(by linarith : (2 : ℝ) ^ n + 1 ≠ 0)]
      ring
    have h2 : 4 * (1 / 10 : ℝ) * (1 / ((2 : ℝ) ^ n)) = (4 / 10 : ℝ) / ((2 : ℝ) ^ n) := by ring
    rw [h1, h2] at hle
    have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
    nlinarith

/-- **Erratum 4 (`main.tex:179–185`, Lemma 3.4 literal horocycle exponent)**:
`main.tex:182` defines `H(p, η) = {z ∈ 𝔻 | |p - z|^2 < η (1 - |z|)^2}` (with `^2` outside
`(1 - |z|)` rather than `1 - |z|^2`) and claims `f(H(p, η)) ⊆ H(p, f'(p) η)`. On
`blaschkeExample` (`p = 1`, `f'(1) = 1 / 2`) with `η = 3 / 2`, `z = 0` satisfies
`|1 - 0|^2 = 1 < 3 / 2`, whereas `f(0) = 1 / 3` satisfies
`|1 - 1 / 3|^2 = 4 / 9 > 1 / 3 = (1 / 2 * 3 / 2) (1 - 1 / 3)^2`. -/
theorem erratum4_wolff_horocycle_exponent :
    IsHyperbolic blaschkeExample 1 ∧
      Complex.IsInnerFunction blaschkeExample ∧
      boundaryDeriv blaschkeExample 1 = 1 / 2 ∧
      ¬ MapsTo blaschkeExample
          {z ∈ ball (0 : ℂ) 1 | ‖(1 : ℂ) - z‖ ^ 2 < (3 / 2 : ℝ) * (1 - ‖z‖) ^ 2}
          {z ∈ ball (0 : ℂ) 1 |
            ‖(1 : ℂ) - z‖ ^ 2 <
              (boundaryDeriv blaschkeExample 1 * (3 / 2 : ℝ)) * (1 - ‖z‖) ^ 2} := by
  refine ⟨blaschkeExample_isHyperbolic, blaschkeExample_isInnerFunction,
    blaschkeExample_boundaryDeriv, fun hmap ↦ ?_⟩
  have h0_mem : (0 : ℂ) ∈
      {z ∈ ball (0 : ℂ) 1 | ‖(1 : ℂ) - z‖ ^ 2 < (3 / 2 : ℝ) * (1 - ‖z‖) ^ 2} := by
    refine ⟨mem_ball_self one_pos, ?_⟩
    norm_num
  have himg := hmap h0_mem
  have hlt : ‖(1 : ℂ) - blaschkeExample 0‖ ^ 2 <
      (boundaryDeriv blaschkeExample 1 * (3 / 2 : ℝ)) * (1 - ‖blaschkeExample 0‖) ^ 2 := himg.2
  have hf0 : blaschkeExample 0 = (1 / 3 : ℂ) := by
    dsimp [blaschkeExample]
    norm_num
  have hnorm1 : ‖(1 : ℂ) - (1 / 3 : ℂ)‖ = 2 / 3 := by
    have heq : (1 : ℂ) - (1 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hnorm0 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
    have heq : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; norm_num
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [blaschkeExample_boundaryDeriv, hf0, hnorm1, hnorm0] at hlt
  norm_num at hlt

/-- **Erratum 5 (`main.tex:149–155`, Definition 3.1 Stolz angle radius bound)**:
`main.tex:154` requires `0 < α < π/2` and `ρ < cos(2α)`. When `α = π / 3 ∈ (0, π / 2)`, we have
`cos(2α) = cos(2π / 3) = -1 / 2 < 0`, so every `ρ < cos(2α)` is negative and the Stolz sector
`stolzAngle a (π / 3) ρ` is empty. -/
theorem erratum5_stolzAngle_cos_two_alpha_empty (a : ℂ) :
    0 < π / 3 ∧ π / 3 < π / 2 ∧ Real.cos (2 * (π / 3)) < 0 ∧
      ∀ ρ : ℝ, ρ < Real.cos (2 * (π / 3)) → stolzAngle a (π / 3) ρ = ∅ := by
  have hcos : Real.cos (2 * (π / 3)) = -1 / 2 := by
    rw [Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  refine ⟨by positivity, by linarith [Real.pi_pos], by linarith, fun ρ hρ ↦ ?_⟩
  ext z
  simp only [mem_stolzAngle_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hdist
  have hnorm : 0 ≤ ‖z - a‖ := norm_nonneg _
  linarith

end Papers.arxiv_2511_20502
