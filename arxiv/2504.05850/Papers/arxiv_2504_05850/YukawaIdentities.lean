module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.YukawaStarTriangle

/-!
# Graphical Spin-Reduction Identities (`fig:Y4ids2`)

Formalizes the two graphical spin-reduction identities of `fig:Y4ids2` (`Y4ids2.pdf`,
`gft2.tex:2088--2101`) from Section 11 of `arXiv:2504.05850v2`:

* **Left triangle reduction** (`y4ids2_left_triangle_reduction`): in any dimension `D` and for
  arbitrary edge weights `ν₁, ν₂, ν₃, ν₄`, a fermion triangle loop with a doubled base reduces
  to two scalar base propagators times an open fermion path.
* **Right 5-vertex house reduction** (`yukawaHouseIntegral`, `y4ids2_right_house_reduction`): in
  dimension 4, two applications of 4D Yukawa star-triangle uniqueness
  (`yukawa_starTriangle_identity`) together with the double-line identity (`diracSlash_mul_neg`)
  reduce the 5-vertex house subgraph on pairwise distinct `(t, b₁, b₂)` to
  $-Q^\emptyset_1(t, b_1) Q^\emptyset_1(t, b_2) S_{3/2}(b_2, b_1)$.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 11
(lines 2088--2101), and source figure `Y4ids2.pdf`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Left graphical reduction identity (`fig:Y4ids2`, arbitrary dimension and weights) -/

/-- Left graphical spin-reduction identity of `fig:Y4ids2` (`Y4ids2.pdf`, `gft2.tex:2088--2099`):
in any dimension `D` and for arbitrary edge weights `ν₁, ν₂, ν₃, ν₄`, a fermion triangle loop
with a doubled base reduces to two scalar base propagators times an open fermion path. -/
theorem y4ids2_left_triangle_reduction (D : ℕ) (ν₁ ν₂ ν₃ ν₄ : ℝ)
    {x y z : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    spinHalfPropagator D ν₄ y x * spinHalfPropagator D ν₃ z y *
        spinHalfPropagator D ν₁ x z * spinHalfPropagator D ν₂ y x =
      (numPropagator D ν₄ Fin.elim0 x y * numPropagator D ν₂ Fin.elim0 x y) •
        (spinHalfPropagator D ν₁ z x * spinHalfPropagator D ν₃ y z) := by
  have hnyx : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  have hslash :
      (diracSlash D y - diracSlash D x) * (diracSlash D z - diracSlash D y) *
          (diracSlash D x - diracSlash D z) * (diracSlash D y - diracSlash D x) =
        (‖y - x‖ ^ 2) •
          ((diracSlash D z - diracSlash D x) * (diracSlash D y - diracSlash D z)) := by
    set a := y - x
    set b := z - x
    have h1 : diracSlash D y - diracSlash D x = diracSlash D a := (diracSlash_sub D y x).symm
    have h2 : diracSlash D z - diracSlash D y = diracSlash D b - diracSlash D a := by
      rw [← diracSlash_sub, ← diracSlash_sub]
      congr 1
      dsimp only [a, b]
      abel
    have h3 : diracSlash D x - diracSlash D z = -diracSlash D b := by
      rw [← diracSlash_sub, show x - z = (-1 : ℝ) • b by simp [b], diracSlash_smul]; simp
    have h4 : diracSlash D z - diracSlash D x = diracSlash D b := (diracSlash_sub D z x).symm
    have h5 : diracSlash D y - diracSlash D z = diracSlash D a - diracSlash D b := by
      rw [← diracSlash_sub, ← diracSlash_sub]
      congr 1
      dsimp only [a, b]
      abel
    rw [h1, h2, h3, h4, h5, diracSlash_triangle_expand, sub_mul, mul_assoc,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_mul_assoc, diracSlash_sq D a,
      Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm (‖b‖ ^ 2) (‖a‖ ^ 2),
      ← smul_smul, ← Algebra.algebraMap_eq_smul_one, ← diracSlash_sq D b,
      ← smul_sub, ← mul_sub]
  rw [spinHalfPropagator_def, spinHalfPropagator_def, spinHalfPropagator_def,
    spinHalfPropagator_def, spinHalfPropagator_def, spinHalfPropagator_def]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hslash, smul_smul, numPropagator_of_ne D ν₄ Fin.elim0 hxy,
    numPropagator_of_ne D ν₂ Fin.elim0 hxy]
  simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, add_zero]
  congr 1
  rw [norm_sub_rev z y, norm_sub_rev x z]
  have hpow :
      ‖y - x‖ ^ (-(2 * lambdaDim D * ν₄ + 1)) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν₂ + 1)) *
          ‖y - x‖ ^ 2 =
        ‖y - x‖ ^ (-(2 * lambdaDim D * ν₄)) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν₂)) := by
    rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_add hnyx, ← Real.rpow_add hnyx,
      ← Real.rpow_add hnyx]
    congr 1; norm_num; ring
  calc
    _ = (‖y - x‖ ^ (-(2 * lambdaDim D * ν₄ + 1)) * ‖y - x‖ ^ (-(2 * lambdaDim D * ν₂ + 1)) *
          ‖y - x‖ ^ 2) *
        (‖z - x‖ ^ (-(2 * lambdaDim D * ν₁ + 1)) * ‖y - z‖ ^ (-(2 * lambdaDim D * ν₃ + 1))) := by
          ring
    _ = _ := by rw [hpow]; ring

/-! ### 2. Right 5-vertex Yukawa house reduction (`fig:Y4ids2`, dimension 4) -/

/-- The 4D Clifford-valued iterated integral of the 5-vertex Yukawa house subgraph in
`fig:Y4ids2` (`Y4ids2.pdf`, `gft2.tex:2099--2101`), on external vertices `(t, b₁, b₂)` with
internal vertices `(m₁, m₂)`, scalar weight-1 edges `(b₁, b₂)`, `(t, m₁)`, `(t, m₂)`, and
fermion weight-3/2 path `b₁ → m₁ → m₂ → b₂`. -/
def yukawaHouseIntegral (t b₁ b₂ : EuclideanSpace ℝ (Fin 4)) :
    CliffordAlgebra (TauCeti.realCliffordForm 4 0) :=
  (Real.pi : ℝ) ^ (-(4 : ℝ)) •
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
      (∫ m₂ : EuclideanSpace ℝ (Fin 4),
        ∫ m₁ : EuclideanSpace ℝ (Fin 4),
          numPropagator 4 1 Fin.elim0 b₁ b₂ *
            numPropagator 4 1 Fin.elim0 t m₁ *
            numPropagator 4 1 Fin.elim0 t m₂ *
            numPropagator 4 (3 / 2) ![i] b₁ m₁ *
            numPropagator 4 (3 / 2) ![j] m₁ m₂ *
            numPropagator 4 (3 / 2) ![k] m₂ b₂) •
      (gammaMat 4 i * gammaMat 4 j * gammaMat 4 k)

private lemma cl4Basis_repr_finset_sum_id {ι : Type*} (t : Finset ι) (g : ι → Cl4)
    (s : Finset (Fin 4)) :
    cl4Basis.repr (∑ a ∈ t, g a) s = ∑ a ∈ t, cl4Basis.repr (g a) s := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t _ _ => simp [map_add]

private lemma sum2_integral_smul_eq_cliffIntegral
    (f : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (v : Fin 4 → Fin 4 → Cl4)
    (hf : ∀ i j, Integrable (f i j)) :
    ∑ i : Fin 4, ∑ j : Fin 4, (∫ y, f i j y) • v i j =
      cliffIntegral (fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) := by
  rw [cliffIntegral_def]
  have hrepr : ∀ s : Finset (Fin 4),
      ∫ y, cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s =
        ∑ i : Fin 4, ∑ j : Fin 4, (∫ y, f i j y) * cl4Basis.repr (v i j) s := by
    intro s
    have hfun : (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) =
        fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y * cl4Basis.repr (v i j) s := by
      ext y
      rw [cl4Basis_repr_finset_sum_id]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cl4Basis_repr_finset_sum_id]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hf i j).mul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  simp_rw [hrepr, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← cl4Basis.sum_repr (v i j)]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]

private lemma integrable_cl4_repr_sum2
    (f : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ) (v : Fin 4 → Fin 4 → Cl4)
    (hf : ∀ i j, Integrable (f i j)) (s : Finset (Fin 4)) :
    Integrable (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) := by
  have hfun : (fun y ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, f i j y • v i j) s) =
      fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, f i j y * cl4Basis.repr (v i j) s := by
    ext y
    rw [cl4Basis_repr_finset_sum_id]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cl4Basis_repr_finset_sum_id]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, smul_eq_mul]
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hf i j).mul_const _

private lemma sum3_integral_smul_eq_cliffIntegral
    (f : Fin 4 → Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (v : Fin 4 → Fin 4 → Fin 4 → Cl4)
    (hf : ∀ i j k, Integrable (f i j k)) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (∫ y, f i j k y) • v i j k =
      cliffIntegral (fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, f i j k y • v i j k) := by
  rw [cliffIntegral_def]
  have hrepr : ∀ s : Finset (Fin 4),
      ∫ y, cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, f i j k y • v i j k) s =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          (∫ y, f i j k y) * cl4Basis.repr (v i j k) s := by
    intro s
    have hfun : (fun y ↦
        cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, f i j k y • v i j k) s) =
        fun y ↦ ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          f i j k y * cl4Basis.repr (v i j k) s := by
      ext y
      rw [cl4Basis_repr_finset_sum_id]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cl4Basis_repr_finset_sum_id]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cl4Basis_repr_finset_sum_id]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hf i j k).mul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hf i j k).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hf i j k).mul_const _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  simp_rw [hrepr, Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← cl4Basis.sum_repr (v i j k)]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]

private lemma yukawaHouse_inner_factor (t b₁ b₂ m₁ m₂ : EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 4) :
    numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₁ *
        numPropagator 4 1 Fin.elim0 t m₂ * numPropagator 4 (3 / 2) ![i] b₁ m₁ *
        numPropagator 4 (3 / 2) ![j] m₁ m₂ * numPropagator 4 (3 / 2) ![k] m₂ b₂ =
      (numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₂ *
          numPropagator 4 (3 / 2) ![k] m₂ b₂) *
        (numPropagator 4 (3 / 2) ![i] b₁ m₁ * numPropagator 4 (3 / 2) ![j] m₁ m₂ *
          numPropagator 4 1 Fin.elim0 t m₁) := by
  ring

private lemma measurable_yukawaHouse_joint (t b₁ b₂ : EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 4) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t p.1 *
        numPropagator 4 1 Fin.elim0 t p.2 * numPropagator 4 (3 / 2) ![i] b₁ p.1 *
        numPropagator 4 (3 / 2) ![j] p.1 p.2 * numPropagator 4 (3 / 2) ![k] p.2 b₂) :=
  (((((measurable_const.mul
    ((measurable_numPropagator4_pair 1 Fin.elim0).comp
      (measurable_const.prodMk measurable_fst))).mul
    ((measurable_numPropagator4_pair 1 Fin.elim0).comp
      (measurable_const.prodMk measurable_snd))).mul
    ((measurable_numPropagator4_pair (3 / 2) ![i]).comp
      (measurable_const.prodMk measurable_fst))).mul
    ((measurable_numPropagator4_pair (3 / 2) ![j]).comp measurable_id)).mul
    ((measurable_numPropagator4_pair (3 / 2) ![k]).comp
      (measurable_snd.prodMk measurable_const)))

private lemma integrable_yukawaHouse_comp {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) (ht2 : t ≠ b₂) (h12 : b₁ ≠ b₂) (i j k : Fin 4) :
    Integrable (fun m₂ : EuclideanSpace ℝ (Fin 4) ↦
      ∫ m₁ : EuclideanSpace ℝ (Fin 4),
        numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₁ *
          numPropagator 4 1 Fin.elim0 t m₂ * numPropagator 4 (3 / 2) ![i] b₁ m₁ *
          numPropagator 4 (3 / 2) ![j] m₁ m₂ * numPropagator 4 (3 / 2) ![k] m₂ b₂) := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  set C : ℝ := |numPropagator 4 1 Fin.elim0 b₁ b₂| *
    ((Real.pi : ℝ) ^ (2 : ℝ) * chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0 *
      ‖b₁ - t‖⁻¹)
  have hdom := ((star_scalar_dom_integrable_and_integral ht2 ht1 h12.symm).1).const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((measurable_yukawaHouse_joint t b₁ b₂ i j k).stronglyMeasurable.integral_prod_left
      ).aestronglyMeasurable
  · filter_upwards [ae_ne_fin4 t, ae_ne_fin4 b₁, ae_ne_fin4 b₂] with m₂ hm2t hm21 hm22
    simp_rw [yukawaHouse_inner_factor, integral_const_mul, Real.norm_eq_abs, abs_mul]
    have hinner_le :
        |∫ m₁ : EuclideanSpace ℝ (Fin 4),
            numPropagator 4 (3 / 2) ![i] b₁ m₁ * numPropagator 4 (3 / 2) ![j] m₁ m₂ *
              numPropagator 4 1 Fin.elim0 t m₁| ≤
          ((Real.pi : ℝ) ^ (2 : ℝ) *
            chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0) *
            (‖b₁ - t‖⁻¹ * ‖m₂ - t‖⁻¹ * ‖m₂ - b₁‖ ^ (-(2 : ℝ))) := by
      have hd := star_scalar_dom_integrable_and_integral hm21.symm ht1.symm hm2t
      rw [← hd.2]
      refine abs_integral_le_integral_abs.trans
        (integral_mono (integrable_yukawaStar_comp hm21.symm ht1.symm hm2t i j).abs hd.1
          fun m₁ ↦ ?_)
      rw [abs_mul, abs_mul]
      have h3 : 0 ≤ numPropagator 4 1 Fin.elim0 t m₁ := by
        rw [numPropagator_def]; split_ifs <;> positivity
      rw [abs_of_nonneg h3]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (numPropagator4_spin1_abs_le _ _ _ _)
          (numPropagator4_spin1_abs_le _ _ _ _) (abs_nonneg _)
          (by rw [numPropagator_def]; split_ifs <;> positivity)) h3
    have hq_t : |numPropagator 4 1 Fin.elim0 t m₂| = ‖m₂ - t‖ ^ (-(2 : ℝ)) := by
      rw [numPropagator_of_ne 4 1 Fin.elim0 hm2t.symm, Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, hlam, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1; norm_num
    have hq_k : |numPropagator 4 (3 / 2) ![k] m₂ b₂| ≤ numPropagator 4 (3 / 2) Fin.elim0 m₂ b₂ :=
      numPropagator4_spin1_abs_le _ _ _ _
    have hq_k0 : 0 ≤ numPropagator 4 (3 / 2) Fin.elim0 m₂ b₂ := by
      rw [numPropagator_def]; split_ifs <;> positivity
    have hq_tm : numPropagator 4 (3 / 2) Fin.elim0 t m₂ = ‖m₂ - t‖ ^ (-(3 : ℝ)) := by
      rw [numPropagator_of_ne 4 (3 / 2) Fin.elim0 hm2t.symm, Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, hlam]
      congr 1; norm_num
    have hq_b1m : numPropagator 4 1 Fin.elim0 b₁ m₂ = ‖m₂ - b₁‖ ^ (-(2 : ℝ)) := by
      rw [numPropagator_of_ne 4 1 Fin.elim0 hm21.symm, Fin.prod_univ_zero, one_mul,
        Nat.cast_zero, add_zero, hlam]
      congr 1; norm_num
    have hmt_pow : ‖m₂ - t‖ ^ (-(2 : ℝ)) * ‖m₂ - t‖⁻¹ = ‖m₂ - t‖ ^ (-(3 : ℝ)) := by
      have hm2t_pos : 0 < ‖m₂ - t‖ := norm_sub_pos_iff.mpr hm2t
      rw [← Real.rpow_neg_one ‖m₂ - t‖, ← Real.rpow_add hm2t_pos]
      congr 1; norm_num
    calc
      |numPropagator 4 1 Fin.elim0 b₁ b₂| * |numPropagator 4 1 Fin.elim0 t m₂| *
          |numPropagator 4 (3 / 2) ![k] m₂ b₂| *
          |∫ m₁, numPropagator 4 (3 / 2) ![i] b₁ m₁ * numPropagator 4 (3 / 2) ![j] m₁ m₂ *
            numPropagator 4 1 Fin.elim0 t m₁|
        ≤ |numPropagator 4 1 Fin.elim0 b₁ b₂| * ‖m₂ - t‖ ^ (-(2 : ℝ)) *
            numPropagator 4 (3 / 2) Fin.elim0 m₂ b₂ *
            (((Real.pi : ℝ) ^ (2 : ℝ) *
              chainConvolutionCoeff (lambdaDim 4) (3 / 2) (3 / 2) 0 0) *
              (‖b₁ - t‖⁻¹ * ‖m₂ - t‖⁻¹ * ‖m₂ - b₁‖ ^ (-(2 : ℝ)))) := by
          rw [hq_t]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hq_k (mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg (norm_nonneg _) _)))
            hinner_le (abs_nonneg _)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) hq_k0)
      _ = C * ((‖m₂ - t‖ ^ (-(2 : ℝ)) * ‖m₂ - t‖⁻¹) *
            numPropagator 4 (3 / 2) Fin.elim0 m₂ b₂ * ‖m₂ - b₁‖ ^ (-(2 : ℝ))) := by
          simp only [C]; ring
      _ = C * (numPropagator 4 (3 / 2) Fin.elim0 t m₂ *
            numPropagator 4 (3 / 2) Fin.elim0 m₂ b₂ *
            numPropagator 4 1 Fin.elim0 b₁ m₂) := by
          rw [hmt_pow, hq_tm, hq_b1m]

private lemma yukawaHouse_integrand_pointwise (t b₁ b₂ m₂ : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        (∫ m₁ : EuclideanSpace ℝ (Fin 4),
          numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₁ *
            numPropagator 4 1 Fin.elim0 t m₂ * numPropagator 4 (3 / 2) ![i] b₁ m₁ *
            numPropagator 4 (3 / 2) ![j] m₁ m₂ * numPropagator 4 (3 / 2) ![k] m₂ b₂) •
        (gammaMat 4 i * gammaMat 4 j * gammaMat 4 k) =
      (numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₂ *
          (Real.pi : ℝ) ^ (2 : ℝ)) •
        (yukawaStarIntegral b₁ m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂) := by
  have hpi : (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [yukawaStarIntegral_def, smul_mul_assoc, smul_smul,
    mul_assoc (numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₂),
    hpi, mul_one, spinHalfPropagator_eq_sum_gammaMat, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_smul_comm, smul_smul]
  congr 1
  simp_rw [yukawaHouse_inner_factor, integral_const_mul]
  ring

private lemma yukawaHouseIntegral_eq_cliffIntegral {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) (ht2 : t ≠ b₂) (h12 : b₁ ≠ b₂) :
    yukawaHouseIntegral t b₁ b₂ =
      (Real.pi : ℝ) ^ (-(4 : ℝ)) •
        cliffIntegral (fun m₂ ↦
          (numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₂ *
              (Real.pi : ℝ) ^ (2 : ℝ)) •
            (yukawaStarIntegral b₁ m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂)) := by
  unfold yukawaHouseIntegral
  congr 1
  rw [sum3_integral_smul_eq_cliffIntegral _ _
    (fun i j k ↦ integrable_yukawaHouse_comp ht1 ht2 h12 i j k)]
  exact cliffIntegral_congr_ae (ae_of_all _ (yukawaHouse_integrand_pointwise t b₁ b₂))

private lemma yukawaHouse_inner_reduction_ae {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) :
    ∀ᵐ m₂ : EuclideanSpace ℝ (Fin 4),
      (numPropagator 4 1 Fin.elim0 b₁ b₂ * numPropagator 4 1 Fin.elim0 t m₂ *
          (Real.pi : ℝ) ^ (2 : ℝ)) •
        (yukawaStarIntegral b₁ m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂) =
      (numPropagator 4 1 Fin.elim0 b₁ b₂ * (Real.pi : ℝ) ^ (2 : ℝ)) •
        (spinHalfPropagator 4 (1 / 2) t b₁ *
          (numPropagator 4 1 Fin.elim0 b₁ m₂ •
            (spinHalfPropagator 4 (3 / 2) m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂))) := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  filter_upwards [ae_ne_fin4 t, ae_ne_fin4 b₁] with m₂ hm2t hm21
  rw [yukawa_starTriangle_identity hm21.symm ht1.symm hm2t]
  have hcomb_prop : numPropagator 4 1 Fin.elim0 t m₂ • spinHalfPropagator 4 (1 / 2) m₂ t =
      spinHalfPropagator 4 (3 / 2) m₂ t := by
    rw [spinHalfPropagator_def, spinHalfPropagator_def,
      numPropagator_of_ne 4 1 Fin.elim0 hm2t.symm, Fin.prod_univ_zero, one_mul]
    simp only [Nat.cast_zero, add_zero, hlam, smul_smul]
    rw [← Real.rpow_add (norm_sub_pos_iff.mpr hm2t)]
    congr 2; norm_num
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [← hcomb_prop]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1; ring

private lemma integrable_yukawaHouse_outer_star {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) (ht2 : t ≠ b₂) (h12 : b₁ ≠ b₂) (s : Finset (Fin 4)) :
    Integrable (fun m₂ : EuclideanSpace ℝ (Fin 4) ↦
      cl4Basis.repr (numPropagator 4 1 Fin.elim0 b₁ m₂ •
        (spinHalfPropagator 4 (3 / 2) m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂)) s) := by
  have hfun : (fun m₂ ↦ cl4Basis.repr (numPropagator 4 1 Fin.elim0 b₁ m₂ •
      (spinHalfPropagator 4 (3 / 2) m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂)) s) =
      fun m₂ ↦ cl4Basis.repr (∑ i : Fin 4, ∑ j : Fin 4,
        (numPropagator 4 (3 / 2) ![i] t m₂ * numPropagator 4 (3 / 2) ![j] m₂ b₂ *
          numPropagator 4 1 Fin.elim0 b₁ m₂) • (gammaMat 4 i * gammaMat 4 j)) s := by
    ext m₂
    exact congrArg (fun x ↦ cl4Basis.repr x s) (yukawaStarIntegrand_eq_sum t b₂ b₁ m₂).symm
  rw [hfun]
  exact integrable_cl4_repr_sum2 _ _
    (fun i j ↦ integrable_yukawaStar_comp ht2 ht1 h12.symm i j) s

private lemma cliffIntegral_yukawaHouse_outer_star {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) (ht2 : t ≠ b₂) (h12 : b₁ ≠ b₂) :
    cliffIntegral (fun m₂ ↦ numPropagator 4 1 Fin.elim0 b₁ m₂ •
        (spinHalfPropagator 4 (3 / 2) m₂ t * spinHalfPropagator 4 (3 / 2) b₂ m₂)) =
      (Real.pi : ℝ) ^ (2 : ℝ) • yukawaStarIntegral t b₂ b₁ := by
  have hpi : (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [yukawaStarIntegral_def, smul_smul, hpi, one_smul,
    sum2_integral_smul_eq_cliffIntegral _ _
      (fun i j ↦ integrable_yukawaStar_comp ht2 ht1 h12.symm i j)]
  exact cliffIntegral_congr_ae (ae_of_all _ fun m₂ ↦ (yukawaStarIntegrand_eq_sum t b₂ b₁ m₂).symm)

/-- Right graphical reduction identity of `fig:Y4ids2` (`Y4ids2.pdf`, `gft2.tex:2099--2101`):
two applications of 4D Yukawa star-triangle uniqueness (`yukawa_starTriangle_identity`) together
with the double-line identity (`diracSlash_mul_neg`) reduce the 5-vertex house subgraph on
pairwise distinct `(t, b₁, b₂)` to `- Q^\emptyset_1(t, b₁) Q^\emptyset_1(t, b₂) S_{3/2}(b₂, b₁)`.
-/
theorem y4ids2_right_house_reduction {t b₁ b₂ : EuclideanSpace ℝ (Fin 4)}
    (ht1 : t ≠ b₁) (ht2 : t ≠ b₂) (h12 : b₁ ≠ b₂) :
    yukawaHouseIntegral t b₁ b₂ =
      -(numPropagator 4 1 Fin.elim0 t b₁ * numPropagator 4 1 Fin.elim0 t b₂) •
        spinHalfPropagator 4 (3 / 2) b₂ b₁ := by
  have hlam : lambdaDim 4 = 1 := by rw [lambdaDim_def]; norm_num
  have hL := cliffIntegral_map_linear (LinearMap.mulLeft ℝ (spinHalfPropagator 4 (1 / 2) t b₁)) _
    (integrable_yukawaHouse_outer_star ht1 ht2 h12)
  simp only [LinearMap.mulLeft_apply] at hL
  rw [yukawaHouseIntegral_eq_cliffIntegral ht1 ht2 h12,
    cliffIntegral_congr_ae (yukawaHouse_inner_reduction_ae ht1), cliffIntegral_smul,
    hL, cliffIntegral_yukawaHouse_outer_star ht1 ht2 h12,
    yukawa_starTriangle_identity ht2 ht1 h12.symm]
  have hpi4 : (Real.pi : ℝ) ^ (-(4 : ℝ)) *
      (numPropagator 4 1 Fin.elim0 b₁ b₂ * (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (2 : ℝ)) =
      numPropagator 4 1 Fin.elim0 b₁ b₂ := by
    have hp : (Real.pi : ℝ) ^ (-(4 : ℝ)) * (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (2 : ℝ) =
        1 := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]; norm_num
    calc
      _ = numPropagator 4 1 Fin.elim0 b₁ b₂ *
          ((Real.pi : ℝ) ^ (-(4 : ℝ)) * (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (2 : ℝ)) := by
            ring
      _ = _ := by rw [hp, mul_one]
  have hdouble : spinHalfPropagator 4 (1 / 2) t b₁ * spinHalfPropagator 4 (1 / 2) b₁ t =
      -(numPropagator 4 1 Fin.elim0 t b₁) • (1 : Cl4) := by
    rw [spinHalfPropagator_def, spinHalfPropagator_def,
      smul_mul_smul_comm, ← diracSlash_sub, ← diracSlash_sub,
      show diracSlash 4 (b₁ - t) = -diracSlash 4 (t - b₁) by
        rw [show b₁ - t = (-1 : ℝ) • (t - b₁) by simp, diracSlash_smul]; simp,
      diracSlash_mul_neg, smul_neg, Algebra.algebraMap_eq_smul_one, smul_smul, ← neg_smul,
      numPropagator_of_ne 4 1 Fin.elim0 ht1, Fin.prod_univ_zero, one_mul]
    simp only [Nat.cast_zero, add_zero, hlam, norm_sub_rev b₁ t]
    have hnt1 : 0 < ‖t - b₁‖ := norm_sub_pos_iff.mpr ht1
    congr 1; congr 1
    rw [← Real.rpow_natCast ‖t - b₁‖ 2, ← Real.rpow_add hnt1, ← Real.rpow_add hnt1]
    congr 1; norm_num
  have hcomb_b : numPropagator 4 1 Fin.elim0 b₁ b₂ • spinHalfPropagator 4 (1 / 2) b₂ b₁ =
      spinHalfPropagator 4 (3 / 2) b₂ b₁ := by
    rw [spinHalfPropagator_def, spinHalfPropagator_def,
      numPropagator_of_ne 4 1 Fin.elim0 h12, Fin.prod_univ_zero, one_mul]
    simp only [Nat.cast_zero, add_zero, hlam, smul_smul]
    rw [← Real.rpow_add (norm_sub_pos_iff.mpr h12.symm)]
    congr 2; norm_num
  simp only [mul_smul_comm, smul_smul, ← mul_assoc]
  rw [hdouble, smul_mul_assoc, one_mul, smul_smul]
  rw [show (Real.pi : ℝ) ^ (-(4 : ℝ)) *
      numPropagator 4 1 Fin.elim0 b₁ b₂ * (Real.pi : ℝ) ^ (2 : ℝ) *
      (Real.pi : ℝ) ^ (2 : ℝ) * numPropagator 4 1 Fin.elim0 t b₂ *
      -numPropagator 4 1 Fin.elim0 t b₁ =
    -(numPropagator 4 1 Fin.elim0 t b₁ * numPropagator 4 1 Fin.elim0 t b₂) *
      numPropagator 4 1 Fin.elim0 b₁ b₂ by
    calc
      _ = ((Real.pi : ℝ) ^ (-(4 : ℝ)) * (numPropagator 4 1 Fin.elim0 b₁ b₂ *
            (Real.pi : ℝ) ^ (2 : ℝ) * (Real.pi : ℝ) ^ (2 : ℝ))) *
          (-(numPropagator 4 1 Fin.elim0 t b₁ * numPropagator 4 1 Fin.elim0 t b₂)) := by ring
      _ = _ := by rw [hpi4]; ring]
  rw [← smul_smul, hcomb_b]

end Papers.arxiv_2504_05850
end
