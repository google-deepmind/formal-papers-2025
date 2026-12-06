/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Gayathri Memana, "Szegő-Type Limit
   Theorem in the Drury-Arveson space", arXiv:2508.00708 (v1), https://arxiv.org/abs/2508.00708.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00708.ArvesonExtension
public import Papers.arxiv_2508_00708.FolnerSzego

/-!
# Szegő-Type Limit Theorem in the Drury–Arveson Space

This module formalizes Section 3 and the main theorem (Theorem 1.1) of Arya
Gayathri Memana, *Szegő-Type Limit Theorem in the Drury-Arveson Space* (`arXiv:2508.00708`).

## Main declarations

* `Papers.arxiv_2508_00708.isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra`: Proposition 3.1,
  proving that the degree projections $\{P_N\}_{N \ge 0}$ form a Følner sequence for the
  Toeplitz $C^*$-algebra $\mathcal{T}_d$.
* `Papers.arxiv_2508_00708.tendsto_chiN_of_mem_compactTwoSidedIdeal`: Proposition 3.3, proving
  $\lim_{N \to \infty} \chi_N(K) = 0$ for every compact operator $K$.
* `Papers.arxiv_2508_00708.chiN_star_daShiftMulti_mul_daShiftMulti_eq_zero`: Proposition 3.4,
  proving $\chi_N((S^\alpha)^* S^\beta) = 0$ for $\alpha \ne \beta$.
* `Papers.arxiv_2508_00708.tendsto_chiN_star_daShiftMulti_mul_self`: Proposition 3.7, proving
  $\lim_{N \to \infty} \chi_N((S^\alpha)^* S^\alpha) =
  \frac{(d - 1)!\,\alpha!}{(d - 1 + |\alpha|)!}$.
* `Papers.arxiv_2508_00708.tendsto_chiN_sum_shiftStar_mul_shift_add_compact`: Corollary 3.8,
  computing $\lim_{N \to \infty} \chi_N(\sum_{m=1}^n c_m (S^{\alpha_m})^* S^{\beta_m} + K)$.
* `Papers.arxiv_2508_00708.toeplitzLimitState`,
  `Papers.arxiv_2508_00708.tendsto_chiN_eq_toeplitzLimitState`: Proposition 3.9, constructing
  the weak$^*$ limit state $\chi(T) = \lim_{N \to \infty} \chi_N(T) =
  \int_{\partial\mathbb{B}_d} \pi(T)\,d\sigma$.
* `Papers.arxiv_2508_00708.isSzegoPair_degreeSubspace_toeplitzCStarAlgebra`,
  `Papers.arxiv_2508_00708.tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral`:
  Theorem 1.1, proving that $(\{P_N\}, \chi)$ is a Szegő pair for $\mathcal{T}_d$ and
  establishing the Szegő eigenvalue distribution limit for positive Toeplitz-like operators
  $T \in \mathcal{T}_d$.

## Source correspondence

* `main.tex` (`arXiv:2508.00708`):
  * Section 3, Proposition 3.1:
    `isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra`.
  * Section 3, Proposition 3.3:
    `tendsto_chiN_of_mem_compactTwoSidedIdeal`.
  * Section 3, Proposition 3.4: `chiN_star_daShiftMulti_mul_daShiftMulti_eq_zero`.
  * Section 3, Proposition 3.7: `tendsto_chiN_star_daShiftMulti_mul_self`.
  * Section 3, Corollary 3.8: `tendsto_chiN_sum_shiftStar_mul_shift_add_compact`.
  * Section 3, Proposition 3.9: `toeplitzLimitState`, `toeplitzLimitState_one`,
    `tendsto_chiN_eq_toeplitzLimitState`.
  * Section 1 & Section 3, Theorem 1.1:
    `isSzegoPair_degreeSubspace_toeplitzCStarAlgebra`,
    `gnsSpectralMeasure_toeplitzLimitState_eq_map`,
    `tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral`.

## Formalization notes

See `Papers/arxiv_2508_00708/Errata.lean` and `README.md#formalization-notes` regarding the
domain of test functions $g$ in Theorem 1.1 and the normalization exponent in Corollary 3.10.
-/

public section

open Filter Finset MeasureTheory Metric Set Submodule Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal lp

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

namespace Papers.arxiv_2508_00708

open scoped Papers.arxiv_2508_00708

private instance instFiniteDimensionalDegreeSubspace' (d N : ℕ) :
    FiniteDimensional ℂ (degreeSubspace d N) :=
  finiteDimensional_degreeSubspace d N

private instance instCompleteSpaceDegreeSubspace' (d N : ℕ) :
    CompleteSpace (degreeSubspace d N) :=
  FiniteDimensional.completeSpace ℂ _

private instance instHasOrthogonalProjectionDegreeSubspace' (d N : ℕ) :
    (degreeSubspace d N).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (degreeSubspace d N)

/-! ### 1. Følner Sequence Property for $\mathcal{T}_d$ (Proposition 3.1) -/

private theorem subspaceProj_degreeSubspace_eq (d N : ℕ) :
    subspaceProj (degreeSubspace d) N = degreeProj d N := by
  rw [subspaceProj_def, degreeProj_def]

private theorem subspaceRank_degreeSubspace_eq (d N : ℕ) [NeZero d] :
    subspaceRank (degreeSubspace d) N = Nat.choose (N + d) d :=
  finrank_degreeSubspace N

private theorem hilbertSchmidtNorm_degreeProj (d N : ℕ) [NeZero d] :
    (degreeProj d N).hilbertSchmidtNorm = Real.sqrt (Nat.choose (N + d) d : ℝ) := by
  rw [← subspaceProj_degreeSubspace_eq, hilbertSchmidtNorm_subspaceProj,
    subspaceRank_degreeSubspace_eq]

private theorem hilbertSchmidtNorm_degreeProj_pos (d N : ℕ) [NeZero d] :
    0 < (degreeProj d N).hilbertSchmidtNorm := by
  rw [hilbertSchmidtNorm_degreeProj]
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left d N)))

/-- Action of $(I - P_N) S_i P_N$ on the orthonormal basis $e_w$ of $H_d^2$: it vanishes unless
$|w| = N$, in which case it sends $e_w \mapsto \sqrt{\frac{w_i + 1}{N + 1}}\,e_{w + \epsilon_i}$. -/
private theorem one_sub_degreeProj_mul_daShift_mul_degreeProj_apply_basis (d N : ℕ) (i : Fin d)
    (w : MultiIndex d) :
    ((1 - degreeProj d N) * daShift i * degreeProj d N) (daBasis d w) =
      if multiWeight w = N then
        ((Real.sqrt ((w i + 1 : ℝ) / (N + 1 : ℝ)) : ℂ)) • daBasis d (w + basisIndex i)
      else 0 := by
  change (1 - degreeProj d N) (daShift i (degreeProj d N (daBasis d w))) = _
  by_cases hgt : N < multiWeight w
  · have hne : multiWeight w ≠ N := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), degreeProj_apply_basis_of_gt hgt,
      map_zero, map_zero]
  · have hle : multiWeight w ≤ N := by omega
    rw [degreeProj_apply_basis_of_le hle, daShift_apply_basis]
    simp only [map_smul, sub_apply, one_apply_eq_self]
    by_cases heq : multiWeight w = N
    · rw [ite_eq_left_iff.mpr (fun h => absurd heq h)]
      have hgt' : N < multiWeight (w + basisIndex i) := by
        rw [multiWeight_add, multiWeight_basisIndex]
        omega
      rw [degreeProj_apply_basis_of_gt hgt', sub_zero, heq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      have hle' : multiWeight (w + basisIndex i) ≤ N := by
        rw [multiWeight_add, multiWeight_basisIndex]
        omega
      rw [degreeProj_apply_basis_of_le hle', sub_self, smul_zero]

/-- $(I - P_N) S_i^* P_N = 0$ for every $N \ge 0$ because $S_i^*$ maps $H_N$ into $H_N$. -/
private theorem one_sub_degreeProj_mul_star_daShift_mul_degreeProj_eq_zero (d N : ℕ) (i : Fin d) :
    (1 - degreeProj d N) * star (daShift i) * degreeProj d N = 0 := by
  apply ext_daBasis
  intro w
  change (1 - degreeProj d N) (star (daShift i) (degreeProj d N (daBasis d w))) = 0
  by_cases hgt : N < multiWeight w
  · rw [degreeProj_apply_basis_of_gt hgt, map_zero, map_zero]
  · have hle : multiWeight w ≤ N := by omega
    rw [degreeProj_apply_basis_of_le hle, star_daShift_apply_basis]
    split_ifs with hwi
    · simp
    · simp only [map_smul, sub_apply, one_apply_eq_self]
      have hle' : multiWeight (w - basisIndex i) ≤ N := by
        have hsub : multiWeight (w - basisIndex i) + 1 = multiWeight w := by
          have heq : w - basisIndex i + basisIndex i = w := by
            ext j
            by_cases hj : j = i
            · subst hj; simp only [Pi.add_apply, Pi.sub_apply, basisIndex_self]; omega
            · simp [basisIndex_of_ne hj]
          calc
            multiWeight (w - basisIndex i) + 1
              = multiWeight (w - basisIndex i) + multiWeight (basisIndex i) := by
                  rw [multiWeight_basisIndex]
            _ = multiWeight (w - basisIndex i + basisIndex i) := (multiWeight_add _ _).symm
            _ = multiWeight w := by rw [heq]
        omega
      rw [degreeProj_apply_basis_of_le hle', sub_self, smul_zero]

/-- Hilbert–Schmidt bound `‖(I - P_N) S_i P_N‖₂² ≤ binom(N + d - 1, d - 1)` from Proposition 3.1. -/
private theorem hilbertSchmidtNorm_sq_one_sub_degreeProj_mul_daShift (d N : ℕ) [NeZero d]
    (i : Fin d) :
    ((1 - degreeProj d N) * daShift i * degreeProj d N).hilbertSchmidtNorm ^ 2 ≤
      (Nat.choose (N + d - 1) (d - 1) : ℝ) := by
  let Z : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    (1 - degreeProj d N) * daShift i * degreeProj d N
  have hnorm_w :
      ∀ w : MultiIndex d,
        ‖Z (daBasis d w)‖ ^ 2 =
          if w ∈ multiIndexWeightFinset d N then (w i + 1 : ℝ) / (N + 1 : ℝ) else 0 := by
    intro w
    dsimp only [Z]
    rw [one_sub_degreeProj_mul_daShift_mul_degreeProj_apply_basis]
    split_ifs with hw1 hw2 hw2
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_daBasis,
        mul_one, Real.sq_sqrt (by positivity)]
    · exact False.elim (hw2 (mem_multiIndexWeightFinset.mpr hw1))
    · exact False.elim (hw1 (mem_multiIndexWeightFinset.mp hw2))
    · simp
  have hsum_fin :
      ∑' w : MultiIndex d, ‖Z (daBasis d w)‖ ^ 2 =
        ∑ w ∈ multiIndexWeightFinset d N, ((w i + 1 : ℝ) / (N + 1 : ℝ)) := by
    simp_rw [hnorm_w]
    rw [tsum_eq_sum (s := multiIndexWeightFinset d N) fun w hw =>
      ite_eq_right_iff.mpr fun h => absurd h hw]
    exact Finset.sum_congr rfl fun w hw => ite_eq_left_iff.mpr fun h => absurd hw h
  have hsq : Z.hilbertSchmidtNorm ^ 2 = ∑' w : MultiIndex d, ‖Z (daBasis d w)‖ ^ 2 := by
    rw [Z.sq_hilbertSchmidtNorm (daHilbertBasis d), ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hterm :
        ∀ w : MultiIndex d,
          ‖Z (daHilbertBasis d w)‖ₑ ^ 2 = ENNReal.ofReal (‖Z (daBasis d w)‖ ^ 2) := by
      intro w
      rw [daHilbertBasis_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [hterm]
    have hsumm : Summable (fun w : MultiIndex d => ‖Z (daBasis d w)‖ ^ 2) := by
      simp_rw [hnorm_w]
      exact summable_of_ne_finset_zero fun w hw => ite_eq_right_iff.mpr fun h => absurd h hw
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)]
  rw [hsq, hsum_fin]
  calc
    ∑ w ∈ multiIndexWeightFinset d N, ((w i + 1 : ℝ) / (N + 1 : ℝ))
      ≤ ∑ _w ∈ multiIndexWeightFinset d N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwN : multiWeight w = N := mem_multiIndexWeightFinset.mp hw
          have hle : (w i + 1 : ℝ) ≤ (N + 1 : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (hwN ▸ coord_le_multiWeight w i) 1
          exact (div_le_one (by positivity)).mpr hle
    _ = (Nat.choose (N + d - 1) (d - 1) : ℝ) := by
          simp [card_multiIndexWeightFinset]

private theorem tendsto_folnerRatio_daShift (d : ℕ) [NeZero d] (i : Fin d) :
    Tendsto
      (fun N : ℕ =>
        ((1 - degreeProj d N) * daShift i * degreeProj d N).hilbertSchmidtNorm /
          (degreeProj d N).hilbertSchmidtNorm)
      atTop (nhds 0) := by
  have hsq_lim :
      Tendsto
        (fun N : ℕ =>
          (((1 - degreeProj d N) * daShift i * degreeProj d N).hilbertSchmidtNorm /
            (degreeProj d N).hilbertSchmidtNorm) ^ 2)
        atTop (nhds 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun N => ?_) (folner_ratio_tendsto_zero (d := d))
    rw [div_pow, hilbertSchmidtNorm_degreeProj,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right
      (hilbertSchmidtNorm_sq_one_sub_degreeProj_mul_daShift d N i) (Nat.cast_nonneg _)
  have hsqrt := hsq_lim.sqrt
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N => Real.sqrt_sq (div_nonneg
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))

private theorem tendsto_folnerRatio_star_daShift (d : ℕ) (i : Fin d) :
    Tendsto
      (fun N : ℕ =>
        ((1 - degreeProj d N) * star (daShift i) * degreeProj d N).hilbertSchmidtNorm /
          (degreeProj d N).hilbertSchmidtNorm)
      atTop (nhds 0) := by
  refine tendsto_const_nhds.congr fun N => ?_
  rw [one_sub_degreeProj_mul_star_daShift_mul_degreeProj_eq_zero,
    ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_div]

private theorem hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top (d N : ℕ)
    (A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    ((1 - degreeProj d N) * A * degreeProj d N).hilbertSchmidtEnergy (daHilbertBasis d) ≠ ⊤ := by
  let bN := stdOrthonormalBasis ℂ (degreeSubspace d N)
  let Z : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    (1 - degreeProj d N) * A * degreeProj d N
  have hZ_fac : Z = (Z ∘L (degreeSubspace d N).subtypeL) ∘L
      (degreeSubspace d N).orthogonalProjectionOnto := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (1 - degreeProj d N) (A (degreeProj d N x)) =
      (1 - degreeProj d N) (A (degreeProj d N ((degreeSubspace d N).orthogonalProjectionOnto x :
        DruryArvesonSpace d)))
    rw [← (degreeSubspace d N).starProjection_apply x, ← degreeProj_def]
    have hP2 : degreeProj d N (degreeProj d N x) = degreeProj d N x := by
      rw [degreeProj_def, ← subspaceProj_def]
      exact congr_fun (congr_arg DFunLike.coe
        (subspaceProj_mul_self (degreeSubspace d) N)) x
    rw [hP2]
  have hfin_left :
      (Z ∘L (degreeSubspace d N).subtypeL).hilbertSchmidtEnergy bN.toHilbertBasis ≠ ⊤ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top
  change Z.hilbertSchmidtEnergy (daHilbertBasis d) ≠ ⊤
  rw [hZ_fac]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hfin_left (ENNReal.pow_ne_top ENNReal.coe_ne_top))
    (ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right
      (Z ∘L (degreeSubspace d N).subtypeL)
      (degreeSubspace d N).orthogonalProjectionOnto
      (daHilbertBasis d) bN.toHilbertBasis)

private theorem opNorm_one_sub_degreeProj_le (d N : ℕ) :
    ‖(1 - degreeProj d N : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)‖ ≤ 1 := by
  rw [degreeProj_def, ← Submodule.starProjection_orthogonal']
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (degreeSubspace d N)ᗮ.norm_starProjection_apply_le x

private theorem opNorm_degreeProj_le (d N : ℕ) :
    ‖degreeProj d N‖ ≤ 1 := by
  rw [degreeProj_def]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact (degreeSubspace d N).norm_starProjection_apply_le x

/-- The closed unital $*$-subalgebra of operators $A \in \mathcal{B}(H_d^2)$ satisfying the
asymptotic Følner condition for both $A$ and $A^*$ (steps (a), (b), (c) of Proposition 3.1). -/
private noncomputable def folnerStarSubalgebra (d : ℕ) [NeZero d] :
    StarSubalgebra ℂ (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) where
  carrier :=
    {A | Tendsto
          (fun N : ℕ =>
            ((1 - degreeProj d N) * A * degreeProj d N).hilbertSchmidtNorm /
              (degreeProj d N).hilbertSchmidtNorm)
          atTop (nhds 0) ∧
        Tendsto
          (fun N : ℕ =>
            ((1 - degreeProj d N) * star A * degreeProj d N).hilbertSchmidtNorm /
              (degreeProj d N).hilbertSchmidtNorm)
          atTop (nhds 0)}
  mul_mem' {A B} hA hB := by
    have hstep :
        ∀ X Y : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * X * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) →
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * Y * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) →
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * (X * Y) * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) := by
      intro X Y hX hY
      have hsum_lim :
          Tendsto
            (fun N : ℕ =>
              ‖X‖ * (((1 - degreeProj d N) * Y * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm) +
              (((1 - degreeProj d N) * X * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm) * ‖Y‖)
            atTop (nhds (‖X‖ * 0 + 0 * ‖Y‖)) :=
        (hY.const_mul ‖X‖).add (hX.mul_const ‖Y‖)
      rw [mul_zero, zero_mul, add_zero] at hsum_lim
      refine squeeze_zero (fun _ => div_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (fun N => ?_) hsum_lim
      let P := degreeProj d N
      let T₁ : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
        ((1 - P) * X) * ((1 - P) * Y * P)
      let T₂ : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
        ((1 - P) * X * P) * (Y * P)
      have hdecomp : (1 - P) * (X * Y) * P = T₁ + T₂ := by
        dsimp only [T₁, T₂]
        ext v
        simp [map_sub]
      have hT₁_fin : T₁.hilbertSchmidtEnergy (daHilbertBasis d) ≠ ⊤ := by
        have hT₁_eq : T₁ = (1 - P) * (X * (1 - P) * Y) * P := by
          simp only [T₁, mul_assoc]
        rw [hT₁_eq]
        exact hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top d N (X * (1 - P) * Y)
      have hT₁_le : T₁.hilbertSchmidtNorm ≤ ‖X‖ * ((1 - P) * Y * P).hilbertSchmidtNorm := by
        calc
          T₁.hilbertSchmidtNorm
            = (((1 - P) * X) ∘SL ((1 - P) * Y * P) ∘SL
                (ContinuousLinearMap.id ℂ _)).hilbertSchmidtNorm := rfl
          _ ≤ ‖(1 - P) * X‖ * ((1 - P) * Y * P).hilbertSchmidtNorm *
                ‖ContinuousLinearMap.id ℂ (DruryArvesonSpace d)‖ :=
              ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
                ((1 - P) * X) ((1 - P) * Y * P) (ContinuousLinearMap.id ℂ _)
                (daHilbertBasis d) (hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top d N Y)
          _ ≤ (‖1 - P‖ * ‖X‖) * ((1 - P) * Y * P).hilbertSchmidtNorm * 1 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                ContinuousLinearMap.norm_id_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          _ ≤ (1 * ‖X‖) * ((1 - P) * Y * P).hilbertSchmidtNorm * 1 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (opNorm_one_sub_degreeProj_le d N) (norm_nonneg _))
                  (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                zero_le_one
          _ = ‖X‖ * ((1 - P) * Y * P).hilbertSchmidtNorm := by ring
      have hT₂_le : T₂.hilbertSchmidtNorm ≤ ((1 - P) * X * P).hilbertSchmidtNorm * ‖Y‖ := by
        calc
          T₂.hilbertSchmidtNorm
            = ((ContinuousLinearMap.id ℂ _) ∘SL ((1 - P) * X * P) ∘SL (Y * P)).hilbertSchmidtNorm :=
              rfl
          _ ≤ ‖ContinuousLinearMap.id ℂ (DruryArvesonSpace d)‖ *
                ((1 - P) * X * P).hilbertSchmidtNorm * ‖Y * P‖ :=
              ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
                (ContinuousLinearMap.id ℂ _) ((1 - P) * X * P) (Y * P)
                (daHilbertBasis d) (hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top d N X)
          _ ≤ 1 * ((1 - P) * X * P).hilbertSchmidtNorm * (‖Y‖ * ‖P‖) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le
                  (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
                (mul_nonneg zero_le_one (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          _ ≤ 1 * ((1 - P) * X * P).hilbertSchmidtNorm * (‖Y‖ * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (opNorm_degreeProj_le d N) (norm_nonneg _))
                (mul_nonneg zero_le_one (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          _ = ((1 - P) * X * P).hilbertSchmidtNorm * ‖Y‖ := by ring
      rw [hdecomp, div_le_iff₀ (hilbertSchmidtNorm_degreeProj_pos d N)]
      calc
        (T₁ + T₂).hilbertSchmidtNorm
          ≤ T₁.hilbertSchmidtNorm + T₂.hilbertSchmidtNorm :=
            T₁.hilbertSchmidtNorm_add_le T₂ (daHilbertBasis d) hT₁_fin
        _ ≤ ‖X‖ * ((1 - P) * Y * P).hilbertSchmidtNorm +
              ((1 - P) * X * P).hilbertSchmidtNorm * ‖Y‖ := add_le_add hT₁_le hT₂_le
        _ = (‖X‖ * (((1 - P) * Y * P).hilbertSchmidtNorm / P.hilbertSchmidtNorm) +
              (((1 - P) * X * P).hilbertSchmidtNorm / P.hilbertSchmidtNorm) * ‖Y‖) *
              P.hilbertSchmidtNorm := by
            have hP_ne : P.hilbertSchmidtNorm ≠ 0 := (hilbertSchmidtNorm_degreeProj_pos d N).ne'
            field_simp [hP_ne]
    refine ⟨hstep A B hA.1 hB.1, ?_⟩
    rw [star_mul]
    exact hstep (star B) (star A) hB.2 hA.2
  one_mem' := by
    have h0 :
        Tendsto
          (fun N : ℕ =>
            ((1 - degreeProj d N) * (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) *
              degreeProj d N).hilbertSchmidtNorm /
              (degreeProj d N).hilbertSchmidtNorm)
          atTop (nhds 0) := by
      refine tendsto_const_nhds.congr fun N => ?_
      have hzero : (1 - degreeProj d N) * (1 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) *
          degreeProj d N = 0 := by
        rw [mul_one]
        refine ContinuousLinearMap.ext fun x => ?_
        rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero,
          degreeProj_def, ← subspaceProj_def]
        exact (congr_fun (congr_arg DFunLike.coe
          (subspaceProj_mul_self (degreeSubspace d) N)) x).symm
      rw [hzero, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_div]
    exact ⟨h0, by simpa only [star_one] using h0⟩
  add_mem' {A B} hA hB := by
    have hstep :
        ∀ X Y : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * X * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) →
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * Y * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) →
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * (X + Y) * degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) := by
      intro X Y hX hY
      have hsum_lim := hX.add hY
      rw [add_zero] at hsum_lim
      refine squeeze_zero (fun _ => div_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (fun N => ?_) hsum_lim
      let P := degreeProj d N
      have hdecomp : (1 - P) * (X + Y) * P = (1 - P) * X * P + (1 - P) * Y * P := by
        rw [mul_add, add_mul]
      rw [hdecomp, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      exact ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ (daHilbertBasis d)
        (hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top d N X)
    refine ⟨hstep A B hA.1 hB.1, ?_⟩
    rw [star_add]
    exact hstep (star A) (star B) hA.2 hB.2
  zero_mem' := by
    have h0 :
        Tendsto
          (fun N : ℕ =>
            ((1 - degreeProj d N) * (0 : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) *
              degreeProj d N).hilbertSchmidtNorm /
              (degreeProj d N).hilbertSchmidtNorm)
          atTop (nhds 0) := by
      refine tendsto_const_nhds.congr fun N => ?_
      simp [ContinuousLinearMap.hilbertSchmidtNorm_zero]
    exact ⟨h0, by simpa only [star_zero] using h0⟩
  algebraMap_mem' c := by
    have hstep :
        ∀ z : ℂ,
          Tendsto
            (fun N : ℕ =>
              ((1 - degreeProj d N) * algebraMap ℂ
                (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) z *
                degreeProj d N).hilbertSchmidtNorm /
                (degreeProj d N).hilbertSchmidtNorm)
            atTop (nhds 0) := by
      intro z
      refine tendsto_const_nhds.congr fun N => ?_
      have hzero : (1 - degreeProj d N) * algebraMap ℂ
          (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) z * degreeProj d N = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
        have h1 : (1 - degreeProj d N) * degreeProj d N = 0 := by
          refine ContinuousLinearMap.ext fun x => ?_
          rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero,
            degreeProj_def, ← subspaceProj_def]
          exact (congr_fun (congr_arg DFunLike.coe
            (subspaceProj_mul_self (degreeSubspace d) N)) x).symm
        rw [h1, smul_zero]
      rw [hzero, ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_div]
    refine ⟨hstep c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    exact hstep (star c)
  star_mem' hA := ⟨hA.2, by simpa only [star_star] using hA.1⟩

private theorem isClosed_folnerStarSubalgebra (d : ℕ) [NeZero d] :
    IsClosed (folnerStarSubalgebra d :
      Set (DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)) := by
  have hsingle :
      IsClosed {A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d |
        Tendsto
          (fun N : ℕ =>
            ((1 - degreeProj d N) * A * degreeProj d N).hilbertSchmidtNorm /
              (degreeProj d N).hilbertSchmidtNorm)
          atTop (nhds 0)} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u L hu hL
    change Tendsto
      (fun N : ℕ =>
        ((1 - degreeProj d N) * L * degreeProj d N).hilbertSchmidtNorm /
          (degreeProj d N).hilbertSchmidtNorm)
      atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
    have hL_sub : ‖L - u k‖ < ε / 2 := by
      have h0 := hk k le_rfl
      rwa [dist_eq_norm, norm_sub_rev] at h0
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hu k) (ε / 2) (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))]
    let P := degreeProj d N
    have hdecomp : (1 - P) * L * P = (1 - P) * (L - u k) * P + (1 - P) * u k * P := by
      noncomm_ring
    have hP_fin : P.hilbertSchmidtEnergy (daHilbertBasis d) ≠ ⊤ := by
      let bN := stdOrthonormalBasis ℂ (degreeSubspace d N)
      have hP_fac : P = (P ∘L (degreeSubspace d N).subtypeL) ∘L
          (degreeSubspace d N).orthogonalProjectionOnto := by
        refine ContinuousLinearMap.ext fun x => ?_
        dsimp only [P]
        rw [degreeProj_def]
        change (degreeSubspace d N).starProjection x =
          (degreeSubspace d N).starProjection
            ((degreeSubspace d N).orthogonalProjectionOnto x : DruryArvesonSpace d)
        rw [← (degreeSubspace d N).starProjection_apply x, ← subspaceProj_def]
        exact (congr_fun (congr_arg DFunLike.coe
          (subspaceProj_mul_self (degreeSubspace d) N)) x).symm
      rw [hP_fac]
      refine ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top ENNReal.coe_ne_top))
        (ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_right
          (P ∘L (degreeSubspace d N).subtypeL)
          (degreeSubspace d N).orthogonalProjectionOnto
          (daHilbertBasis d) bN.toHilbertBasis)
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hdiff_le :
        ((1 - P) * (L - u k) * P).hilbertSchmidtNorm ≤ ‖L - u k‖ * P.hilbertSchmidtNorm := by
      calc
        ((1 - P) * (L - u k) * P).hilbertSchmidtNorm
          = (((1 - P) * (L - u k)) ∘SL P ∘SL (ContinuousLinearMap.id ℂ _)).hilbertSchmidtNorm :=
            rfl
        _ ≤ ‖(1 - P) * (L - u k)‖ * P.hilbertSchmidtNorm *
              ‖ContinuousLinearMap.id ℂ (DruryArvesonSpace d)‖ :=
            ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
              ((1 - P) * (L - u k)) P (ContinuousLinearMap.id ℂ _)
              (daHilbertBasis d) hP_fin
        _ ≤ (‖1 - P‖ * ‖L - u k‖) * P.hilbertSchmidtNorm * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
              ContinuousLinearMap.norm_id_le (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        _ ≤ (1 * ‖L - u k‖) * P.hilbertSchmidtNorm * 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (opNorm_one_sub_degreeProj_le d N) (norm_nonneg _))
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
              zero_le_one
        _ = ‖L - u k‖ * P.hilbertSchmidtNorm := by ring
    have htri :
        ((1 - P) * L * P).hilbertSchmidtNorm ≤
          ‖L - u k‖ * P.hilbertSchmidtNorm + ((1 - P) * u k * P).hilbertSchmidtNorm := by
      rw [hdecomp]
      calc
        ((1 - P) * (L - u k) * P + (1 - P) * u k * P).hilbertSchmidtNorm
          ≤ ((1 - P) * (L - u k) * P).hilbertSchmidtNorm +
              ((1 - P) * u k * P).hilbertSchmidtNorm :=
            ContinuousLinearMap.hilbertSchmidtNorm_add_le _ _ (daHilbertBasis d)
              (hilbertSchmidtEnergy_one_sub_degreeProj_mul_ne_top d N (L - u k))
        _ ≤ ‖L - u k‖ * P.hilbertSchmidtNorm + ((1 - P) * u k * P).hilbertSchmidtNorm := by
            gcongr
    have huk_N := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))] at huk_N
    have hP_pos := hilbertSchmidtNorm_degreeProj_pos d N
    calc
      ((1 - P) * L * P).hilbertSchmidtNorm / P.hilbertSchmidtNorm
        ≤ (‖L - u k‖ * P.hilbertSchmidtNorm + ((1 - P) * u k * P).hilbertSchmidtNorm) /
            P.hilbertSchmidtNorm := div_le_div_of_nonneg_right htri hP_pos.le
      _ = ‖L - u k‖ + ((1 - P) * u k * P).hilbertSchmidtNorm / P.hilbertSchmidtNorm := by
            have hP_ne : P.hilbertSchmidtNorm ≠ 0 := hP_pos.ne'
            field_simp [hP_ne]
      _ < ε / 2 + ε / 2 := add_lt_add hL_sub huk_N
      _ = ε := add_halves ε
  exact hsingle.inter (hsingle.preimage continuous_star)

/-- **Proposition 3.1**: The sequence $\{P_N\}_{N \ge 0}$ of finite-rank degree
projections forms a Følner sequence for the Toeplitz $C^*$-algebra $\mathcal{T}_d$. -/
theorem isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra (d : ℕ) [NeZero d] :
    IsFolnerSequence (degreeSubspace d) (toeplitzCStarAlgebra d) := by
  rw [isFolnerSequence_iff_one_sub]
  intro T hT
  have hgen : Set.range (@daShift d) ⊆ (folnerStarSubalgebra d : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨tendsto_folnerRatio_daShift d i, tendsto_folnerRatio_star_daShift d i⟩
  rw [toeplitzCStarAlgebra_def] at hT
  have hadj_le : StarAlgebra.adjoin ℂ (Set.range (@daShift d)) ≤ folnerStarSubalgebra d :=
    (StarAlgebra.adjoin_le_iff (S := folnerStarSubalgebra d)).mpr hgen
  have hlim :=
    (StarSubalgebra.topologicalClosure_minimal hadj_le (isClosed_folnerStarSubalgebra d) hT).1
  refine hlim.congr fun N => ?_
  simp only [subspaceProj_degreeSubspace_eq]

/-! ### 2. Normalized Trace Asymptotics on $\mathcal{T}_d$ (Propositions 3.3–3.9) -/

/-- Rank-one trace decay: $\lim_{N \to \infty} \chi_N(|x\rangle\langle y|) = 0$. -/
private theorem tendsto_chiN_rankOne {d : ℕ} [NeZero d] (x y : DruryArvesonSpace d) :
    Tendsto (fun N : ℕ => chiN N (InnerProductSpace.rankOne ℂ x y)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ => (‖y‖ * ‖x‖) / (Nat.choose (N + d) d : ℝ))
    (fun _ => norm_nonneg _) (fun N => ?_) ?_
  · rw [chiN_def, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsum_inner :
        ∑ w ∈ multiIndexLeFinset d N,
            ⟪daBasis d w, InnerProductSpace.rankOne ℂ x y (daBasis d w)⟫_ℂ =
          ∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]
    rw [hsum_inner]
    have hcs :
        ‖∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ‖ ^ 2 ≤
          (∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ‖ ^ 2) *
            (∑ w ∈ multiIndexLeFinset d N, ‖⟪daBasis d w, x⟫_ℂ‖ ^ 2) := by
      calc
        ‖∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ‖ ^ 2
          ≤ (∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
              exact norm_sum_le _ _)
        _ = (∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ‖ * ‖⟪daBasis d w, x⟫_ℂ‖) ^ 2 := by
            simp_rw [norm_mul]
        _ ≤ (∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ‖ ^ 2) *
              (∑ w ∈ multiIndexLeFinset d N, ‖⟪daBasis d w, x⟫_ℂ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hy_hasSum : HasSum (fun w : MultiIndex d => ‖⟪y, daBasis d w⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
      simp only [inner_daBasis_right, RCLike.norm_conj]
      rw [← Complex.DruryArvesonSpace.norm_toLp y]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) y.toLp
    have hx_hasSum : HasSum (fun w : MultiIndex d => ‖⟪daBasis d w, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
      simp only [inner_daBasis_left]
      rw [← Complex.DruryArvesonSpace.norm_toLp x]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (by norm_num) x.toLp
    have hy_le : ∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      sum_le_hasSum (multiIndexLeFinset d N) (fun _ _ => sq_nonneg _) hy_hasSum
    have hx_le : ∑ w ∈ multiIndexLeFinset d N, ‖⟪daBasis d w, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      sum_le_hasSum (multiIndexLeFinset d N) (fun _ _ => sq_nonneg _) hx_hasSum
    have hsq_bound :
        ‖∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ‖ ^ 2 ≤
          (‖y‖ * ‖x‖) ^ 2 := by
      calc
        ‖∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ‖ ^ 2
          ≤ (∑ w ∈ multiIndexLeFinset d N, ‖⟪y, daBasis d w⟫_ℂ‖ ^ 2) *
              (∑ w ∈ multiIndexLeFinset d N, ‖⟪daBasis d w, x⟫_ℂ‖ ^ 2) := hcs
        _ ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul hy_le hx_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (‖y‖ * ‖x‖) ^ 2 := by ring
    nlinarith [norm_nonneg (∑ w ∈ multiIndexLeFinset d N, ⟪y, daBasis d w⟫_ℂ * ⟪daBasis d w, x⟫_ℂ),
      mul_nonneg (norm_nonneg y) (norm_nonneg x)]
  · have hchoose_inf : Tendsto (fun N : ℕ => (Nat.choose (N + d) d : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => add_one_le_choose_add d N) (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.div_atTop hchoose_inf

private theorem chiN_add {d : ℕ} (N : ℕ)
    (A B : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    chiN N (A + B) = chiN N A + chiN N B := by
  simp only [chiN_def, add_apply, inner_add_right, Finset.sum_add_distrib, add_div]

private theorem chiN_sub {d : ℕ} (N : ℕ)
    (A B : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    chiN N (A - B) = chiN N A - chiN N B := by
  simp only [chiN_def, sub_apply, inner_sub_right, Finset.sum_sub_distrib, sub_div]

private theorem chiN_smul {d : ℕ} (N : ℕ) (c : ℂ)
    (A : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    chiN N (c • A) = c * chiN N A := by
  simp only [chiN_def, smul_apply, inner_smul_right, ← Finset.mul_sum, mul_div_assoc]

/-- **Proposition 3.3**: For every compact operator $K \in \mathcal{K}(H_d^2)$,
$$\lim_{N \to \infty} \chi_N(K) = 0.$$ -/
theorem tendsto_chiN_of_mem_compactTwoSidedIdeal {d : ℕ} [NeZero d]
    {K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d)) :
    Tendsto (fun N : ℕ => chiN N K) atTop (nhds 0) := by
  have hfin_lim :
      ∀ R : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d,
        (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d).HasFiniteRange →
        Tendsto (fun N : ℕ => chiN N R) atTop (nhds 0) := by
    intro R hR
    let W : Submodule ℂ (DruryArvesonSpace d) :=
      LinearMap.range (R : DruryArvesonSpace d →ₗ[ℂ] DruryArvesonSpace d)
    have hW : FiniteDimensional ℂ W :=
      Submodule.fg_iff_finiteDimensional W |>.mp hR
    let b := stdOrthonormalBasis ℂ W
    have hR_eq :
        R = ∑ k, InnerProductSpace.rankOne ℂ (b k : DruryArvesonSpace d)
          (ContinuousLinearMap.adjoint R (b k : DruryArvesonSpace d)) := by
      refine ContinuousLinearMap.ext fun z => ?_
      have hz : R z ∈ W := LinearMap.mem_range_self _ z
      have hdecomp := b.sum_repr ⟨R z, hz⟩
      have hval := congr_arg (Subtype.val : W → DruryArvesonSpace d) hdecomp
      simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply,
        Submodule.coe_inner, sum_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.adjoint_inner_left] at hval ⊢
      exact hval.symm
    have hchi_sum :
        ∀ N : ℕ,
          chiN N R = ∑ k, chiN N (InnerProductSpace.rankOne ℂ (b k : DruryArvesonSpace d)
            (ContinuousLinearMap.adjoint R (b k : DruryArvesonSpace d))) := by
      intro N
      conv_lhs => rw [hR_eq]
      classical
      induction (Finset.univ : Finset (Fin (Module.finrank ℂ W))) using Finset.induction_on with
      | empty => simp [chiN_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, chiN_add, ih]
    simp_rw [hchi_sum]
    classical
    induction (Finset.univ : Finset (Fin (Module.finrank ℂ W))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (tendsto_chiN_rankOne (b a : DruryArvesonSpace d)
        (ContinuousLinearMap.adjoint R (b a : DruryArvesonSpace d))).add ih
  rw [← SetLike.mem_coe,
    ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange] at hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR_fin, hKR⟩ := Metric.mem_closure_iff.mp hK (ε / 2) (by positivity)
  rw [dist_eq_norm] at hKR
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hfin_lim R hR_fin) (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Complex.dist_eq, sub_zero]
  have h1 := hN₀ N hN
  rw [Complex.dist_eq, sub_zero] at h1
  calc
    ‖chiN N K‖ = ‖chiN N (K - R) + chiN N R‖ := by rw [← chiN_add, sub_add_cancel]
    _ ≤ ‖chiN N (K - R)‖ + ‖chiN N R‖ := norm_add_le _ _
    _ ≤ ‖K - R‖ + ‖chiN N R‖ := by gcongr; exact norm_chiN_le N (K - R)
    _ < ε / 2 + ε / 2 := add_lt_add hKR h1
    _ = ε := add_halves ε

/-- **Proposition 3.4**: For distinct multi-indices $\alpha \ne \beta$,
$\chi_N((S^\alpha)^* S^\beta) = 0$ for all $N \ge 0$. -/
theorem chiN_star_daShiftMulti_mul_daShiftMulti_eq_zero {d : ℕ}
    {α β : MultiIndex d} (hne : α ≠ β) (N : ℕ) :
    chiN N (star (daShiftMulti α) * daShiftMulti β) = 0 := by
  rw [chiN_def]
  have hsum :
      ∑ w ∈ multiIndexLeFinset d N,
          ⟪daBasis d w, (star (daShiftMulti α) * daShiftMulti β) (daBasis d w)⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    change ⟪daBasis d w, (star (daShiftMulti α)) (daShiftMulti β (daBasis d w))⟫_ℂ = 0
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      daShiftMulti_apply_basis, daShiftMulti_apply_basis, inner_smul_left, inner_smul_right,
      inner_daBasis_eq_ite]
    have hw_ne : w + α ≠ w + β := fun h => hne (add_left_cancel h)
    simp [hw_ne]
  rw [hsum, zero_div]

/-- **Proposition 3.7**: For every multi-index $\alpha \in \mathbb{N}^d$,
$$\lim_{N \to \infty} \chi_N((S^\alpha)^* S^\alpha) =
\frac{(d - 1)!\,\alpha!}{(d - 1 + |\alpha|)!}.$$ -/
theorem tendsto_chiN_star_daShiftMulti_mul_self {d : ℕ} [NeZero d] (α : MultiIndex d) :
    Tendsto (fun N : ℕ => chiN N (star (daShiftMulti α) * daShiftMulti α))
      atTop
      (nhds (((Nat.factorial (d - 1) * multiFactorial α : ℝ) /
        (Nat.factorial (d - 1 + multiWeight α) : ℝ) : ℝ) : ℂ)) := by
  have hrew :
      ∀ N : ℕ,
        chiN N (star (daShiftMulti α) * daShiftMulti α) =
          (((∑ w ∈ multiIndexLeFinset d N,
              (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
                ((multiFactorial (w + α) : ℝ) /
                  (Nat.factorial (multiWeight (w + α)) : ℝ))) /
            (Nat.choose (N + d) d : ℝ) : ℝ) : ℂ) := by
    intro N
    rw [chiN_def]
    have hsum_term :
        ∀ w : MultiIndex d,
          ⟪daBasis d w, (star (daShiftMulti α) * daShiftMulti α) (daBasis d w)⟫_ℂ =
            (((Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
              ((multiFactorial (w + α) : ℝ) /
                (Nat.factorial (multiWeight (w + α)) : ℝ)) : ℝ) : ℂ) := by
      intro w
      change ⟪daBasis d w, (star (daShiftMulti α)) (daShiftMulti α (daBasis d w))⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        daShiftMulti_apply_basis, inner_smul_left, inner_smul_right, inner_daBasis_eq_ite]
      simp only [ite_true, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hnonneg :
          0 ≤ (Nat.factorial (multiWeight w) : ℝ) / (multiFactorial w : ℝ) *
            ((multiFactorial (w + α) : ℝ) / (Nat.factorial (multiWeight (w + α)) : ℝ)) := by
        positivity
      exact Real.mul_self_sqrt hnonneg
    simp_rw [hsum_term]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  simp_rw [hrew]
  exact (Complex.continuous_ofReal.tendsto _).comp (trace_shift_diag_ratio_tendsto α)

/-- **Corollary 3.8**: For every finite polynomial-plus-compact operator
$T = \sum_{m=1}^n c_m (S^{\alpha_m})^* S^{\beta_m} + K$ with $K \in \mathcal{K}(H_d^2)$,
$$\lim_{N \to \infty} \chi_N(T) = \int_{\partial\mathbb{B}_d}
  \sum_{m=1}^n c_m \overline{z^{\alpha_m}} z^{\beta_m}\, d\sigma(z).$$ -/
theorem tendsto_chiN_sum_shiftStar_mul_shift_add_compact {d : ℕ} [NeZero d]
    (n : ℕ) (c : Fin n → ℂ) (α β : Fin n → MultiIndex d)
    {K : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d}
    (hK : K ∈ ContinuousLinearMap.compactTwoSidedIdeal ℂ (DruryArvesonSpace d)) :
    Tendsto
      (fun N : ℕ =>
        chiN N ((∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) + K))
      atTop
      (nhds (∫ z : ComplexBallBoundary d,
        ∑ m : Fin n, c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z)
          ∂(sphereMeasure d))) := by
  have hterm :
      ∀ m : Fin n,
        Tendsto
          (fun N : ℕ => chiN N (c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))))
          atTop
          (nhds (∫ z : ComplexBallBoundary d,
            c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z) ∂(sphereMeasure d))) := by
    intro m
    simp_rw [chiN_smul]
    rw [integral_const_mul]
    refine Filter.Tendsto.const_mul (c m) ?_
    by_cases heq : α m = β m
    · rw [heq, integral_sphere_norm_monomial_sq (β m)]
      exact tendsto_chiN_star_daShiftMulti_mul_self (β m)
    · rw [integral_sphere_conj_monomial_mul_monomial_eq_zero heq]
      exact tendsto_const_nhds.congr fun N =>
        (chiN_star_daShiftMulti_mul_daShiftMulti_eq_zero heq N).symm
  have hpoly :
      Tendsto
        (fun N : ℕ =>
          chiN N (∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))))
        atTop
        (nhds (∫ z : ComplexBallBoundary d,
          ∑ m : Fin n, c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z)
            ∂(sphereMeasure d))) := by
    have hchi_sum :
        ∀ N : ℕ,
          chiN N (∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) =
            ∑ m : Fin n, chiN N (c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))) := by
      intro N
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [chiN_def]
      | insert a s ha ih => simp only [Finset.sum_insert ha, chiN_add, ih]
    simp_rw [hchi_sum]
    have hint_sum :
        ∫ z : ComplexBallBoundary d,
          ∑ m : Fin n, c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z)
            ∂(sphereMeasure d) =
          ∑ m : Fin n, ∫ z : ComplexBallBoundary d,
            c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z) ∂(sphereMeasure d) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add, ih]
        · exact (continuous_const.mul ((sphereConjMonomial (α a)).continuous.mul
            (sphereMonomial (β a)).continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · have hcont_s :
              Continuous fun z : ComplexBallBoundary d =>
                ∑ m ∈ s, c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z) := by
            fun_prop
          exact hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hint_sum]
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa using (hterm a).add ih
  have htotal := hpoly.add (tendsto_chiN_of_mem_compactTwoSidedIdeal hK)
  rw [add_zero] at htotal
  refine htotal.congr fun N => (chiN_add N _ _).symm

/-- **Proposition 3.9 (Limit State)**: The weak$^*$ limit state
$\chi(T) = \int_{\partial\mathbb{B}_d} \pi(T)\, d\sigma$ on $\mathcal{T}_d$. -/
@[nolint defsWithUnderscore]
noncomputable def toeplitzLimitState (d : ℕ) [NeZero d] : toeplitzCStarAlgebra d →ₚ[ℂ] ℂ where
  toFun T := ∫ z : ComplexBallBoundary d, continuousSymbol T.1 T.2 z ∂(sphereMeasure d)
  map_add' T₁ T₂ := by
    have hadd : continuousSymbol (T₁ + T₂).1 (T₁ + T₂).2 =
        continuousSymbol T₁.1 T₁.2 + continuousSymbol T₂.1 T₂.2 := by
      simp only [continuousSymbol_def]
      exact map_add (arvesonSymbolHom d) T₁ T₂
    rw [hadd]
    exact integral_add
      ((continuousSymbol T₁.1 T₁.2).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuousSymbol T₂.1 T₂.2).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' c T := by
    have hsmul : continuousSymbol (c • T).1 (c • T).2 = c • continuousSymbol T.1 T.2 := by
      simp only [continuousSymbol_def]
      exact map_smul (arvesonSymbolHom d) c T
    rw [hsmul, RingHom.id_apply]
    exact integral_smul c _
  monotone' := by
    intro T₁ T₂ hle
    have hpos_op : (T₂ - T₁).1.IsPositive :=
      isPositive_of_starSubalgebra_nonneg (toeplitzCStarAlgebra d) (sub_nonneg.mpr hle)
    have hpos : IsPositiveToeplitzLike (T₂ - T₁).1 :=
      (isPositiveToeplitzLike_iff (T₂ - T₁).1).mpr ⟨(T₂ - T₁).2, hpos_op⟩
    have hpt :
        ∀ z : ComplexBallBoundary d,
          continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 z =
            ((continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 z).re : ℂ) := by
      intro z
      apply Complex.ext
      · simp
      · simpa using (continuousSymbol_nonneg_of_isPositive hpos z).2
    have hnonneg :
        0 ≤ ∫ z : ComplexBallBoundary d,
          continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 z ∂(sphereMeasure d) := by
      have hint_eq :
          (∫ z : ComplexBallBoundary d,
            continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 z ∂(sphereMeasure d)) =
          ∫ z : ComplexBallBoundary d,
            ((continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 z).re : ℂ) ∂(sphereMeasure d) :=
        integral_congr_ae (ae_of_all _ hpt)
      rw [hint_eq, integral_complex_ofReal, Complex.le_def]
      exact ⟨by simpa using integral_nonneg fun z =>
          (continuousSymbol_nonneg_of_isPositive hpos z).1, by simp⟩
    have hsym_sub :
        continuousSymbol (T₂ - T₁).1 (T₂ - T₁).2 =
          continuousSymbol T₂.1 T₂.2 - continuousSymbol T₁.1 T₁.2 := by
      simp only [continuousSymbol_def]
      exact map_sub (arvesonSymbolHom d) T₂ T₁
    rw [hsym_sub] at hnonneg
    simp only [ContinuousMap.sub_apply] at hnonneg
    rw [integral_sub
      ((continuousSymbol T₂.1 T₂.2).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuousSymbol T₁.1 T₁.2).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), sub_nonneg] at hnonneg
    exact hnonneg

@[simp]
theorem toeplitzLimitState_apply (d : ℕ) [NeZero d] (T : toeplitzCStarAlgebra d) :
    toeplitzLimitState d T =
      ∫ z : ComplexBallBoundary d, continuousSymbol T.1 T.2 z ∂(sphereMeasure d) := by
  unfold toeplitzLimitState; rfl

theorem toeplitzLimitState_one (d : ℕ) [NeZero d] :
    toeplitzLimitState d 1 = 1 := by
  rw [toeplitzLimitState_apply]
  have h1 : continuousSymbol (1 : toeplitzCStarAlgebra d).1 (1 : toeplitzCStarAlgebra d).2 = 1 := by
    rw [continuousSymbol_def]
    exact map_one (arvesonSymbolHom d)
  simp only [h1, ContinuousMap.one_apply, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

private theorem norm_toeplitzLimitState_le (d : ℕ) [NeZero d] (T : toeplitzCStarAlgebra d) :
    ‖toeplitzLimitState d T‖ ≤ ‖T‖ := by
  rw [toeplitzLimitState_apply]
  calc
    ‖∫ z : ComplexBallBoundary d, continuousSymbol T.1 T.2 z ∂(sphereMeasure d)‖
      ≤ ∫ z : ComplexBallBoundary d, ‖continuousSymbol T.1 T.2 z‖ ∂(sphereMeasure d) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _z : ComplexBallBoundary d, ‖T‖ ∂(sphereMeasure d) := by
        refine integral_mono
          ((continuousSymbol T.1 T.2).continuous.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun z => ?_
        calc
          ‖continuousSymbol T.1 T.2 z‖ ≤ ‖continuousSymbol T.1 T.2‖ :=
            ContinuousMap.norm_coe_le_norm _ z
          _ ≤ ‖T‖ := by
            rw [continuousSymbol_def]
            exact norm_arvesonSymbolHom_le d T
    _ = ‖T‖ := by simp

/-- **Proposition 3.9**: For every Toeplitz-like operator $T \in \mathcal{T}_d$ with continuous
symbol $\pi(T)$, the normalized trace $\chi_N(T)$ converges to
$\chi(T) = \int_{\partial\mathbb{B}_d} \pi(T)\, d\sigma$. -/
theorem tendsto_chiN_eq_toeplitzLimitState (d : ℕ) [NeZero d] (T : toeplitzCStarAlgebra d) :
    Tendsto (fun N : ℕ => chiN N T.1) atTop (nhds (toeplitzLimitState d T)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, c, α, β, K, hK, hdist⟩ :=
    dense_span_shiftStar_mul_shift_add_compact d T.1 T.2 (ε / 3) (by positivity)
  let P : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d :=
    ∑ m : Fin n, c m • (star (daShiftMulti (α m)) * daShiftMulti (β m))
  have hP_mem : P ∈ toeplitzCStarAlgebra d :=
    sum_mem fun m _ => SMulMemClass.smul_mem (c m)
      (mul_mem (star_mem (daShiftMulti_mem_toeplitzCStarAlgebra (α m)))
        (daShiftMulti_mem_toeplitzCStarAlgebra (β m)))
  have hK_mem : K ∈ toeplitzCStarAlgebra d :=
    compactTwoSidedIdeal_subset_toeplitzCStarAlgebra d hK
  let A : toeplitzCStarAlgebra d := ⟨P + K, add_mem hP_mem hK_mem⟩
  have hchi_A :
      toeplitzLimitState d A =
        ∫ z : ComplexBallBoundary d,
          ∑ m : Fin n, c m * (sphereConjMonomial (α m) z * sphereMonomial (β m) z)
            ∂(sphereMeasure d) := by
    rw [toeplitzLimitState_apply]
    congr 1
    ext z
    have hadd_el : A = ⟨P, hP_mem⟩ + ⟨K, hK_mem⟩ := rfl
    have hK_sym : arvesonSymbolHom d ⟨K, hK_mem⟩ = 0 := by
      rw [← continuousSymbol_def]
      exact continuousSymbol_of_mem_compactTwoSidedIdeal hK
    rw [continuousSymbol_def, hadd_el, map_add, ContinuousMap.add_apply, hK_sym,
      ContinuousMap.zero_apply, add_zero]
    have hP_eq :
        (⟨P, hP_mem⟩ : toeplitzCStarAlgebra d) =
          ∑ m : Fin n, c m •
            (star ⟨daShiftMulti (α m), daShiftMulti_mem_toeplitzCStarAlgebra (α m)⟩ *
              ⟨daShiftMulti (β m), daShiftMulti_mem_toeplitzCStarAlgebra (β m)⟩) := by
      ext; simp [P]
    rw [hP_eq, map_sum, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, map_mul, map_star, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      ContinuousMap.star_apply, smul_eq_mul, ← continuousSymbol_def, ← continuousSymbol_def,
      continuousSymbol_daShiftMulti, continuousSymbol_daShiftMulti, sphereConjMonomial_apply,
      Complex.star_def]
  have hA_lim : Tendsto (fun N : ℕ => chiN N A.1) atTop (nhds (toeplitzLimitState d A)) := by
    rw [hchi_A]
    exact tendsto_chiN_sum_shiftStar_mul_shift_add_compact n c α β hK
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hA_lim (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Complex.dist_eq]
  have h1 : ‖chiN N T.1 - chiN N A.1‖ < ε / 3 := by
    rw [← chiN_sub]
    exact lt_of_le_of_lt (norm_chiN_le N (T.1 - A.1)) hdist
  have h2 := hN₀ N hN
  rw [Complex.dist_eq] at h2
  have h3 : ‖toeplitzLimitState d A - toeplitzLimitState d T‖ < ε / 3 := by
    rw [← map_sub]
    refine lt_of_le_of_lt (norm_toeplitzLimitState_le d (A - T)) ?_
    change ‖A.1 - T.1‖ < ε / 3
    rw [norm_sub_rev]
    exact hdist
  calc
    ‖chiN N T.1 - toeplitzLimitState d T‖
      = ‖(chiN N T.1 - chiN N A.1) + (chiN N A.1 - toeplitzLimitState d A) +
          (toeplitzLimitState d A - toeplitzLimitState d T)‖ := by abel_nf
    _ ≤ ‖(chiN N T.1 - chiN N A.1) + (chiN N A.1 - toeplitzLimitState d A)‖ +
          ‖toeplitzLimitState d A - toeplitzLimitState d T‖ := norm_add_le _ _
    _ ≤ ‖chiN N T.1 - chiN N A.1‖ + ‖chiN N A.1 - toeplitzLimitState d A‖ +
          ‖toeplitzLimitState d A - toeplitzLimitState d T‖ := by
        gcongr
        exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 3. Szegő-Type Limit Theorem in the Drury–Arveson Space (Theorem 1.1) -/

private theorem subspaceTrace_degreeSubspace_div_rank_eq_chiN {d : ℕ} [NeZero d] (N : ℕ)
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d) :
    subspaceTrace (degreeSubspace d) N T / (subspaceRank (degreeSubspace d) N : ℂ) =
      chiN N T := by
  let vN : multiIndexLeFinset d N → degreeSubspace d N :=
    fun p => ⟨daBasis d p.1, daBasis_mem_degreeSubspace (mem_multiIndexLeFinset.mp p.2)⟩
  have hvN_orth : Orthonormal ℂ vN :=
    (daBasis_orthonormal d).comp Subtype.val Subtype.val_injective
  let bN : OrthonormalBasis (multiIndexLeFinset d N) ℂ (degreeSubspace d N) :=
    OrthonormalBasis.mk hvN_orth
      (by
        rintro ⟨x, hx⟩ -
        have hmem :
            x ∈ Submodule.span ℂ
              (Set.range fun p : multiIndexLeFinset d N => (vN p : DruryArvesonSpace d)) := by
          rw [degreeSubspace_def] at hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨p, rfl⟩
            exact Submodule.subset_span ⟨p, rfl⟩
          | zero => exact zero_mem _
          | add u v _ _ ihu ihv => exact Submodule.add_mem _ ihu ihv
          | smul c u _ ihu => exact Submodule.smul_mem _ c ihu
        have hmap :
            x ∈ (Submodule.span ℂ (Set.range vN)).map (degreeSubspace d N).subtype := by
          rw [Submodule.map_span, ← Set.range_comp]
          exact hmem
        rcases Submodule.mem_map.mp hmap with ⟨y, hy, hyx⟩
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        exact hy_eq ▸ hy)
  rw [subspaceTrace_eq_sum_orthonormalBasis (degreeSubspace d) N bN T,
    subspaceRank_degreeSubspace_eq, chiN_def]
  congr 1
  exact Finset.sum_bij (fun p _ => p.1) (fun p _ => p.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ => by
      simp only [bN, OrthonormalBasis.coe_mk]
      rfl)

/-- **Theorem 1.1 (Szegő pair)**: For every $d \ge 1$, the pair
$(\{P_N\}_{N \ge 0}, \chi)$ is a Szegő pair for the Toeplitz $C^*$-algebra $\mathcal{T}_d$. -/
theorem isSzegoPair_degreeSubspace_toeplitzCStarAlgebra (d : ℕ) [NeZero d] :
    IsSzegoPair (degreeSubspace d) (toeplitzCStarAlgebra d) (toeplitzLimitState d) := by
  have hRank : ∀ᶠ N in atTop, 0 < subspaceRank (degreeSubspace d) N :=
    Eventually.of_forall fun N => by
      rw [subspaceRank_degreeSubspace_eq]
      exact Nat.choose_pos (Nat.le_add_left d N)
  rw [isSzegoPair_iff (degreeSubspace d) hRank (toeplitzCStarAlgebra d)
    (toeplitzLimitState d) (toeplitzLimitState_one d)]
  refine ⟨fun T => ?_, isFolnerSequence_degreeSubspace_toeplitzCStarAlgebra d⟩
  refine (tendsto_chiN_eq_toeplitzLimitState d T).congr fun N => ?_
  exact (subspaceTrace_degreeSubspace_div_rank_eq_chiN N T.1).symm

/-- Identification of the GNS spectral measure of a self-adjoint $T \in \mathcal{T}_d$ under
$\chi$ with the pushforward $\pi(T)_*\sigma$ of the normalized sphere measure $\sigma$. -/
theorem gnsSpectralMeasure_toeplitzLimitState_eq_map (d : ℕ) [NeZero d]
    (T : toeplitzCStarAlgebra d) (hT : IsSelfAdjoint T) :
    gnsSpectralMeasure (toeplitzLimitState d) T =
      (sphereMeasure d).map (fun z => (continuousSymbol T.1 T.2 z).re) := by
  let φ_real : C(ComplexBallBoundary d, ℝ) :=
    ⟨fun z => (continuousSymbol T.1 T.2 z).re,
      Complex.continuous_re.comp (continuousSymbol T.1 T.2).continuous⟩
  have hsym_eq : continuousSymbol T.1 T.2 = φ_real.realToRCLike ℂ := by
    have hsa_sym : IsSelfAdjoint (continuousSymbol T.1 T.2) := by
      rw [continuousSymbol_def]
      exact hT.map (arvesonSymbolHom d)
    ext z
    have hz : star (continuousSymbol T.1 T.2 z) = continuousSymbol T.1 T.2 z :=
      ContinuousMap.congr_fun hsa_sym.star_eq z
    apply Complex.ext
    · simp [φ_real]
    · have him : -(continuousSymbol T.1 T.2 z).im = (continuousSymbol T.1 T.2 z).im := by
        simpa [Complex.star_def] using congr_arg Complex.im hz
      change (continuousSymbol T.1 T.2 z).im = ((continuousSymbol T.1 T.2 z).re : ℂ).im
      rw [Complex.ofReal_im]
      linarith
  change gnsSpectralMeasure (toeplitzLimitState d) T = (sphereMeasure d).map φ_real
  rw [← PositiveLinearMap.law_integralPositiveLinearMap_realToRCLike (sphereMeasure d) φ_real]
  rw [gnsSpectralMeasure_eq_gns_diagMeasure (toeplitzLimitState d) hT]
  rw [← (toeplitzLimitState d).law_eq_map_gns_diagMeasure hT,
    PositiveLinearMap.law_eq_law_iff_forall_apply_pow (φ := toeplitzLimitState d)
      (ψ := ContinuousMap.integralPositiveLinearMap (sphereMeasure d))
      hT (ContinuousMap.isSelfAdjoint_realToRCLike ℂ)]
  intro n
  rw [toeplitzLimitState_apply, ContinuousMap.integralPositiveLinearMap_apply]
  congr 1
  ext z
  have hpow : continuousSymbol (T ^ n).1 (T ^ n).2 = (continuousSymbol T.1 T.2) ^ n := by
    simp only [continuousSymbol_def]
    exact map_pow (arvesonSymbolHom d) T n
  rw [hpow, hsym_eq, ContinuousMap.pow_apply]

/-- **Theorem 1.1**: Let $d \ge 1$ and let $T \in \mathcal{T}_d$ be a positive
Toeplitz-like operator with continuous symbol $\phi = \pi(T)$. For every
$g \in C(\mathbb{R}, \mathbb{R})$, the empirical spectral measures
$\mu_T^N = \frac{1}{d_N}\sum_{j=1}^{d_N} \delta_{\lambda_j(P_N T P_N)}$ satisfy
$$\lim_{N \to \infty} \int_{\mathbb{R}} g\, d\mu_T^N =
\int_{\partial\mathbb{B}_d} (g \circ \phi)\, d\sigma.$$ -/
theorem tendsto_integral_empiricalSpectralMeasure_eq_sphereIntegral (d : ℕ) [NeZero d]
    (T : DruryArvesonSpace d →L[ℂ] DruryArvesonSpace d)
    (hT : IsPositiveToeplitzLike T) (g : C(ℝ, ℝ)) :
    Tendsto
      (fun N : ℕ =>
        ∫ x, g x ∂(empiricalSpectralMeasure (degreeSubspace d) N
          ((isPositiveToeplitzLike_iff T).mp hT).2.isSelfAdjoint))
      atTop
      (nhds (∫ z : ComplexBallBoundary d,
        g ((continuousSymbol T ((isPositiveToeplitzLike_iff T).mp hT).1 z).re)
          ∂(sphereMeasure d))) := by
  rcases (isPositiveToeplitzLike_iff T).mp hT with ⟨hT_mem, hT_pos⟩
  let Tel : toeplitzCStarAlgebra d := ⟨T, hT_mem⟩
  have hTel_sa : IsSelfAdjoint Tel :=
    Subtype.ext hT_pos.isSelfAdjoint.star_eq
  have hszego :=
    (isSzegoPair_def _ _ _).mp (isSzegoPair_degreeSubspace_toeplitzCStarAlgebra d) Tel hTel_sa g
  have hmeas_eq := gnsSpectralMeasure_toeplitzLimitState_eq_map d Tel hTel_sa
  rw [hmeas_eq] at hszego
  have hint_eq :
      (∫ x, g x ∂((sphereMeasure d).map (fun z => (continuousSymbol T hT_mem z).re))) =
        ∫ z : ComplexBallBoundary d, g ((continuousSymbol T hT_mem z).re) ∂(sphereMeasure d) :=
    integral_map
      (Complex.continuous_re.comp (continuousSymbol T hT_mem).continuous).aemeasurable
      g.continuous.aestronglyMeasurable
  rwa [hint_eq] at hszego

end Papers.arxiv_2508_00708
