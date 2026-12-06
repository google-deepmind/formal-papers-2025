module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruchi and Lalit Kumar Vashisht, "Frames for source recovery from non-uniform dynamical samples",
arXiv:2501.16949v1 (2025), https://arxiv.org/abs/2501.16949, DOI 10.1142/S0219691325500456.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Gabor.LiuWang
public import Papers.arxiv_2501_16949.Spectrum

/-!
# Gabardo–Nashed Spectral Pair

Proof that the Gabardo–Nashed pair
`(\Omega_N, \Lambda) = ([0, 1/2) ∪ [N/2, (N + 1)/2), {0, r/N} + 2ℤ)` is a one-dimensional
Lebesgue spectral pair for every admissible `(N, r)` satisfying `IsNonuniformParam N r`.

## Main declarations

- `Papers.arxiv_2501_16949.gabardoNashedSet`,
  `Papers.arxiv_2501_16949.gabardoNashedSet_def`,
  `Papers.arxiv_2501_16949.mem_gabardoNashedSet_iff`,
  `Papers.arxiv_2501_16949.measurableSet_gabardoNashedSet`,
  `Papers.arxiv_2501_16949.volume_gabardoNashedSet`,
  `Papers.arxiv_2501_16949.isLebesgueSpectralPair_gabardoNashed`.

## Source correspondence

From `main.tex` (`arXiv:2501.16949v1`, Section 2.2, ll. 134–142):

- Definition 2.2 (ll. 134–138): `MeasureTheory.IsLebesgueSpectralPair`.
- Example 2.3 (ll. 140–142): `gabardoNashedSet`, `isLebesgueSpectralPair_gabardoNashed`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2501_16949

/-- The Gabardo–Nashed dual set `Ω_N = [0, 1/2) ∪ [N/2, (N + 1)/2) ⊆ ℝ`. -/
@[expose, nolint defsWithUnderscore] def gabardoNashedSet (N : ℕ) : Set ℝ :=
  Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)

/-- Definitional equation for `gabardoNashedSet`. -/
theorem gabardoNashedSet_def (N : ℕ) :
    gabardoNashedSet N = Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2) :=
  rfl

/-- Membership characterization for `gabardoNashedSet`. -/
@[simp, grind =] theorem mem_gabardoNashedSet_iff {N : ℕ} {x : ℝ} :
    x ∈ gabardoNashedSet N ↔
      x ∈ Set.Ico (0 : ℝ) (1 / 2) ∨ x ∈ Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2) :=
  Iff.rfl

/-- `gabardoNashedSet N` is Borel measurable. -/
theorem measurableSet_gabardoNashedSet (N : ℕ) : MeasurableSet (gabardoNashedSet N) :=
  measurableSet_Ico.union measurableSet_Ico

private lemma disjoint_gabardoNashed_pieces {N : ℕ} (hN : 1 ≤ N) :
    Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [hx1.2, hx2.1]

/-- For `1 ≤ N`, `gabardoNashedSet N` has Lebesgue measure `1`. -/
theorem volume_gabardoNashedSet {N : ℕ} (hN : 1 ≤ N) :
    MeasureTheory.volume (gabardoNashedSet N) = 1 := by
  rw [gabardoNashedSet_def,
    MeasureTheory.measure_union (disjoint_gabardoNashed_pieces hN) measurableSet_Ico,
    Real.volume_Ico, Real.volume_Ico,
    show (1 / 2 : ℝ) - 0 = 1 / 2 by ring,
    show ((N : ℝ) + 1) / 2 - (N : ℝ) / 2 = 1 / 2 by ring,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma unitIco_parseval (η : ℝ) :
    Summable (fun k : ℤ ↦
      ‖∫ x in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((η + k : ℝ) * x : ℝ) : ℂ))‖ ^ 2) ∧
    (∑' k : ℤ,
      ‖∫ x in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((η + k : ℝ) * x : ℝ) : ℂ))‖ ^ 2) = 1 := by
  have hunit : MeasureTheory.IsLebesgueSpectralPair
      (Gabor.realEquivEuclideanFinOne '' Set.Ico (0 : ℝ) 1)
      (Gabor.realEquivEuclideanFinOne '' Set.range (Int.cast : ℤ → ℝ)) := by
    have himg1 : Gabor.realEquivEuclideanFinOne '' Set.Ico (0 : ℝ) 1 =
        MeasureTheory.unitCubeIco 1 := by
      ext v
      simp only [Set.mem_image, MeasureTheory.mem_unitCubeIco_iff]
      refine ⟨fun ⟨y, hy, hyv⟩ i ↦ by rw [← hyv, Gabor.realEquivEuclideanFinOne_apply]; exact hy,
        fun hv ↦ ⟨v 0, hv 0, ?_⟩⟩
      ext i
      fin_cases i
      simp [Gabor.realEquivEuclideanFinOne_apply]
    have himg2 : Gabor.realEquivEuclideanFinOne '' Set.range (Int.cast : ℤ → ℝ) =
        Set.range (MeasureTheory.zLatticeVec (d := 1)) := by
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨fun _ ↦ k, by ext i; simp [MeasureTheory.zLatticeVec_apply]⟩
      · rintro ⟨k, rfl⟩
        refine ⟨(k 0 : ℝ), ⟨k 0, rfl⟩, ?_⟩
        ext i
        fin_cases i
        simp [MeasureTheory.zLatticeVec_apply]
    rw [himg1, himg2]
    refine MeasureTheory.isLebesgueSpectralPair_iff.mpr
      ⟨MeasureTheory.measurableSet_unitCubeIco 1, by simp, by simp, ?_⟩
    simpa using MeasureTheory.isSpectralPair_restrict_unitCubeIco 1
  have hQ := (MeasureTheory.isLebesgueSpectralPair_finOne_iff.mp hunit).2.2.2.2 η
  let e : ℤ ≃ ↥(Set.range (Int.cast : ℤ → ℝ)) :=
    Equiv.ofInjective (Int.cast : ℤ → ℝ) Int.cast_injective
  have htsum : (∑' k : ℤ,
      ‖∫ x in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((η + k : ℝ) * x : ℝ) : ℂ))‖ ^ 2) = 1 := by
    conv_rhs => rw [← hQ, ← e.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [e, Real.volume_Ico]
  have hsum : Summable (fun k : ℤ ↦
      ‖∫ x in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((η + k : ℝ) * x : ℝ) : ℂ))‖ ^ 2) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at htsum
    norm_num at htsum
  exact ⟨hsum, htsum⟩

private lemma setIntegral_gabardoNashed_exp {N : ℕ} (hN : 1 ≤ N) (u : ℝ) :
    (∫ x in gabardoNashedSet N,
      Complex.exp (-(2 * Real.pi * Complex.I) * ((u * x : ℝ) : ℂ))) =
      ((1 + Complex.exp (-(Real.pi * Complex.I) * ((u * (N : ℝ) : ℝ) : ℂ))) / 2) *
        ∫ t in Set.Ico (0 : ℝ) 1,
          Complex.exp (-(2 * Real.pi * Complex.I) * (((u / 2) * t : ℝ) : ℂ)) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((u * x : ℝ) : ℂ))
  have hcont : Continuous φ := by fun_prop
  have hint1 : MeasureTheory.IntegrableOn φ (Set.Ico (0 : ℝ) (1 / 2)) MeasureTheory.volume :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn φ
      (Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2)) MeasureTheory.volume :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsplit : (∫ x in gabardoNashedSet N, φ x) =
      (∫ x in Set.Ico (0 : ℝ) (1 / 2), φ x) +
        (∫ x in Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2), φ x) := by
    rw [gabardoNashedSet_def]
    exact MeasureTheory.setIntegral_union (disjoint_gabardoNashed_pieces hN)
      measurableSet_Ico hint1 hint2
  have hI1 : (∫ x in Set.Ico (0 : ℝ) (1 / 2), φ x) =
      (1 / 2 : ℂ) * ∫ t in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((u / 2) * t : ℝ) : ℂ)) := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (f := φ) (a := 0) (b := 1) (1 / 2 : ℝ)
    simp only [mul_zero, mul_one, Complex.real_smul] at hcomp
    rw [← hcomp]
    push_cast
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [φ]
    congr 1
    push_cast
    ring
  have hI2 : (∫ x in Set.Ico ((N : ℝ) / 2) (((N : ℝ) + 1) / 2), φ x) =
      Complex.exp (-(Real.pi * Complex.I) * ((u * (N : ℝ) : ℝ) : ℂ)) *
        ∫ x in Set.Ico (0 : ℝ) (1 / 2), φ x := by
    have hle1 : (N : ℝ) / 2 ≤ ((N : ℝ) + 1) / 2 := by linarith
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hle1,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show ((N : ℝ) / 2) = 0 + (N : ℝ) / 2 by ring,
      show (((N : ℝ) + 1) / 2) = (1 / 2) + (N : ℝ) / 2 by ring,
      ← intervalIntegral.integral_comp_add_right φ ((N : ℝ) / 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [φ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, hI2, hI1]
  ring

/-- **Gabardo–Nashed spectral pair**: for any admissible `(N, r)` satisfying
`IsNonuniformParam N r`, the pair `(Ω_N, Λ)` with `Ω_N = [0, 1/2) ∪ [N/2, (N + 1)/2)` and
`Λ = {0, r / N} + 2ℤ` is a Lebesgue spectral pair in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isLebesgueSpectralPair_gabardoNashed {N r : ℕ} (h : IsNonuniformParam N r) :
    MeasureTheory.IsLebesgueSpectralPair
      (Gabor.realEquivEuclideanFinOne '' gabardoNashedSet N)
      (Gabor.realEquivEuclideanFinOne '' nonuniformSet N r) := by
  rw [MeasureTheory.isLebesgueSpectralPair_finOne_iff]
  have hvol : MeasureTheory.volume (gabardoNashedSet N) = 1 := volume_gabardoNashedSet h.one_le_N
  refine ⟨measurableSet_gabardoNashedSet N, by rw [hvol]; exact zero_lt_one,
    by rw [hvol]; exact ENNReal.one_lt_top, countable_nonuniformSet N r, fun ξ ↦ ?_⟩
  have hvol_coef : ((MeasureTheory.volume (gabardoNashedSet N))⁻¹.toReal : ℂ) = 1 := by
    simp [hvol]
  simp_rw [hvol_coef, one_mul]
  let e : ℤ ⊕ ℤ ≃ NonuniformIdx N r :=
    Equiv.ofBijective (Sum.elim (evenPt N r) (shiftedPt N r))
      ⟨fun a b hab ↦ by
        rcases a with k₁ | k₁ <;> rcases b with k₂ | k₂
        · exact congrArg Sum.inl (evenPt_injective N r hab)
        · exact (evenPt_ne_shiftedPt h k₁ k₂ hab).elim
        · exact (shiftedPt_ne_evenPt h k₁ k₂ hab).elim
        · exact congrArg Sum.inr (shiftedPt_injective N r hab),
      fun x ↦ by
        rcases exists_evenPt_or_shiftedPt x with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨Sum.inl k, rfl⟩
        · exact ⟨Sum.inr k, rfl⟩⟩
  let f : NonuniformIdx N r → ℝ := fun l ↦
    ‖∫ x in gabardoNashedSet N,
      Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ + l.1 : ℝ) * x : ℂ))‖ ^ 2
  change (∑' l : NonuniformIdx N r, f l) = 1
  rw [← e.tsum_eq]
  let z : ℂ := Complex.exp (-(Real.pi * Complex.I) * ((ξ * (N : ℝ) : ℝ) : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [show -(Real.pi * Complex.I) * ((ξ * (N : ℝ) : ℝ) : ℂ) =
        ((-(Real.pi * (ξ * (N : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hexp_even : ∀ k : ℤ,
      Complex.exp (-(Real.pi * Complex.I) * (((ξ + 2 * (k : ℝ)) * (N : ℝ) : ℝ) : ℂ)) = z :=
    fun k ↦ by
      have harg : -(Real.pi * Complex.I) * (((ξ + 2 * (k : ℝ)) * (N : ℝ) : ℝ) : ℂ) =
          -(Real.pi * Complex.I) * ((ξ * (N : ℝ) : ℝ) : ℂ) +
            (((-k * (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.one_le_N)
  have hexp_shifted : ∀ k : ℤ,
      Complex.exp
          (-(Real.pi * Complex.I) *
            (((ξ + (2 * (k : ℝ) + (r : ℝ) / (N : ℝ))) * (N : ℝ) : ℝ) : ℂ)) = -z := by
    intro k
    obtain ⟨m, rfl⟩ := h.odd_r
    have hrN : (((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) = ((2 * m + 1 : ℕ) : ℝ) :=
      div_mul_cancel₀ _ hN0
    have hmul : (ξ + (2 * (k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ))) * (N : ℝ) =
        ξ * (N : ℝ) + 2 * (k : ℝ) * (N : ℝ) + ((2 * m + 1 : ℕ) : ℝ) := by
      linarith [show (2 * (k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) =
        2 * (k : ℝ) * (N : ℝ) + (((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * (N : ℝ) by ring]
    have harg : -(Real.pi * Complex.I) *
          (((ξ + (2 * (k : ℝ) + ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ))) * (N : ℝ) : ℝ) : ℂ) =
        -(Real.pi * Complex.I) * ((ξ * (N : ℝ) : ℝ) : ℂ) +
          ((((-k * (N : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) -
          (Real.pi * Complex.I) := by
      rw [hmul]; push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I]
    ring
  have hf_even : ∀ k : ℤ, f (e (Sum.inl k)) = ‖(1 + z) / 2‖ ^ 2 *
      ‖∫ t in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * Complex.I) * (((ξ / 2 + k : ℝ) * t : ℝ) : ℂ))‖ ^ 2 := by
    intro k
    have hint := setIntegral_gabardoNashed_exp h.one_le_N (ξ + 2 * (k : ℝ))
    rw [hexp_even k, show (ξ + 2 * (k : ℝ)) / 2 = ξ / 2 + k by ring] at hint
    have hval : (e (Sum.inl k)).1 = 2 * (k : ℝ) := rfl
    dsimp only [f]
    rw [hval]
    simp only [← Complex.ofReal_mul]
    rw [hint, norm_mul, mul_pow]
  have hf_shifted : ∀ k : ℤ, f (e (Sum.inr k)) = ‖(1 - z) / 2‖ ^ 2 *
      ‖∫ t in Set.Ico (0 : ℝ) 1, Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((ξ / 2 + (r : ℝ) / (2 * (N : ℝ))) + k : ℝ) * t : ℝ) : ℂ))‖ ^ 2 := by
    intro k
    have hint := setIntegral_gabardoNashed_exp h.one_le_N (ξ + (2 * (k : ℝ) + (r : ℝ) / (N : ℝ)))
    rw [hexp_shifted k, show (1 + -z) / 2 = (1 - z) / 2 by ring,
      show (ξ + (2 * (k : ℝ) + (r : ℝ) / (N : ℝ))) / 2 =
        (ξ / 2 + (r : ℝ) / (2 * (N : ℝ))) + k by ring] at hint
    have hval : (e (Sum.inr k)).1 = 2 * (k : ℝ) + (r : ℝ) / (N : ℝ) := rfl
    dsimp only [f]
    rw [hval]
    simp only [← Complex.ofReal_mul]
    rw [hint, norm_mul, mul_pow]
  obtain ⟨hsum1, htsum1⟩ := unitIco_parseval (ξ / 2)
  obtain ⟨hsum2, htsum2⟩ := unitIco_parseval (ξ / 2 + (r : ℝ) / (2 * (N : ℝ)))
  have hsummable1 : Summable (fun k : ℤ ↦ f (e (Sum.inl k))) := by
    simp_rw [hf_even]; exact hsum1.mul_left _
  have hsummable2 : Summable (fun k : ℤ ↦ f (e (Sum.inr k))) := by
    simp_rw [hf_shifted]; exact hsum2.mul_left _
  rw [hsummable1.tsum_sum hsummable2]
  have htsum_even : (∑' k : ℤ, f (e (Sum.inl k))) = ‖(1 + z) / 2‖ ^ 2 := by
    simp_rw [hf_even]; rw [tsum_mul_left, htsum1, mul_one]
  have htsum_shifted : (∑' k : ℤ, f (e (Sum.inr k))) = ‖(1 - z) / 2‖ ^ 2 := by
    simp_rw [hf_shifted]; rw [tsum_mul_left, htsum2, mul_one]
  rw [htsum_even, htsum_shifted, norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hpara := parallelogram_law_with_norm (𝕜 := ℝ) (1 : ℂ) z
  rw [norm_one, hz_norm] at hpara
  linarith [div_pow ‖(1 : ℂ) + z‖ 2 2, div_pow ‖(1 : ℂ) - z‖ 2 2]

end Papers.arxiv_2501_16949
