module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Roca-Jerat, Juan Román-Roche, "A
   genetic algorithm to generate maximally orthogonal frames in complex space", arXiv:2504.21084
   (v2), https://arxiv.org/abs/2504.21084v2, DOI: https://doi.org/10.1088/2632-2153/adf53d.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21084.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Welch Bounds, Complex Projective `p`-Designs, and Tight Frames

This module formalizes the Welch lower bounds, complex projective `p`-designs, frame looseness,
and the Benedetto–Fickus local-minima characterization for finite complex frames, all proved under
standard Lean axioms.

## Source correspondence (`arXiv:2504.21084v2` / `main_v2.tex`)

- Section 2.2.3, Eq. (8): `welch_bound_one`, `welch_bound_two`, `welch_bound_general`,
  `IsComplexProjectiveDesign`, `isComplexProjectiveDesign_one_iff`,
  `isComplexProjectiveDesign_two_iff`, `isMaximallyOrthogonalFrame_of_isComplexProjectiveDesign`.
- Section 2.2.4 & Section 3: `isComplexProjectiveDesign_one_iff_isTightUnitNormFrame`,
  `framePotential_one_local_min_is_tight`, `isTightUnitNormFrame_iff_isMOF_framePotentialOne`.
- Section 4.2.1, Eq. (19): `looseness_nonneg`, `looseness_eq_zero_iff_isTightUnitNormFrame`.
-/

public section

namespace Papers.arxiv_2504_21084

open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### 1. General, First, and Second Welch Bounds -/

section WelchBounds

private lemma inner_eq_sum_coords {d : ℕ} (u v : ComplexSpace d) :
    ⟪u, v⟫_ℂ = ∑ a : Fin d, star (u a) * v a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]

private lemma sum_inner_pow_eq_add_framePotential {d n p : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖⟪Φ i, Φ j⟫_ℂ‖ ^ (2 * p)) =
      (n : ℝ) + framePotential (p : ℝ) Φ := by
  rw [framePotential_nat]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, ‖⟪Φ i, Φ j⟫_ℂ‖ ^ (2 * p)) =
        1 + ∑ j ∈ Finset.univ.erase i, (overlap (Φ i) (Φ j)) ^ (2 * p) := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hΦ.inner_self_eq_one i, norm_one, one_pow]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [overlap_def]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma card_piAntidiag_univ_fin (d p : ℕ) :
    (Finset.piAntidiag (Finset.univ : Finset (Fin d)) p).card = Nat.choose (d + p - 1) p := by
  rw [← Finset.map_sym_eq_piAntidiag (Finset.univ : Finset (Fin d)) p, Finset.card_map,
    Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]

private lemma choose_add_sub_one_pos {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) :
    0 < Nat.choose (d + p - 1) p :=
  Nat.choose_pos (by omega)

private noncomputable def symIndexEquiv (d p : ℕ) :
    Fin (Nat.choose (d + p - 1) p) ≃ Finset.piAntidiag (Finset.univ : Finset (Fin d)) p :=
  (Finset.equivFinOfCardEq (card_piAntidiag_univ_fin d p)).symm

private noncomputable def symCoord {d : ℕ} (v : ComplexSpace d) (k : Fin d → ℕ) : ℂ :=
  ((Real.sqrt ((Nat.multinomial Finset.univ k : ℕ) : ℝ) : ℝ) : ℂ) * ∏ a : Fin d, v a ^ k a

private noncomputable def symTensorMap {d : ℕ} (p : ℕ) (v : ComplexSpace d) :
    ComplexSpace (Nat.choose (d + p - 1) p) :=
  WithLp.toLp 2 fun i => symCoord v (symIndexEquiv d p i).1

private lemma inner_symTensorMap {d : ℕ} (p : ℕ) (u v : ComplexSpace d) :
    ⟪symTensorMap p u, symTensorMap p v⟫_ℂ = ⟪u, v⟫_ℂ ^ p := by
  rw [inner_eq_sum_coords]
  have hterm : ∀ i : Fin (Nat.choose (d + p - 1) p),
      star (symTensorMap p u i) * symTensorMap p v i =
        ((Nat.multinomial Finset.univ (symIndexEquiv d p i).1 : ℕ) : ℂ) *
          ∏ a : Fin d, (star (u a) * v a) ^ (symIndexEquiv d p i).1 a := fun i => by
    simp only [symTensorMap, WithLp.ofLp_toLp, symCoord, star_mul', Complex.star_def,
      Complex.conj_ofReal, star_prod, star_pow]
    have hsqrt :
        ((Real.sqrt ((Nat.multinomial Finset.univ (symIndexEquiv d p i).1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((Nat.multinomial Finset.univ (symIndexEquiv d p i).1 : ℕ) : ℝ) : ℝ) : ℂ) =
            ((Nat.multinomial Finset.univ (symIndexEquiv d p i).1 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    calc
      ((Real.sqrt _ : ℝ) : ℂ) * (∏ a : Fin d, star (u a) ^ (symIndexEquiv d p i).1 a) *
          (((Real.sqrt _ : ℝ) : ℂ) * ∏ a : Fin d, v a ^ (symIndexEquiv d p i).1 a)
        = (((Real.sqrt _ : ℝ) : ℂ) * ((Real.sqrt _ : ℝ) : ℂ)) *
            ((∏ a : Fin d, star (u a) ^ (symIndexEquiv d p i).1 a) *
              ∏ a : Fin d, v a ^ (symIndexEquiv d p i).1 a) := by ring
      _ = ((Nat.multinomial Finset.univ (symIndexEquiv d p i).1 : ℕ) : ℂ) *
            ∏ a : Fin d, (star (u a) * v a) ^ (symIndexEquiv d p i).1 a := by
          rw [hsqrt, ← Finset.prod_mul_distrib]
          refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
          rw [mul_pow]
  simp_rw [hterm]
  rw [(symIndexEquiv d p).sum_comp
    (fun k : ↥(Finset.piAntidiag (Finset.univ : Finset (Fin d)) p) =>
      ((Nat.multinomial Finset.univ k.1 : ℕ) : ℂ) *
        ∏ a : Fin d, (star (u a) * v a) ^ k.1 a),
    Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin d)) p)
      (fun k => ((Nat.multinomial Finset.univ k : ℕ) : ℂ) * ∏ a : Fin d, (star (u a) * v a) ^ k a),
    ← Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun a => star (u a) * v a) p,
    ← inner_eq_sum_coords]

private lemma norm_symTensorMap_eq_one {d : ℕ} (p : ℕ) {u : ComplexSpace d} (hu : ‖u‖ = 1) :
    ‖symTensorMap p u‖ = 1 := by
  have h1 : ⟪symTensorMap p u, symTensorMap p u⟫_ℂ = 1 := by
    rw [inner_symTensorMap, inner_self_eq_norm_sq_to_K, hu]
    norm_num
  rw [inner_self_eq_norm_sq_to_K] at h1
  have hsq : ‖symTensorMap p u‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg (symTensorMap p u)]

/-- General `p`-th Welch lower bound: for `1 ≤ d`, `1 ≤ p`, and any unit-norm vectors
`Φ : Fin n → ℂ^d`, `FP_p(Φ) ≥ n^2 / binom(d + p - 1, p) - n`. -/
theorem welch_bound_general {d n p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    (n : ℝ) ^ 2 / ((Nat.choose (d + p - 1) p : ℕ) : ℝ) - (n : ℝ) ≤
      framePotential (p : ℝ) Φ := by
  have hw := Projectivization.welch_first_bound (choose_add_sub_one_pos hd hp)
    (fun i => norm_symTensorMap_eq_one p (hΦ.norm_eq_one i))
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ‖⟪symTensorMap p (Φ i), symTensorMap p (Φ j)⟫_ℂ‖ ^ 2) =
        (n : ℝ) + framePotential (p : ℝ) Φ := by
    rw [← sum_inner_pow_eq_add_framePotential hΦ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inner_symTensorMap, norm_pow, ← pow_mul, mul_comm p 2]
  rw [hsum] at hw
  linarith

/-- First Welch lower bound (`p = 1`): `FP_1(Φ) ≥ n^2 / d - n`. -/
theorem welch_bound_one {d n : ℕ} (hd : 1 ≤ d) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) ≤ framePotential 1 Φ := by
  have hw := Projectivization.welch_first_bound (by omega : 0 < d) (fun i => hΦ.norm_eq_one i)
  have hsum := sum_inner_pow_eq_add_framePotential (p := 1) hΦ
  simp only [Nat.mul_one, Nat.cast_one] at hsum
  rw [hsum] at hw
  linarith

/-- Second Welch lower bound (`p = 2`): `FP_2(Φ) ≥ 2 n^2 / (d (d + 1)) - n`. -/
theorem welch_bound_two {d n : ℕ} (hd : 1 ≤ d) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    2 * (n : ℝ) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) - (n : ℝ) ≤ framePotential 2 Φ := by
  have hw := Projectivization.welch_second_bound (by omega : 0 < d) (fun i => hΦ.norm_eq_one i)
  have hsum := sum_inner_pow_eq_add_framePotential (p := 2) hΦ
  norm_num at hsum
  rw [hsum] at hw
  linarith

end WelchBounds

/-! ### 2. Complex Projective `p`-Designs -/

section ProjectiveDesigns

/-- A unit-norm tuple `Φ : Fin n → ℂ^d` (`1 ≤ d`, `1 ≤ n`) is a complex projective `p`-design
if it saturates the `p`-th Welch bound: `FP_p(Φ) = n^2 / binom(d + p - 1, p) - n`. -/
def IsComplexProjectiveDesign {d n : ℕ} (p : ℕ) (Φ : Fin n → ComplexSpace d) : Prop :=
  1 ≤ d ∧ 1 ≤ n ∧ IsUnitNormVectors Φ ∧
    framePotential (p : ℝ) Φ = (n : ℝ) ^ 2 / ((Nat.choose (d + p - 1) p : ℕ) : ℝ) - (n : ℝ)

/-- Unapplied definitional unfolding of `IsComplexProjectiveDesign`. -/
theorem isComplexProjectiveDesign_def {d n : ℕ} (p : ℕ) (Φ : Fin n → ComplexSpace d) :
    IsComplexProjectiveDesign p Φ =
      (1 ≤ d ∧ 1 ≤ n ∧ IsUnitNormVectors Φ ∧
        framePotential (p : ℝ) Φ =
          (n : ℝ) ^ 2 / ((Nat.choose (d + p - 1) p : ℕ) : ℝ) - (n : ℝ)) := by rfl

/-- Characterization of `IsComplexProjectiveDesign` by Welch-bound saturation. -/
@[simp]
theorem isComplexProjectiveDesign_iff {d n : ℕ} {p : ℕ} {Φ : Fin n → ComplexSpace d} :
    IsComplexProjectiveDesign p Φ ↔
      1 ≤ d ∧ 1 ≤ n ∧ IsUnitNormVectors Φ ∧
        framePotential (p : ℝ) Φ =
          (n : ℝ) ^ 2 / ((Nat.choose (d + p - 1) p : ℕ) : ℝ) - (n : ℝ) := by rfl

/-- Equivalence between `IsComplexProjectiveDesign 1` and
`Projectivization.IsComplexProjectiveOneDesign`. -/
theorem isComplexProjectiveDesign_one_iff {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsComplexProjectiveDesign 1 Φ ↔ Projectivization.IsComplexProjectiveOneDesign d n Φ := by
  rw [isComplexProjectiveDesign_iff, Projectivization.isComplexProjectiveOneDesign_iff]
  constructor
  · rintro ⟨hd, hn, hΦ, hfp⟩
    refine ⟨by omega, by omega, fun i => hΦ.norm_eq_one i, ?_⟩
    have hsum := sum_inner_pow_eq_add_framePotential (p := 1) hΦ
    simp only [Nat.mul_one, Nat.cast_one, Nat.add_sub_cancel, Nat.choose_one_right] at hsum hfp
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [hsum, hfp]
    field_simp
    ring
  · rintro ⟨hn, hd, hnorm, hdes⟩
    have hΦ : IsUnitNormVectors Φ := isUnitNormVectors_iff.mpr hnorm
    refine ⟨by omega, by omega, hΦ, ?_⟩
    have hsum := sum_inner_pow_eq_add_framePotential (p := 1) hΦ
    simp only [Nat.mul_one, Nat.cast_one, Nat.add_sub_cancel, Nat.choose_one_right] at hsum ⊢
    rw [hsum] at hdes
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp at hdes
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity : (d : ℝ) ≠ 0)]
    linarith

private lemma two_welch_rhs_eq (d n : ℕ) :
    (n : ℝ) ^ 2 / ((Nat.choose (d + 2 - 1) 2 : ℕ) : ℝ) - (n : ℝ) =
      2 * (n : ℝ) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) - (n : ℝ) := by
  have h2 : d + 2 - 1 = d + 1 := by omega
  have hchoose_nat : 2 * Nat.choose (d + 1) 2 = d * (d + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (d + 1) d]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  have hchoose : (2 : ℝ) * ((Nat.choose (d + 1) 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hchoose_nat
  rw [h2, ← hchoose, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Equivalence between `IsComplexProjectiveDesign 2` and
`Projectivization.IsComplexProjectiveTwoDesign`. -/
theorem isComplexProjectiveDesign_two_iff {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    IsComplexProjectiveDesign 2 Φ ↔ Projectivization.IsComplexProjectiveTwoDesign d n Φ := by
  rw [isComplexProjectiveDesign_iff, Projectivization.isComplexProjectiveTwoDesign_iff,
    two_welch_rhs_eq]
  constructor
  · rintro ⟨hd, hn, hΦ, hfp⟩
    refine ⟨by omega, by omega, fun i => hΦ.norm_eq_one i, ?_⟩
    have hsum := sum_inner_pow_eq_add_framePotential (p := 2) hΦ
    norm_num at hsum hfp
    rw [hsum, hfp, add_sub_cancel]
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · rintro ⟨hn, hd, hnorm, hdes⟩
    have hΦ : IsUnitNormVectors Φ := isUnitNormVectors_iff.mpr hnorm
    refine ⟨by omega, by omega, hΦ, ?_⟩
    have hsum := sum_inner_pow_eq_add_framePotential (p := 2) hΦ
    norm_num at hsum ⊢
    rw [hsum] at hdes
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)] at hdes
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    linarith

/-- Any complex projective `p`-design (`1 ≤ p`) is a maximally orthogonal frame for `W(x) = x^{2p}`.
-/
theorem isMaximallyOrthogonalFrame_of_isComplexProjectiveDesign {d n p : ℕ} (hp : 1 ≤ p)
    {Φ : Fin n → ComplexSpace d} (hdes : IsComplexProjectiveDesign p Φ) :
    IsMaximallyOrthogonalFrame (fun x => x ^ (2 * (p : ℝ))) Φ := by
  rcases hdes with ⟨hd, _, hΦ, hfp⟩
  rw [isMaximallyOrthogonalFrame_iff]
  refine ⟨hΦ, fun Ψ hΨ => ?_⟩
  rw [overlapEnergy_def, ← framePotential_def, overlapEnergy_def, ← framePotential_def, hfp]
  exact welch_bound_general hd hp hΨ

end ProjectiveDesigns

/-! ### 3. Tight Frames, Looseness, and the Benedetto–Fickus Local-Minima Theorem -/

section TightnessAndLooseness

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_complex]

private noncomputable def frameOp {d n : ℕ} (Φ : Fin n → ComplexSpace d) (v : ComplexSpace d) :
    ComplexSpace d :=
  ∑ i : Fin n, ⟪Φ i, v⟫_ℂ • Φ i

private lemma frameOp_add {d n : ℕ} (Φ : Fin n → ComplexSpace d) (u v : ComplexSpace d) :
    frameOp Φ (u + v) = frameOp Φ u + frameOp Φ v := by
  simp only [frameOp, inner_add_right, add_smul, Finset.sum_add_distrib]

private lemma frameOp_sub {d n : ℕ} (Φ : Fin n → ComplexSpace d) (u v : ComplexSpace d) :
    frameOp Φ (u - v) = frameOp Φ u - frameOp Φ v := by
  simp only [frameOp, inner_sub_right, sub_smul, Finset.sum_sub_distrib]

private lemma frameOp_smul {d n : ℕ} (Φ : Fin n → ComplexSpace d) (c : ℂ) (v : ComplexSpace d) :
    frameOp Φ (c • v) = c • frameOp Φ v := by
  simp only [frameOp, inner_smul_right, smul_smul, Finset.smul_sum]

private lemma inner_frameOp_right {d n : ℕ} (Φ : Fin n → ComplexSpace d) (u v : ComplexSpace d) :
    ⟪u, frameOp Φ v⟫_ℂ = ∑ i : Fin n, ⟪u, Φ i⟫_ℂ * ⟪Φ i, v⟫_ℂ := by
  rw [frameOp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, mul_comm]

private lemma inner_frameOp_left {d n : ℕ} (Φ : Fin n → ComplexSpace d) (u v : ComplexSpace d) :
    ⟪frameOp Φ u, v⟫_ℂ = ∑ i : Fin n, ⟪u, Φ i⟫_ℂ * ⟪Φ i, v⟫_ℂ := by
  rw [frameOp, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_conj_symm]

private lemma inner_frameOp_symm {d n : ℕ} (Φ : Fin n → ComplexSpace d) (u v : ComplexSpace d) :
    ⟪frameOp Φ u, v⟫_ℂ = ⟪u, frameOp Φ v⟫_ℂ := by
  rw [inner_frameOp_left, inner_frameOp_right]

private lemma inner_frameOp_self {d n : ℕ} (Φ : Fin n → ComplexSpace d) (v : ComplexSpace d) :
    ⟪v, frameOp Φ v⟫_ℂ = ((∑ i : Fin n, overlap v (Φ i) ^ 2 : ℝ) : ℂ) := by
  rw [inner_frameOp_right, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (Φ i) v, ← Complex.star_def, mul_star_self_complex, overlap_def]

private lemma re_inner_frameOp_self {d n : ℕ} (Φ : Fin n → ComplexSpace d) (v : ComplexSpace d) :
    (⟪v, frameOp Φ v⟫_ℂ).re = ∑ i : Fin n, overlap v (Φ i) ^ 2 := by
  rw [inner_frameOp_self, Complex.ofReal_re]

private noncomputable def stdBasisVec {d : ℕ} (a : Fin d) : ComplexSpace d :=
  WithLp.toLp 2 (Pi.single a 1)

private lemma norm_stdBasisVec {d : ℕ} (a : Fin d) : ‖stdBasisVec a‖ = 1 := by
  have hsq : ‖stdBasisVec a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
    · simp [stdBasisVec]
    · intro b _ hba
      simp [stdBasisVec, hba]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  nlinarith [norm_nonneg (stdBasisVec a)]

private lemma inner_stdBasisVec_right {d : ℕ} (v : ComplexSpace d) (a : Fin d) :
    ⟪v, stdBasisVec a⟫_ℂ = star (v a) := by
  rw [inner_eq_sum_coords, Finset.sum_eq_single a]
  · simp [stdBasisVec]
  · intro b _ hba
    simp [stdBasisVec, hba]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

private lemma inner_stdBasisVec_left {d : ℕ} (a : Fin d) (v : ComplexSpace d) :
    ⟪stdBasisVec a, v⟫_ℂ = v a := by
  rw [← inner_conj_symm, inner_stdBasisVec_right, ← Complex.star_def, star_star]

private lemma inner_stdBasisVec_frameOp {d n : ℕ} (Φ : Fin n → ComplexSpace d) (a b : Fin d) :
    ⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ = ∑ i : Fin n, Φ i a * star (Φ i b) := by
  rw [inner_frameOp_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_stdBasisVec_left, inner_stdBasisVec_right]

private noncomputable def coordEnergy {d n : ℕ} (Φ : Fin n → ComplexSpace d) (a : Fin d) : ℝ :=
  ∑ i : Fin n, ‖Φ i a‖ ^ 2

private lemma sum_coordEnergy_eq {d n : ℕ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    (∑ a : Fin d, coordEnergy Φ a) = (n : ℝ) := by
  simp only [coordEnergy]
  rw [Finset.sum_comm]
  have hi : ∀ i : Fin n, (∑ a : Fin d, ‖Φ i a‖ ^ 2) = 1 := fun i => by
    rw [← EuclideanSpace.norm_sq_eq, hΦ.norm_eq_one i, one_pow]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_norm_inner_sq_eq_frameOp_coords {d n : ℕ} (Φ : Fin n → ComplexSpace d) :
    (∑ i : Fin n, ∑ j : Fin n, ‖⟪Φ i, Φ j⟫_ℂ‖ ^ 2) =
      ∑ a : Fin d, ∑ b : Fin d, ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2 := by
  have hlhs :
      (((∑ i : Fin n, ∑ j : Fin n, ‖⟪Φ i, Φ j⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) := by
    simp only [Complex.ofReal_sum, ← star_mul_self_complex, inner_eq_sum_coords, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have hrhs :
      (((∑ a : Fin d, ∑ b : Fin d,
          ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
          Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) := by
    simp only [Complex.ofReal_sum, ← mul_star_self_complex, inner_stdBasisVec_frameOp, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine Complex.ofReal_injective (hlhs.trans ?_)
  rw [hrhs]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b)) =
      ∑ i : Fin n, ∑ a : Fin d, ∑ j : Fin n, ∑ b : Fin d,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h2 :
      (∑ i : Fin n, ∑ a : Fin d, ∑ j : Fin n, ∑ b : Fin d,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b)) =
      ∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin d,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) :=
    Finset.sum_comm
  have h3 :
      (∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin d,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b)) =
      ∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, ∑ j : Fin n,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have h4 :
      (∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d, ∑ j : Fin n,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b)) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n, ∑ j : Fin n,
        Φ i a * star (Φ j a) * (star (Φ i b) * Φ j b) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  exact h1.trans (h2.trans (h3.trans h4))

private lemma looseness_eq_sum_sq {d n : ℕ} (hd : 1 ≤ d) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) :
    looseness Φ =
      (∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2) +
        ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
          ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hsum_all := sum_inner_pow_eq_add_framePotential (p := 1) hΦ
  simp only [Nat.mul_one, Nat.cast_one] at hsum_all
  rw [sum_norm_inner_sq_eq_frameOp_coords] at hsum_all
  have hdiag : ∀ a : Fin d,
      ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ‖ ^ 2 = coordEnergy Φ a ^ 2 := fun a => by
    have h1 : ⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ = ((coordEnergy Φ a : ℝ) : ℂ) := by
      rw [inner_stdBasisVec_frameOp, coordEnergy, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_star_self_complex]
    have hnn : 0 ≤ coordEnergy Φ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hsplit :
      (∑ a : Fin d, ∑ b : Fin d, ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2) =
        (∑ a : Fin d, coordEnergy Φ a ^ 2) +
          ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
            ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag]
  have hvar :
      (∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2) =
        (∑ a : Fin d, coordEnergy Φ a ^ 2) - (n : ℝ) ^ 2 / (d : ℝ) := by
    have hsum_c := sum_coordEnergy_eq hΦ
    have hterm : ∀ a : Fin d,
        (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2 =
          coordEnergy Φ a ^ 2 - 2 * ((n : ℝ) / (d : ℝ)) * coordEnergy Φ a +
            ((n : ℝ) / (d : ℝ)) ^ 2 := fun _ => by ring
    have h1 : (∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2) =
        (∑ a : Fin d, coordEnergy Φ a ^ 2) -
          2 * ((n : ℝ) / (d : ℝ)) * (∑ a : Fin d, coordEnergy Φ a) +
          (d : ℝ) * ((n : ℝ) / (d : ℝ)) ^ 2 := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [h1, hsum_c]
    field_simp
    ring
  rw [looseness_def]
  linarith

/-- Nonnegativity of frame looseness `λ(Φ) ≥ 0` for any unit-norm vectors in `ℂ^d` (`1 ≤ d`). -/
theorem looseness_nonneg {d n : ℕ} (hd : 1 ≤ d) {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) : 0 ≤ looseness Φ := by
  rw [looseness_def]
  linarith [welch_bound_one hd hΦ]

private lemma frameOp_eq_smul_iff_isTightFrame {d n : ℕ} (hdn : d ≤ n) {A : ℝ} (hA : 0 < A)
    (Φ : Fin n → ComplexSpace d) :
    (∀ v : ComplexSpace d, frameOp Φ v = (A : ℂ) • v) ↔ IsTightFrame Φ A := by
  constructor
  · intro hop
    rw [isTightFrame_iff, isFiniteFrame_iff]
    refine ⟨hdn, hA, le_rfl, fun v => ?_⟩
    have hre : ∑ i : Fin n, overlap v (Φ i) ^ 2 = A * ‖v‖ ^ 2 := by
      rw [← re_inner_frameOp_self, hop v, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [sq]
    exact ⟨hre.ge, hre.le⟩
  · intro ht v
    rw [isTightFrame_iff, isFiniteFrame_iff] at ht
    obtain ⟨_, _, _, hbounds⟩ := ht
    have hquad : ∀ w : ComplexSpace d,
        (⟪w, frameOp Φ w - (A : ℂ) • w⟫_ℂ).re = 0 := fun w => by
      have hw := le_antisymm (hbounds w).2 (hbounds w).1
      rw [inner_sub_right, Complex.sub_re, re_inner_frameOp_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hw]
      simp [sq]
    have hsymm : ∀ u w : ComplexSpace d,
        ⟪frameOp Φ u - (A : ℂ) • u, w⟫_ℂ = ⟪u, frameOp Φ w - (A : ℂ) • w⟫_ℂ := fun u w => by
      rw [inner_sub_left, inner_sub_right, inner_frameOp_symm, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    have hre0 : ∀ u w : ComplexSpace d, (⟪u, frameOp Φ w - (A : ℂ) • w⟫_ℂ).re = 0 := by
      intro u w
      set Tu := frameOp Φ u - (A : ℂ) • u
      set Tw := frameOp Φ w - (A : ℂ) • w
      have hplus := hquad (u + w)
      have hminus := hquad (u - w)
      have hlin1 : frameOp Φ (u + w) - (A : ℂ) • (u + w) = Tu + Tw := by
        simp only [Tu, Tw, frameOp_add, smul_add]; abel
      have hlin2 : frameOp Φ (u - w) - (A : ℂ) • (u - w) = Tu - Tw := by
        simp only [Tu, Tw, frameOp_sub, smul_sub]; abel
      rw [hlin1] at hplus
      rw [hlin2] at hminus
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        Complex.add_re, Complex.sub_re] at hplus hminus
      have hwu : (⟪w, Tu⟫_ℂ).re = (⟪u, Tw⟫_ℂ).re := by
        simp only [Tu, Tw]
        rw [← hsymm u w, ← inner_conj_symm, Complex.conj_re]
      linarith
    have him0 : ∀ u w : ComplexSpace d, (⟪u, frameOp Φ w - (A : ℂ) • w⟫_ℂ).im = 0 := by
      intro u w
      have hi := hre0 (Complex.I • u) w
      rw [inner_smul_left, Complex.conj_I] at hi
      simpa using hi
    have hzero : ⟪frameOp Φ v - (A : ℂ) • v, frameOp Φ v - (A : ℂ) • v⟫_ℂ = 0 := by
      apply Complex.ext
      · exact hre0 _ _
      · exact him0 _ _
    rw [inner_self_eq_norm_sq_to_K] at hzero
    have hnorm0 : ‖frameOp Φ v - (A : ℂ) • v‖ ^ 2 = 0 :=
      Complex.ofReal_injective (by simpa using hzero)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Characterization of tight unit-norm frames by zero frame looseness `λ(Φ) = 0`. -/
theorem looseness_eq_zero_iff_isTightUnitNormFrame {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    looseness Φ = 0 ↔ IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
  rw [isTightUnitNormFrame_iff, and_iff_right hΦ, ← frameOp_eq_smul_iff_isTightFrame hdn hA_pos,
    looseness_eq_sum_sq hd hΦ]
  have hnn1 : 0 ≤ ∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
      ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoord : ∀ (v : ComplexSpace d) (a : Fin d),
      (frameOp Φ v) a = ∑ b : Fin d, v b * ⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ := by
    intro v a
    have hlhs : (frameOp Φ v) a = ∑ i : Fin n, ∑ b : Fin d, star (Φ i b) * v b * Φ i a := by
      simp only [frameOp, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, inner_eq_sum_coords, Finset.sum_mul]
    have hrhs :
        (∑ b : Fin d, v b * ⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ) =
          ∑ b : Fin d, ∑ i : Fin n, v b * (Φ i a * star (Φ i b)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_stdBasisVec_frameOp, Finset.mul_sum]
    rw [hlhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro h0
    have h1 : (∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2) = 0 := by linarith
    have h2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at h1
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    intro v
    ext a
    rw [hcoord, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hoff : ∀ b ∈ Finset.univ.erase a,
        v b * ⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ = 0 := by
      intro b hb
      have h2a := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        (h2 a (Finset.mem_univ a)) b hb
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h2a), mul_zero]
    rw [Finset.sum_eq_zero hoff, add_zero]
    have hdiag_a : ⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ =
        (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
      have ha_eq : coordEnergy Φ a = (n : ℝ) / (d : ℝ) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (h1 a (Finset.mem_univ a)))
      rw [← ha_eq, inner_stdBasisVec_frameOp, coordEnergy, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_star_self_complex]
    simp [hdiag_a, mul_comm]
  · intro hop
    have hdiag_a : ∀ a : Fin d, coordEnergy Φ a = (n : ℝ) / (d : ℝ) := by
      intro a
      have h1 : ⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ =
          (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
        rw [hop (stdBasisVec a), inner_smul_right, inner_self_eq_norm_sq_to_K, norm_stdBasisVec]
        simp
      have h2 : ⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ = ((coordEnergy Φ a : ℝ) : ℂ) := by
        rw [inner_stdBasisVec_frameOp, coordEnergy, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_star_self_complex]
      exact Complex.ofReal_injective (h2.symm.trans h1)
    have hoff_ab : ∀ a : Fin d, ∀ b ∈ Finset.univ.erase a,
        ⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ = 0 := by
      intro a b hb
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      rw [hop (stdBasisVec b), inner_smul_right, inner_stdBasisVec_left]
      simp [stdBasisVec, hab]
    have hs1 : (∑ a : Fin d, (coordEnergy Φ a - (n : ℝ) / (d : ℝ)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [hdiag_a a]
    have hs2 : (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        ‖⟪stdBasisVec a, frameOp Φ (stdBasisVec b)⟫_ℂ‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => by simp [hoff_ab a b hb]
    linarith

/-- Equivalence between complex projective `1`-designs and tight unit-norm frames. -/
theorem isComplexProjectiveDesign_one_iff_isTightUnitNormFrame {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    IsComplexProjectiveDesign 1 Φ ↔ IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) := by
  rw [← looseness_eq_zero_iff_isTightUnitNormFrame hd hdn hΦ, looseness_def,
    isComplexProjectiveDesign_iff]
  simp only [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one, and_iff_right hΦ,
    and_iff_right hd, and_iff_right (by omega : 1 ≤ n), sub_eq_zero]

private lemma framePotential_one_update {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (k : Fin n) {w : ComplexSpace d} (hw : ‖w‖ = 1) :
    framePotential 1 (Function.update Φ k w) - framePotential 1 Φ =
      2 * (((⟪w, frameOp Φ w⟫_ℂ).re - ‖⟪w, Φ k⟫_ℂ‖ ^ 2) -
           ((⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1)) := by
  have hΦ' : IsUnitNormVectors (Function.update Φ k w) := by
    rw [isUnitNormVectors_iff]
    intro i
    by_cases hi : i = k <;> simp [hi, hw, hΦ.norm_eq_one]
  have hsum_split : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (∑ i : Fin n, ∑ j : Fin n, ‖⟪Ψ i, Ψ j⟫_ℂ‖ ^ 2) =
        1 + (∑ j ∈ Finset.univ.erase k, ‖⟪Ψ k, Ψ j⟫_ℂ‖ ^ 2) +
          (∑ i ∈ Finset.univ.erase k, ‖⟪Ψ i, Ψ k⟫_ℂ‖ ^ 2) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, ‖⟪Ψ i, Ψ j⟫_ℂ‖ ^ 2 := by
    intro Ψ hΨ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hΨ.inner_self_eq_one k, norm_one, one_pow]
    simp_rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_add_distrib]
    ring
  have h1 := sum_inner_pow_eq_add_framePotential (p := 1) hΦ'
  have h0 := sum_inner_pow_eq_add_framePotential (p := 1) hΦ
  simp only [Nat.mul_one, Nat.cast_one] at h1 h0
  rw [hsum_split _ hΦ'] at h1
  rw [hsum_split _ hΦ] at h0
  have herase_eq :
      (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
          ‖⟪Function.update Φ k w i, Function.update Φ k w j⟫_ℂ‖ ^ 2) =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, ‖⟪Φ i, Φ j⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hi, Finset.ne_of_mem_erase hj]
  have hrow_w :
      (∑ j ∈ Finset.univ.erase k, ‖⟪Function.update Φ k w k, Function.update Φ k w j⟫_ℂ‖ ^ 2) =
        (⟪w, frameOp Φ w⟫_ℂ).re - ‖⟪w, Φ k⟫_ℂ‖ ^ 2 := by
    have hs : (∑ j ∈ Finset.univ.erase k, ‖⟪w, Φ j⟫_ℂ‖ ^ 2) =
        (∑ j : Fin n, ‖⟪w, Φ j⟫_ℂ‖ ^ 2) - ‖⟪w, Φ k⟫_ℂ‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
    rw [re_inner_frameOp_self]
    simp only [overlap_def] at hs ⊢
    rw [← hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  have hcol_w :
      (∑ i ∈ Finset.univ.erase k, ‖⟪Function.update Φ k w i, Function.update Φ k w k⟫_ℂ‖ ^ 2) =
        (⟪w, frameOp Φ w⟫_ℂ).re - ‖⟪w, Φ k⟫_ℂ‖ ^ 2 := by
    rw [← hrow_w]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp only [Function.update_of_ne hik, Function.update_self]
    rw [← inner_conj_symm (Φ i) w, RCLike.norm_conj]
  have hrow_k :
      (∑ j ∈ Finset.univ.erase k, ‖⟪Φ k, Φ j⟫_ℂ‖ ^ 2) =
        (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1 := by
    have hs : (∑ j ∈ Finset.univ.erase k, ‖⟪Φ k, Φ j⟫_ℂ‖ ^ 2) =
        (∑ j : Fin n, ‖⟪Φ k, Φ j⟫_ℂ‖ ^ 2) - ‖⟪Φ k, Φ k⟫_ℂ‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; ring
    rw [hΦ.inner_self_eq_one k, norm_one, one_pow] at hs
    rw [hs, re_inner_frameOp_self]
    simp [overlap_def]
  have hcol_k :
      (∑ i ∈ Finset.univ.erase k, ‖⟪Φ i, Φ k⟫_ℂ‖ ^ 2) =
        (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1 := by
    rw [← hrow_k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (Φ i) (Φ k), RCLike.norm_conj]
  linarith

private noncomputable def greatCircle {d : ℕ} (u v : ComplexSpace d) (t : ℝ) : ComplexSpace d :=
  (Real.cos t : ℂ) • u + (Real.sin t : ℂ) • v

private lemma norm_greatCircle {d : ℕ} {u v : ComplexSpace d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) (t : ℝ) : ‖greatCircle u v t‖ = 1 := by
  have hsq : ‖greatCircle u v t‖ ^ 2 = 1 := by
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv]; simp
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
    have hc : ⟪greatCircle u v t, greatCircle u v t⟫_ℂ = 1 := by
      rw [greatCircle]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, huu, hvv, huv, hvu, mul_one, mul_zero, add_zero, zero_add]
      rw [← sq, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq t, Complex.ofReal_one]
    rw [inner_self_eq_norm_sq_to_K] at hc
    exact Complex.ofReal_injective (by simpa using hc)
  nlinarith [norm_nonneg (greatCircle u v t)]

private lemma norm_greatCircle_sub_le {d : ℕ} {u v : ComplexSpace d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (ht : |t| ≤ 1) : ‖greatCircle u v t - u‖ ≤ 2 * |t| := by
  have hdiff : greatCircle u v t - u =
      ((Real.cos t - 1 : ℝ) : ℂ) • u + (Real.sin t : ℂ) • v := by
    simp only [greatCircle, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hcos_id : Real.cos t - 1 = - (2 * Real.sin (t / 2) ^ 2) := by
    have h1 := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h1
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have hsin_half : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hcos : |Real.cos t - 1| ≤ |t| := by
    rw [hcos_id, abs_neg, abs_of_nonneg (by positivity)]
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin_half 2
      simpa [sq_abs] using this
    nlinarith [abs_nonneg t, sq_abs t]
  have hsin : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  calc
    ‖greatCircle u v t - u‖
      ≤ ‖((Real.cos t - 1 : ℝ) : ℂ) • u‖ + ‖(Real.sin t : ℂ) • v‖ := by
        rw [hdiff]; exact norm_add_le _ _
    _ = |Real.cos t - 1| + |Real.sin t| := by
        simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu, hv, mul_one]
    _ ≤ 2 * |t| := by linarith

private lemma framePotential_one_greatCircle {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) (k : Fin n) {v : ComplexSpace d} (hv : ‖v‖ = 1)
    (hkv : ⟪Φ k, v⟫_ℂ = 0) (t : ℝ) :
    framePotential 1 (Function.update Φ k (greatCircle (Φ k) v t)) - framePotential 1 Φ =
      2 * Real.sin t *
        (2 * Real.cos t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
          Real.sin t * ((⟪v, frameOp Φ v⟫_ℂ).re - (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re + 1)) := by
  have hw := norm_greatCircle (hΦ.norm_eq_one k) hv hkv t
  rw [framePotential_one_update hΦ k hw]
  have hvk : ⟪v, Φ k⟫_ℂ = 0 := by rw [← inner_conj_symm, hkv]; simp
  have hinner_k : ‖⟪greatCircle (Φ k) v t, Φ k⟫_ℂ‖ ^ 2 = Real.cos t ^ 2 := by
    simp only [greatCircle, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      hΦ.inner_self_eq_one k, hvk, mul_one, mul_zero, add_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hquad :
      (⟪greatCircle (Φ k) v t, frameOp Φ (greatCircle (Φ k) v t)⟫_ℂ).re =
        Real.cos t ^ 2 * (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re +
          2 * Real.cos t * Real.sin t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
          Real.sin t ^ 2 * (⟪v, frameOp Φ v⟫_ℂ).re := by
    have h1 : ⟪greatCircle (Φ k) v t, frameOp Φ (greatCircle (Φ k) v t)⟫_ℂ =
        ((Real.cos t ^ 2 : ℝ) : ℂ) * ⟪Φ k, frameOp Φ (Φ k)⟫_ℂ +
          ((Real.cos t * Real.sin t : ℝ) : ℂ) *
            (⟪Φ k, frameOp Φ v⟫_ℂ + ⟪v, frameOp Φ (Φ k)⟫_ℂ) +
          ((Real.sin t ^ 2 : ℝ) : ℂ) * ⟪v, frameOp Φ v⟫_ℂ := by
      simp only [greatCircle, frameOp_add, frameOp_smul, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_pow,
        Complex.ofReal_mul]
      ring
    have hsym : (⟪Φ k, frameOp Φ v⟫_ℂ + ⟪v, frameOp Φ (Φ k)⟫_ℂ).re =
        2 * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re := by
      rw [← inner_frameOp_symm Φ v (Φ k), ← inner_conj_symm, Complex.add_re, Complex.conj_re]
      ring
    rw [h1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hsym]
    ring
  rw [hinner_k, hquad]
  have htrig : Real.cos t ^ 2 - 1 = - Real.sin t ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq t]
  calc
    2 * ((Real.cos t ^ 2 * (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re +
            2 * Real.cos t * Real.sin t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
            Real.sin t ^ 2 * (⟪v, frameOp Φ v⟫_ℂ).re - Real.cos t ^ 2) -
          ((⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1))
      = 2 * ((Real.cos t ^ 2 - 1) * ((⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1) +
          2 * Real.cos t * Real.sin t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
          Real.sin t ^ 2 * (⟪v, frameOp Φ v⟫_ℂ).re) := by ring
    _ = 2 * ((- Real.sin t ^ 2) * ((⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re - 1) +
          2 * Real.cos t * Real.sin t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
          Real.sin t ^ 2 * (⟪v, frameOp Φ v⟫_ℂ).re) := by rw [htrig]
    _ = 2 * Real.sin t *
          (2 * Real.cos t * (⟪v, frameOp Φ (Φ k)⟫_ℂ).re +
            Real.sin t * ((⟪v, frameOp Φ v⟫_ℂ).re - (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re + 1)) := by
        ring

private lemma local_min_eigenvector {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (∀ i, ‖Ψ i - Φ i‖ < δ) → framePotential 1 Φ ≤ framePotential 1 Ψ) (k : Fin n) :
    frameOp Φ (Φ k) = (((⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re : ℝ) : ℂ) • Φ k := by
  set μ : ℝ := (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re
  set y : ComplexSpace d := frameOp Φ (Φ k) - (μ : ℂ) • Φ k
  have hinner_real : ⟪Φ k, frameOp Φ (Φ k)⟫_ℂ = (μ : ℂ) := by
    dsimp [μ]
    rw [inner_frameOp_self, Complex.ofReal_re]
  have hky : ⟪Φ k, y⟫_ℂ = 0 := by
    simp only [y, inner_sub_right, inner_smul_right, hinner_real, hΦ.inner_self_eq_one k, mul_one,
      sub_self]
  by_cases hy : y = 0
  · exact sub_eq_zero.mp hy
  · exfalso
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let v : ComplexSpace d := ((-‖y‖⁻¹ : ℝ) : ℂ) • y
    have hv : ‖v‖ = 1 := by
      simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    have hkv : ⟪Φ k, v⟫_ℂ = 0 := by
      simp only [v, inner_smul_right, hky, mul_zero]
    have hvy : ⟪v, frameOp Φ (Φ k)⟫_ℂ = ((-‖y‖ : ℝ) : ℂ) := by
      have hdecomp : frameOp Φ (Φ k) = y + (μ : ℂ) • Φ k := by simp [y]
      have hyk : ⟪y, Φ k⟫_ℂ = 0 := by rw [← inner_conj_symm, hky]; simp
      rw [hdecomp]
      simp only [v, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        hyk, mul_zero, add_zero, inner_self_eq_norm_sq_to_K]
      push_cast
      field_simp [hy_pos.ne']
      rfl
    set C : ℝ := |(⟪v, frameOp Φ v⟫_ℂ).re - μ + 1| + 1
    have hC_pos : 0 < C := by positivity
    set t : ℝ := min (min (δ / 3) 1) (‖y‖ / (2 * C))
    have ht_pos : 0 < t := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have ht_lt_pi_div_three : t < Real.pi / 3 := by linarith [Real.pi_gt_three]
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_gt_three])
    have hsin_le : Real.sin t ≤ t := Real.sin_le ht_pos.le
    have hcos_ge : 1 / 2 ≤ Real.cos t := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ht_pos.le
        (by linarith [Real.pi_gt_three]) ht_lt_pi_div_three.le
    have hpert_norm :
        ∀ i : Fin n, ‖Function.update Φ k (greatCircle (Φ k) v t) i - Φ i‖ < δ := by
      intro i
      by_cases hi : i = k
      · subst i
        simp only [Function.update_self]
        have hle := norm_greatCircle_sub_le (hΦ.norm_eq_one k) hv
          (by rwa [abs_of_pos ht_pos])
        rw [abs_of_pos ht_pos] at hle
        have ht_δ : t ≤ δ / 3 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      · simp [hi, hδ]
    have hpert_unit : IsUnitNormVectors (Function.update Φ k (greatCircle (Φ k) v t)) := by
      rw [isUnitNormVectors_iff]
      intro i
      by_cases hi : i = k
      · subst i; simp [norm_greatCircle (hΦ.norm_eq_one k) hv hkv t]
      · simp [hi, hΦ.norm_eq_one i]
    have hle_min := hmin _ hpert_unit hpert_norm
    have hdiff := framePotential_one_greatCircle hΦ k hv hkv t
    rw [hvy, Complex.ofReal_re] at hdiff
    have ht_C : t * C ≤ ‖y‖ / 2 := by
      have ht_le : t ≤ ‖y‖ / (2 * C) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at ht_le
      linarith
    have hbracket :
        2 * Real.cos t * (-‖y‖) + Real.sin t * ((⟪v, frameOp Φ v⟫_ℂ).re - μ + 1) < 0 := by
      have h1 : Real.sin t * ((⟪v, frameOp Φ v⟫_ℂ).re - μ + 1) ≤ t * C := by
        calc
          Real.sin t * ((⟪v, frameOp Φ v⟫_ℂ).re - μ + 1)
            ≤ Real.sin t * |(⟪v, frameOp Φ v⟫_ℂ).re - μ + 1| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hsin_pos.le
          _ ≤ t * C :=
              mul_le_mul hsin_le (by simp [C]) (abs_nonneg _) ht_pos.le
      nlinarith
    have hlt_zero :
        framePotential 1 (Function.update Φ k (greatCircle (Φ k) v t)) -
          framePotential 1 Φ < 0 := by
      rw [hdiff]
      exact mul_neg_of_pos_of_neg (by positivity) hbracket
    linarith

private noncomputable def rotPair {d n : ℕ} (Φ : Fin n → ComplexSpace d) (k l : Fin n) (t : ℝ) :
    Fin n → ComplexSpace d :=
  Function.update
    (Function.update Φ k ((Real.cos t : ℂ) • Φ k + (Real.sin t : ℂ) • Φ l))
    l ((- (Real.sin t : ℂ)) • Φ k + (Real.cos t : ℂ) • Φ l)

private lemma rotPair_unit {d n : ℕ} {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    {k l : Fin n} (hkl : ⟪Φ k, Φ l⟫_ℂ = 0) (t : ℝ) :
    IsUnitNormVectors (rotPair Φ k l t) := by
  rw [isUnitNormVectors_iff]
  intro i
  by_cases hil : i = l
  · subst i
    simp only [rotPair, Function.update_self]
    have h2 : (- (Real.sin t : ℂ)) • Φ k + (Real.cos t : ℂ) • Φ l =
        greatCircle (Φ l) (- Φ k) t := by
      rw [greatCircle, neg_smul, smul_neg, add_comm]
    rw [h2]
    refine norm_greatCircle (hΦ.norm_eq_one l) ?_ ?_ t
    · simp [hΦ.norm_eq_one k]
    · rw [inner_neg_right, ← inner_conj_symm, hkl]; simp
  · by_cases hik : i = k
    · subst i
      simp only [rotPair, Function.update_of_ne hil, Function.update_self]
      exact norm_greatCircle (hΦ.norm_eq_one k) (hΦ.norm_eq_one l) hkl t
    · simp [rotPair, hil, hik, hΦ.norm_eq_one i]

private lemma rotPair_frameOp {d n : ℕ} (Φ : Fin n → ComplexSpace d) {k l : Fin n} (hne : k ≠ l)
    (t : ℝ) (v : ComplexSpace d) :
    frameOp (rotPair Φ k l t) v = frameOp Φ v := by
  simp only [frameOp]
  have hsplit : ∀ Ψ : Fin n → ComplexSpace d,
      (∑ i : Fin n, ⟪Ψ i, v⟫_ℂ • Ψ i) =
        ⟪Ψ k, v⟫_ℂ • Ψ k + ⟪Ψ l, v⟫_ℂ • Ψ l +
          ∑ i ∈ (Finset.univ.erase k).erase l, ⟪Ψ i, v⟫_ℂ • Ψ i := by
    intro Ψ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩)]
    abel
  rw [hsplit (rotPair Φ k l t), hsplit Φ]
  have hrest :
      (∑ i ∈ (Finset.univ.erase k).erase l, ⟪rotPair Φ k l t i, v⟫_ℂ • rotPair Φ k l t i) =
        ∑ i ∈ (Finset.univ.erase k).erase l, ⟪Φ i, v⟫_ℂ • Φ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i ≠ l := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [rotPair, hil, hik]
  rw [hrest]
  congr 1
  simp only [rotPair, Function.update_self, Function.update_of_ne hne, inner_add_left,
    inner_smul_left, Complex.conj_ofReal, smul_add, smul_smul]
  have htrig : ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq t, Complex.ofReal_one]
  calc
    (((Real.cos t : ℂ) * ⟪Φ k, v⟫_ℂ + (Real.sin t : ℂ) * ⟪Φ l, v⟫_ℂ) * (Real.cos t : ℂ)) • Φ k +
        (((Real.cos t : ℂ) * ⟪Φ k, v⟫_ℂ + (Real.sin t : ℂ) * ⟪Φ l, v⟫_ℂ) * (Real.sin t : ℂ)) • Φ l +
        (((starRingEnd ℂ (-(Real.sin t : ℂ)) * ⟪Φ k, v⟫_ℂ + (Real.cos t : ℂ) * ⟪Φ l, v⟫_ℂ) *
            (-(Real.sin t : ℂ))) • Φ k +
          ((starRingEnd ℂ (-(Real.sin t : ℂ)) * ⟪Φ k, v⟫_ℂ + (Real.cos t : ℂ) * ⟪Φ l, v⟫_ℂ) *
            (Real.cos t : ℂ)) • Φ l)
      = (((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) * ⟪Φ k, v⟫_ℂ) • Φ k +
          (((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) * ⟪Φ l, v⟫_ℂ) • Φ l := by
        simp only [map_neg, Complex.conj_ofReal]
        module
    _ = ⟪Φ k, v⟫_ℂ • Φ k + ⟪Φ l, v⟫_ℂ • Φ l := by rw [htrig, one_mul, one_mul]

private lemma rotPair_framePotential_one {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) {k l : Fin n} (hne : k ≠ l) (hkl : ⟪Φ k, Φ l⟫_ℂ = 0) (t : ℝ) :
    framePotential 1 (rotPair Φ k l t) = framePotential 1 Φ := by
  have hΨ := rotPair_unit hΦ hkl t
  have hsum_fp : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (n : ℝ) + framePotential 1 Ψ = ∑ i : Fin n, (⟪Ψ i, frameOp Ψ (Ψ i)⟫_ℂ).re := by
    intro Ψ hΨ'
    have hs := sum_inner_pow_eq_add_framePotential (p := 1) hΨ'
    simp only [Nat.mul_one, Nat.cast_one] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [re_inner_frameOp_self]
    simp [overlap_def]
  have h1 := hsum_fp (rotPair Φ k l t) hΨ
  have h0 := hsum_fp Φ hΦ
  simp_rw [rotPair_frameOp Φ hne t] at h1
  have hsplit : ∀ Ψ : Fin n → ComplexSpace d,
      (∑ i : Fin n, (⟪Ψ i, frameOp Φ (Ψ i)⟫_ℂ).re) =
        (⟪Ψ k, frameOp Φ (Ψ k)⟫_ℂ).re + (⟪Ψ l, frameOp Φ (Ψ l)⟫_ℂ).re +
          ∑ i ∈ (Finset.univ.erase k).erase l, (⟪Ψ i, frameOp Φ (Ψ i)⟫_ℂ).re := by
    intro Ψ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l⟩)]
    ring
  rw [hsplit] at h1 h0
  have hrest :
      (∑ i ∈ (Finset.univ.erase k).erase l,
          (⟪rotPair Φ k l t i, frameOp Φ (rotPair Φ k l t i)⟫_ℂ).re) =
        ∑ i ∈ (Finset.univ.erase k).erase l, (⟪Φ i, frameOp Φ (Φ i)⟫_ℂ).re := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i ≠ l := (Finset.mem_erase.mp hi).1
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [rotPair, hil, hik]
  rw [hrest] at h1
  have hpair :
      ⟪rotPair Φ k l t k, frameOp Φ (rotPair Φ k l t k)⟫_ℂ +
        ⟪rotPair Φ k l t l, frameOp Φ (rotPair Φ k l t l)⟫_ℂ =
      ⟪Φ k, frameOp Φ (Φ k)⟫_ℂ + ⟪Φ l, frameOp Φ (Φ l)⟫_ℂ := by
    simp only [rotPair, Function.update_self, Function.update_of_ne hne, frameOp_add,
      frameOp_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      map_neg, Complex.conj_ofReal]
    have htrig : ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq t, Complex.ofReal_one]
    trans (((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) * ⟪Φ k, frameOp Φ (Φ k)⟫_ℂ +
      ((Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2) * ⟪Φ l, frameOp Φ (Φ l)⟫_ℂ)
    · ring
    · rw [htrig, one_mul, one_mul]
  have hpair_re := congrArg Complex.re hpair
  simp only [Complex.add_re] at hpair_re
  linarith

private lemma local_min_equal_eigenvalues {d n : ℕ} {Φ : Fin n → ComplexSpace d}
    (hΦ : IsUnitNormVectors Φ) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (∀ i, ‖Ψ i - Φ i‖ < δ) → framePotential 1 Φ ≤ framePotential 1 Ψ) (k l : Fin n) :
    (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re = (⟪Φ l, frameOp Φ (Φ l)⟫_ℂ).re := by
  by_cases hkl_eq : k = l
  · rw [hkl_eq]
  · set μk : ℝ := (⟪Φ k, frameOp Φ (Φ k)⟫_ℂ).re
    set μl : ℝ := (⟪Φ l, frameOp Φ (Φ l)⟫_ℂ).re
    by_contra hne_μ
    have heig_k := local_min_eigenvector hΦ hδ hmin k
    have heig_l := local_min_eigenvector hΦ hδ hmin l
    have horth : ⟪Φ k, Φ l⟫_ℂ = 0 := by
      have h1 : (μk : ℂ) * ⟪Φ k, Φ l⟫_ℂ = (μl : ℂ) * ⟪Φ k, Φ l⟫_ℂ := by
        calc
          (μk : ℂ) * ⟪Φ k, Φ l⟫_ℂ = ⟪((μk : ℂ) • Φ k), Φ l⟫_ℂ := by
            rw [inner_smul_left, Complex.conj_ofReal]
          _ = ⟪frameOp Φ (Φ k), Φ l⟫_ℂ := by rw [← heig_k]
          _ = ⟪Φ k, frameOp Φ (Φ l)⟫_ℂ := inner_frameOp_symm Φ (Φ k) (Φ l)
          _ = ⟪Φ k, (μl : ℂ) • Φ l⟫_ℂ := by rw [heig_l]
          _ = (μl : ℂ) * ⟪Φ k, Φ l⟫_ℂ := inner_smul_right _ _ _
      have hdiff_ne : ((μk : ℂ) - (μl : ℂ)) ≠ 0 := by
        intro h0
        exact hne_μ (Complex.ofReal_injective (sub_eq_zero.mp h0))
      have hmul0 : ((μk : ℂ) - (μl : ℂ)) * ⟪Φ k, Φ l⟫_ℂ = 0 := by
        rw [sub_mul]
        exact sub_eq_zero.mpr h1
      exact (mul_eq_zero.mp hmul0).resolve_left hdiff_ne
    set t : ℝ := min (δ / 5) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have ht_lt_pi_div_two : t < Real.pi / 2 := by
      have h1 : t ≤ 1 / 2 := min_le_right _ _
      linarith [Real.pi_gt_three]
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_gt_three])
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_lt_pi_div_two⟩
    let Ψ := rotPair Φ k l t
    have hΨ_unit := rotPair_unit hΦ horth t
    have hΨ_close : ∀ i : Fin n, ‖Ψ i - Φ i‖ < δ / 2 := by
      intro i
      by_cases hil : i = l
      · subst i
        have h1 : Ψ l - Φ l = greatCircle (Φ l) (- Φ k) t - Φ l := by
          simp only [Ψ, rotPair, Function.update_self, greatCircle, neg_smul, smul_neg, add_comm]
        rw [h1]
        have hneg_norm : ‖- Φ k‖ = 1 := by rw [norm_neg, hΦ.norm_eq_one k]
        have hle := norm_greatCircle_sub_le (hΦ.norm_eq_one l) hneg_norm
          (by rwa [abs_of_pos ht_pos])
        rw [abs_of_pos ht_pos] at hle
        have ht_δ : t ≤ δ / 5 := min_le_left _ _
        linarith
      · by_cases hik : i = k
        · subst i
          have h1 : Ψ k - Φ k = greatCircle (Φ k) (Φ l) t - Φ k := by
            simp only [Ψ, rotPair, Function.update_of_ne hil, Function.update_self, greatCircle]
          rw [h1]
          have hle := norm_greatCircle_sub_le (hΦ.norm_eq_one k) (hΦ.norm_eq_one l)
            (by rwa [abs_of_pos ht_pos])
          rw [abs_of_pos ht_pos] at hle
          have ht_δ : t ≤ δ / 5 := min_le_left _ _
          linarith
        · simp [Ψ, rotPair, hil, hik, half_pos hδ]
    have hΨ_min : ∀ Ξ : Fin n → ComplexSpace d, IsUnitNormVectors Ξ →
        (∀ i, ‖Ξ i - Ψ i‖ < δ / 2) → framePotential 1 Ψ ≤ framePotential 1 Ξ := by
      intro Ξ hΞ hΞ_close
      rw [rotPair_framePotential_one hΦ hkl_eq horth t]
      refine hmin Ξ hΞ fun i => ?_
      calc
        ‖Ξ i - Φ i‖ ≤ ‖Ξ i - Ψ i‖ + ‖Ψ i - Φ i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hΞ_close i) (hΨ_close i)
        _ = δ := add_halves δ
    have hΨ_eig := local_min_eigenvector hΨ_unit (by positivity : 0 < δ / 2) hΨ_min k
    simp_rw [rotPair_frameOp Φ hkl_eq t] at hΨ_eig
    have hΨ_k : rotPair Φ k l t k = (Real.cos t : ℂ) • Φ k + (Real.sin t : ℂ) • Φ l := by
      simp [rotPair, hkl_eq]
    rw [hΨ_k, frameOp_add, frameOp_smul, frameOp_smul, heig_k, heig_l] at hΨ_eig
    set ν : ℝ := (⟪(Real.cos t : ℂ) • Φ k + (Real.sin t : ℂ) • Φ l,
      (Real.cos t : ℂ) • ((μk : ℂ) • Φ k) + (Real.sin t : ℂ) • ((μl : ℂ) • Φ l)⟫_ℂ).re
    have hinner_k := congrArg (fun z => ⟪Φ k, z⟫_ℂ) hΨ_eig
    have hinner_l := congrArg (fun z => ⟪Φ l, z⟫_ℂ) hΨ_eig
    have hlk : ⟪Φ l, Φ k⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
    simp only [inner_add_right, inner_smul_right, hΦ.inner_self_eq_one k,
      hΦ.inner_self_eq_one l, horth, hlk, mul_one, mul_zero, add_zero,
      zero_add] at hinner_k hinner_l
    have hμk_ν : μk * Real.cos t = ν * Real.cos t := by
      have hre := congrArg Complex.re hinner_k
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      linarith
    have hμl_ν : μl * Real.sin t = ν * Real.sin t := by
      have hre := congrArg Complex.re hinner_l
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      linarith
    have h1 : μk = ν := mul_right_cancel₀ hcos_pos.ne' hμk_ν
    have h2 : μl = ν := mul_right_cancel₀ hsin_pos.ne' hμl_ν
    exact hne_μ (h1.trans h2.symm)

private lemma local_min_ker_eq_zero {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (∀ i, ‖Ψ i - Φ i‖ < δ) → framePotential 1 Φ ≤ framePotential 1 Ψ)
    (u : ComplexSpace d) (hu : frameOp Φ u = 0) : u = 0 := by
  by_contra hu0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let w : ComplexSpace d := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hw_ker : frameOp Φ w = 0 := by
    simp only [w, frameOp_smul, hu, smul_zero]
  have hw_orth : ∀ j : Fin n, ⟪w, Φ j⟫_ℂ = 0 := by
    have hsum0 : (∑ j : Fin n, overlap w (Φ j) ^ 2) = 0 := by
      rw [← re_inner_frameOp_self, hw_ker, inner_zero_right, Complex.zero_re]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hsum0
    intro j
    have hj := sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))
    rw [overlap_def, norm_eq_zero] at hj
    exact hj
  let k₀ : Fin n := ⟨0, by omega⟩
  set μ : ℝ := (⟪Φ k₀, frameOp Φ (Φ k₀)⟫_ℂ).re
  have hμ_ge_one : 1 ≤ μ := by
    have hs : μ = 1 + ∑ j ∈ Finset.univ.erase k₀, overlap (Φ k₀) (Φ j) ^ 2 := by
      dsimp [μ]
      rw [re_inner_frameOp_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        overlap_self_of_norm_eq_one (hΦ.norm_eq_one k₀), one_pow]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k₀, overlap (Φ k₀) (Φ j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hkw : ⟪Φ k₀, w⟫_ℂ = 0 := by rw [← inner_conj_symm, hw_orth k₀]; simp
  set t : ℝ := min (δ / 3) 1
  have ht_pos : 0 < t := lt_min (by positivity) zero_lt_one
  have ht_le_one : t ≤ 1 := min_le_right _ _
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_gt_three])
  have hpert_norm : ∀ i : Fin n, ‖Function.update Φ k₀ (greatCircle (Φ k₀) w t) i - Φ i‖ < δ := by
    intro i
    by_cases hi : i = k₀
    · subst i
      simp only [Function.update_self]
      have hle := norm_greatCircle_sub_le (hΦ.norm_eq_one k₀) hw (by rwa [abs_of_pos ht_pos])
      rw [abs_of_pos ht_pos] at hle
      have ht_δ : t ≤ δ / 3 := min_le_left _ _
      linarith
    · simp [hi, hδ]
  have hpert_unit : IsUnitNormVectors (Function.update Φ k₀ (greatCircle (Φ k₀) w t)) := by
    rw [isUnitNormVectors_iff]
    intro i
    by_cases hi : i = k₀
    · subst i; simp [norm_greatCircle (hΦ.norm_eq_one k₀) hw hkw t]
    · simp [hi, hΦ.norm_eq_one i]
  have hle_min := hmin _ hpert_unit hpert_norm
  have hdiff := framePotential_one_greatCircle hΦ k₀ hw hkw t
  rw [← inner_frameOp_symm Φ w (Φ k₀)] at hdiff
  simp only [hw_ker, inner_zero_left, inner_zero_right, Complex.zero_re, mul_zero, zero_add,
    zero_sub] at hdiff
  have hμ_le_one : μ ≤ 1 := by
    have hnonneg : 0 ≤ 2 * Real.sin t * (Real.sin t * (-μ + 1)) := by linarith
    have hsin_sq_pos : 0 < 2 * Real.sin t ^ 2 := by positivity
    have hprod : 2 * Real.sin t ^ 2 * (1 - μ) = 2 * Real.sin t * (Real.sin t * (-μ + 1)) := by ring
    rw [← hprod] at hnonneg
    nlinarith
  have hμ_eq_one : μ = 1 := le_antisymm hμ_le_one hμ_ge_one
  have hΦ_orth : ∀ i j : Fin n, i ≠ j → ⟪Φ i, Φ j⟫_ℂ = 0 := by
    intro i j hij
    have hμi : (⟪Φ i, frameOp Φ (Φ i)⟫_ℂ).re = 1 :=
      (local_min_equal_eigenvalues hΦ hδ hmin i k₀).trans hμ_eq_one
    rw [re_inner_frameOp_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      overlap_self_of_norm_eq_one (hΦ.norm_eq_one i), one_pow] at hμi
    have hsum0 : (∑ l ∈ Finset.univ.erase i, overlap (Φ i) (Φ l) ^ 2) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hsum0
    have hlj := sq_eq_zero_iff.mp (hsum0 j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    rw [overlap_def, norm_eq_zero] at hlj
    exact hlj
  let Ψ : Fin (n + 1) → ComplexSpace d := Fin.snoc Φ w
  have hΨ_orth : Orthonormal ℂ Ψ := by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun m => ?_) i
      · simp [Ψ, hw]
      · simp [Ψ, hΦ.norm_eq_one m]
    · intro i
      refine Fin.lastCases
        (motive := fun i => ∀ j : Fin (n + 1), i ≠ j → ⟪Ψ i, Ψ j⟫_ℂ = 0) ?_ (fun m => ?_) i
      · intro j hij
        refine Fin.lastCases
          (motive := fun j => Fin.last n ≠ j → ⟪Ψ (Fin.last n), Ψ j⟫_ℂ = 0)
          (fun h => (h rfl).elim) (fun r _ => ?_) j hij
        simp [Ψ, hw_orth r]
      · intro j hij
        refine Fin.lastCases
          (motive := fun j => m.castSucc ≠ j → ⟪Ψ m.castSucc, Ψ j⟫_ℂ = 0)
          (fun _ => ?_) (fun r hmr => ?_) j hij
        · simp only [Ψ, Fin.snoc_castSucc, Fin.snoc_last]
          rw [← inner_conj_symm, hw_orth m]
          simp
        · simp only [Ψ, Fin.snoc_castSucc]
          exact hΦ_orth m r (fun h => hmr (congrArg Fin.castSucc h))
  have hcard_le : Fintype.card (Fin (n + 1)) ≤ Module.finrank ℂ (ComplexSpace d) :=
    hΨ_orth.linearIndependent.fintype_card_le_finrank
  simp only [Fintype.card_fin, finrank_euclideanSpace] at hcard_le
  omega

/-- **Benedetto–Fickus theorem**: every local minimizer of the `1`-frame potential `FP_1` on
`(S^{2d-1})^n` (`1 ≤ d ≤ n`) is a tight unit-norm frame (and hence a global minimizer saturating
the first Welch bound). -/
theorem framePotential_one_local_min_is_tight {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ)
    (hloc : ∃ δ > 0, ∀ Ψ : Fin n → ComplexSpace d, IsUnitNormVectors Ψ →
      (∀ i, ‖Ψ i - Φ i‖ < δ) → framePotential 1 Φ ≤ framePotential 1 Ψ) :
    IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) := by
  rcases hloc with ⟨δ, hδ, hmin⟩
  let k₀ : Fin n := ⟨0, by omega⟩
  set μ : ℝ := (⟪Φ k₀, frameOp Φ (Φ k₀)⟫_ℂ).re
  have heig_all : ∀ k : Fin n, frameOp Φ (Φ k) = (μ : ℂ) • Φ k := by
    intro k
    rw [local_min_eigenvector hΦ hδ hmin k, local_min_equal_eigenvalues hΦ hδ hmin k k₀]
  have hop_all : ∀ v : ComplexSpace d, frameOp Φ v = (μ : ℂ) • v := by
    intro v
    refine sub_eq_zero.mp (local_min_ker_eq_zero hd hdn hΦ hδ hmin _ ?_)
    rw [frameOp_sub, frameOp_smul]
    have hlin : frameOp Φ (∑ i : Fin n, ⟪Φ i, v⟫_ℂ • Φ i) =
        ∑ i : Fin n, ⟪Φ i, v⟫_ℂ • frameOp Φ (Φ i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp [frameOp]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, frameOp_add, frameOp_smul, ih, Finset.sum_insert ha]
    have h1 : frameOp Φ (frameOp Φ v) = (μ : ℂ) • frameOp Φ v := by
      change frameOp Φ (∑ i : Fin n, ⟪Φ i, v⟫_ℂ • Φ i) = _
      rw [hlin]
      simp_rw [heig_all, smul_comm _ (μ : ℂ), ← Finset.smul_sum]
      rfl
    rw [h1, sub_self]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hA_pos : 0 < (n : ℝ) / (d : ℝ) := div_pos hn_pos hd_pos
  rw [isTightUnitNormFrame_iff, and_iff_right hΦ, ← frameOp_eq_smul_iff_isTightFrame hdn hA_pos]
  have hμ_eq : μ = (n : ℝ) / (d : ℝ) := by
    have htr : (∑ a : Fin d, (⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ).re) =
        ∑ a : Fin d, μ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hop_all (stdBasisVec a), inner_smul_right, inner_self_eq_norm_sq_to_K, norm_stdBasisVec]
      simp
    have htr_lhs : (∑ a : Fin d, (⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ).re) = (n : ℝ) := by
      rw [← sum_coordEnergy_eq hΦ]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hc : ⟪stdBasisVec a, frameOp Φ (stdBasisVec a)⟫_ℂ = ((coordEnergy Φ a : ℝ) : ℂ) := by
        rw [inner_stdBasisVec_frameOp, coordEnergy, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_star_self_complex]
      rw [hc, Complex.ofReal_re]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    rw [htr_lhs] at htr
    rw [eq_div_iff hd_pos.ne']
    linarith
  intro v
  rw [hop_all v, hμ_eq]

/-- Equivalence between tight unit-norm frames and maximally orthogonal frames for `W(x) = x^2`. -/
theorem isTightUnitNormFrame_iff_isMOF_framePotentialOne {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {Φ : Fin n → ComplexSpace d} (hΦ : IsUnitNormVectors Φ) :
    IsTightUnitNormFrame Φ ((n : ℝ) / (d : ℝ)) ↔
      IsMaximallyOrthogonalFrame (fun x => x ^ 2) Φ := by
  have hfp_eq : ∀ Ψ : Fin n → ComplexSpace d,
      overlapEnergy (fun x => x ^ 2) Ψ = framePotential 1 Ψ := by
    intro Ψ
    rw [overlapEnergy_def, framePotential_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    norm_num
  constructor
  · intro ht
    have hlo := (looseness_eq_zero_iff_isTightUnitNormFrame hd hdn hΦ).mpr ht
    rw [looseness_def, sub_eq_zero] at hlo
    rw [isMaximallyOrthogonalFrame_iff]
    refine ⟨hΦ, fun Ψ hΨ => ?_⟩
    rw [hfp_eq, hfp_eq, hlo]
    exact welch_bound_one hd hΨ
  · intro hmof
    rw [isMaximallyOrthogonalFrame_iff] at hmof
    refine framePotential_one_local_min_is_tight hd hdn hΦ ⟨1, zero_lt_one, fun Ψ hΨ _ => ?_⟩
    rw [← hfp_eq, ← hfp_eq]
    exact hmof.2 Ψ hΨ

end TightnessAndLooseness

end Papers.arxiv_2504_21084
