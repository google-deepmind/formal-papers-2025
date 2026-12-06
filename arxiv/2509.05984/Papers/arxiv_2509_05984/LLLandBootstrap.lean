module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import PaperLib.NumberTheory.Transcendental.ApproximationLattice

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Dimensional LLL Lower Bounds and Logarithmic Bootstrap

Two-dimensional LLL lattice-reduction criteria, canonical bridges to
`InnerProductSpace.IsLLLReducedBasis` and `ZLattice.IsLovaszReduced`, and the Gúzman
Sánchez--Luca logarithmic bootstrap bound from Section 2.3 of Mahadi Ddamulira,
*"Tribonacci-Lucas numbers that are palindromic concatenations of two distinct repdigits"*
(`arXiv:2509.05984v1`), formalized under standard Lean axioms.

## Main declarations

* **Two-dimensional LLL**: `Papers.arxiv_2509_05984.vec2`,
  `Papers.arxiv_2509_05984.lllCol₁`, `Papers.arxiv_2509_05984.lllCol₂`,
  `Papers.arxiv_2509_05984.lllApproxLattice`,
  `Papers.arxiv_2509_05984.gramSchmidtSecond`, `Papers.arxiv_2509_05984.IsZBasis2D`,
  `Papers.arxiv_2509_05984.IsLLLReducedBasis2D`,
  `Papers.arxiv_2509_05984.IsLLLReducedBasis2D.isLLLReducedBasis`,
  `Papers.arxiv_2509_05984.IsLLLReducedBasis2D.isLovaszReduced`,
  `Papers.arxiv_2509_05984.lllDistParam`, `Papers.arxiv_2509_05984.lllQuadParamT`,
  `Papers.arxiv_2509_05984.lllLinParamT`,
  `Papers.arxiv_2509_05984.lll_lemma_zero_tuple_counterexample`,
  `Papers.arxiv_2509_05984.cohen_lll_linearForm_lower_bound`,
  `Papers.arxiv_2509_05984.lll_linearForm_lower_bound`,
  `Papers.arxiv_2509_05984.lllDistParam_sq_le_abs_round`.
* **Logarithmic bootstrap**: `Papers.arxiv_2509_05984.guzmanSanchez_luca_bound`.

## Source correspondence

* Section 2.3, `\label{LLL}` (`lines 186–203`): `lllApproxLattice`, `IsLLLReducedBasis2D`,
  `IsLLLReducedBasis2D.isLLLReducedBasis`, `IsLLLReducedBasis2D.isLovaszReduced`,
  `lllDistParam`, `lllQuadParamT`, `lllLinParamT`, `lll_lemma_zero_tuple_counterexample`,
  `lll_linearForm_lower_bound`, `cohen_lll_linearForm_lower_bound`,
  `lllDistParam_sq_le_abs_round`.
* Section 2.3, `\label{l3}` (`lines 210–215`): `guzmanSanchez_luca_bound`.

## Formalization Notes

* **Nonzero tuple condition and parameter `T` in `\label{LLL}` (`lines 186–203`)**:
  The source statement omits `(x₁, x₂) ≠ (0, 0)`, at which `|λ₁ x₁ + λ₂ x₂| = 0` whereas
  `(√(d_Λ² - X₁²) - T) / C > 0` whenever `d_Λ² > T² + X₁²`
  (`lll_lemma_zero_tuple_counterexample`), and writes `T = (1 + X₁² + X₂²) / 2` where Cohen's
  Proposition 2.3.20 uses `(1 + X₁ + X₂) / 2`; both `lll_linearForm_lower_bound` and
  `cohen_lll_linearForm_lower_bound` add `x₁ ≠ 0 ∨ x₂ ≠ 0`.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. Two-dimensional LLL linear-form lower bounds -/

section LLL

/-- Two-dimensional Euclidean vector `(a, b) ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

theorem vec2_def (a b : ℝ) : vec2 a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] := by rfl
@[simp] theorem vec2_zero_apply (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp] theorem vec2_one_apply (a b : ℝ) : vec2 a b 1 = b := by rfl
@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_add (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ + vec2 a₂ b₂ = vec2 (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    vec2 a₁ b₁ - vec2 a₂ b₂ = vec2 (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  ext i; fin_cases i <;> rfl
@[simp] theorem vec2_zsmul (c : ℤ) (a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [zsmul_eq_mul]
@[simp] theorem vec2_eq_iff {a₁ b₁ a₂ b₂ : ℝ} : vec2 a₁ b₁ = vec2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
    by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩
@[simp] theorem inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (vec2 a₁ b₁) (vec2 a₂ b₂) = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
@[simp] theorem norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2]; ring

/-- Euclidean norm of `vec2 a b`. -/
theorem norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_vec2_sq]

/-- First column `(1, round(C λ₁))` of the two-dimensional LLL approximation matrix. -/
noncomputable def lllCol₁ (C lam₁ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 1 (round (C * lam₁))

theorem lllCol₁_def (C lam₁ : ℝ) : lllCol₁ C lam₁ = vec2 1 (round (C * lam₁)) := by rfl
@[simp] theorem lllCol₁_zero_apply (C lam₁ : ℝ) : lllCol₁ C lam₁ 0 = 1 := by rfl
@[simp] theorem lllCol₁_one_apply (C lam₁ : ℝ) : lllCol₁ C lam₁ 1 = round (C * lam₁) := by rfl

/-- Second column `(0, round(C λ₂))` of the two-dimensional LLL approximation matrix. -/
noncomputable def lllCol₂ (C lam₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 0 (round (C * lam₂))

theorem lllCol₂_def (C lam₂ : ℝ) : lllCol₂ C lam₂ = vec2 0 (round (C * lam₂)) := by rfl
@[simp] theorem lllCol₂_zero_apply (C lam₂ : ℝ) : lllCol₂ C lam₂ 0 = 0 := by rfl
@[simp] theorem lllCol₂_one_apply (C lam₂ : ℝ) : lllCol₂ C lam₂ 1 = round (C * lam₂) := by rfl

/-- Additive subgroup `Λ ⊂ ℝ²` generated by `lllCol₁ C lam₁` and `lllCol₂ C lam₂`. -/
noncomputable def lllApproxLattice (C lam₁ lam₂ : ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin 2)) :=
  AddSubgroup.closure {lllCol₁ C lam₁, lllCol₂ C lam₂}

theorem lllApproxLattice_def (C lam₁ lam₂ : ℝ) :
    lllApproxLattice C lam₁ lam₂ = AddSubgroup.closure {lllCol₁ C lam₁, lllCol₂ C lam₂} := by rfl

/-- The first column belongs to `lllApproxLattice`. -/
theorem lllCol₁_mem_lllApproxLattice (C lam₁ lam₂ : ℝ) :
    lllCol₁ C lam₁ ∈ lllApproxLattice C lam₁ lam₂ := AddSubgroup.subset_closure (by simp)

/-- The second column belongs to `lllApproxLattice`. -/
theorem lllCol₂_mem_lllApproxLattice (C lam₁ lam₂ : ℝ) :
    lllCol₂ C lam₂ ∈ lllApproxLattice C lam₁ lam₂ := AddSubgroup.subset_closure (by simp)

@[simp] theorem mem_lllApproxLattice_iff {C lam₁ lam₂ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ lllApproxLattice C lam₁ lam₂ ↔
      ∃ x₁ x₂ : ℤ, w = x₁ • lllCol₁ C lam₁ + x₂ • lllCol₂ C lam₂ := by
  refine ⟨fun hw ↦ ?_, fun ⟨x₁, x₂, hw⟩ ↦ hw ▸ add_mem
    (zsmul_mem (lllCol₁_mem_lllApproxLattice C lam₁ lam₂) x₁)
    (zsmul_mem (lllCol₂_mem_lllApproxLattice C lam₁ lam₂) x₂)⟩
  rw [lllApproxLattice_def] at hw
  refine AddSubgroup.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hw
  · rintro u (rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  · rintro _ _ _ _ ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩
    exact ⟨a₁ + b₁, a₂ + b₂, by rw [add_zsmul, add_zsmul]; abel⟩
  · rintro _ _ ⟨a₁, a₂, rfl⟩; exact ⟨-a₁, -a₂, by rw [neg_zsmul, neg_zsmul]; abel⟩

/-- Second Gram--Schmidt vector `v₂* = v₂ - (⟨v₂, v₁⟩ / ⟨v₁, v₁⟩) v₁` associated to `(v₁, v₂)`.
-/
noncomputable def gramSchmidtSecond (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  v₂ - (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) • v₁

theorem gramSchmidtSecond_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    gramSchmidtSecond v₁ v₂ = v₂ - (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) • v₁ := by rfl

@[simp] theorem inner_gramSchmidtSecond_right (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (gramSchmidtSecond v₁ v₂) v₁ = 0 := by
  rcases eq_or_ne v₁ 0 with rfl | hv₁
  · simp [gramSchmidtSecond_def]
  · rw [gramSchmidtSecond_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv₁)).symm

@[simp] theorem inner_gramSchmidtSecond_left (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v₁ (gramSchmidtSecond v₁ v₂) = 0 := by
  rw [real_inner_comm, inner_gramSchmidtSecond_right]

/-- Predicate that `(v₁, v₂)` is an ℝ-linearly independent `ℤ`-basis of `L ⊂ ℝ²`. -/
def IsZBasis2D (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v₁ ∈ L ∧ v₂ ∈ L ∧ LinearIndependent ℝ ![v₁, v₂] ∧
    ∀ w ∈ L, ∃ c₁ c₂ : ℤ, w = c₁ • v₁ + c₂ • v₂

@[simp] theorem isZBasis2D_iff {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} :
    IsZBasis2D L v₁ v₂ ↔ v₁ ∈ L ∧ v₂ ∈ L ∧ LinearIndependent ℝ ![v₁, v₂] ∧
      ∀ w ∈ L, ∃ c₁ c₂ : ℤ, w = c₁ • v₁ + c₂ • v₂ := by rfl

/-- Predicate that `(v₁, v₂)` is an LLL-reduced (parameter `3 / 4`) `ℤ`-basis of `L ⊂ ℝ²`. -/
def IsLLLReducedBasis2D (L : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsZBasis2D L v₁ v₂ ∧ |inner ℝ v₂ v₁ / inner ℝ v₁ v₁| ≤ 1 / 2 ∧
    (3 / 4 : ℝ) * ‖v₁‖ ^ 2 ≤
      ‖gramSchmidtSecond v₁ v₂‖ ^ 2 + (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) ^ 2 * ‖v₁‖ ^ 2

@[simp] theorem isLLLReducedBasis2D_iff {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} :
    IsLLLReducedBasis2D L v₁ v₂ ↔ IsZBasis2D L v₁ v₂ ∧ |inner ℝ v₂ v₁ / inner ℝ v₁ v₁| ≤ 1 / 2 ∧
      (3 / 4 : ℝ) * ‖v₁‖ ^ 2 ≤
        ‖gramSchmidtSecond v₁ v₂‖ ^ 2 + (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) ^ 2 * ‖v₁‖ ^ 2 := by rfl

private lemma gramSchmidt_fin2_zero (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.gramSchmidt ℝ ![v₁, v₂] 0 = v₁ := by
  change InnerProductSpace.gramSchmidt ℝ ![v₁, v₂] ⊥ = v₁
  rw [InnerProductSpace.gramSchmidt_bot]; rfl

private lemma gramSchmidt_fin2_one (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.gramSchmidt ℝ ![v₁, v₂] 1 = gramSchmidtSecond v₁ v₂ := by
  have h := InnerProductSpace.gramSchmidt_def'' ℝ ![v₁, v₂] 1
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [hIio, Finset.sum_singleton, gramSchmidt_fin2_zero] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [gramSchmidtSecond_def, real_inner_comm v₁ v₂, real_inner_self_eq_norm_sq]
  exact eq_sub_of_add_eq h.symm

private lemma gramSchmidtCoeff_fin2_one_zero (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.gramSchmidtCoeff ![v₁, v₂] 1 0 = inner ℝ v₂ v₁ / inner ℝ v₁ v₁ := by
  rw [InnerProductSpace.gramSchmidtCoeff_def, gramSchmidt_fin2_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, real_inner_comm, real_inner_self_eq_norm_sq]

/-- Any two-dimensional LLL-reduced basis `IsLLLReducedBasis2D L v₁ v₂` gives a canonical
`InnerProductSpace.IsLLLReducedBasis ![v₁, v₂]` (with Lovász parameter `3 / 4`). -/
theorem IsLLLReducedBasis2D.isLLLReducedBasis {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (h : IsLLLReducedBasis2D L v₁ v₂) :
    InnerProductSpace.IsLLLReducedBasis ![v₁, v₂] := by
  rw [InnerProductSpace.isLLLReducedBasis_iff, InnerProductSpace.isLLLReducedBasisWith_iff,
    InnerProductSpace.isLLLReducedWith_iff]
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · have hi_lt : i.1 < 2 := i.isLt
    have hij' : j.1 < i.1 := hij
    obtain rfl : i = 1 := Fin.ext (show i.1 = 1 by omega)
    obtain rfl : j = 0 := Fin.ext (show j.1 = 0 by omega)
    rw [gramSchmidtCoeff_fin2_one_zero]
    exact h.2.1
  · obtain rfl : i = 0 := Fin.ext (show i.1 = 0 by omega)
    have h1 : (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 := rfl
    rw [h1, gramSchmidt_fin2_zero, gramSchmidt_fin2_one, gramSchmidtCoeff_fin2_one_zero]
    have hpyth : ‖gramSchmidtSecond v₁ v₂ +
        (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) • v₁‖ ^ 2 =
        ‖gramSchmidtSecond v₁ v₂‖ ^ 2 +
          (inner ℝ v₂ v₁ / inner ℝ v₁ v₁) ^ 2 * ‖v₁‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, inner_gramSchmidtSecond_right, mul_zero,
        mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hpyth]
    exact h.2.2

/-- Any two-dimensional LLL-reduced basis `IsLLLReducedBasis2D L v₁ v₂` satisfies
`ZLattice.IsLovaszReduced (3 / 4) ![v₁, v₂]`. -/
theorem IsLLLReducedBasis2D.isLovaszReduced {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (h : IsLLLReducedBasis2D L v₁ v₂) :
    ZLattice.IsLovaszReduced (3 / 4) ![v₁, v₂] := by
  rw [ZLattice.isLovaszReduced_iff, ZLattice.isSizeReduced_iff]
  have hmu : ∀ a b : Fin 2, ZLattice.gsoMu ![v₁, v₂] a b =
      InnerProductSpace.gramSchmidtCoeff ![v₁, v₂] a b := fun a b ↦ by
    rw [ZLattice.gsoMu_def, ZLattice.gsoVec_def, InnerProductSpace.gramSchmidtCoeff_def,
      real_inner_comm]
  refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · have hi_lt : i.1 < 2 := i.isLt
    have hij' : j.1 < i.1 := hij
    obtain rfl : i = 1 := Fin.ext (show i.1 = 1 by omega)
    obtain rfl : j = 0 := Fin.ext (show j.1 = 0 by omega)
    rw [hmu, gramSchmidtCoeff_fin2_one_zero]
    exact h.2.1
  · obtain rfl : i = 0 := Fin.ext (show i.1 = 0 by omega)
    have h1 : (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 := rfl
    rw [h1, hmu 1 0, ZLattice.gsoVec_def, ZLattice.gsoVec_def, gramSchmidt_fin2_zero,
      gramSchmidt_fin2_one, gramSchmidtCoeff_fin2_one_zero, sub_mul]
    linarith [h.2.2]

/-- Distance parameter `d_Λ = ‖v₁‖ / max(1, ‖v₁‖ / ‖v₂*‖)` of a two-dimensional basis
`(v₁, v₂)`. -/
noncomputable def lllDistParam (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖v₁‖ / max 1 (‖v₁‖ / ‖gramSchmidtSecond v₁ v₂‖)

theorem lllDistParam_def (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    lllDistParam v₁ v₂ = ‖v₁‖ / max 1 (‖v₁‖ / ‖gramSchmidtSecond v₁ v₂‖) := by rfl

/-- `lllDistParam` is nonnegative. -/
theorem lllDistParam_nonneg (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ lllDistParam v₁ v₂ := by
  rw [lllDistParam_def]; exact div_nonneg (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))

/-- Quadratic bound parameter `T = (1 + X₁² + X₂²) / 2` from the paper's LLL statement. -/
noncomputable def lllQuadParamT (X₁ X₂ : ℕ) : ℝ := (1 + (X₁ : ℝ) ^ 2 + (X₂ : ℝ) ^ 2) / 2

theorem lllQuadParamT_def (X₁ X₂ : ℕ) :
    lllQuadParamT X₁ X₂ = (1 + (X₁ : ℝ) ^ 2 + (X₂ : ℝ) ^ 2) / 2 := by rfl
@[simp] theorem lllQuadParamT_zero_zero : lllQuadParamT 0 0 = 1 / 2 := by
  norm_num [lllQuadParamT_def]

/-- Linear bound parameter `T = (1 + X₁ + X₂) / 2` from Cohen's Proposition 2.3.20. -/
noncomputable def lllLinParamT (X₁ X₂ : ℕ) : ℝ := (1 + (X₁ : ℝ) + (X₂ : ℝ)) / 2

theorem lllLinParamT_def (X₁ X₂ : ℕ) :
    lllLinParamT X₁ X₂ = (1 + (X₁ : ℝ) + (X₂ : ℝ)) / 2 := by rfl
@[simp] theorem lllLinParamT_zero_zero : lllLinParamT 0 0 = 1 / 2 := by
  norm_num [lllLinParamT_def]

/-- Cohen's linear parameter `lllLinParamT` never exceeds `lllQuadParamT`. -/
theorem lllLinParamT_le_lllQuadParamT (X₁ X₂ : ℕ) :
    lllLinParamT X₁ X₂ ≤ lllQuadParamT X₁ X₂ := by
  rw [lllLinParamT_def, lllQuadParamT_def]
  have nat_le_sq (X : ℕ) : (X : ℝ) ≤ (X : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · norm_num
    · have : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr hX; nlinarith
  linarith [nat_le_sq X₁, nat_le_sq X₂]

private lemma gramSchmidtSecond_ne_zero_of_linearIndependent
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![v₁, v₂]) :
    gramSchmidtSecond v₁ v₂ ≠ 0 := fun h0 ↦ by
  rw [gramSchmidtSecond_def, sub_eq_zero] at h0
  set μ : ℝ := inner ℝ v₂ v₁ / inner ℝ v₁ v₁
  have hcomb : (-μ) • ![v₁, v₂] 0 + (1 : ℝ) • ![v₁, v₂] 1 = 0 := by simp [h0, neg_smul]
  have hrel := Fintype.linearIndependent_iff.mp hli ![-μ, 1]
    (by simpa [Fin.sum_univ_two] using hcomb) 1
  norm_num at hrel

/-- When `(v₁, v₂)` is linearly independent, `lllDistParam v₁ v₂ = min ‖v₁‖ ‖v₂*‖`. -/
theorem lllDistParam_eq_min {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hli : LinearIndependent ℝ ![v₁, v₂]) :
    lllDistParam v₁ v₂ = min ‖v₁‖ ‖gramSchmidtSecond v₁ v₂‖ := by
  have hv₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr (hli.ne_zero 0)
  have hv₂ : 0 < ‖gramSchmidtSecond v₁ v₂‖ :=
    norm_pos_iff.mpr (gramSchmidtSecond_ne_zero_of_linearIndependent hli)
  rw [lllDistParam_def]
  rcases le_total ‖v₁‖ ‖gramSchmidtSecond v₁ v₂‖ with hle | hge
  · rw [max_eq_left ((div_le_one hv₂).mpr hle), div_one, min_eq_left hle]
  · rw [max_eq_right ((one_le_div hv₂).mpr hge), div_div_cancel₀ hv₁.ne', min_eq_right hge]

private lemma lllDistParam_sq_le_norm_sq_of_mem {L : AddSubgroup (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ w : EuclideanSpace ℝ (Fin 2)} (hb : IsZBasis2D L v₁ v₂) (hw : w ∈ L) (hne : w ≠ 0) :
    lllDistParam v₁ v₂ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨-, -, hli, hspan⟩ := hb
  obtain ⟨c₁, c₂, rfl⟩ := hspan w hw
  set μ : ℝ := inner ℝ v₂ v₁ / inner ℝ v₁ v₁
  set v₂s := gramSchmidtSecond v₁ v₂
  have hv₂_eq : v₂ = v₂s + μ • v₁ := by simp [v₂s, μ, gramSchmidtSecond_def]
  have hw_eq : c₁ • v₁ + c₂ • v₂ = ((c₁ : ℝ) + (c₂ : ℝ) * μ) • v₁ + (c₂ : ℝ) • v₂s := by
    ext i; rw [← Int.cast_smul_eq_zsmul ℝ c₁, ← Int.cast_smul_eq_zsmul ℝ c₂, hv₂_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have horth : inner ℝ (((c₁ : ℝ) + (c₂ : ℝ) * μ) • v₁) ((c₂ : ℝ) • v₂s) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_gramSchmidtSecond_left]; simp
  have horth' : inner ℝ ((c₂ : ℝ) • v₂s) (((c₁ : ℝ) + (c₂ : ℝ) * μ) • v₁) = 0 := by
    rw [real_inner_comm, horth]
  have hnorm : ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 =
      ((c₁ : ℝ) + (c₂ : ℝ) * μ) ^ 2 * ‖v₁‖ ^ 2 + (c₂ : ℝ) ^ 2 * ‖v₂s‖ ^ 2 := by
    rw [hw_eq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', add_zero, zero_add, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  rw [lllDistParam_eq_min hli, hnorm]
  have hmin_nn : 0 ≤ min ‖v₁‖ ‖v₂s‖ := le_min (norm_nonneg _) (norm_nonneg _)
  rcases eq_or_ne c₂ 0 with rfl | hc₂
  · have hc₁ : c₁ ≠ 0 := by rintro rfl; exact hne (by simp)
    have hc₁_sq : (1 : ℝ) ≤ (c₁ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(c₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₁
      nlinarith [sq_abs (c₁ : ℝ)]
    have hmin_sq : min ‖v₁‖ ‖v₂s‖ ^ 2 ≤ ‖v₁‖ ^ 2 := pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2
    simp only [Int.cast_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
    nlinarith [sq_nonneg ‖v₁‖]
  · have hc₂_sq : (1 : ℝ) ≤ (c₂ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(c₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₂
      nlinarith [sq_abs (c₂ : ℝ)]
    have hmin_sq : min ‖v₁‖ ‖v₂s‖ ^ 2 ≤ ‖v₂s‖ ^ 2 := pow_le_pow_left₀ hmin_nn (min_le_right _ _) 2
    nlinarith [sq_nonneg ‖v₂s‖, show 0 ≤ ((c₁ : ℝ) + (c₂ : ℝ) * μ) ^ 2 * ‖v₁‖ ^ 2 by positivity]

private def det2 (u w : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * w 1 - u 1 * w 0

private lemma det2_zsmul_linear {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (a b c d : ℤ) :
    det2 (a • u₁ + b • u₂) (c • u₁ + d • u₂) = ((a * d - b * c : ℤ) : ℝ) * det2 u₁ u₂ := by
  rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b,
    ← Int.cast_smul_eq_zsmul ℝ c, ← Int.cast_smul_eq_zsmul ℝ d]
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring

private lemma abs_det2_eq_norm_mul_norm_gramSchmidtSecond
    (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    |det2 v₁ v₂| = ‖v₁‖ * ‖gramSchmidtSecond v₁ v₂‖ := by
  set v₂s := gramSchmidtSecond v₁ v₂
  have hdet : det2 v₁ v₂ = det2 v₁ v₂s := by
    simp only [det2, v₂s, gramSchmidtSecond_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have horth : v₁ 0 * v₂s 0 + v₁ 1 * v₂s 1 = 0 := by
    have h := inner_gramSchmidtSecond_left v₁ v₂
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    change v₂s 0 * v₁ 0 + v₂s 1 * v₁ 1 = 0 at h; linarith
  have norm_sq_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsq : det2 v₁ v₂ ^ 2 = (‖v₁‖ * ‖v₂s‖) ^ 2 := by
    rw [hdet, mul_pow, norm_sq_two v₁, norm_sq_two v₂s]
    have hlag : (v₁ 0 * v₂s 1 - v₁ 1 * v₂s 0) ^ 2 + (v₁ 0 * v₂s 0 + v₁ 1 * v₂s 1) ^ 2 =
        (v₁ 0 ^ 2 + v₁ 1 ^ 2) * (v₂s 0 ^ 2 + v₂s 1 ^ 2) := by ring
    rw [horth] at hlag; dsimp [det2]; linarith
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by positivity)]

/-- **Two-dimensional covolume bound**: for any `ℤ`-basis `(v₁, v₂)` of
`lllApproxLattice C lam₁ lam₂`, `lllDistParam v₁ v₂ ^ 2 ≤ |round(C lam₂)|`. -/
theorem lllDistParam_sq_le_abs_round {C lam₁ lam₂ : ℝ} {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hbasis : IsZBasis2D (lllApproxLattice C lam₁ lam₂) v₁ v₂) :
    lllDistParam v₁ v₂ ^ 2 ≤ |(round (C * lam₂) : ℝ)| := by
  obtain ⟨hv₁_mem, hv₂_mem, hli, hspan⟩ := hbasis
  obtain ⟨a₁₁, a₁₂, hcol₁⟩ := hspan (lllCol₁ C lam₁) (lllCol₁_mem_lllApproxLattice C lam₁ lam₂)
  obtain ⟨a₂₁, a₂₂, hcol₂⟩ := hspan (lllCol₂ C lam₂) (lllCol₂_mem_lllApproxLattice C lam₁ lam₂)
  obtain ⟨p₁₁, p₁₂, hv₁_col⟩ := mem_lllApproxLattice_iff.mp hv₁_mem
  obtain ⟨p₂₁, p₂₂, hv₂_col⟩ := mem_lllApproxLattice_iff.mp hv₂_mem
  have hdet_cols : det2 (lllCol₁ C lam₁) (lllCol₂ C lam₂) = (round (C * lam₂) : ℝ) := by
    simp [det2]
  have hdet_v_pos : 0 < |det2 v₁ v₂| := by
    rw [abs_det2_eq_norm_mul_norm_gramSchmidtSecond]
    exact mul_pos (norm_pos_iff.mpr (hli.ne_zero 0))
      (norm_pos_iff.mpr (gramSchmidtSecond_ne_zero_of_linearIndependent hli))
  have hdet_v_eq :
      det2 v₁ v₂ = ((p₁₁ * p₂₂ - p₁₂ * p₂₁ : ℤ) : ℝ) * (round (C * lam₂) : ℝ) := by
    rw [← hdet_cols, hv₁_col, hv₂_col, det2_zsmul_linear]
  have hb₂_ne : (round (C * lam₂) : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet_v_eq; exact hdet_v_pos.ne' (by simp [hdet_v_eq])
  have hdet_cols_eq :
      (round (C * lam₂) : ℝ) = ((a₁₁ * a₂₂ - a₁₂ * a₂₁ : ℤ) : ℝ) * det2 v₁ v₂ := by
    rw [← hdet_cols, hcol₁, hcol₂, det2_zsmul_linear]
  set m : ℤ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hm_ne : m ≠ 0 := fun hm0 ↦
    hb₂_ne (by rw [hm0, Int.cast_zero, zero_mul] at hdet_cols_eq; exact hdet_cols_eq)
  have habs_le : |det2 v₁ v₂| ≤ |(round (C * lam₂) : ℝ)| := by
    rw [hdet_cols_eq, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hm_ne)
  rw [lllDistParam_eq_min hli]
  have hmin_sq :
      min ‖v₁‖ ‖gramSchmidtSecond v₁ v₂‖ ^ 2 ≤ ‖v₁‖ * ‖gramSchmidtSecond v₁ v₂‖ := by
    rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  exact hmin_sq.trans
    ((abs_det2_eq_norm_mul_norm_gramSchmidtSecond v₁ v₂).symm.trans_le habs_le)

private lemma round_lam₂_ne_zero_of_isZBasis2D {C lam₁ lam₂ : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hbasis : IsZBasis2D (lllApproxLattice C lam₁ lam₂) v₁ v₂) :
    round (C * lam₂) ≠ 0 := fun h0 ↦ by
  have hle := lllDistParam_sq_le_abs_round hbasis
  rw [h0, Int.cast_zero, abs_zero] at hle
  have hli := hbasis.2.2.1
  have hd_pos : 0 < lllDistParam v₁ v₂ := by
    rw [lllDistParam_eq_min hli]
    exact lt_min (norm_pos_iff.mpr (hli.ne_zero 0))
      (norm_pos_iff.mpr (gramSchmidtSecond_ne_zero_of_linearIndependent hli))
  linarith [pow_pos hd_pos 2]

/-- **Cohen's Proposition 2.3.20 (two-dimensional linear-form lower bound)**: let `C > 0`, let
`(v₁, v₂)` be an LLL-reduced basis of `lllApproxLattice C lam₁ lam₂`, and let `X₁, X₂ ∈ ℕ`. If
`lllLinParamT X₁ X₂ ^ 2 + X₁ ^ 2 ≤ lllDistParam v₁ v₂ ^ 2`, then for all integers `x₁, x₂` not
both zero with `|x₁| ≤ X₁` and `|x₂| ≤ X₂`,
`(√(d_Λ² - X₁²) - lllLinParamT X₁ X₂) / C ≤ |lam₁ x₁ + lam₂ x₂|`. -/
theorem cohen_lll_linearForm_lower_bound {lam₁ lam₂ C : ℝ} {X₁ X₂ : ℕ} {x₁ x₂ : ℤ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : |x₁| ≤ X₁) (hx₂ : |x₂| ≤ X₂) (hne : x₁ ≠ 0 ∨ x₂ ≠ 0) (hC : 0 < C)
    (hbasis : IsLLLReducedBasis2D (lllApproxLattice C lam₁ lam₂) v₁ v₂)
    (hd : lllLinParamT X₁ X₂ ^ 2 + (X₁ : ℝ) ^ 2 ≤ lllDistParam v₁ v₂ ^ 2) :
    (Real.sqrt (lllDistParam v₁ v₂ ^ 2 - (X₁ : ℝ) ^ 2) - lllLinParamT X₁ X₂) / C ≤
      |lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)| := by
  set b₁ : ℤ := round (C * lam₁)
  set b₂ : ℤ := round (C * lam₂)
  set y : ℤ := x₁ * b₁ + x₂ * b₂
  set w : EuclideanSpace ℝ (Fin 2) := x₁ • lllCol₁ C lam₁ + x₂ • lllCol₂ C lam₂
  have hw_eq : w = vec2 (x₁ : ℝ) (y : ℝ) := by
    simp only [w, y, lllCol₁_def, lllCol₂_def, vec2_zsmul, vec2_add]
    congr 1 <;> push_cast <;> ring
  have hw_mem : w ∈ lllApproxLattice C lam₁ lam₂ := mem_lllApproxLattice_iff.mpr ⟨x₁, x₂, rfl⟩
  have hb₂_ne : b₂ ≠ 0 := round_lam₂_ne_zero_of_isZBasis2D hbasis.1
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]; intro h0; rw [← vec2_zero_zero, vec2_eq_iff] at h0
    have hx₁Z : x₁ = 0 := Int.cast_eq_zero.mp h0.1
    have hx₂Z : x₂ ≠ 0 := hne.resolve_left (not_not.mpr hx₁Z)
    have hyZ : y = 0 := Int.cast_eq_zero.mp h0.2
    simp [y, hx₁Z, hb₂_ne, hx₂Z] at hyZ
  have hd_le_w : lllDistParam v₁ v₂ ^ 2 ≤ (x₁ : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    simpa [hw_eq] using lllDistParam_sq_le_norm_sq_of_mem hbasis.1 hw_mem hw_ne
  have hx₁R : |(x₁ : ℝ)| ≤ (X₁ : ℝ) := by exact_mod_cast hx₁
  have hx₂R : |(x₂ : ℝ)| ≤ (X₂ : ℝ) := by exact_mod_cast hx₂
  have hx₁_sq : (x₁ : ℝ) ^ 2 ≤ (X₁ : ℝ) ^ 2 := by
    rw [← sq_abs (x₁ : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hx₁R 2
  have hsub_nn : 0 ≤ lllDistParam v₁ v₂ ^ 2 - (X₁ : ℝ) ^ 2 := by
    linarith [sq_nonneg (lllLinParamT X₁ X₂), hd]
  have hsub_le_y : lllDistParam v₁ v₂ ^ 2 - (X₁ : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (lllDistParam v₁ v₂ ^ 2 - (X₁ : ℝ) ^ 2) ≤ |(y : ℝ)| :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp (by rwa [Real.sq_sqrt hsub_nn, sq_abs])
  have herr : |C * (lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)) - (y : ℝ)| ≤ lllLinParamT X₁ X₂ := by
    have hid : C * (lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)) - (y : ℝ) =
        (x₁ : ℝ) * (C * lam₁ - (b₁ : ℝ)) + (x₂ : ℝ) * (C * lam₂ - (b₂ : ℝ)) := by
      simp only [y, Int.cast_add, Int.cast_mul]; ring
    rw [hid, lllLinParamT_def]
    have htri :=
      abs_add_le ((x₁ : ℝ) * (C * lam₁ - (b₁ : ℝ))) ((x₂ : ℝ) * (C * lam₂ - (b₂ : ℝ)))
    rw [abs_mul, abs_mul] at htri
    have hm₁ := mul_le_mul hx₁R (abs_sub_round (C * lam₁)) (abs_nonneg _) (Nat.cast_nonneg _)
    have hm₂ := mul_le_mul hx₂R (abs_sub_round (C * lam₂)) (abs_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hy_le : |(y : ℝ)| ≤
      |C * (lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)) - (y : ℝ)| +
        C * |lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)| := by
    have h := abs_sub_le (y : ℝ) (C * (lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ))) 0
    rwa [sub_zero, sub_zero, abs_sub_comm, abs_mul, abs_of_pos hC] at h
  rw [div_le_iff₀ hC, mul_comm]; linarith

/-- **Two-dimensional LLL linear-form lower bound (repaired source form)**: with
`T = (1 + X₁² + X₂²) / 2`, if `T² + X₁² ≤ d_Λ²`, then every integer pair `(x₁, x₂) ≠ (0, 0)` with
`|x₁| ≤ X₁` and `|x₂| ≤ X₂` satisfies `(√(d_Λ² - X₁²) - T) / C ≤ |lam₁ x₁ + lam₂ x₂|`. -/
theorem lll_linearForm_lower_bound {lam₁ lam₂ C : ℝ} {X₁ X₂ : ℕ} {x₁ x₂ : ℤ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : |x₁| ≤ X₁) (hx₂ : |x₂| ≤ X₂) (hne : x₁ ≠ 0 ∨ x₂ ≠ 0) (hC : 0 < C)
    (hbasis : IsLLLReducedBasis2D (lllApproxLattice C lam₁ lam₂) v₁ v₂)
    (hd : lllQuadParamT X₁ X₂ ^ 2 + (X₁ : ℝ) ^ 2 ≤ lllDistParam v₁ v₂ ^ 2) :
    (Real.sqrt (lllDistParam v₁ v₂ ^ 2 - (X₁ : ℝ) ^ 2) - lllQuadParamT X₁ X₂) / C ≤
      |lam₁ * (x₁ : ℝ) + lam₂ * (x₂ : ℝ)| := by
  have hT : lllLinParamT X₁ X₂ ≤ lllQuadParamT X₁ X₂ := lllLinParamT_le_lllQuadParamT X₁ X₂
  have hT_nn : 0 ≤ lllLinParamT X₁ X₂ := by rw [lllLinParamT_def]; positivity
  have hd_lin : lllLinParamT X₁ X₂ ^ 2 + (X₁ : ℝ) ^ 2 ≤ lllDistParam v₁ v₂ ^ 2 := by
    linarith [pow_le_pow_left₀ hT_nn hT 2]
  exact (div_le_div_of_nonneg_right (by linarith) hC.le).trans
    (cohen_lll_linearForm_lower_bound hx₁ hx₂ hne hC hbasis hd_lin)

/-- **Counterexample at `(x₁, x₂) = (0, 0)` without the nonzero-tuple condition**: for `C = 100`,
`lam₁ = 1 / 10`, `lam₂ = 1`, `X₁ = 1`, `X₂ = 1`, `v₁ = (10, 0)`, and `v₂ = (1, 10)`, every
hypothesis of the unguarded LLL bound holds at `(x₁, x₂) = (0, 0)`, whereas the conclusion
`(√(d_Λ² - X₁²) - T) / C ≤ |lam₁ x₁ + lam₂ x₂|` fails. -/
theorem lll_lemma_zero_tuple_counterexample :
    |(0 : ℤ)| ≤ (1 : ℕ) ∧ |(0 : ℤ)| ≤ (1 : ℕ) ∧ (0 : ℝ) < 100 ∧
      IsLLLReducedBasis2D (lllApproxLattice 100 (1 / 10) 1) (vec2 10 0) (vec2 1 10) ∧
      lllQuadParamT 1 1 ^ 2 + (1 : ℝ) ^ 2 ≤ lllDistParam (vec2 10 0) (vec2 1 10) ^ 2 ∧
      ¬ ((Real.sqrt (lllDistParam (vec2 10 0) (vec2 1 10) ^ 2 - (1 : ℝ) ^ 2) -
            lllQuadParamT 1 1) / 100 ≤
          |(1 / 10 : ℝ) * ((0 : ℤ) : ℝ) + (1 : ℝ) * ((0 : ℤ) : ℝ)|) := by
  have hcol₁ : lllCol₁ 100 (1 / 10) = vec2 1 10 := by
    rw [lllCol₁_def, show (100 : ℝ) * (1 / 10) = ((10 : ℤ) : ℝ) by norm_num, round_intCast,
      vec2_eq_iff]; norm_num
  have hcol₂ : lllCol₂ 100 1 = vec2 0 100 := by
    rw [lllCol₂_def, show (100 : ℝ) * 1 = ((100 : ℤ) : ℝ) by norm_num, round_intCast,
      vec2_eq_iff]; norm_num
  have hv₁_mem : vec2 10 0 ∈ lllApproxLattice 100 (1 / 10) 1 :=
    mem_lllApproxLattice_iff.mpr ⟨10, -1, by
      rw [hcol₁, hcol₂, vec2_zsmul, vec2_zsmul, vec2_add, vec2_eq_iff]; norm_num⟩
  have hv₂_mem : vec2 1 10 ∈ lllApproxLattice 100 (1 / 10) 1 :=
    hcol₁ ▸ lllCol₁_mem_lllApproxLattice 100 (1 / 10) 1
  have hli : LinearIndependent ℝ ![vec2 10 0, vec2 1 10] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      vec2_smul, vec2_smul, vec2_add, ← vec2_zero_zero, vec2_eq_iff] at hg
    have hg0_eq : g 0 = 0 := by linarith [hg.1, hg.2]
    have hg1_eq : g 1 = 0 := by linarith [hg.1, hg.2]
    fin_cases i
    · exact hg0_eq
    · exact hg1_eq
  have hspan : ∀ w ∈ lllApproxLattice 100 (1 / 10) 1,
      ∃ c₁ c₂ : ℤ, w = c₁ • vec2 10 0 + c₂ • vec2 1 10 := by
    intro w hw; obtain ⟨x₁, x₂, rfl⟩ := mem_lllApproxLattice_iff.mp hw
    refine ⟨-x₂, x₁ + 10 * x₂, ?_⟩
    rw [hcol₁, hcol₂, vec2_zsmul, vec2_zsmul, vec2_zsmul, vec2_zsmul, vec2_add, vec2_add,
      vec2_eq_iff]
    constructor <;> push_cast <;> ring
  have hgs : gramSchmidtSecond (vec2 10 0) (vec2 1 10) = vec2 0 10 := by
    rw [gramSchmidtSecond_def, inner_vec2, inner_vec2, vec2_smul, vec2_sub, vec2_eq_iff]
    norm_num
  have hd_eq : lllDistParam (vec2 10 0) (vec2 1 10) = 10 := by
    rw [lllDistParam_eq_min hli, hgs, norm_vec2, norm_vec2,
      show (10 : ℝ) ^ 2 + 0 ^ 2 = 10 ^ 2 by ring,
      show (0 : ℝ) ^ 2 + 10 ^ 2 = 10 ^ 2 by ring,
      Real.sqrt_sq (by positivity), min_self]
  refine ⟨by norm_num, by norm_num, by norm_num,
    ⟨⟨hv₁_mem, hv₂_mem, hli, hspan⟩, by rw [inner_vec2, inner_vec2]; norm_num,
      by rw [hgs, inner_vec2, inner_vec2, norm_vec2_sq, norm_vec2_sq]; norm_num⟩,
    by rw [hd_eq, lllQuadParamT_def]; norm_num, ?_⟩
  rw [hd_eq, lllQuadParamT_def]; push_cast
  have hT : ((1 : ℝ) + 1 ^ 2 + 1 ^ 2) / 2 = 3 / 2 := by norm_num
  have h0 : |(1 / 10 : ℝ) * 0 + 1 * 0| = 0 := by norm_num
  rw [hT, h0]
  have hsqrt : (3 : ℝ) < Real.sqrt (10 ^ 2 - 1 ^ 2) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  exact not_le_of_gt (div_pos (sub_pos.mpr ((by norm_num : (3 / 2 : ℝ) < 3).trans hsqrt))
    (by positivity))

end LLL

/-! ### 2. Gúzman Sánchez--Luca logarithmic bootstrap bound -/

section Bootstrap

private lemma four_mul_log_lt_sq {r x : ℝ} (hr : 1 ≤ r) (hx : 2 * r ≤ x) :
    4 * r * Real.log x < x ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set t : ℝ := x / (2 * r)
  have ht_ge : 1 ≤ t := (one_le_div (by positivity)).mpr hx
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have hx_eq : x = 2 * r * t := by dsimp [t]; field_simp [hr_pos.ne']
  have hlog2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  have hlogr : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hlogt : 2 * Real.log t ≤ t ^ 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (pow_pos ht_pos 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogx : Real.log x < r + t ^ 2 / 2 - 3 / 4 := by
    rw [hx_eq, Real.log_mul (by positivity) ht_pos.ne', Real.log_mul two_ne_zero hr_pos.ne']
    linarith
  have hmul : 4 * r * Real.log x < 4 * r ^ 2 + 2 * r * t ^ 2 - 3 * r := by nlinarith
  have hdiff : 0 < x ^ 2 - (4 * r ^ 2 + 2 * r * t ^ 2 - 3 * r) := by
    rw [hx_eq]
    have hprod_nn : 0 ≤ r * (2 * r - 1) * (t ^ 2 - 1) :=
      mul_nonneg (mul_nonneg hr_pos.le (by linarith)) (by nlinarith)
    have hid : (2 * r * t) ^ 2 - (4 * r ^ 2 + 2 * r * t ^ 2 - 3 * r) =
        2 * (r * (2 * r - 1) * (t ^ 2 - 1)) + r := by ring
    linarith
  linarith

/-- **Gúzman Sánchez--Luca logarithmic bootstrap**: if `r ≥ 1`, `H > 0`, `H > (4 r²)^r`, and
`L / (log L)^r < H`, then `L < 2^r H (log H)^r`. -/
theorem guzmanSanchez_luca_bound {r H L : ℝ} (hr : 1 ≤ r) (hH_pos : 0 < H)
    (hH : (4 * r ^ 2) ^ r < H) (hL : L / Real.log L ^ r < H) :
    L < 2 ^ r * H * Real.log H ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h4r2 : 4 ≤ 4 * r ^ 2 := by nlinarith
  have h4_lt_H : 4 < H := by
    have h2 : (4 : ℝ) ^ (1 : ℝ) ≤ (4 : ℝ) ^ r :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
    have h3 : (4 : ℝ) ^ r ≤ (4 * r ^ 2) ^ r := Real.rpow_le_rpow (by positivity) h4r2 hr_pos.le
    linarith [Real.rpow_one 4]
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hlogH_gt1 : 1 < Real.log H := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (hexp1.trans h4_lt_H)
  have hlogH_pos : 0 < Real.log H := zero_lt_one.trans hlogH_gt1
  have h2r_ge2 : 2 ≤ (2 : ℝ) ^ r := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr
  have hlogHr_gt1 : 1 < Real.log H ^ r := Real.one_lt_rpow hlogH_gt1 hr_pos
  set B : ℝ := 2 ^ r * H * Real.log H ^ r
  have hH_lt_B : H < B := by
    have : 1 < 2 ^ r * Real.log H ^ r := by nlinarith
    dsimp [B]; nlinarith
  rcases le_or_gt L H with hLH | hHL
  · exact hLH.trans_lt hH_lt_B
  by_contra! hBL
  have hB_pos : 0 < B := hH_pos.trans hH_lt_B
  have hL_pos : 0 < L := hB_pos.trans_le hBL
  have hr_lt_logB : r < Real.log B := by
    have hexpr : Real.exp r < H := by
      rw [show Real.exp r = Real.exp 1 ^ r by rw [← Real.exp_mul, one_mul]]
      exact (Real.rpow_lt_rpow (Real.exp_nonneg 1) hexp1 hr_pos).trans
        ((Real.rpow_le_rpow (by positivity) h4r2 hr_pos.le).trans_lt hH)
    rw [← Real.log_exp r]; exact Real.log_lt_log (Real.exp_pos r) (hexpr.trans hH_lt_B)
  set x : ℝ := H ^ (1 / (2 * r))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hH_pos _
  have h2r_lt_x : 2 * r < x := by
    have h2r_pow : (2 * r) ^ (2 * r) < H := by
      have hid : (2 * r) ^ (2 * r) = (4 * r ^ 2) ^ r := by
        rw [show 2 * r = ((2 : ℕ) : ℝ) * r by norm_num, Real.rpow_mul (by positivity),
          Real.rpow_natCast]; congr 1; ring
      rwa [hid]
    have h := Real.rpow_lt_rpow (by positivity) h2r_pow (by positivity : 0 < 1 / (2 * r))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one] at h
  have hH_eq_x : H = x ^ (2 * r) := by
    dsimp [x]; rw [← Real.rpow_mul hH_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have h2logH_lt : 2 * Real.log H < H ^ (1 / r) := by
    have hlogH_x : Real.log H = 2 * r * Real.log x := by rw [hH_eq_x, Real.log_rpow hx_pos]
    have hHr_x : H ^ (1 / r) = x ^ 2 := by
      have hexp2 : 2 * r * (1 / r) = ((2 : ℕ) : ℝ) := by field_simp [hr_pos.ne']; norm_num
      rw [hH_eq_x, ← Real.rpow_mul hx_pos.le, hexp2, Real.rpow_natCast]
    rw [hlogH_x, hHr_x]; linarith [four_mul_log_lt_sq hr h2r_lt_x.le]
  have hB_lt_Hsq : B < H ^ 2 := by
    have hpow := Real.rpow_lt_rpow (by positivity) h2logH_lt hr_pos
    rw [Real.mul_rpow (by positivity) hlogH_pos.le, ← Real.rpow_mul hH_pos.le,
      one_div_mul_cancel hr_pos.ne', Real.rpow_one] at hpow
    dsimp [B]; nlinarith
  have hlogB_lt : Real.log B < 2 * Real.log H := by
    have h := Real.log_lt_log hB_pos hB_lt_Hsq; rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogB_pos : 0 < Real.log B := hr_pos.trans hr_lt_logB
  have hH_le_Bdiv : H < B / Real.log B ^ r := by
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hlogB_pos r)]
    have hpow := Real.rpow_lt_rpow hlogB_pos.le hlogB_lt hr_pos
    rw [Real.mul_rpow (by positivity) hlogH_pos.le] at hpow
    dsimp [B]; linarith [mul_lt_mul_of_pos_left hpow hH_pos]
  set u : ℝ := Real.log B
  set v : ℝ := Real.log L
  have huv : u ≤ v := Real.log_le_log hB_pos hBL
  have hv_pos : 0 < v := hlogB_pos.trans_le huv
  have hvu_le : v / u ≤ Real.exp ((v - u) / r) := by
    have h1 : v / u = 1 + (v - u) / u := by field_simp [hlogB_pos.ne']; ring
    have h2 : (v - u) / u ≤ (v - u) / r :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hr_pos hr_lt_logB.le
    linarith [Real.add_one_le_exp ((v - u) / r)]
  have hpow_vu : (v / u) ^ r ≤ L / B := by
    have h := Real.rpow_le_rpow (by positivity) hvu_le hr_pos.le
    rwa [← Real.exp_mul, div_mul_cancel₀ _ hr_pos.ne', Real.exp_sub,
      Real.exp_log hL_pos, Real.exp_log hB_pos] at h
  have hBdiv_le_Ldiv : B / u ^ r ≤ L / v ^ r := by
    rw [Real.div_rpow hv_pos.le hlogB_pos.le] at hpow_vu
    have hvr_pos : 0 < v ^ r := Real.rpow_pos_of_pos hv_pos r
    have hur_pos : 0 < u ^ r := Real.rpow_pos_of_pos hlogB_pos r
    rw [div_le_div_iff₀ hur_pos hvr_pos]
    rw [div_le_div_iff₀ hur_pos hB_pos] at hpow_vu; linarith
  exact hL.not_ge (hH_le_Bdiv.le.trans hBdiv_le_Ldiv)

end Bootstrap

end Papers.arxiv_2509_05984
