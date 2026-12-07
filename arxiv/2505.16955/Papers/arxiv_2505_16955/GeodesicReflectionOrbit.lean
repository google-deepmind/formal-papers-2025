module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16955.GeometricRealization

/-!
# Geodesic Reflection Orbit Correspondence (`[FT2017, Sections 2.2 and 4]`)

Establishes the exact algebraic and geometric correspondence between Fomin--Zelevinsky matrix
mutation `Matrix.orderedMatrixMutation` on skew-symmetric `3 × 3` real quivers and reflections
`v ↦ v - (2 * g v u) • u` with respect to a symmetric bilinear pairing `g` (instantiated for both
the Euclidean/spherical inner product `⟪·, ·⟫` and the Minkowski pairing `lorentzForm`):

- `IsUnitFormRealization`, `IsInnerQuiverRealization`, `IsLorentzQuiverRealization`: edge-weight
  and cyclic/acyclic orientation invariant linking unit normals `U : Fin 3 → V` to `B`.
- Two-way orbit equivalence between `B.orderedMutationClass` and iterated reflections along
  distinct index pairs, preserving linear independence of the normal triple.

## Main declarations

- `Papers.arxiv_2505_16955.formReflect`, `Papers.arxiv_2505_16955.formReflectAtWord`,
  `Papers.arxiv_2505_16955.spacelikeReflectAtWord`
- `Papers.arxiv_2505_16955.IsUnitFormRealization`,
  `Papers.arxiv_2505_16955.IsInnerQuiverRealization`,
  `Papers.arxiv_2505_16955.IsLorentzQuiverRealization`
- `Papers.arxiv_2505_16955.transport_inner_acyclic_realization`,
  `Papers.arxiv_2505_16955.transport_lorentz_acyclic_realization`,
  `Papers.arxiv_2505_16955.exists_mem_orderedMutationClass_of_spacelikeReflectAtWord`,
  `Papers.arxiv_2505_16955.quiverNorm_le_two_of_isInnerQuiverRealization`

## Source correspondence

- `main.tex` lines 668--674 (`[FT2017, Section 2.2.1 and Theorem 4.4]`): geodesic reflection
  realization of quiver mutations across spherical, Euclidean, and hyperbolic models.
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix TauCeti TauCeti.Hyperboloid
open scoped RealInnerProductSpace

/-- Reflection `v - (2 * g v u) • u` with respect to a pairing `g : V → V → ℝ`. -/
def formReflect {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V → V → ℝ) (u v : V) : V :=
  v - (2 * g v u) • u

/-- Iterated reflection of a triple `U : Fin 3 → V` along a word of pairs `(i, j)`. -/
def formReflectAtWord {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V → V → ℝ)
    (U : Fin 3 → V) : List (Fin 3 × Fin 3) → Fin 3 → V
  | [] => U
  | (i, j) :: w => formReflectAtWord g (Function.update U i (formReflect g (U j) (U i))) w

/-- Iterated Lorentz reflection of three normals `U : Fin 3 → ℝ × E` along a word of pairs. -/
noncomputable def spacelikeReflectAtWord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Fin 3 → ℝ × E) (w : List (Fin 3 × Fin 3)) : Fin 3 → ℝ × E :=
  formReflectAtWord (fun u v ↦ lorentzForm u v) U w

theorem spacelikeReflectAtWord_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → ℝ × E) (w : List (Fin 3 × Fin 3)) :
    spacelikeReflectAtWord U w = formReflectAtWord (fun u v ↦ lorentzForm u v) U w := by rfl

@[simp, grind =] theorem spacelikeReflectAtWord_nil {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Fin 3 → ℝ × E) :
    spacelikeReflectAtWord U [] = U := by rfl

@[simp, grind =] theorem spacelikeReflectAtWord_cons {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Fin 3 → ℝ × E) (i j : Fin 3) (w : List (Fin 3 × Fin 3)) :
    spacelikeReflectAtWord U ((i, j) :: w) =
      spacelikeReflectAtWord (Function.update U i (spacelikeReflect (U j) (U i))) w := by
  simp [spacelikeReflectAtWord, formReflectAtWord, formReflect, spacelikeReflect_def]

theorem formReflectAtWord_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → E) (w : List (Fin 3 × Fin 3)) :
    formReflectAtWord (fun u v ↦ ⟪u, v⟫) U w = unitReflectAtWord U w := by
  induction w generalizing U with
  | nil => simp [formReflectAtWord]
  | cons p w ih =>
    rcases p with ⟨i, j⟩
    simp only [formReflectAtWord, unitReflectAtWord_cons, formReflect, unitReflect_def]
    exact ih _

/-- A triple `U : Fin 3 → V` of `g`-unit vectors realizes a skew-symmetric rank-3 quiver `B` when
`|B i j| = |2 * g (U i) (U j)|` on all three edges and the sign of
`g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0)` matches cyclicity (`> 0`) versus acyclicity
(`≤ 0`). -/
def IsUnitFormRealization {V : Type*} (g : V → V → ℝ) (U : Fin 3 → V)
    (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i, g (U i) (U i) = 1) ∧
    |B 0 1| = |2 * g (U 0) (U 1)| ∧
    |B 1 2| = |2 * g (U 1) (U 2)| ∧
    |B 2 0| = |2 * g (U 2) (U 0)| ∧
    (B.IsCyclicWeightedQuiver → 0 < g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0)) ∧
    (B.IsAcyclicWeightedQuiver → g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) ≤ 0)

theorem isUnitFormRealization_iff {V : Type*} (g : V → V → ℝ) (U : Fin 3 → V)
    (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsUnitFormRealization g U B ↔
      (∀ i, g (U i) (U i) = 1) ∧
        |B 0 1| = |2 * g (U 0) (U 1)| ∧
        |B 1 2| = |2 * g (U 1) (U 2)| ∧
        |B 2 0| = |2 * g (U 2) (U 0)| ∧
        (B.IsCyclicWeightedQuiver → 0 < g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0)) ∧
        (B.IsAcyclicWeightedQuiver → g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) ≤ 0) :=
  Iff.rfl

/-- Euclidean/spherical unit-normal realization of `B` in an inner product space `E`. -/
def IsInnerQuiverRealization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → E) (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsUnitFormRealization (fun u v ↦ ⟪u, v⟫) U B

theorem isInnerQuiverRealization_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → E) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsInnerQuiverRealization U B = IsUnitFormRealization (fun u v ↦ ⟪u, v⟫) U B := by rfl

/-- Hyperbolic spacelike-normal geodesic realization of `B` in `ℝ × E`. -/
def IsLorentzQuiverRealization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → ℝ × E) (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsUnitFormRealization (fun u v ↦ lorentzForm u v) U B

theorem isLorentzQuiverRealization_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Fin 3 → ℝ × E) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    IsLorentzQuiverRealization U B =
      IsUnitFormRealization (fun u v ↦ lorentzForm u v) U B := by rfl

/-- Any triple `u₀, u₁, u₂` of `g`-unit vectors with `2 * g u₀ u₁ = -p`, `2 * g u₁ u₂ = -q`, and
`2 * g u₂ u₀ = -r` (`p, q, r ≥ 0`) realizes `acyclicQuiverMatrix p q r`. -/
theorem isUnitFormRealization_acyclicQuiverMatrix {V : Type*} {g : V → V → ℝ}
    {u₀ u₁ u₂ : V} {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu0 : g u₀ u₀ = 1) (hu1 : g u₁ u₁ = 1) (hu2 : g u₂ u₂ = 1)
    (hi01 : 2 * g u₀ u₁ = -p) (hi12 : 2 * g u₁ u₂ = -q) (hi20 : 2 * g u₂ u₀ = -r) :
    IsUnitFormRealization g ![u₀, u₁, u₂] (acyclicQuiverMatrix p q r) := by
  refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> assumption,
    by dsimp; rw [acyclicQuiverMatrix_zero_one, hi01, abs_neg, abs_of_nonneg hp],
    by dsimp; rw [acyclicQuiverMatrix_one_two, hi12, abs_neg, abs_of_nonneg hq],
    by dsimp; rw [acyclicQuiverMatrix_two_zero, hi20, abs_neg],
    fun hc ↦ absurd hc (not_isCyclicWeightedQuiver_iff.mpr
      (isAcyclicWeightedQuiver_acyclicQuiverMatrix hp hr q)), fun _ ↦ ?_⟩
  dsimp
  have hprod : 8 * (g u₀ u₁ * g u₁ u₂ * g u₂ u₀) = -(p * q * r) := by
    linear_combination (2 * g u₁ u₂) * (2 * g u₂ u₀) * hi01 +
      (-p) * (2 * g u₂ u₀) * hi12 + (-p) * (-q) * hi20
  nlinarith [mul_nonneg (mul_nonneg hp hq) hr]

private structure SymmBilinearForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) : Prop where
  symm : ∀ x y, g x y = g y x
  sub_left : ∀ x y z, g (x - y) z = g x z - g y z
  smul_left : ∀ (c : ℝ) x y, g (c • x) y = c * g x y

private lemma symmBilinearForm_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SymmBilinearForm (fun u v : E ↦ ⟪u, v⟫) where
  symm := fun x y ↦ real_inner_comm y x
  sub_left := inner_sub_left
  smul_left := fun c x y ↦ by rw [inner_smul_left_eq_smul, smul_eq_mul]

private lemma symmBilinearForm_lorentz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SymmBilinearForm (fun u v : ℝ × E ↦ lorentzForm u v) where
  symm := lorentzForm_comm
  sub_left := fun x y z ↦ by simp
  smul_left := fun c x y ↦ by simp

private lemma formReflect_unit {V : Type*} [AddCommGroup V] [Module ℝ V] {g : V → V → ℝ}
    (hg : SymmBilinearForm g) {u v : V} (hu : g u u = 1) (hv : g v v = 1) :
    g (formReflect g u v) (formReflect g u v) = 1 := by
  have hvu : g v (formReflect g u v) = 1 - 2 * g v u ^ 2 := by
    rw [hg.symm, formReflect, hg.sub_left, hg.smul_left, hv, hg.symm u v]; ring
  have huu : g u (formReflect g u v) = -g v u := by
    rw [hg.symm, formReflect, hg.sub_left, hg.smul_left, hu]; ring
  nth_rw 1 [formReflect]
  rw [hg.sub_left, hg.smul_left, hvu, huu]; ring

private lemma formReflect_left {V : Type*} [AddCommGroup V] [Module ℝ V] {g : V → V → ℝ}
    (hg : SymmBilinearForm g) {u v : V} (hu : g u u = 1) :
    g u (formReflect g u v) = -g u v := by
  rw [hg.symm u (formReflect g u v), formReflect, hg.sub_left, hg.smul_left, hu, hg.symm v u]; ring

private lemma formReflect_other {V : Type*} [AddCommGroup V] [Module ℝ V] {g : V → V → ℝ}
    (hg : SymmBilinearForm g) (u v w : V) :
    g (formReflect g u v) w = g v w - 2 * g v u * g u w := by
  rw [formReflect, hg.sub_left, hg.smul_left]

private lemma isUnitFormRealization_neg {V : Type*} {g : V → V → ℝ} {U : Fin 3 → V}
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    IsUnitFormRealization g U (-B) ↔ IsUnitFormRealization g U B := by
  simp only [IsUnitFormRealization, Matrix.neg_apply, abs_neg, isCyclicWeightedQuiver_neg_iff hB,
    isAcyclicWeightedQuiver_neg_iff hB]

private lemma isUnitFormRealization_submatrix_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → V → ℝ} (hg : SymmBilinearForm g) (σ : Fin 3 ≃ Fin 3)
    {U : Fin 3 → V} {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) :
    IsUnitFormRealization g (U ∘ σ) (B.submatrix σ σ) ↔ IsUnitFormRealization g U B := by
  have h10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have h21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  have s10 : g (U 1) (U 0) = g (U 0) (U 1) := hg.symm (U 1) (U 0)
  have s21 : g (U 2) (U 1) = g (U 1) (U 2) := hg.symm (U 2) (U 1)
  have s02 : g (U 0) (U 2) = g (U 2) (U 0) := hg.symm (U 0) (U 2)
  have hunit : (∀ i, g (U (σ i)) (U (σ i)) = 1) ↔ ∀ i, g (U i) (U i) = 1 :=
    ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hcases : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
      (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
    have ne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have ne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have ne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    generalize e0 : σ 0 = a0; generalize e1 : σ 1 = a1; generalize e2 : σ 2 = a2
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp_all
  simp only [IsUnitFormRealization, Function.comp_apply, submatrix_apply,
    isCyclicWeightedQuiver_submatrix_equiv_iff, isAcyclicWeightedQuiver_submatrix_equiv_iff, hunit]
  rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ |
      ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
    simp only [e0, e1, e2, h10, h21, h02, abs_neg, s10, s21, s02]
  · rw [show g (U 2) (U 0) * g (U 1) (U 2) * g (U 0) (U 1) =
      g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) by ring]; tauto
  · rw [show g (U 0) (U 1) * g (U 2) (U 0) * g (U 1) (U 2) =
      g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) by ring]; tauto
  · rw [show g (U 1) (U 2) * g (U 2) (U 0) * g (U 0) (U 1) =
      g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) by ring]; tauto
  · rw [show g (U 2) (U 0) * g (U 0) (U 1) * g (U 1) (U 2) =
      g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) by ring]; tauto
  · rw [show g (U 1) (U 2) * g (U 0) (U 1) * g (U 2) (U 0) =
      g (U 0) (U 1) * g (U 1) (U 2) * g (U 2) (U 0) by ring]; tauto

private lemma isUnitFormRealization_reflect_two_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → V → ℝ} (hg : SymmBilinearForm g) {U : Fin 3 → V} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hreal : IsUnitFormRealization g U B) (hp : 0 < B 0 1) (hq : 0 < B 1 2) :
    IsUnitFormRealization g (Function.update U 2 (formReflect g (U 1) (U 2)))
      (B.orderedMatrixMutation 1) := by
  obtain ⟨hunit, habs01, habs12, habs20, hcyc_sign, hacyc_sign⟩ := hreal
  let U' := Function.update U 2 (formReflect g (U 1) (U 2))
  change IsUnitFormRealization g U' (B.orderedMatrixMutation 1)
  have hU'0 : U' 0 = U 0 := by simp [U']
  have hU'1 : U' 1 = U 1 := by simp [U']
  have hU'2 : U' 2 = formReflect g (U 1) (U 2) := by simp [U']
  have hg22' : g (U' 2) (U' 2) = 1 := by
    rw [hU'2]; exact formReflect_unit hg (hunit 1) (hunit 2)
  have hunit' : ∀ i, g (U' i) (U' i) = 1 := fun i ↦ by
    fin_cases i <;> simp [hU'0, hU'1, hg22', hunit 0, hunit 1]
  have hg12' : g (U' 1) (U' 2) = -g (U 1) (U 2) := by
    rw [hU'1, hU'2]; exact formReflect_left hg (hunit 1)
  have hg20' : 2 * g (U' 2) (U' 0) =
      2 * g (U 2) (U 0) - (2 * g (U 0) (U 1)) * (2 * g (U 1) (U 2)) := by
    rw [hU'2, hU'0, formReflect_other hg, hg.symm (U 2) (U 1), hg.symm (U 1) (U 0)]; ring
  have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  have hB'01 : (B.orderedMatrixMutation 1) 0 1 = -B 0 1 := by simp
  have hB'12 : (B.orderedMatrixMutation 1) 1 2 = -B 1 2 := by simp
  have hB'20 : (B.orderedMatrixMutation 1) 2 0 = B 2 0 - B 0 1 * B 1 2 := by
    have h := B.orderedMatrixMutation_apply_of_ne (k := 1) (i := 0) (j := 2) (by decide) (by decide)
    have hskew' := skewSymm_orderedMatrixMutation hB 1
    have h20' : (B.orderedMatrixMutation 1) 2 0 = -(B.orderedMatrixMutation 1) 0 2 :=
      congr_fun (congr_fun hskew' 0) 2
    rw [h20', h, h02, posPart_eq_self.mpr hp.le, posPart_eq_self.mpr hq.le,
      negPart_eq_zero.mpr hp.le]
    ring
  let x01 := 2 * g (U 0) (U 1)
  let x12 := 2 * g (U 1) (U 2)
  let x20 := 2 * g (U 2) (U 0)
  have hx01_abs : |x01| = B 0 1 := by dsimp [x01]; rw [← habs01, abs_of_pos hp]
  have hx12_abs : |x12| = B 1 2 := by dsimp [x12]; rw [← habs12, abs_of_pos hq]
  have hprod_ne : x01 * x12 ≠ 0 := by
    intro hz; have := congrArg abs hz; rw [abs_mul, hx01_abs, hx12_abs, abs_zero] at this
    nlinarith
  let σs : ℝ := if 0 < x01 * x12 then 1 else -1
  have hσ_sq : σs ^ 2 = 1 := by dsimp [σs]; split_ifs <;> norm_num
  have hσ_abs : |σs| = 1 := by dsimp [σs]; split_ifs <;> norm_num
  have hx01_x12 : x01 * x12 = σs * (B 0 1 * B 1 2) := by
    dsimp [σs]; split_ifs with hpos
    · have : |x01 * x12| = B 0 1 * B 1 2 := by rw [abs_mul, hx01_abs, hx12_abs]
      rw [abs_of_pos hpos] at this; linarith
    · have hlt : x01 * x12 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hprod_ne
      have : |x01 * x12| = B 0 1 * B 1 2 := by rw [abs_mul, hx01_abs, hx12_abs]
      rw [abs_of_neg hlt] at this; linarith
  have hx20_eq : x20 = σs * B 2 0 := by
    rcases lt_or_ge 0 (B 2 0) with hr | hr
    · have hcyc : B.IsCyclicWeightedQuiver :=
        (isCyclicWeightedQuiver_fin_three_iff hB).mpr (Or.inl ⟨hp, hq, hr⟩)
      have hps : 0 < x01 * x12 * x20 := by
        have := hcyc_sign hcyc; dsimp [x01, x12, x20]; linarith
      rw [hx01_x12] at hps
      have hσx : 0 < σs * x20 := by nlinarith [mul_pos hp hq]
      have habs : |σs * x20| = B 2 0 := by
        rw [abs_mul, hσ_abs, one_mul]; dsimp [x20]; rw [← habs20, abs_of_pos hr]
      rw [abs_of_pos hσx] at habs
      calc x20 = σs ^ 2 * x20 := by rw [hσ_sq, one_mul]
        _ = σs * (σs * x20) := by ring
        _ = σs * B 2 0 := by rw [habs]
    · have hacyc : B.IsAcyclicWeightedQuiver := by
        rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB]
        rintro (⟨_, _, hr'⟩ | ⟨hp', _, _⟩) <;> linarith
      have hps : x01 * x12 * x20 ≤ 0 := by
        have := hacyc_sign hacyc; dsimp [x01, x12, x20]; linarith
      rw [hx01_x12] at hps
      have hσx : σs * x20 ≤ 0 := by nlinarith [mul_pos hp hq]
      have habs : |σs * x20| = -B 2 0 := by
        rw [abs_mul, hσ_abs, one_mul]; dsimp [x20]; rw [← habs20, abs_of_nonpos hr]
      rw [abs_of_nonpos hσx] at habs
      have habs' : σs * x20 = B 2 0 := by linarith
      calc x20 = σs ^ 2 * x20 := by rw [hσ_sq, one_mul]
        _ = σs * (σs * x20) := by ring
        _ = σs * B 2 0 := by rw [habs']
  have hx20' : 2 * g (U' 2) (U' 0) = σs * (B.orderedMatrixMutation 1) 2 0 := by
    rw [hg20', hB'20]; change x20 - x01 * x12 = _; rw [hx20_eq, hx01_x12]; ring
  have hB'_skew : (B.orderedMatrixMutation 1)ᵀ = -B.orderedMatrixMutation 1 :=
    skewSymm_orderedMatrixMutation hB 1
  have hprod' : 8 * (g (U' 0) (U' 1) * g (U' 1) (U' 2) * g (U' 2) (U' 0)) =
      -(B 0 1 * B 1 2 * (B.orderedMatrixMutation 1) 2 0) := by
    calc 8 * (g (U' 0) (U' 1) * g (U' 1) (U' 2) * g (U' 2) (U' 0))
        = x01 * (-x12) * (2 * g (U' 2) (U' 0)) := by
          rw [hg12', hU'0, hU'1]; dsimp [x01, x12]; ring
      _ = -(x01 * x12) * (σs * (B.orderedMatrixMutation 1) 2 0) := by rw [hx20']; ring
      _ = -(B 0 1 * B 1 2 * (B.orderedMatrixMutation 1) 2 0) * σs ^ 2 := by rw [hx01_x12]; ring
      _ = -(B 0 1 * B 1 2 * (B.orderedMatrixMutation 1) 2 0) := by rw [hσ_sq, mul_one]
  refine ⟨hunit', by rw [hB'01, abs_neg, hU'0, hU'1, habs01],
    by rw [hB'12, abs_neg, hg12', mul_neg, abs_neg, habs12],
    by rw [hx20', abs_mul, hσ_abs, one_mul], fun hcyc' ↦ ?_, fun hacyc' ↦ ?_⟩
  · rcases (isCyclicWeightedQuiver_fin_three_iff hB'_skew).mp hcyc' with
      ⟨h1, _, _⟩ | ⟨_, _, h3⟩
    · linarith [hB'01]
    · nlinarith [mul_pos hp hq]
  · rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB'_skew] at hacyc'
    have hge0 : 0 ≤ (B.orderedMatrixMutation 1) 2 0 := by
      by_contra hlt; exact hacyc' (Or.inr ⟨by linarith [hB'01], by linarith [hB'12], not_le.mp hlt⟩)
    nlinarith [mul_pos hp hq]

private lemma exists_reflect_step_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → V → ℝ} (hg : SymmBilinearForm g) {U : Fin 3 → V} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hreal : IsUnitFormRealization g U B) :
    ∃ w : List (Fin 3 × Fin 3), (∀ p ∈ w, p.1 ≠ p.2) ∧
      IsUnitFormRealization g (formReflectAtWord g U w) (B.orderedMatrixMutation 1) := by
  rcases lt_or_ge 0 (B 0 1 * B 1 2) with hsame | hopp
  · rcases lt_or_ge 0 (B 0 1) with hp | hp
    · have hq : 0 < B 1 2 := pos_of_mul_pos_right hsame hp.le
      exact ⟨[(2, 1)], by simp, isUnitFormRealization_reflect_two_one hg hB hreal hp hq⟩
    · have hp' : 0 < (-B) 0 1 := by
        have hne : B 0 1 ≠ 0 := fun h0 ↦ by simp [h0] at hsame
        simp [lt_of_le_of_ne hp hne]
      have hq' : 0 < (-B) 1 2 := by
        have hlt : B 0 1 < 0 := lt_of_le_of_ne hp fun h0 ↦ by simp [h0] at hsame
        have hqlt : B 1 2 < 0 := by nlinarith
        simp [hqlt]
      have hneg : IsUnitFormRealization g U (-B) := (isUnitFormRealization_neg hB).mpr hreal
      have hstep := isUnitFormRealization_reflect_two_one hg (by rw [transpose_neg, hB]) hneg hp'
        hq'
      rw [orderedMatrixMutation_neg,
        isUnitFormRealization_neg (skewSymm_orderedMatrixMutation hB 1)] at hstep
      exact ⟨[(2, 1)], by simp, hstep⟩
  · refine ⟨[], by simp, ?_⟩
    change IsUnitFormRealization g U (B.orderedMatrixMutation 1)
    obtain ⟨hunit, habs01, habs12, habs20, _, hacyc_sign⟩ := hreal
    have h02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
    have hB'_skew : (B.orderedMatrixMutation 1)ᵀ = -B.orderedMatrixMutation 1 :=
      skewSymm_orderedMatrixMutation hB 1
    have hB'20 : (B.orderedMatrixMutation 1) 2 0 = B 2 0 := by
      have h := B.orderedMatrixMutation_apply_of_ne (k := 1) (i := 0) (j := 2) (by decide)
        (by decide)
      have h20' : (B.orderedMatrixMutation 1) 2 0 = -(B.orderedMatrixMutation 1) 0 2 :=
        congr_fun (congr_fun hB'_skew 0) 2
      have hpos0 : (B 0 1)⁺ * (B 1 2)⁺ = 0 := by
        rcases le_or_gt (B 0 1) 0 with h1 | h1
        · simp [posPart_eq_zero.mpr h1]
        · simp [posPart_eq_zero.mpr (by nlinarith : B 1 2 ≤ 0)]
      have hneg0 : (B 0 1)⁻ * (B 1 2)⁻ = 0 := by
        rcases le_or_gt 0 (B 0 1) with h1 | h1
        · simp [negPart_eq_zero.mpr h1]
        · simp [negPart_eq_zero.mpr (by nlinarith : 0 ≤ B 1 2)]
      rw [h20', h, hpos0, hneg0, h02]; ring
    have hacyc : B.IsAcyclicWeightedQuiver := by
      rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hB]
      rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> nlinarith
    have hn_cyc' : ¬ (B.orderedMatrixMutation 1).IsCyclicWeightedQuiver := by
      rw [isCyclicWeightedQuiver_fin_three_iff hB'_skew]
      simp only [orderedMatrixMutation_apply_row, orderedMatrixMutation_apply_col]
      rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> nlinarith
    exact ⟨hunit, by simp [habs01], by simp [habs12], by rw [hB'20, habs20],
      fun hc ↦ absurd hc hn_cyc', fun _ ↦ hacyc_sign hacyc⟩

private lemma formReflectAtWord_comp_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) (σ : Fin 3 ≃ Fin 3) (U : Fin 3 → V) (w : List (Fin 3 × Fin 3)) :
    formReflectAtWord g (U ∘ σ) w =
      formReflectAtWord g U (w.map fun p ↦ (σ p.1, σ p.2)) ∘ σ := by
  induction w generalizing U with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i, j⟩
    have hupd : Function.update (U ∘ σ) i (formReflect g (U (σ j)) (U (σ i))) =
        Function.update U (σ i) (formReflect g (U (σ j)) (U (σ i))) ∘ σ := by
      ext m; by_cases hm : m = i
      · subst hm; simp
      · simp [hm, σ.injective.ne hm]
    simp only [formReflectAtWord, List.map_cons, Function.comp_apply, hupd, ih]

private lemma formReflectAtWord_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) (U : Fin 3 → V) (w₁ w₂ : List (Fin 3 × Fin 3)) :
    formReflectAtWord g U (w₁ ++ w₂) = formReflectAtWord g (formReflectAtWord g U w₁) w₂ := by
  induction w₁ generalizing U with
  | nil => rfl
  | cons p w₁ ih => rcases p with ⟨i, j⟩; exact ih _

private lemma exists_formReflectAtWord_of_mem_orderedMutationClass {V : Type*} [AddCommGroup V]
    [Module ℝ V] {g : V → V → ℝ} (hg : SymmBilinearForm g) {U : Fin 3 → V}
    {B B' : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hreal : IsUnitFormRealization g U B)
    (hmem : B' ∈ B.orderedMutationClass) :
    ∃ w : List (Fin 3 × Fin 3), (∀ p ∈ w, p.1 ≠ p.2) ∧
      IsUnitFormRealization g (formReflectAtWord g U w) B' := by
  have hsingle : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (V₀ : Fin 3 → V) (k : Fin 3),
      Aᵀ = -A → IsUnitFormRealization g V₀ A →
        ∃ w : List (Fin 3 × Fin 3), (∀ p ∈ w, p.1 ≠ p.2) ∧
          IsUnitFormRealization g (formReflectAtWord g V₀ w) (A.orderedMatrixMutation k) := by
    intro A V₀ k hA hV₀
    have pull (σ : Fin 3 ≃ Fin 3) (hσ1 : σ 1 = k) :
        ∃ w : List (Fin 3 × Fin 3), (∀ p ∈ w, p.1 ≠ p.2) ∧
          IsUnitFormRealization g (formReflectAtWord g V₀ w) (A.orderedMatrixMutation k) := by
      have hAσ : (A.submatrix σ σ)ᵀ = -A.submatrix σ σ := by rw [transpose_submatrix, hA]; rfl
      have hVσ : IsUnitFormRealization g (V₀ ∘ σ) (A.submatrix σ σ) :=
        (isUnitFormRealization_submatrix_equiv hg σ hA).mpr hV₀
      obtain ⟨w₀, hw₀_ne, hw₀⟩ := exists_reflect_step_one hg hAσ hVσ
      rw [orderedMatrixMutation_submatrix_equiv σ A 1, hσ1, formReflectAtWord_comp_equiv,
        isUnitFormRealization_submatrix_equiv hg σ (skewSymm_orderedMatrixMutation hA k)] at hw₀
      refine ⟨w₀.map fun p ↦ (σ p.1, σ p.2), ?_, hw₀⟩
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact σ.injective.ne (hw₀_ne p hp)
    fin_cases k
    · exact pull perm201 rfl
    · exact exists_reflect_step_one hg hA hV₀
    · exact pull perm120 rfl
  suffices ∀ (v : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ) (V₀ : Fin 3 → V),
      Aᵀ = -A → IsUnitFormRealization g V₀ A →
        ∃ w : List (Fin 3 × Fin 3), (∀ p ∈ w, p.1 ≠ p.2) ∧
          IsUnitFormRealization g (formReflectAtWord g V₀ w) (A.orderedMatrixAtWord v) by
    rcases mem_orderedMutationClass_iff.mp hmem with ⟨v, rfl⟩
    exact this v B U hB hreal
  intro v
  induction v with
  | nil => intro A V₀ _ hV₀; exact ⟨[], by simp, by simpa [formReflectAtWord] using hV₀⟩
  | cons k v ih =>
    intro A V₀ hA hV₀
    obtain ⟨w₁, hw₁_ne, hw₁⟩ := hsingle A V₀ k hA hV₀
    obtain ⟨w₂, hw₂_ne, hw₂⟩ := ih (A.orderedMatrixMutation k) (formReflectAtWord g V₀ w₁)
      (skewSymm_orderedMatrixMutation hA k) hw₁
    refine ⟨w₁ ++ w₂, ?_, by rw [orderedMatrixAtWord_cons, formReflectAtWord_append]; exact hw₂⟩
    intro p hp; rcases List.mem_append.mp hp with h1 | h2
    · exact hw₁_ne p h1
    · exact hw₂_ne p h2

private lemma exists_mem_orderedMutationClass_of_reflect_two_one {V : Type*} [AddCommGroup V]
    [Module ℝ V] {g : V → V → ℝ} (hg : SymmBilinearForm g) {U : Fin 3 → V}
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hreal : IsUnitFormRealization g U B) :
    ∃ B' ∈ B.orderedMutationClass,
      IsUnitFormRealization g (Function.update U 2 (formReflect g (U 1) (U 2))) B' := by
  have ⟨hunit, habs01, habs12, habs20, _, _⟩ := hreal
  rcases eq_or_ne (B 1 2) 0 with h12z | h12_ne
  · have hg12z : g (U 1) (U 2) = 0 := by
      have := habs12; rw [h12z, abs_zero] at this
      have h0 : 2 * g (U 1) (U 2) = 0 := abs_eq_zero.mp this.symm; linarith
    have hrefl_id : formReflect g (U 1) (U 2) = U 2 := by
      rw [formReflect, hg.symm (U 2) (U 1), hg12z, mul_zero, zero_smul, sub_zero]
    exact ⟨B, B.self_mem_orderedMutationClass, by simpa [hrefl_id] using hreal⟩
  rcases eq_or_ne (B 0 1) 0 with h01z | h01_ne
  · have hg01z : g (U 0) (U 1) = 0 := by
      have := habs01; rw [h01z, abs_zero] at this
      have h0 : 2 * g (U 0) (U 1) = 0 := abs_eq_zero.mp this.symm; linarith
    let U' := Function.update U 2 (formReflect g (U 1) (U 2))
    have hU'0 : U' 0 = U 0 := by simp [U']
    have hU'1 : U' 1 = U 1 := by simp [U']
    have hU'2 : U' 2 = formReflect g (U 1) (U 2) := by simp [U']
    have hg22' : g (U' 2) (U' 2) = 1 := by
      rw [hU'2]; exact formReflect_unit hg (hunit 1) (hunit 2)
    have hg12' : g (U' 1) (U' 2) = -g (U 1) (U 2) := by
      rw [hU'1, hU'2]; exact formReflect_left hg (hunit 1)
    have hg20' : g (U' 2) (U' 0) = g (U 2) (U 0) := by
      rw [hU'2, hU'0, formReflect_other hg, hg.symm (U 1) (U 0), hg01z]; ring
    have hn_cyc : ¬ B.IsCyclicWeightedQuiver := by
      rw [isCyclicWeightedQuiver_fin_three_iff hB, h01z]; simp
    refine ⟨B, B.self_mem_orderedMutationClass, ?_⟩
    change IsUnitFormRealization g U' B
    refine ⟨fun i ↦ by fin_cases i <;> simp [hU'0, hU'1, hg22', hunit 0, hunit 1],
      by rw [hU'0, hU'1, habs01], by rw [hg12', mul_neg, abs_neg, habs12],
      by rw [hg20', habs20], fun hc ↦ absurd hc hn_cyc, fun _ ↦ ?_⟩
    rw [hU'0, hU'1, hg01z]; simp
  · have aux : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → IsUnitFormRealization g U A →
        0 < A 1 2 → A 0 1 ≠ 0 →
        ∃ B' ∈ A.orderedMutationClass,
          IsUnitFormRealization g (Function.update U 2 (formReflect g (U 1) (U 2))) B' := by
      intro A hA hAU hq h01A
      rcases lt_or_gt_of_ne h01A with hp_neg | hp_pos
      · have h10 : A 1 0 = -A 0 1 := congr_fun (congr_fun hA 0) 1
        have h21 : A 2 1 = -A 1 2 := congr_fun (congr_fun hA 1) 2
        have h02 : A 0 2 = -A 2 0 := congr_fun (congr_fun hA 2) 0
        rcases lt_or_ge 0 (A 2 0) with hr_pos | hr_nonpos
        · have hsink0 : A.IsWeightedSink 0 := by
            rw [isWeightedSink_iff]
            refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
            · fin_cases i
              · simp [diag_eq_zero_of_skewSymm hA 0]
              · simpa [h10] using hp_neg.le
              · exact hr_pos.le
            · fin_cases j
              · simp [diag_eq_zero_of_skewSymm hA 0]
              · exact hp_neg.le
              · simpa [h02] using hr_pos.le
          let A₁ := A.orderedMatrixMutation 0
          have hA₁_eq := orderedMatrixMutation_of_isWeightedSink hsink0
          have hA₁_skew : A₁ᵀ = -A₁ := skewSymm_orderedMatrixMutation hA 0
          have hacycA : A.IsAcyclicWeightedQuiver := by
            rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hA]
            rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith
          have hacycA₁ : A₁.IsAcyclicWeightedQuiver :=
            isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSink hacycA hsink0
          have hU_A₁ : IsUnitFormRealization g U A₁ :=
            ⟨hAU.1, by simp [A₁, hAU.2.1], by simp [A₁, hA₁_eq, hAU.2.2.1],
              by simp [A₁, hAU.2.2.2.1],
              fun hc ↦ absurd hc (not_isCyclicWeightedQuiver_iff.mpr hacycA₁),
              fun _ ↦ hAU.2.2.2.2.2 hacycA⟩
          have hp₁ : 0 < A₁ 0 1 := by simp [A₁]; linarith
          have hq₁ : 0 < A₁ 1 2 := by simp [A₁, hA₁_eq, hq]
          refine ⟨A₁.orderedMatrixMutation 1,
            orderedMatrixMutation_mem_orderedMutationClass_of_mem
              (A.orderedMatrixMutation_mem_orderedMutationClass 0) 1,
            isUnitFormRealization_reflect_two_one hg hA₁_skew hU_A₁ hp₁ hq₁⟩
        · have hsink2 : A.IsWeightedSink 2 := by
            rw [isWeightedSink_iff]
            refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
            · fin_cases i
              · dsimp; linarith [h02]
              · exact hq.le
              · simp [diag_eq_zero_of_skewSymm hA 2]
            · fin_cases j
              · exact hr_nonpos
              · simpa [h21] using hq.le
              · simp [diag_eq_zero_of_skewSymm hA 2]
          let A₁ := A.orderedMatrixMutation 2
          have hA₁_eq := orderedMatrixMutation_of_isWeightedSink hsink2
          have hA₁_skew : A₁ᵀ = -A₁ := skewSymm_orderedMatrixMutation hA 2
          have hacycA : A.IsAcyclicWeightedQuiver := by
            rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hA]
            rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩) <;> linarith
          have hacycA₁ : A₁.IsAcyclicWeightedQuiver :=
            isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSink hacycA hsink2
          have hU_negA₁ : IsUnitFormRealization g U (-A₁) :=
            ⟨hAU.1, by simp [A₁, hA₁_eq, hAU.2.1], by simp [A₁, hAU.2.2.1],
              by simp [A₁, hAU.2.2.2.1],
              fun hc ↦ absurd ((isCyclicWeightedQuiver_neg_iff hA₁_skew).mp hc)
                (not_isCyclicWeightedQuiver_iff.mpr hacycA₁),
              fun _ ↦ hAU.2.2.2.2.2 hacycA⟩
          have hp₁ : 0 < (-A₁) 0 1 := by simp [A₁, hA₁_eq]; linarith
          have hq₁ : 0 < (-A₁) 1 2 := by simp [A₁, hq]
          have hstep := isUnitFormRealization_reflect_two_one hg
            (by rw [transpose_neg, hA₁_skew]) hU_negA₁ hp₁ hq₁
          rw [orderedMatrixMutation_neg,
            isUnitFormRealization_neg (skewSymm_orderedMatrixMutation hA₁_skew 1)] at hstep
          exact ⟨A₁.orderedMatrixMutation 1,
            orderedMatrixMutation_mem_orderedMutationClass_of_mem
              (A.orderedMatrixMutation_mem_orderedMutationClass 2) 1, hstep⟩
      · exact ⟨A.orderedMatrixMutation 1, A.orderedMatrixMutation_mem_orderedMutationClass 1,
          isUnitFormRealization_reflect_two_one hg hA hAU hp_pos hq⟩
    rcases lt_or_gt_of_ne h12_ne with h12_neg | h12_pos
    · obtain ⟨B', hB'mem, hB'real⟩ := aux (-B) (by rw [transpose_neg, hB])
        ((isUnitFormRealization_neg hB).mpr hreal) (by simp [h12_neg]) (by simp [h01_ne])
      have hB'_skew := skewSymm_of_mem_orderedMutationClass (by rw [transpose_neg, hB]) hB'mem
      exact ⟨-B', mem_orderedMutationClass_neg_iff.mp hB'mem,
        (isUnitFormRealization_neg hB'_skew).mpr hB'real⟩
    · exact aux B hB hreal h12_pos h01_ne

private lemma exists_mem_orderedMutationClass_of_formReflectAtWord {V : Type*} [AddCommGroup V]
    [Module ℝ V] {g : V → V → ℝ} (hg : SymmBilinearForm g) {U : Fin 3 → V}
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hreal : IsUnitFormRealization g U B)
    (w : List (Fin 3 × Fin 3)) (hw : ∀ p ∈ w, p.1 ≠ p.2) :
    ∃ B' ∈ B.orderedMutationClass, IsUnitFormRealization g (formReflectAtWord g U w) B' := by
  have hsingle : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (V₀ : Fin 3 → V) (i j : Fin 3),
      i ≠ j → Aᵀ = -A → IsUnitFormRealization g V₀ A →
        ∃ A' ∈ A.orderedMutationClass,
          IsUnitFormRealization g (Function.update V₀ i (formReflect g (V₀ j) (V₀ i))) A' := by
    intro A V₀ i j hij hA hV₀
    have pull (σ : Fin 3 ≃ Fin 3) (hσ2 : σ 2 = i) (hσ1 : σ 1 = j) :
        ∃ A' ∈ A.orderedMutationClass,
          IsUnitFormRealization g (Function.update V₀ i (formReflect g (V₀ j) (V₀ i))) A' := by
      have hAσ : (A.submatrix σ σ)ᵀ = -A.submatrix σ σ := by rw [transpose_submatrix, hA]; rfl
      have hVσ : IsUnitFormRealization g (V₀ ∘ σ) (A.submatrix σ σ) :=
        (isUnitFormRealization_submatrix_equiv hg σ hA).mpr hV₀
      obtain ⟨C', hC'mem, hC'real⟩ :=
        exists_mem_orderedMutationClass_of_reflect_two_one hg hAσ hVσ
      have hupd : Function.update (V₀ ∘ σ) 2 (formReflect g (V₀ (σ 1)) (V₀ (σ 2))) =
          Function.update V₀ i (formReflect g (V₀ j) (V₀ i)) ∘ σ := by
        ext m; by_cases hm : m = 2
        · subst hm; simp [hσ2, hσ1]
        · have hne : σ m ≠ i := hσ2 ▸ σ.injective.ne hm
          simp [hm, hne]
      have hC'_skew : C'ᵀ = -C' := skewSymm_of_mem_orderedMutationClass hAσ hC'mem
      have hC'_back : (C'.submatrix σ.symm σ.symm).submatrix σ σ = C' := by simp
      rw [Function.comp_apply, Function.comp_apply, hupd, ← hC'_back,
        isUnitFormRealization_submatrix_equiv hg σ
          (by rw [transpose_submatrix, hC'_skew]; rfl)] at hC'real
      exact ⟨C'.submatrix σ.symm σ.symm,
        (mem_orderedMutationClass_submatrix_equiv_iff σ).mp hC'mem, hC'real⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact pull perm210 rfl rfl
    · exact pull perm120 rfl rfl
    · exact pull perm201 rfl rfl
    · exact absurd rfl hij
    · exact pull perm021 rfl rfl
    · exact pull perm102 rfl rfl
    · exact pull (Equiv.refl _) rfl rfl
    · exact absurd rfl hij
  induction w generalizing U B with
  | nil => exact ⟨B, B.self_mem_orderedMutationClass, hreal⟩
  | cons p w ih =>
    rcases p with ⟨i, j⟩
    obtain ⟨B₁, hB₁_mem, hB₁_real⟩ :=
      hsingle B U i j (hw (i, j) List.mem_cons_self) hB hreal
    obtain ⟨B', hB'_mem, hB'_real⟩ := ih (skewSymm_of_mem_orderedMutationClass hB hB₁_mem) hB₁_real
      (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    rw [orderedMutationClass_eq_of_mem hB₁_mem] at hB'_mem
    exact ⟨B', hB'_mem, hB'_real⟩

/-- Every distinct-pair iterated Lorentz reflection word from a Lorentz realization `U` of `B`
realizes a quiver `B' ∈ B.orderedMutationClass`. -/
theorem exists_mem_orderedMutationClass_of_spacelikeReflectAtWord {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Fin 3 → ℝ × E} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hreal : IsLorentzQuiverRealization U B)
    (w : List (Fin 3 × Fin 3)) (hw : ∀ p ∈ w, p.1 ≠ p.2) :
    ∃ B' ∈ B.orderedMutationClass, IsLorentzQuiverRealization (spacelikeReflectAtWord U w) B' :=
  exists_mem_orderedMutationClass_of_formReflectAtWord symmBilinearForm_lorentz hB hreal w hw

/-- Iterated reflections along distinct index pairs preserve linear independence. -/
theorem linearIndependent_formReflectAtWord {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ) {U : Fin 3 → V} (hli : LinearIndependent ℝ U)
    (w : List (Fin 3 × Fin 3)) (hw : ∀ p ∈ w, p.1 ≠ p.2) :
    LinearIndependent ℝ (formReflectAtWord g U w) := by
  induction w generalizing U with
  | nil => exact hli
  | cons p w ih =>
    rcases p with ⟨i, j⟩
    have hij : i ≠ j := hw (i, j) List.mem_cons_self
    refine ih ?_ (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    let d : Fin 3 → ℝ := fun m ↦
      if m = j then c j - c i * (2 * g (U i) (U j)) else c m
    have hsum : ∑ m : Fin 3, c m • Function.update U i (formReflect g (U j) (U i)) m =
        ∑ m : Fin 3, d m • U m := by
      have hterm1 : ∀ m : Fin 3,
          c m • Function.update U i (formReflect g (U j) (U i)) m =
            c m • U m - (if m = i then (c i * (2 * g (U i) (U j))) • U j else 0) := fun m ↦ by
        by_cases hm : m = i
        · subst hm; simp only [Function.update_self, ↓reduceIte, formReflect]; module
        · simp [hm]
      have hterm2 : ∀ m : Fin 3,
          d m • U m = c m • U m - (if m = j then (c i * (2 * g (U i) (U j))) • U j else 0) :=
        fun m ↦ by
        by_cases hm : m = j
        · subst hm; simp only [d, ↓reduceIte]; module
        · simp [d, hm]
      simp only [hterm1, hterm2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [hsum] at hc
    have hd0 := hli d hc
    have hci0 : c i = 0 := by simpa [d, hij] using hd0 i
    intro m
    by_cases hm : m = j
    · subst hm; simpa [d, hci0] using hd0 m
    · simpa [d, hm] using hd0 m

private lemma transport_acyclic_realization {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : V → V → ℝ} (hg : SymmBilinearForm g) {B B₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hB₀_mem : B₀ ∈ B.orderedMutationClass) (σ : Fin 3 ≃ Fin 3) {p q r : ℝ}
    (hsub : B₀.submatrix σ σ = acyclicQuiverMatrix p q r) {V₀ : Fin 3 → V}
    (hV₀ : IsUnitFormRealization g V₀ (acyclicQuiverMatrix p q r)) :
    ∃ w₀ : List (Fin 3 × Fin 3), (∀ pair ∈ w₀, pair.1 ≠ pair.2) ∧
      IsUnitFormRealization g (formReflectAtWord g (V₀ ∘ σ.symm) w₀) B ∧
      ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
        (∀ pair ∈ w, pair.1 ≠ pair.2) ∧
        IsUnitFormRealization g
          (formReflectAtWord g (formReflectAtWord g (V₀ ∘ σ.symm) w₀) w) B' := by
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_of_mem_orderedMutationClass hB hB₀_mem
  have hB₀_real : IsUnitFormRealization g (V₀ ∘ σ.symm) B₀ := by
    have h1 := (isUnitFormRealization_submatrix_equiv hg σ.symm
      (skewSymm_acyclicQuiverMatrix p q r)).mpr hV₀
    have hback : (acyclicQuiverMatrix p q r).submatrix σ.symm σ.symm = B₀ := by
      rw [← hsub]; simp
    rwa [hback] at h1
  have hB_mem : B ∈ B₀.orderedMutationClass := by
    rw [orderedMutationClass_eq_of_mem hB₀_mem]; exact B.self_mem_orderedMutationClass
  obtain ⟨w₀, hw₀_ne, hw₀⟩ :=
    exists_formReflectAtWord_of_mem_orderedMutationClass hg hB₀_skew hB₀_real hB_mem
  exact ⟨w₀, hw₀_ne, hw₀, fun B' hB' ↦
    exists_formReflectAtWord_of_mem_orderedMutationClass hg hB hw₀ hB'⟩

/-- Transports an inner-product realization of `acyclicQuiverMatrix p q r` along `σ` and
`B₀ ∈ B.orderedMutationClass` to `B` and all `B' ∈ B.orderedMutationClass`. -/
theorem transport_inner_acyclic_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B B₀ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hB₀_mem : B₀ ∈ B.orderedMutationClass) (σ : Fin 3 ≃ Fin 3) {p q r : ℝ}
    (hsub : B₀.submatrix σ σ = acyclicQuiverMatrix p q r) {V₀ : Fin 3 → E}
    (hV₀ : IsInnerQuiverRealization V₀ (acyclicQuiverMatrix p q r)) :
    ∃ w₀ : List (Fin 3 × Fin 3), (∀ pair ∈ w₀, pair.1 ≠ pair.2) ∧
      IsInnerQuiverRealization (unitReflectAtWord (V₀ ∘ σ.symm) w₀) B ∧
      ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
        IsInnerQuiverRealization
          (unitReflectAtWord (unitReflectAtWord (V₀ ∘ σ.symm) w₀) w) B' := by
  obtain ⟨w₀, hw₀_ne, hw₀, horb⟩ :=
    transport_acyclic_realization symmBilinearForm_inner hB hB₀_mem σ hsub hV₀
  rw [formReflectAtWord_inner_eq] at hw₀
  refine ⟨w₀, hw₀_ne, hw₀, fun B' hB' ↦ ?_⟩
  obtain ⟨w, _, hw⟩ := horb B' hB'
  rw [formReflectAtWord_inner_eq, formReflectAtWord_inner_eq] at hw
  exact ⟨w, hw⟩

/-- Transports a Lorentz realization of `acyclicQuiverMatrix p q r` along `σ` and
`B₀ ∈ B.orderedMutationClass` to `B` and all `B' ∈ B.orderedMutationClass`. -/
theorem transport_lorentz_acyclic_realization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B B₀ : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B)
    (hB₀_mem : B₀ ∈ B.orderedMutationClass) (σ : Fin 3 ≃ Fin 3) {p q r : ℝ}
    (hsub : B₀.submatrix σ σ = acyclicQuiverMatrix p q r) {V₀ : Fin 3 → ℝ × E}
    (hV₀ : IsLorentzQuiverRealization V₀ (acyclicQuiverMatrix p q r)) :
    ∃ w₀ : List (Fin 3 × Fin 3), (∀ pair ∈ w₀, pair.1 ≠ pair.2) ∧
      IsLorentzQuiverRealization (spacelikeReflectAtWord (V₀ ∘ σ.symm) w₀) B ∧
      ∀ B' ∈ B.orderedMutationClass, ∃ w : List (Fin 3 × Fin 3),
        IsLorentzQuiverRealization
          (spacelikeReflectAtWord (spacelikeReflectAtWord (V₀ ∘ σ.symm) w₀) w) B' := by
  obtain ⟨w₀, hw₀_ne, hw₀, horb⟩ :=
    transport_acyclic_realization symmBilinearForm_lorentz hB hB₀_mem σ hsub hV₀
  refine ⟨w₀, hw₀_ne, hw₀, fun B' hB' ↦ ?_⟩
  obtain ⟨w, _, hw⟩ := horb B' hB'
  exact ⟨w, hw⟩

/-- Every skew-symmetric `3 × 3` real quiver with an inner-product unit-normal realization satisfies
`B.quiverNorm ≤ 2`. -/
theorem quiverNorm_le_two_of_isInnerQuiverRealization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Fin 3 → E} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Bᵀ = -B) (hU : ∀ i, ‖U i‖ = 1) (hreal : IsInnerQuiverRealization U B) :
    B.quiverNorm ≤ 2 := by
  rw [quiverNorm_le_iff (by norm_num)]
  have h01 : |B 0 1| ≤ 2 := by
    rw [hreal.2.1, ← unitNormalWeight_def]; exact unitNormalWeight_le_two (hU 0) (hU 1)
  have h12 : |B 1 2| ≤ 2 := by
    rw [hreal.2.2.1, ← unitNormalWeight_def]; exact unitNormalWeight_le_two (hU 1) (hU 2)
  have h20 : |B 2 0| ≤ 2 := by
    rw [hreal.2.2.2.1, ← unitNormalWeight_def]; exact unitNormalWeight_le_two (hU 2) (hU 0)
  have d0 := diag_eq_zero_of_skewSymm hB 0
  have d1 := diag_eq_zero_of_skewSymm hB 1
  have d2 := diag_eq_zero_of_skewSymm hB 2
  have s10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have s21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have s02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> simp [d0, d1, d2, s10, s21, s02, h01, h12, h20]

theorem isInnerQuiverRealization_acyclicQuiverMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ u₁ u₂ : E} {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hu0 : ⟪u₀, u₀⟫ = 1) (hu1 : ⟪u₁, u₁⟫ = 1) (hu2 : ⟪u₂, u₂⟫ = 1)
    (hi01 : 2 * ⟪u₀, u₁⟫ = -p) (hi12 : 2 * ⟪u₁, u₂⟫ = -q) (hi20 : 2 * ⟪u₂, u₀⟫ = -r) :
    IsInnerQuiverRealization ![u₀, u₁, u₂] (acyclicQuiverMatrix p q r) :=
  isUnitFormRealization_acyclicQuiverMatrix (g := fun x y ↦ ⟪x, y⟫) hp hq hr hu0 hu1 hu2 hi01
    hi12 hi20

theorem isLorentzQuiverRealization_acyclicQuiverMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u₀ u₁ u₂ : ℝ × E} {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hu0 : lorentzForm u₀ u₀ = 1) (hu1 : lorentzForm u₁ u₁ = 1)
    (hu2 : lorentzForm u₂ u₂ = 1) (hi01 : 2 * lorentzForm u₀ u₁ = -p)
    (hi12 : 2 * lorentzForm u₁ u₂ = -q) (hi20 : 2 * lorentzForm u₂ u₀ = -r) :
    IsLorentzQuiverRealization ![u₀, u₁, u₂] (acyclicQuiverMatrix p q r) :=
  isUnitFormRealization_acyclicQuiverMatrix (g := fun x y ↦ lorentzForm x y) hp hq hr hu0 hu1 hu2
    hi01 hi12 hi20

theorem IsInnerQuiverRealization.norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Fin 3 → E} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hreal : IsInnerQuiverRealization U B) (i : Fin 3) : ‖U i‖ = 1 := by
  nlinarith [norm_nonneg (U i), real_inner_self_eq_norm_sq (U i), hreal.1 i]

theorem IsLorentzQuiverRealization.isSpacelikeUnit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Fin 3 → ℝ × E} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hreal : IsLorentzQuiverRealization U B) (i : Fin 3) : IsSpacelikeUnit (U i) :=
  isSpacelikeUnit_iff.mpr (hreal.1 i)

theorem IsLorentzQuiverRealization.abs_apply_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Fin 3 → ℝ × E} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hreal : IsLorentzQuiverRealization U B) (hB : Bᵀ = -B) {a b : Fin 3} (hab : a ≠ b) :
    |B a b| = spacelikeNormalWeight (U a) (U b) := by
  have s10 : B 1 0 = -B 0 1 := congr_fun (congr_fun hB 0) 1
  have s21 : B 2 1 = -B 1 2 := congr_fun (congr_fun hB 1) 2
  have s02 : B 0 2 = -B 2 0 := congr_fun (congr_fun hB 2) 0
  have e01 : |B 0 1| = spacelikeNormalWeight (U 0) (U 1) := by
    rw [spacelikeNormalWeight_def, hreal.2.1]
  have e12 : |B 1 2| = spacelikeNormalWeight (U 1) (U 2) := by
    rw [spacelikeNormalWeight_def, hreal.2.2.1]
  have e20 : |B 2 0| = spacelikeNormalWeight (U 2) (U 0) := by
    rw [spacelikeNormalWeight_def, hreal.2.2.2.1]
  fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
    first | exact absurd rfl hab | (simp [s10, s21, s02, e01, e12, e20]; done) |
      (simp only [s10, s21, s02, abs_neg, e01, e12, e20]
       rw [spacelikeNormalWeight_def, spacelikeNormalWeight_def, lorentzForm_comm])

end Papers.arxiv_2505_16955
