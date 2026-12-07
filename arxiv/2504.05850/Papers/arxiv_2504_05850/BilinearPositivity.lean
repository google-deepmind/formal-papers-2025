module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.TensorContractions
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Real

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Symmetry and Positive Semidefiniteness of Spin-Partition Gram Matrices

Establishes symmetry and Hermitian/real Gram factorization for the spin-partition bilinear forms
$\langle \cdot, \cdot \rangle_0$, $\langle \cdot, \cdot \rangle_1$, and
$\langle \cdot, \cdot \rangle_2$.

## Main declarations

* `pairBilin0_symm`, `pairBilin1_symm`, `openStringPoly_symm`, `pairBilin2_symm`,
  `evalPairBilin2_symm`.
* `pairBilinForm0_isSymm`, `pairBilinForm1_isSymm`, `pairBilinForm2_isSymm`,
  `evalPairBilinForm2_isSymm`.
* `pairTensorMatrix2`, `evalPairBilinMatrix2Real`, `evalPairBilinForm2Real`.
* `evalPairBilinMatrix2_eq_conjTranspose_mul_self`, `evalPairBilinMatrix2_posSemidef`,
  `evalPairBilinMatrix2Real_posSemidef`, `evalPairBilinForm2Real_nonneg`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Sections 4--6
(`\label{bilin}`, lines 486--490, 614--618, 747--750).
-/

@[expose] public section

namespace Papers.arxiv_2504_05850

open scoped Matrix ComplexOrder

section Symmetry

variable {I : Type*}

private theorem toBilin'_isSymm_of_isSymm {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} (hM : M.IsSymm) : (Matrix.toBilin' M).IsSymm where
  eq x y := by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hM.eq]

/-- Symmetry of `pairBilinPoly0`. -/
theorem pairBilinPoly0_symm [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilinPoly0 π₁ π₂ = pairBilinPoly0 π₂ π₁ := by
  rw [pairBilinPoly0_def, pairBilinPoly0_def, loopCount_comm]

/-- Symmetry of `pairBilin0`. -/
theorem pairBilin0_symm [Fintype I] (π₁ π₂ : PairPartition0 I) :
    pairBilin0 π₁ π₂ = pairBilin0 π₂ π₁ := by
  rw [pairBilin0_def, pairBilin0_def, pairBilinPoly0_symm]

/-- Symmetry of `evalPairBilin0`. -/
theorem evalPairBilin0_symm [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition0 I) :
    evalPairBilin0 D π₁ π₂ = evalPairBilin0 D π₂ π₁ := by
  rw [evalPairBilin0_def, evalPairBilin0_def, loopCount_comm]

/-- Symmetry of `evalPairBilin0Real`. -/
theorem evalPairBilin0Real_symm [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition0 I) :
    evalPairBilin0Real D π₁ π₂ = evalPairBilin0Real D π₂ π₁ := by
  rw [evalPairBilin0Real_def, evalPairBilin0Real_def, loopCount_comm]

/-- `pairBilinMatrix0 I` is a symmetric matrix. -/
theorem pairBilinMatrix0_isSymm (I : Type*) [Fintype I] :
    (pairBilinMatrix0 I).IsSymm := by
  ext π₁ π₂
  exact pairBilin0_symm π₂ π₁

/-- `pairBilinForm0 I` is a symmetric bilinear form. -/
theorem pairBilinForm0_isSymm (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm0 I).IsSymm := by
  rw [pairBilinForm0_def]
  exact toBilin'_isSymm_of_isSymm (pairBilinMatrix0_isSymm I)

/-- Symmetry of `pairBilinPoly1`. -/
theorem pairBilinPoly1_symm [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilinPoly1 π₁ π₂ = pairBilinPoly1 π₂ π₁ := by
  rw [pairBilinPoly1_def, pairBilinPoly1_def, loopCount_comm]

/-- Symmetry of `pairBilin1`. -/
theorem pairBilin1_symm [Fintype I] (π₁ π₂ : PairPartition1 I) :
    pairBilin1 π₁ π₂ = pairBilin1 π₂ π₁ := by
  rw [pairBilin1_def, pairBilin1_def, pairBilinPoly1_symm]

/-- Symmetry of `evalPairBilin1`. -/
theorem evalPairBilin1_symm [Fintype I] (D : ℂ) (π₁ π₂ : PairPartition1 I) :
    evalPairBilin1 D π₁ π₂ = evalPairBilin1 D π₂ π₁ := by
  rw [evalPairBilin1_def, evalPairBilin1_def, loopCount_comm]

/-- Symmetry of `evalPairBilin1Real`. -/
theorem evalPairBilin1Real_symm [Fintype I] (D : ℝ) (π₁ π₂ : PairPartition1 I) :
    evalPairBilin1Real D π₁ π₂ = evalPairBilin1Real D π₂ π₁ := by
  rw [evalPairBilin1Real_def, evalPairBilin1Real_def, loopCount_comm]

/-- `pairBilinMatrix1 I` is a symmetric matrix. -/
theorem pairBilinMatrix1_isSymm (I : Type*) [Fintype I] :
    (pairBilinMatrix1 I).IsSymm := by
  ext π₁ π₂
  exact pairBilin1_symm π₂ π₁

/-- `pairBilinForm1 I` is a symmetric bilinear form. -/
theorem pairBilinForm1_isSymm (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm1 I).IsSymm := by
  rw [pairBilinForm1_def]
  exact toBilin'_isSymm_of_isSymm (pairBilinMatrix1_isSymm I)

private def endpointSwap (π₁ π₂ : PairPartition2 I) :
    ({x : I // π₁.pair x = x} ⊕ {y : I // π₂.pair y = y}) ≃
      ({y : I // π₂.pair y = y} ⊕ {x : I // π₁.pair x = x}) :=
  Equiv.sumComm _ _

private theorem openStringMatching_swap [Fintype I] (π₁ π₂ : PairPartition2 I)
    (v : {x : I // π₁.pair x = x} ⊕ {y : I // π₂.pair y = y}) :
    endpointSwap π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v) =
      (openStringMatching π₂.involutive π₁.involutive).val (endpointSwap π₁ π₂ v) := by
  classical
  have hmk : (Quotient.mk'' (endpointVal π₂.pair π₁.pair
      (endpointSwap π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v))) :
      MulAction.orbitRel.Quotient (pairClosure π₂.pair π₁.pair) I) =
      Quotient.mk'' (endpointVal π₂.pair π₁.pair (endpointSwap π₁ π₂ v)) := by
    have h1 := openStringMatching_same_orbit π₁.involutive π₂.involutive v
    have hval1 : endpointVal π₂.pair π₁.pair
        (endpointSwap π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v)) =
        endpointVal π₁.pair π₂.pair ((openStringMatching π₁.involutive π₂.involutive).val v) := by
      rcases (openStringMatching π₁.involutive π₂.involutive).val v with x | y <;> rfl
    have hval2 : endpointVal π₂.pair π₁.pair (endpointSwap π₁ π₂ v) =
        endpointVal π₁.pair π₂.pair v := by
      rcases v with x | y <;> rfl
    rw [hval1, hval2]
    obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact h1
    change g (endpointVal π₁.pair π₂.pair v) = _ at hgx
    rw [← hgx]
    refine Subgroup.closure_induction
      (p := fun k _ => ∀ z : I, (Quotient.mk'' (k z) :
        MulAction.orbitRel.Quotient (pairClosure π₂.pair π₁.pair) I) = Quotient.mk'' z)
      ?_ ?_ ?_ ?_ hg (endpointVal π₁.pair π₂.pair v)
    · rintro k (hk | hk) z
      · rw [hk]
        exact mk_mem_orbit_right π₂.pair π₁.pair z
      · rw [hk]
        exact mk_mem_orbit_left π₂.pair π₁.pair z
    · exact fun _ => rfl
    · intro g₁ g₂ _ _ ih₁ ih₂ z
      rw [Equiv.Perm.mul_apply, ih₁ (g₂ z), ih₂ z]
    · rintro g _ ih z
      have hback := ih (g⁻¹ z)
      simpa using hback.symm
  have hmem : endpointSwap π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val v) ∈
      @Finset.filter ({y : I // π₂.pair y = y} ⊕ {x : I // π₁.pair x = x})
        (fun u => (Quotient.mk'' (endpointVal π₂.pair π₁.pair u) :
          MulAction.orbitRel.Quotient (pairClosure π₂.pair π₁.pair) I) =
          Quotient.mk'' (endpointVal π₂.pair π₁.pair (endpointSwap π₁ π₂ v)))
        (by classical infer_instance) Finset.univ := by
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩
  rw [filter_endpointVal_eq_pair π₂.involutive π₁.involutive (endpointSwap π₁ π₂ v)] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with heq | heq
  · exact False.elim ((openStringMatching π₁.involutive π₂.involutive).apply_ne v
      ((endpointSwap π₁ π₂).injective heq))
  · exact heq

/-- Symmetry `openStringPoly π₁ π₂ = openStringPoly π₂ π₁`. -/
theorem openStringPoly_symm [Fintype I] (π₁ π₂ : PairPartition2 I) :
    openStringPoly π₁ π₂ = openStringPoly π₂ π₁ := by
  classical
  have hid1 : openStringPoly π₁ π₂ = RingHom.id (MvPolynomial (Fin 3) ℚ) (openStringPoly π₁ π₂) :=
    rfl
  have hid2 : openStringPoly π₂ π₁ = RingHom.id (MvPolynomial (Fin 3) ℚ) (openStringPoly π₂ π₁) :=
    rfl
  rw [hid1, hid2, map_openStringPoly, map_openStringPoly]
  let M₁ := openStringMatching π₁.involutive π₂.involutive
  let M₂ := openStringMatching π₂.involutive π₁.involutive
  let eQ : Quotient (Equiv.Perm.SameCycle.setoid M₁.val) ≃
      Quotient (Equiv.Perm.SameCycle.setoid M₂.val) :=
    Quotient.congr (endpointSwap π₁ π₂) fun v₁ v₂ => by
      change M₁.val.SameCycle v₁ v₂ ↔ M₂.val.SameCycle (endpointSwap π₁ π₂ v₁)
        (endpointSwap π₁ π₂ v₂)
      rw [involutive_sameCycle_iff M₁.val M₁.apply_apply,
        involutive_sameCycle_iff M₂.val M₂.apply_apply, ← openStringMatching_swap π₁ π₂ v₁]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (h | h)
        · exact Or.inl ((endpointSwap π₁ π₂).injective h)
        · exact Or.inr ((endpointSwap π₁ π₂).injective h)
  refine Finset.prod_bij (fun q _ => eQ q) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => eQ.injective h)
    (fun q _ => ⟨eQ.symm q, Finset.mem_univ _, eQ.apply_symm_apply q⟩)
    (fun q _ => ?_)
  induction q using Quotient.ind with | _ v
  have hslot : ∀ u : {x : I // π₁.pair x = x} ⊕ {y : I // π₂.pair y = y},
      endpointSlot π₂ π₁ (endpointSwap π₁ π₂ u) = endpointSlot π₁ π₂ u := by
    rintro (x | y) <;> rfl
  change openStringWeightPoly (endpointSlot π₁ π₂ v) (endpointSlot π₁ π₂ (M₁.val v)) =
    openStringWeightPoly (endpointSlot π₂ π₁ (endpointSwap π₁ π₂ v))
      (endpointSlot π₂ π₁ (M₂.val (endpointSwap π₁ π₂ v)))
  rw [← openStringMatching_swap π₁ π₂ v, hslot v, hslot (M₁.val v)]

/-- Symmetry of `pairBilinPoly2`. -/
theorem pairBilinPoly2_symm [Fintype I] (π₁ π₂ : PairPartition2 I) :
    pairBilinPoly2 π₁ π₂ = pairBilinPoly2 π₂ π₁ := by
  rw [pairBilinPoly2_def, pairBilinPoly2_def, loopCount_comm, openStringPoly_symm]

/-- Symmetry of `pairBilin2`. -/
theorem pairBilin2_symm [Fintype I] (π₁ π₂ : PairPartition2 I) :
    pairBilin2 π₁ π₂ = pairBilin2 π₂ π₁ := by
  rw [pairBilin2_def, pairBilin2_def, pairBilinPoly2_symm]

/-- Symmetry of `evalPairBilin2`. -/
theorem evalPairBilin2_symm [Fintype I] (D z : ℂ) (π₁ π₂ : PairPartition2 I) :
    evalPairBilin2 D z π₁ π₂ = evalPairBilin2 D z π₂ π₁ := by
  rw [evalPairBilin2_def, evalPairBilin2_def, pairBilinPoly2_symm]

/-- Symmetry of `evalPairBilin2Real`. -/
theorem evalPairBilin2Real_symm [Fintype I] (D z : ℝ) (π₁ π₂ : PairPartition2 I) :
    evalPairBilin2Real D z π₁ π₂ = evalPairBilin2Real D z π₂ π₁ := by
  rw [evalPairBilin2Real_def, evalPairBilin2Real_def, pairBilinPoly2_symm]

/-- `pairBilinMatrix2 I` is a symmetric matrix. -/
theorem pairBilinMatrix2_isSymm (I : Type*) [Fintype I] :
    (pairBilinMatrix2 I).IsSymm := by
  ext π₁ π₂
  exact pairBilin2_symm π₂ π₁

/-- `pairBilinForm2 I` is a symmetric bilinear form. -/
theorem pairBilinForm2_isSymm (I : Type*) [Fintype I] [DecidableEq I] :
    (pairBilinForm2 I).IsSymm := by
  rw [pairBilinForm2_def]
  exact toBilin'_isSymm_of_isSymm (pairBilinMatrix2_isSymm I)

/-- `evalPairBilinMatrix2 I D z` is a symmetric matrix. -/
theorem evalPairBilinMatrix2_isSymm (I : Type*) [Fintype I] (D z : ℂ) :
    (evalPairBilinMatrix2 I D z).IsSymm := by
  ext π₁ π₂
  exact evalPairBilin2_symm D z π₂ π₁

/-- `evalPairBilinForm2 I D z` is a symmetric bilinear form. -/
theorem evalPairBilinForm2_isSymm (I : Type*) [Fintype I] [DecidableEq I] (D z : ℂ) :
    (evalPairBilinForm2 I D z).IsSymm := by
  rw [evalPairBilinForm2_def]
  exact toBilin'_isSymm_of_isSymm (evalPairBilinMatrix2_isSymm I D z)

end Symmetry

section PositivityAndUpperHalfPlane

variable {I : Type*}

/-- Matrix of index-labeled pair tensors `A_{α, π} = pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π α`
for `2 ≤ D`. -/
noncomputable def pairTensorMatrix2 (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    Matrix (I → Fin D) (PairPartition2 I) ℂ :=
  fun α π => pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π α

/-- Matrix entries of `pairTensorMatrix2`. -/
@[simp]
theorem pairTensorMatrix2_apply (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) (α : I → Fin D) (π : PairPartition2 I) :
    pairTensorMatrix2 I hD z α π = pairTensor2 ℂ ![z1Vec D hD, z2Vec D hD z] π α := rfl

/-- Real-valued Gram matrix of `evalPairBilin2 (D : ℂ) z` on `PairPartition2 I`. -/
noncomputable def evalPairBilinMatrix2Real (I : Type*) [Fintype I] (D : ℕ) (z : ℂ) :
    Matrix (PairPartition2 I) (PairPartition2 I) ℝ :=
  (evalPairBilinMatrix2 I (D : ℂ) z).map Complex.re

/-- Matrix entries of `evalPairBilinMatrix2Real`. -/
@[simp]
theorem evalPairBilinMatrix2Real_apply (I : Type*) [Fintype I] (D : ℕ) (z : ℂ)
    (π₁ π₂ : PairPartition2 I) :
    evalPairBilinMatrix2Real I D z π₁ π₂ = (evalPairBilin2 (D : ℂ) z π₁ π₂).re := rfl

/-- Real bilinear form on `PairPartition2 I → ℝ` at `(D, z)`. -/
noncomputable def evalPairBilinForm2Real (I : Type*) [Fintype I] [DecidableEq I]
    (D : ℕ) (z : ℂ) :
    LinearMap.BilinForm ℝ (PairPartition2 I → ℝ) :=
  Matrix.toBilin' (evalPairBilinMatrix2Real I D z)

/-- Unfolding `evalPairBilinForm2Real`. -/
theorem evalPairBilinForm2Real_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) (z : ℂ) :
    evalPairBilinForm2Real I D z = Matrix.toBilin' (evalPairBilinMatrix2Real I D z) := rfl

/-- Every entry of `evalPairBilinMatrix2 I (D : ℂ) z` is invariant under complex conjugation
(hence purely real) for all `D : ℕ` and `z : ℂ`. -/
theorem star_evalPairBilin2 [Fintype I] (D : ℕ) (z : ℂ) (π₁ π₂ : PairPartition2 I) :
    starRingEnd ℂ (evalPairBilin2 (D : ℂ) z π₁ π₂) = evalPairBilin2 (D : ℂ) z π₁ π₂ := by
  have hweight : ∀ a b : Fin 2,
      starRingEnd ℂ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z]
        (openStringWeightPoly a b)) =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z]
        (openStringWeightPoly a b) := by
    intro a b
    fin_cases a <;> fin_cases b
    · simp
    · simp [openStringWeightPoly_zero_one, add_comm, map_ofNat]
    · simp [openStringWeightPoly_one_zero, add_comm, map_ofNat]
    · simp [openStringWeightPoly_one_one, mul_comm]
  rw [evalPairBilin2_def, pairBilinPoly2_def]
  change starRingEnd ℂ ((MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z])
    ((MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair * openStringPoly π₁ π₂)) =
    (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z])
    ((MvPolynomial.X 0) ^ loopCount π₁.pair π₂.pair * openStringPoly π₁ π₂)
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.eval₂Hom_X']
  simp only [Matrix.cons_val_zero, map_natCast]
  congr 1
  change starRingEnd ℂ (MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z]
    (openStringPoly π₁ π₂)) =
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![D, z, starRingEnd ℂ z] (openStringPoly π₁ π₂)
  rw [eval₂_openStringPoly, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  induction q using Quotient.ind with | _ v
  exact hweight _ _

/-- Complex coercion of `evalPairBilinMatrix2Real` recovers `evalPairBilinMatrix2`. -/
theorem ofReal_evalPairBilinMatrix2Real [Fintype I] (D : ℕ) (z : ℂ) (π₁ π₂ : PairPartition2 I) :
    (evalPairBilinMatrix2Real I D z π₁ π₂ : ℂ) = evalPairBilin2 (D : ℂ) z π₁ π₂ := by
  rw [evalPairBilinMatrix2Real_apply, ← Complex.conj_eq_iff_re]
  exact star_evalPairBilin2 D z π₁ π₂

/-- `evalPairBilinMatrix2Real I D z` is a symmetric real matrix. -/
theorem evalPairBilinMatrix2Real_isSymm (I : Type*) [Fintype I] (D : ℕ) (z : ℂ) :
    (evalPairBilinMatrix2Real I D z).IsSymm := by
  ext π₁ π₂
  simp [evalPairBilin2_symm D z π₂ π₁]

/-- `evalPairBilinForm2Real I D z` is a symmetric real bilinear form. -/
theorem evalPairBilinForm2Real_isSymm (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) (z : ℂ) :
    (evalPairBilinForm2Real I D z).IsSymm := by
  rw [evalPairBilinForm2Real_def]
  exact toBilin'_isSymm_of_isSymm (evalPairBilinMatrix2Real_isSymm I D z)

/-- Gram factorization `evalPairBilinMatrix2 I (D : ℂ) z = (pairTensorMatrix2 I hD z)ᴴ *
pairTensorMatrix2 I hD z` for `2 ≤ D`. -/
theorem evalPairBilinMatrix2_eq_conjTranspose_mul_self (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    evalPairBilinMatrix2 I (D : ℂ) z =
      (pairTensorMatrix2 I hD z)ᴴ * pairTensorMatrix2 I hD z := by
  ext π₁ π₂
  rw [evalPairBilinMatrix2_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, pairTensorMatrix2_apply, Complex.star_def]
  exact (sum_pairTensor2_canonical_mul_eq hD z π₁ π₂).symm

/-- `evalPairBilinMatrix2 I (D : ℂ) z` is Hermitian positive semidefinite for all `2 ≤ D` and
`z : ℂ`. -/
theorem evalPairBilinMatrix2_posSemidef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    (evalPairBilinMatrix2 I (D : ℂ) z).PosSemidef := by
  classical
  rw [evalPairBilinMatrix2_eq_conjTranspose_mul_self I hD z]
  exact Matrix.posSemidef_conjTranspose_mul_self (pairTensorMatrix2 I hD z)

/-- `evalPairBilinMatrix2Real I D z` is real positive semidefinite for all `2 ≤ D` and `z : ℂ`. -/
theorem evalPairBilinMatrix2Real_posSemidef (I : Type*) [Fintype I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) :
    (evalPairBilinMatrix2Real I D z).PosSemidef := by
  have hC := evalPairBilinMatrix2_posSemidef I hD z
  have hH : (evalPairBilinMatrix2Real I D z).IsHermitian := by
    ext i j
    simp [evalPairBilin2_symm (D : ℂ) z j i]
  refine ⟨hH, fun x => ?_⟩
  have hxC := hC.2 (x.mapRange Complex.ofReal Complex.ofReal_zero)
  have hsum : ((x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun i xi =>
      (x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun j xj =>
        star xi * evalPairBilinMatrix2 I (D : ℂ) z i j * xj) =
      ((x.sum fun i xi => x.sum fun j xj =>
        star xi * evalPairBilinMatrix2Real I D z i j * xj : ℝ) : ℂ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [Complex.ofReal_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.sum, Finsupp.sum_mapRange_index (by simp), Finsupp.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ofReal_evalPairBilinMatrix2Real, -evalPairBilinMatrix2Real_apply]
  rw [hsum, Complex.zero_le_real] at hxC
  exact hxC

/-- For `2 ≤ D` and any `z : ℂ`, `evalPairBilinForm2Real I D z x x ≥ 0` for all
`x : PairPartition2 I → ℝ`. -/
theorem evalPairBilinForm2Real_nonneg (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 ≤ D) (z : ℂ) (x : PairPartition2 I → ℝ) :
    0 ≤ evalPairBilinForm2Real I D z x x := by
  rw [evalPairBilinForm2Real_def, Matrix.toBilin'_apply']
  exact (evalPairBilinMatrix2Real_posSemidef I hD z).dotProduct_mulVec_nonneg x


end PositivityAndUpperHalfPlane

end Papers.arxiv_2504_05850
