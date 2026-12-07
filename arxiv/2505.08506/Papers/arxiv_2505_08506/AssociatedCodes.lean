module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, Trygve Johnsen, "On the
   hull-variation problem of equivalent vector rank metric codes", arXiv:2505.08506 (v2),
   https://arxiv.org/abs/2505.08506v2, DOI: https://doi.org/10.3934/amc.2026005. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08506.Basic
public import Mathlib.RingTheory.Trace.Basic

/-!
# Associated Matrix Codes, Associated Extended Block Codes, and Duality Transfer

This module formalizes Section 2.2 and Section 2.4 of Duy Ho and Trygve Johnsen,
*On the hull-variation problem of equivalent vector rank-metric codes* (`arXiv:2505.08506v2`):

1. **Coordinate matrix representation**: the `F`-linear isomorphism
   `vecToMatrix b : (Fin n → L) ≃ₗ[F] Matrix (Fin n) (Fin m) F` (`M_{\mathcal{G}}`) expanding
   coordinates in an `F`-basis `b` of `L`, preserving rank weight (`rank_vecToMatrix`) and rank
   distance (`matrixRankDist_vecToMatrix`).
2. **Associated matrix and extended block codes**: `assocMatrixCode b C` (`\mathcal{C}_b(C)`) and
   `assocExtendedBlockCode b C = extendedBlockCode (assocMatrixCode b C)`
   (`\rho(\mathcal{C}_b(C))`), with dimension scaling `\dim_F \mathcal{C}_b(C) = m \cdot \dim_L C`.
3. **Dual and self-dual bases and duality/hull transfer**: `AreTraceDualBases b b'` and
   `IsSelfDualBasis b` linked to `Module.Basis.traceDual`, Ravagnani's duality transfer
   (`assocMatrixCode_euclideanDual_of_dualBases`), and the Liu–Liu self-dual
   basis hull transfer (`assocMatrixCode_euclideanHull_of_isSelfDualBasis`)
   together with its extended block code counterpart.

## Main declarations

* `vecToMatrix`, `rank_vecToMatrix`, `matrixRankDist_vecToMatrix`: coordinate matrix isomorphism
  and rank-distance isometry.
* `assocMatrixCode`, `assocExtendedBlockCode`, `finrank_assocMatrixCode`,
  `finrank_assocExtendedBlockCode`: associated matrix and extended block codes.
* `AreTraceDualBases`, `IsSelfDualBasis`, `areTraceDualBases_iff_eq_traceDual`,
  `isSelfDualBasis_iff_traceDual_eq`: trace-dual and self-dual bases.
* `assocMatrixCode_traceDual_euclideanDual`, `assocMatrixCode_euclideanDual_of_dualBases`:
  Ravagnani's duality transfer.
* `assocMatrixCode_euclideanHull_of_isSelfDualBasis`,
  `matrixHullDim_assocMatrixCode_of_isSelfDualBasis`,
  `assocExtendedBlockCode_euclideanHull_of_isSelfDualBasis`,
  `hullDim_assocExtendedBlockCode_of_isSelfDualBasis`:
  Liu–Liu hull transfer.

## Source correspondence

* `Hull201025__3_.tex`:
  * Section 2.2 (lines 232–255): `vecToMatrix`, `assocMatrixCode`, `assocExtendedBlockCode`,
    `AreTraceDualBases`, `IsSelfDualBasis`.
  * Lemma 2.1 (`\label{ravagnani}`, lines 245–250): `assocMatrixCode_euclideanDual_of_dualBases`,
    `assocMatrixCode_traceDual_euclideanDual`.
  * Lemma 2.5 (`\label{hulltransfer}`, lines 354–357):
    `assocMatrixCode_euclideanHull_of_isSelfDualBasis`,
    `assocMatrixCode_euclideanHull_of_selfDual`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2505_08506

section AssociatedMatrixCodes

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {n m : ℕ}

/-- The `F`-linear isomorphism `M_{\mathcal{G}} : (\mathrm{Fin}\,n \to L) \simeqₗ[F]
\mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,m)\,F` expanding each coordinate of `\alpha`
in the `F`-basis `b` of `L`. -/
def vecToMatrix (b : Module.Basis (Fin m) F L) :
    (Fin n → L) ≃ₗ[F] Matrix (Fin n) (Fin m) F where
  toFun α := Matrix.of fun i j ↦ b.repr (α i) j
  invFun M i := ∑ j : Fin m, M i j • b j
  left_inv α := by
    ext i
    exact b.sum_repr (α i)
  right_inv M := by
    ext i j
    simp [Matrix.of_apply, map_sum, map_smul, Finsupp.single_apply]
  map_add' α β := by
    ext i j
    simp
  map_smul' c α := by
    ext i j
    simp

@[simp, grind =]
theorem vecToMatrix_apply (b : Module.Basis (Fin m) F L) (α : Fin n → L) (i : Fin n) (j : Fin m) :
    vecToMatrix b α i j = b.repr (α i) j := by
  rfl

@[simp, grind =]
theorem vecToMatrix_symm_apply (b : Module.Basis (Fin m) F L)
    (M : Matrix (Fin n) (Fin m) F) (i : Fin n) :
    (vecToMatrix b).symm M i = ∑ j : Fin m, M i j • b j := by
  rfl

/-- Coordinate reconstruction formula `\alpha_i = \sum_j M_{\mathcal{G}}(\alpha)_{ij} \gamma_j`. -/
theorem sum_vecToMatrix_smul (b : Module.Basis (Fin m) F L) (α : Fin n → L) (i : Fin n) :
    ∑ j : Fin m, vecToMatrix b α i j • b j = α i :=
  b.sum_repr (α i)

/-- The matrix rank of `M_{\mathcal{G}}(\alpha)` equals the vector rank weight of `\alpha`. -/
theorem rank_vecToMatrix (b : Module.Basis (Fin m) F L) (α : Fin n → L) :
    (vecToMatrix b α).rank = vectorRankWeight F α := by
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows, vectorRankWeight_def]
  have hmap : (Submodule.span F (Set.range α)).map b.equivFun.toLinearMap =
      Submodule.span F (Set.range (vecToMatrix b α).row) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, funext fun j ↦ rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨α i, ⟨i, rfl⟩, funext fun j ↦ rfl⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq b.equivFun _

/-- `vecToMatrix b` is an isometry from `(Fin n → L, vectorRankDist F)` to
`(Matrix (Fin n) (Fin m) F, matrixRankDist)`. -/
theorem matrixRankDist_vecToMatrix (b : Module.Basis (Fin m) F L) (α β : Fin n → L) :
    matrixRankDist (vecToMatrix b α) (vecToMatrix b β) = vectorRankDist F α β := by
  rw [matrixRankDist_def, ← map_sub, rank_vecToMatrix, vectorRankDist_def]

/-- The matrix code `\mathcal{C}_{\mathcal{G}}(C) \le \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,
(\mathrm{Fin}\,m)\,F` associated with an `L`-linear vector rank-metric code `C` with respect to
the `F`-basis `b` of `L`. -/
def assocMatrixCode (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    Submodule F (Matrix (Fin n) (Fin m) F) :=
  (C.restrictScalars F).map (vecToMatrix b).toLinearMap

/-- Definitional unfolding of `assocMatrixCode`. -/
theorem assocMatrixCode_def (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b C = (C.restrictScalars F).map (vecToMatrix b).toLinearMap := by
  rfl

@[simp, grind =]
theorem mem_assocMatrixCode {b : Module.Basis (Fin m) F L} {C : TauCeti.LinearCode L (Fin n)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ assocMatrixCode b C ↔ (vecToMatrix b).symm M ∈ C := by
  rw [assocMatrixCode, Submodule.mem_map_equiv]
  rfl

/-- `assocMatrixCode b` commutes with binary intersections of `L`-linear codes. -/
theorem assocMatrixCode_inf (b : Module.Basis (Fin m) F L)
    (C₁ C₂ : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b (C₁ ⊓ C₂) = assocMatrixCode b C₁ ⊓ assocMatrixCode b C₂ := by
  ext M
  simp [Submodule.mem_inf]

/-- Dimension relation `\dim_F \mathcal{C}_{\mathcal{G}}(C) = m \cdot \dim_L C`. -/
theorem finrank_assocMatrixCode
    (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    Module.finrank F (assocMatrixCode b C) = m * Module.finrank L C := by
  have h1 : Module.finrank F (assocMatrixCode b C) = Module.finrank F (C.restrictScalars F) :=
    LinearEquiv.finrank_map_eq (vecToMatrix b) (C.restrictScalars F)
  have hsub : Module.finrank F (C.restrictScalars F) = Module.finrank F C := rfl
  have h2 : Module.finrank F L = m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [h1, hsub, ← Module.finrank_mul_finrank F L C, h2]

/-- The extended block code
`\rho(\mathcal{C}_{\mathcal{G}}(C)) \le (\mathrm{Fin}\,(n \cdot m) \to F)` associated with a vector
rank-metric code `C` with respect to the `F`-basis `b` of `L`. -/
def assocExtendedBlockCode (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    TauCeti.LinearCode F (Fin (n * m)) :=
  extendedBlockCode (assocMatrixCode b C)

/-- Definitional unfolding of `assocExtendedBlockCode`. -/
theorem assocExtendedBlockCode_def (b : Module.Basis (Fin m) F L)
    (C : TauCeti.LinearCode L (Fin n)) :
    assocExtendedBlockCode b C = extendedBlockCode (assocMatrixCode b C) := by
  rfl

/-- Dimension relation `\dim_F \rho(\mathcal{C}_{\mathcal{G}}(C)) = m \cdot \dim_L C`. -/
theorem finrank_assocExtendedBlockCode
    (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    Module.finrank F (assocExtendedBlockCode b C) = m * Module.finrank L C := by
  rw [assocExtendedBlockCode_def, finrank_extendedBlockCode, finrank_assocMatrixCode]

/-- Two `F`-bases `b, b'` of `L` are trace-dual when `\mathrm{Tr}_{L/F}(b_i b'_j) = \delta_{ij}`. -/
def AreTraceDualBases (b b' : Module.Basis (Fin m) F L) : Prop :=
  ∀ i j : Fin m, Algebra.trace F L (b i * b' j) = if i = j then 1 else 0

/-- Definitional unfolding of `AreTraceDualBases`. -/
@[simp, grind =]
theorem areTraceDualBases_iff {b b' : Module.Basis (Fin m) F L} :
    AreTraceDualBases b b' ↔
      ∀ i j : Fin m, Algebra.trace F L (b i * b' j) = if i = j then 1 else 0 := by
  rfl

/-- An `F`-basis `b` of `L` is self-dual when it is trace-dual with itself. -/
def IsSelfDualBasis (b : Module.Basis (Fin m) F L) : Prop :=
  AreTraceDualBases b b

/-- Definitional unfolding of `IsSelfDualBasis`. -/
@[simp, grind =]
theorem isSelfDualBasis_iff {b : Module.Basis (Fin m) F L} :
    IsSelfDualBasis b ↔ AreTraceDualBases b b := by
  rfl

/-- Over a finite separable extension `L / F`, `b` and `b.traceDual` are trace-dual bases. -/
theorem areTraceDualBases_traceDual [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (b : Module.Basis (Fin m) F L) :
    AreTraceDualBases b b.traceDual := by
  intro i j
  exact Module.Basis.trace_mul_traceDual b i j

/-- Over a finite separable extension `L / F`, `AreTraceDualBases b b'` holds if and only if
`b' = b.traceDual`. -/
theorem areTraceDualBases_iff_eq_traceDual [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {b b' : Module.Basis (Fin m) F L} :
    AreTraceDualBases b b' ↔ b' = b.traceDual := by
  constructor
  · intro hb
    ext j
    have h := (Module.Basis.traceDual_eq_iff (b := b) (v := fun i ↦ b' i)).mpr ?_
    · exact (congrFun h j).symm
    · intro i k
      rw [Algebra.traceForm_apply, mul_comm, hb k i]
  · rintro rfl
    exact areTraceDualBases_traceDual b

/-- Over a finite separable extension `L / F`, `IsSelfDualBasis b` holds if and only if
`b.traceDual = b`. -/
theorem isSelfDualBasis_iff_traceDual_eq [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {b : Module.Basis (Fin m) F L} :
    IsSelfDualBasis b ↔ b.traceDual = b := by
  rw [isSelfDualBasis_iff, areTraceDualBases_iff_eq_traceDual, eq_comm]

/-- Trace-inner-product identity linking the Euclidean dot product on `L^n` with the matrix trace
inner product on dual bases `b` and `b'`. -/
theorem trace_dotProduct_eq_trace_mul_of_dualBases {b b' : Module.Basis (Fin m) F L}
    (hb : AreTraceDualBases b b') (α β : Fin n → L) :
    Algebra.trace F L (α ⬝ᵥ β) =
      matrixTraceInner (vecToMatrix b α) (vecToMatrix b' β) := by
  set A := vecToMatrix b α
  set B := vecToMatrix b' β
  rw [dotProduct, map_sum, matrixTraceInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    Algebra.trace F L (α i * β i)
      = Algebra.trace F L ((∑ j : Fin m, A i j • b j) *
          (∑ l : Fin m, B i l • b' l)) := by
          rw [sum_vecToMatrix_smul, sum_vecToMatrix_smul]
    _ = ∑ j : Fin m, ∑ l : Fin m,
          A i j * B i l * Algebra.trace F L (b j * b' l) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
    _ = ∑ j : Fin m, A i j * B i j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hb j]

/-- Trace-inner-product identity linking the Euclidean dot product on `L^n` with the matrix trace
inner product on `b` and `b.traceDual`. -/
theorem trace_dotProduct_eq_trace_mul [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (b : Module.Basis (Fin m) F L) (α β : Fin n → L) :
    Algebra.trace F L (α ⬝ᵥ β) =
      matrixTraceInner (vecToMatrix b α) (vecToMatrix b.traceDual β) :=
  trace_dotProduct_eq_trace_mul_of_dualBases (areTraceDualBases_traceDual b) α β

/-- **Ravagnani's duality transfer**: if `b` and `b'` are dual bases of
`L / F`, then `\mathcal{C}_{b'}(C^\perp) = \mathcal{C}_b(C)^\perp`. -/
theorem assocMatrixCode_euclideanDual_of_dualBases
    {b b' : Module.Basis (Fin m) F L} (hb : AreTraceDualBases b b')
    (C : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b' C.euclideanDual = matrixDual (assocMatrixCode b C) := by
  have : FiniteDimensional F L := Module.Finite.of_basis b
  have hle : assocMatrixCode b' C.euclideanDual ≤ matrixDual (assocMatrixCode b C) := by
    rintro _ ⟨β, hβ, rfl⟩
    rw [mem_matrixDual]
    rintro _ ⟨α, hα, rfl⟩
    simp only [LinearEquiv.coe_coe]
    rw [← trace_dotProduct_eq_trace_mul_of_dualBases hb α β,
      Submodule.mem_euclideanDual.mp hβ α hα, map_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdimC := Submodule.finrank_add_finrank_euclideanDual C
  rw [Fintype.card_fin] at hdimC
  have hmul : m * (Module.finrank L C + Module.finrank L C.euclideanDual) = n * m := by
    rw [hdimC, Nat.mul_comm]
  rw [mul_add] at hmul
  have hdimD := finrank_add_finrank_matrixDual (assocMatrixCode b C)
  rw [finrank_assocMatrixCode b C] at hdimD
  rw [finrank_assocMatrixCode b' C.euclideanDual]
  omega

/-- **Duality transfer on trace-dual basis**:
`\mathcal{C}_{b^{\#}}(C^\perp) = \mathcal{C}_b(C)^\perp`. -/
theorem assocMatrixCode_traceDual_euclideanDual
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (b : Module.Basis (Fin m) F L) (C : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b.traceDual C.euclideanDual = matrixDual (assocMatrixCode b C) :=
  assocMatrixCode_euclideanDual_of_dualBases (areTraceDualBases_traceDual b) C

/-- **Liu–Liu hull transfer**: for a self-dual basis `b` of `L / F`,
`\mathcal{C}_b(C \cap C^\perp) = \mathcal{C}_b(C) \cap \mathcal{C}_b(C)^\perp`. -/
theorem assocMatrixCode_euclideanHull_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b C.euclideanHull = matrixHull (assocMatrixCode b C) := by
  have hdual : assocMatrixCode b C.euclideanDual = matrixDual (assocMatrixCode b C) :=
    assocMatrixCode_euclideanDual_of_dualBases hb C
  rw [Submodule.euclideanHull_def, matrixHull_def, ← hdual, assocMatrixCode_inf]

/-- **Liu–Liu hull transfer (`\label{hulltransfer}`, `traceDual` form)**: when `b.traceDual = b`,
`\mathcal{C}_b(C \cap C^\perp) = \mathcal{C}_b(C) \cap \mathcal{C}_b(C)^\perp`. -/
theorem assocMatrixCode_euclideanHull_of_selfDual
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {b : Module.Basis (Fin m) F L} (hb : b.traceDual = b)
    (C : TauCeti.LinearCode L (Fin n)) :
    assocMatrixCode b C.euclideanHull = matrixHull (assocMatrixCode b C) :=
  assocMatrixCode_euclideanHull_of_isSelfDualBasis (isSelfDualBasis_iff_traceDual_eq.mpr hb) C

/-- For a self-dual basis `b` of `L / F`, the matrix hull dimension of `\mathcal{C}_b(C)` equals
`m \cdot \dim_L H(C)`. -/
theorem matrixHullDim_assocMatrixCode_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    matrixHullDim (assocMatrixCode b C) = m * C.hullDim := by
  rw [matrixHullDim_def, ← assocMatrixCode_euclideanHull_of_isSelfDualBasis hb C,
    finrank_assocMatrixCode, Submodule.hullDim_def]

/-- For a self-dual basis `b` of `L / F`, `\mathcal{C}_b(C)` is matrix-LCD if and only if `C` is
LCD. -/
theorem isMatrixLCD_assocMatrixCode_iff_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    IsMatrixLCD (assocMatrixCode b C) ↔ C.IsLCD := by
  have : FiniteDimensional F L := Module.Finite.of_basis b
  have hm : 0 < m := by
    have hpos : 0 < Module.finrank F L := Module.finrank_pos
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at hpos
  rw [isMatrixLCD_iff_matrixHullDim_eq_zero, matrixHullDim_assocMatrixCode_of_isSelfDualBasis hb C,
    Submodule.isLCD_iff_hullDim_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hm.ne', fun h ↦ Or.inr h⟩

/-- Extended block code hull transfer over a self-dual basis:
`H(\rho(\mathcal{C}_b(C))) = \rho(\mathcal{C}_b(H(C)))`. -/
theorem assocExtendedBlockCode_euclideanHull_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    (assocExtendedBlockCode b C).euclideanHull = assocExtendedBlockCode b C.euclideanHull := by
  rw [assocExtendedBlockCode_def, ← extendedBlockCode_matrixHull,
    ← assocMatrixCode_euclideanHull_of_isSelfDualBasis hb C, assocExtendedBlockCode_def]

/-- For a self-dual basis `b` of `L / F`, the hull dimension of `\rho(\mathcal{C}_b(C))` equals
`m \cdot \dim_L H(C)`. -/
theorem hullDim_assocExtendedBlockCode_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    (assocExtendedBlockCode b C).hullDim = m * C.hullDim := by
  rw [assocExtendedBlockCode_def, hullDim_extendedBlockCode,
    matrixHullDim_assocMatrixCode_of_isSelfDualBasis hb C]

/-- For a self-dual basis `b` of `L / F`, `\rho(\mathcal{C}_b(C))` is LCD if and only if `C` is
LCD. -/
theorem isLCD_assocExtendedBlockCode_iff_of_isSelfDualBasis
    {b : Module.Basis (Fin m) F L} (hb : IsSelfDualBasis b)
    (C : TauCeti.LinearCode L (Fin n)) :
    (assocExtendedBlockCode b C).IsLCD ↔ C.IsLCD := by
  rw [assocExtendedBlockCode_def, isLCD_extendedBlockCode_iff,
    isMatrixLCD_assocMatrixCode_iff_of_isSelfDualBasis hb C]

end AssociatedMatrixCodes

end Papers.arxiv_2505_08506
