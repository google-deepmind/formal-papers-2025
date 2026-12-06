module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CircuitSONC
public import Papers.arxiv_2512_07373.NonseparableLemmas

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Barycentric Decomposition System (Definition 3.12) and Lemma 3.13

Intrinsic simplex barycentric coordinates, the barycentric linear system $\mathcal{Z}(\Lambda, c)$
(Definition 3.12), and the extended-circuit and circuit SONC decompositions
from nonnegative solutions (Lemma 3.13,
`arXiv:2512.07373v3`, `main.tex:1720-1765`), formalized under standard Lean axioms.

## Main declarations

- **Intrinsic simplex barycentric coordinates**: `simplexBarycentricCoord`,
  `simplexBarycentricCoord_nonneg`, `sum_simplexBarycentricCoord`,
  `sum_simplexBarycentricCoord_smul`, `simplexBarycentricCoord_pos_iff_mem_minimalFace`,
  `continuous_simplexBarycentricCoord`.
- **Definition 3.12**: `decompMatrix`, `decompSolSet`,
  `nonneg_of_mem_decompSolSet`, `mulVec_eq_of_mem_decompSolSet`,
  `coeff_eq_sum_of_mem_decompSolSet`.
- **Lemma 3.13**:
  `sum_eq_one_of_mem_decompSolSet`, `nonseparableCircuitComponent`,
  `exists_sonc_of_nonneg_mem_decompSolSet`,
  `sum_extendedCircuitComponent_eq_of_nonneg_mem_decompSolSet`,
  `isSONC_of_nonneg_mem_decompSolSet`.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Definition 3.12 (`main.tex:1720-1728`), Eq. (3.8): `decompMatrix`,
  `decompSolSet`, `simplexBarycentricCoord`.
- Lemma 3.13 (`main.tex:1732-1765`):
  `sum_eq_one_of_mem_decompSolSet`, `nonseparableCircuitComponent`,
  `exists_sonc_of_nonneg_mem_decompSolSet`,
  `sum_extendedCircuitComponent_eq_of_nonneg_mem_decompSolSet`,
  `isSONC_of_nonneg_mem_decompSolSet`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Simplex vertex sets and intrinsic barycentric coordinates -/

section SimplexBarycentric

private lemma polytopeVerticesFinset_eq_of_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    ∃ V : Finset (Fin n → ℝ), polytopeVerticesFinset Δ = V ∧ V ⊆ Apos ∧
      AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
      V.card = supportDim Apos + 1 ∧ supportHull V = Δ := by
  obtain ⟨V, hVA, hVaff, hVcard, hVeq⟩ := mem_dSimplices_iff.mp hΔ
  have hPV : polytopeVerticesFinset Δ = V := Finset.coe_inj.mp (by
    rw [coe_polytopeVerticesFinset_of_isPolytope (isPolytope_of_mem_dSimplices hΔ),
      ← hVeq, polytopeVertices_supportHull_of_affineIndependent hVaff])
  exact ⟨V, hPV, hVA, hVaff, hVcard, hVeq⟩

theorem polytopeVerticesFinset_subset_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    polytopeVerticesFinset Δ ⊆ Apos := by
  obtain ⟨V, rfl, hVA, _, _, _⟩ := polytopeVerticesFinset_eq_of_dSimplices hΔ; exact hVA

theorem affineIndependent_polytopeVerticesFinset_of_mem_dSimplices {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    AffineIndependent ℝ (Subtype.val : ↥(polytopeVerticesFinset Δ) → (Fin n → ℝ)) := by
  obtain ⟨V, rfl, _, hVaff, _, _⟩ := polytopeVerticesFinset_eq_of_dSimplices hΔ; exact hVaff

theorem supportHull_polytopeVerticesFinset_of_mem_dSimplices {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    supportHull (polytopeVerticesFinset Δ) = Δ := by
  obtain ⟨V, rfl, _, _, _, hVeq⟩ := polytopeVerticesFinset_eq_of_dSimplices hΔ; exact hVeq

theorem card_polytopeVerticesFinset_of_mem_dSimplices {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    (polytopeVerticesFinset Δ).card = supportDim Apos + 1 := by
  obtain ⟨V, rfl, _, _, hVcard, _⟩ := polytopeVerticesFinset_eq_of_dSimplices hΔ; exact hVcard

theorem polytopeVerticesFinset_nonempty_of_mem_dSimplices {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) :
    (polytopeVerticesFinset Δ).Nonempty :=
  Finset.card_pos.mp (by rw [card_polytopeVerticesFinset_of_mem_dSimplices hΔ]; omega)

/-- Intrinsic barycentric coordinate $\lambda_a^b$ of $b \in \mathrm{aff}(\mathrm{vert}(\Delta))$
at vertex $a \in \mathrm{vert}(\Delta)$ (and $0$ outside $\mathrm{vert}(\Delta)$), formalized
under standard Lean axioms. -/
noncomputable def simplexBarycentricCoord {n : ℕ} (Δ : Set (Fin n → ℝ)) (b a : Fin n → ℝ) : ℝ :=
  vertexBarycentricCoord (polytopeVerticesFinset Δ) b a

theorem simplexBarycentricCoord_def {n : ℕ} (Δ : Set (Fin n → ℝ)) (b a : Fin n → ℝ) :
    simplexBarycentricCoord Δ b a =
      vertexBarycentricCoord (polytopeVerticesFinset Δ) b a := by rfl

@[simp]
theorem simplexBarycentricCoord_eq_zero_of_notMem {n : ℕ} {Δ : Set (Fin n → ℝ)}
    {b a : Fin n → ℝ} (ha : a ∉ polytopeVerticesFinset Δ) :
    simplexBarycentricCoord Δ b a = 0 :=
  vertexBarycentricCoord_eq_zero_of_notMem ha

theorem simplexBarycentricCoord_eq_zero_of_not_vertex {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b a : Fin n → ℝ}
    (ha : a ∉ polytopeVertices Δ) :
    simplexBarycentricCoord Δ b a = 0 :=
  simplexBarycentricCoord_eq_zero_of_notMem
    (mt (mem_polytopeVerticesFinset_iff_of_isPolytope (isPolytope_of_mem_dSimplices hΔ)).mp ha)

theorem simplexBarycentricCoord_nonneg {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ)
    (a : Fin n → ℝ) : 0 ≤ simplexBarycentricCoord Δ b a := by
  rw [simplexBarycentricCoord_def]
  exact vertexBarycentricCoord_nonneg_of_mem_supportHull
    (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ)
    (by rwa [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ]) a

private lemma mem_affineSpan_vertices_of_mem {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ) :
    b ∈ affineSpan ℝ (polytopeVerticesFinset Δ : Set (Fin n → ℝ)) := by
  rw [← affineSpan_convexHull, ← supportHull_def,
    supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ]
  exact subset_affineSpan ℝ Δ hb

theorem sum_simplexBarycentricCoord {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ) :
    ∑ a ∈ polytopeVerticesFinset Δ, simplexBarycentricCoord Δ b a = 1 :=
  sum_vertexBarycentricCoord (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ)
    (mem_affineSpan_vertices_of_mem hΔ hb)

theorem sum_simplexBarycentricCoord_apos {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ) :
    ∑ a ∈ Apos, simplexBarycentricCoord Δ b a = 1 := by
  rw [← Finset.sum_subset (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ)
    (fun a _ ha ↦ simplexBarycentricCoord_eq_zero_of_notMem ha)]
  exact sum_simplexBarycentricCoord hΔ hb

theorem simplexBarycentricCoord_le_one {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ)
    (a : Fin n → ℝ) : simplexBarycentricCoord Δ b a ≤ 1 := by
  by_cases ha : a ∈ polytopeVerticesFinset Δ
  · rw [← sum_simplexBarycentricCoord hΔ hb]
    exact Finset.single_le_sum (fun u _ ↦ simplexBarycentricCoord_nonneg hΔ hb u) ha
  · rw [simplexBarycentricCoord_eq_zero_of_notMem ha]; exact zero_le_one

theorem sum_simplexBarycentricCoord_smul {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ) :
    ∑ a ∈ polytopeVerticesFinset Δ, simplexBarycentricCoord Δ b a • a = b :=
  sum_vertexBarycentricCoord_smul (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ)
    (mem_affineSpan_vertices_of_mem hΔ hb)

theorem sum_simplexBarycentricCoord_smul_apos {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ) :
    ∑ a ∈ Apos, simplexBarycentricCoord Δ b a • a = b := by
  rw [← Finset.sum_subset (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ)
    (fun a _ ha ↦ by rw [simplexBarycentricCoord_eq_zero_of_notMem ha, zero_smul])]
  exact sum_simplexBarycentricCoord_smul hΔ hb

theorem eq_simplexBarycentricCoord_of_sum_eq_one {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ}
    {w : (Fin n → ℝ) → ℝ} (hsum : ∑ a ∈ polytopeVerticesFinset Δ, w a = 1)
    (hcomb : ∑ a ∈ polytopeVerticesFinset Δ, w a • a = b) :
    ∀ a ∈ polytopeVerticesFinset Δ, w a = simplexBarycentricCoord Δ b a :=
  eq_vertexBarycentricCoord_of_sum_eq_one
    (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ) hsum hcomb

theorem simplexBarycentricCoord_pos_iff_mem_minimalFace {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ)
    {a : Fin n → ℝ} (ha : a ∈ polytopeVerticesFinset Δ) :
    0 < simplexBarycentricCoord Δ b a ↔ a ∈ Convex.minimalFace Δ b := by
  rw [simplexBarycentricCoord_def]
  have h' := vertexBarycentricCoord_pos_iff_mem_minimalFace
    (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ)
    (by rwa [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ]) ha
  rwa [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ] at h'

theorem simplexBarycentricCoord_pos_iff {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) {b : Fin n → ℝ} (hb : b ∈ Δ)
    (a : Fin n → ℝ) : 0 < simplexBarycentricCoord Δ b a ↔
      a ∈ polytopeVerticesFinset Δ ∧ a ∈ Convex.minimalFace Δ b := by
  by_cases ha : a ∈ polytopeVerticesFinset Δ
  · simpa [ha] using simplexBarycentricCoord_pos_iff_mem_minimalFace hΔ hb ha
  · simp [ha]

theorem continuous_simplexBarycentricCoord {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    (hfull : IsFullDim Apos) {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos)
    (a : Fin n → ℝ) : Continuous (fun b ↦ simplexBarycentricCoord Δ b a) := by
  by_cases ha : a ∈ polytopeVerticesFinset Δ
  · have hV := affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ
    have hspan : affineSpan ℝ (polytopeVerticesFinset Δ : Set (Fin n → ℝ)) = ⊤ := by
      have hdim : Convex.affineDim (supportHull (polytopeVerticesFinset Δ)) = n := by
        rw [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ,
          affineDim_of_mem_dSimplices hΔ, isFullDim_iff.mp hfull]
      rw [← affineSpan_convexHull, ← supportHull_def]
      obtain ⟨v, hv⟩ := polytopeVerticesFinset_nonempty_of_mem_dSimplices hΔ
      refine AffineSubspace.ext_of_direction_eq ?_
        ⟨v, subset_affineSpan ℝ _ (subset_supportHull _ hv), AffineSubspace.mem_top _ _ v⟩
      rw [direction_affineSpan, AffineSubspace.direction_top]
      exact Submodule.eq_top_of_finrank_eq
        (by rw [← Convex.affineDim_def, Module.finrank_fin_fun]; exact hdim)
    obtain ⟨f, hf, _, _⟩ := hV.exists_continuousAffineMap_apply_affineCombination
    have heq : (fun b ↦ simplexBarycentricCoord Δ b a) = fun b ↦ f ⟨a, ha⟩ b := by
      ext b
      have hb : b ∈ affineSpan ℝ (polytopeVerticesFinset Δ : Set (Fin n → ℝ)) :=
        hspan ▸ AffineSubspace.mem_top ℝ (Fin n → ℝ) b
      have hsum1 : ∑ u : ↥(polytopeVerticesFinset Δ),
          simplexBarycentricCoord Δ b u.1 = 1 := by
        simp_rw [simplexBarycentricCoord_def]
        exact (Finset.sum_attach _ _).trans (sum_vertexBarycentricCoord hV hb)
      have hcomb : Finset.univ.affineCombination ℝ
          (Subtype.val : ↥(polytopeVerticesFinset Δ) → (Fin n → ℝ))
          (fun u ↦ simplexBarycentricCoord Δ b u.1) = b := by
        rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum1]
        simp_rw [simplexBarycentricCoord_def]
        exact (Finset.sum_attach _ (fun u ↦ vertexBarycentricCoord
          (polytopeVerticesFinset Δ) b u • u)).trans (sum_vertexBarycentricCoord_smul hV hb)
      conv_rhs => rw [← hcomb, hf _ hsum1 ⟨a, ha⟩]
    rw [heq]
    exact (f ⟨a, ha⟩).continuous
  · simp_rw [simplexBarycentricCoord_eq_zero_of_notMem ha]; exact continuous_const

end SimplexBarycentric

/-! ### 2. Barycentric decomposition system and Lemma 3.13 -/

section Def312AndLemma313

/-- Coefficient matrix $M \in \mathbb{R}^{\mathcal{A}_+ \times \mathrm{Fin}\,r}$ of the linear
system in Definition 3.12, formalized under standard Lean axioms. -/
noncomputable def decompMatrix {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Fin r → Set (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) : Matrix ↥Apos (Fin r) ℝ :=
  Matrix.of fun a k ↦
    ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
      c ⟨b.1, Finset.mem_union_right _ b.2⟩

theorem decompMatrix_def {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Fin r → Set (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) :
    decompMatrix Apos Aneg Δ c = Matrix.of fun a k ↦
      ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by rfl

@[grind =]
theorem decompMatrix_apply {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Fin r → Set (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) (a : ↥Apos) (k : Fin r) :
    decompMatrix Apos Aneg Δ c a k =
      ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by rfl

theorem decompMatrix_apply_eq_zero_of_notMem {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Fin r → Set (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) {a : ↥Apos} {k : Fin r}
    (ha : a.1 ∉ polytopeVerticesFinset (Δ k)) :
    decompMatrix Apos Aneg Δ c a k = 0 := by
  simp [decompMatrix_apply, simplexBarycentricCoord_eq_zero_of_notMem ha]

theorem decompMatrix_apply_eq_zero_of_not_vertex {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos) (c : ↑(Apos ∪ Aneg) → ℝ)
    {a : ↥Apos} {k : Fin r} (ha : a.1 ∉ polytopeVertices (Δ k)) :
    decompMatrix Apos Aneg Δ c a k = 0 := by
  simp [decompMatrix_apply, simplexBarycentricCoord_eq_zero_of_not_vertex (hΔ k) ha]

/-- Solution set $\mathcal{Z}(\Lambda, c) \subseteq \mathbb{R}^r_{\ge 0}$ from Definition 3.12
(Eq. (3.8), `main.tex:1720-1728`), formalized under standard Lean axioms. -/
def decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (Δ : Fin r → Set (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) : Set (Fin r → ℝ) :=
  {δ : Fin r → ℝ | (∀ k : Fin r, 0 ≤ δ k) ∧ ∀ a : ↥Apos,
    c ⟨a.1, Finset.mem_union_left _ a.2⟩ = (decompMatrix Apos Aneg Δ c *ᵥ δ) a}

theorem decompSolSet_def {n r : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (Δ : Fin r → Set (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    decompSolSet Apos Aneg Δ c = {δ : Fin r → ℝ | (∀ k : Fin r, 0 ≤ δ k) ∧ ∀ a : ↥Apos,
      c ⟨a.1, Finset.mem_union_left _ a.2⟩ = (decompMatrix Apos Aneg Δ c *ᵥ δ) a} := by rfl

@[grind =]
theorem mem_decompSolSet_iff {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ} :
    δ ∈ decompSolSet Apos Aneg Δ c ↔ (∀ k : Fin r, 0 ≤ δ k) ∧ ∀ a : ↥Apos,
      c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
        ∑ k : Fin r, δ k * ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
          c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  simp only [decompSolSet_def, Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, decompMatrix_apply]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ eq_comm.symm.trans (by
    rw [eq_comm]; exact iff_of_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)))

theorem mem_decompSolSet_iff_mulVec {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ} :
    δ ∈ decompSolSet Apos Aneg Δ c ↔ (∀ k : Fin r, 0 ≤ δ k) ∧
      decompMatrix Apos Aneg Δ c *ᵥ δ =
        fun a : ↥Apos ↦ c ⟨a.1, Finset.mem_union_left _ a.2⟩ := by
  simp only [decompSolSet_def, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ funext fun a ↦ (h a).symm, fun h a ↦ (congrFun h a).symm⟩

private lemma sum_subtype_coe {α E : Type*} [AddCommMonoid E] (s : Finset α) (f : α → E) :
    ∑ a : ↥s, f a.1 = ∑ a ∈ s, f a := Finset.sum_attach s f

theorem mem_decompSolSet_iff_vertex_sum {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ} :
    δ ∈ decompSolSet Apos Aneg Δ c ↔ (∀ k : Fin r, 0 ≤ δ k) ∧ ∀ a : ↥Apos,
      c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ a.1 ∈ polytopeVerticesFinset (Δ k)),
          δ k * ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
            c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  rw [mem_decompSolSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  have hsum : (∑ k : Fin r, δ k * ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ a.1 ∈ polytopeVerticesFinset (Δ k)),
        δ k * ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
          c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
    (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun k _ hk ↦ by
      rw [Finset.mem_filter] at hk
      have ha_not : a.1 ∉ polytopeVerticesFinset (Δ k) := fun h ↦ hk ⟨Finset.mem_univ k, h⟩
      simp [simplexBarycentricCoord_eq_zero_of_notMem ha_not]).symm
  rw [hsum]

theorem nonneg_of_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ}
    (hδ : δ ∈ decompSolSet Apos Aneg Δ c) (k : Fin r) : 0 ≤ δ k :=
  (mem_decompSolSet_iff.mp hδ).1 k

theorem mulVec_eq_of_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ}
    (hδ : δ ∈ decompSolSet Apos Aneg Δ c) :
    decompMatrix Apos Aneg Δ c *ᵥ δ = fun a : ↥Apos ↦ c ⟨a.1, Finset.mem_union_left _ a.2⟩ :=
  (mem_decompSolSet_iff_mulVec.mp hδ).2

theorem coeff_eq_sum_of_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Δ : Fin r → Set (Fin n → ℝ)}
    {c : ↑(Apos ∪ Aneg) → ℝ} {δ : Fin r → ℝ}
    (hδ : δ ∈ decompSolSet Apos Aneg Δ c) (a : ↥Apos) :
    c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
      ∑ k : Fin r, δ k * ∑ b : ↥Aneg, simplexBarycentricCoord (Δ k) b.1 a.1 *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
  (mem_decompSolSet_iff.mp hδ).2 a

private lemma nonsignedCoeff_pos_of_mem {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    nonsignedCoeff Apos Aneg f ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := by
  have hs := hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)
  refine mem_posCoeffOrthant_iff.mpr fun a ↦ ?_
  rw [nonsignedCoeff_apply, abs_pos]
  rcases Finset.mem_union.mp a.2 with ha | hb
  · exact (hs.2.1 a.1 ha).ne'
  · exact (hs.2.2.1 a.1 hb).ne

theorem neg_nonempty_of_one_mem_posSingSet {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) : Aneg.Nonempty := by
  have hf_supp := mem_signomialSet_iff.mp hf
  have hs := hasSignedSupport_iff.mp hf_supp
  obtain ⟨hsum, _⟩ := (one_mem_posSingSet_iff_of_hasSignedSupport hf_supp).mp h1
  have hpos : 0 < ∑ a ∈ Apos, f a :=
    Finset.sum_pos (fun a ha ↦ hs.2.1 a ha) hApos
  rw [hsum] at hpos
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  simp [hemp] at hpos

private lemma sum_eq_one_of_mem_decompSolSet_aux {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos)
    (hAneg_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f)
    {δ : Fin r → ℝ} (hδ : δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f)) :
    ∑ i : Fin r, δ i = 1 := by
  set c := nonsignedCoeff Apos Aneg f
  have hf_supp := mem_signomialSet_iff.mp hf
  have hs := hasSignedSupport_iff.mp hf_supp
  obtain ⟨hsum_f, _⟩ := (one_mem_posSingSet_iff_of_hasSignedSupport hf_supp).mp h1
  have hsum_pos : ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
      ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    have hA : ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ = ∑ a ∈ Apos, f a := by
      rw [← sum_subtype_coe Apos f]
      exact Finset.sum_congr rfl fun a _ ↦ by
        dsimp [c]; rw [nonsignedCoeff_apply, abs_of_pos (hs.2.1 a.1 a.2)]
    have hB : ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ = ∑ b ∈ Aneg, (-f b) := by
      rw [← sum_subtype_coe Aneg fun b ↦ -f b]
      exact Finset.sum_congr rfl fun b _ ↦ by
        dsimp [c]; rw [nonsignedCoeff_apply, abs_of_neg (hs.2.2.1 b.1 b.2)]
    rw [hA, hB, hsum_f]
  have hsum_ne : ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ ≠ 0 := by
    refine ne_of_gt (Finset.sum_pos (fun a _ ↦ ?_)
      (let ⟨a₀, ha₀⟩ := hApos; ⟨⟨a₀, ha₀⟩, Finset.mem_univ _⟩))
    exact mem_posCoeffOrthant_iff.mp (nonsignedCoeff_pos_of_mem hf) _
  have hcalc : ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
      (∑ k : Fin r, δ k) * ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ := by
    calc ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩
        = ∑ a : ↥Apos, ∑ k : Fin r, δ k * ∑ b : ↥Aneg,
            simplexBarycentricCoord (Δ k) b.1 a.1 * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
          Finset.sum_congr rfl fun a _ ↦ (mem_decompSolSet_iff.mp hδ).2 a
      _ = ∑ k : Fin r, δ k * ∑ b : ↥Aneg,
            (∑ a : ↥Apos, simplexBarycentricCoord (Δ k) b.1 a.1) *
              c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ k : Fin r, δ k * ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sum_subtype_coe Apos (fun a ↦ simplexBarycentricCoord (Δ k) b.1 a),
            sum_simplexBarycentricCoord_apos (hΔ k) (hAneg_sub k b.2), one_mul]
      _ = (∑ k : Fin r, δ k) * ∑ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ := by
          rw [← Finset.sum_mul, hsum_pos]
  exact mul_right_cancel₀ hsum_ne (by linarith)

/-- **Lemma 3.13(i)** (`main.tex:1732-1755`): for
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with
$\mathbbm{1} \in \mathrm{Sing}_{>0}(f)$ and $\mathcal{A}_+ \neq \varnothing$, every
$\delta \in \mathcal{Z}(\Lambda, c)$ satisfies $\sum_{i=1}^r \delta_i = 1$, formalized under
standard Lean axioms. -/
theorem sum_eq_one_of_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos)
    (hAneg_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f)
    {δ : Fin r → ℝ} (hδ : δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f)) :
    ∑ i : Fin r, δ i = 1 :=
  sum_eq_one_of_mem_decompSolSet_aux hApos hΔ hAneg_sub hf h1 hδ

/-- Extended-circuit component $q_j(x) = \sum_{b \in \mathcal{A}_-} q_{j,b}(x)$ associated with
simplex $\Delta_j$ and weight $\delta_j$ in Lemma 3.13(ii), formalized under standard Lean axioms.
-/
noncomputable def nonseparableCircuitComponent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Set (Fin n → ℝ)) (δj : ℝ)
    (c : ↑(Apos ∪ Aneg) → ℝ) : RealSignomial n :=
  ∑ b : ↥Aneg,
    extendedCircuitComponent (polytopeVerticesFinset Δ)
      (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1

theorem nonseparableCircuitComponent_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Δ : Set (Fin n → ℝ)) (δj : ℝ)
    (c : ↑(Apos ∪ Aneg) → ℝ) :
    nonseparableCircuitComponent Apos Aneg Δ δj c = ∑ b : ↥Aneg,
      extendedCircuitComponent (polytopeVerticesFinset Δ)
        (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 := by rfl

private lemma mem_polytopeVerticesFinset_faceCarrier_iff_aux {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    {a : Fin n → ℝ} :
    a ∈ polytopeVerticesFinset (Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ))) ↔
      a ∈ polytopeVerticesFinset Δ ∧ ∃ b ∈ Aneg, 0 < simplexBarycentricCoord Δ b a := by
  set Γ := Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ))
  have hΔpoly := isPolytope_of_mem_dSimplices hΔ
  have hΓface : Convex.IsFace Δ Γ := Convex.isFace_faceCarrier hΔpoly hAneg_sub
  have hΓpoly : Convex.IsPolytope Γ := hΔpoly.of_isFace hΓface
  rw [mem_polytopeVerticesFinset_iff_of_isPolytope hΓpoly, polytopeVertices_def,
    hΓface.extremePoints_eq, Set.mem_inter_iff, ← polytopeVertices_def,
    ← mem_polytopeVerticesFinset_iff_of_isPolytope hΔpoly]
  refine and_congr_right fun haV ↦ ⟨fun haΓ ↦ ?_, fun ⟨b, hb, hpos⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have hzero : ∀ b ∈ Aneg, simplexBarycentricCoord Δ b a = 0 := fun b hb ↦
      le_antisymm (hnone b hb) (simplexBarycentricCoord_nonneg hΔ (hAneg_sub hb) a)
    have hcard2 : 2 ≤ (polytopeVerticesFinset Δ).card := by
      by_contra hlt
      have hne := polytopeVerticesFinset_nonempty_of_mem_dSimplices hΔ
      have h1 : (polytopeVerticesFinset Δ).card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
      have hva : a = v₀ := by
        rw [hv₀, Finset.mem_singleton] at haV; exact haV
      obtain ⟨b₀, hb₀⟩ := hAne
      have hbΔ : b₀ ∈ supportHull (polytopeVerticesFinset Δ) := by
        rw [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ]; exact hAneg_sub hb₀
      rw [hv₀, supportHull_def, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hbΔ
      have hvA := polytopeVerticesFinset_subset_of_mem_dSimplices hΔ
        (hv₀ ▸ Finset.mem_singleton_self v₀)
      exact Finset.disjoint_left.mp hdisj (hbΔ ▸ hvA) hb₀
    have hVaff := affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ
    have hFface : Convex.IsFace Δ (supportHull ((polytopeVerticesFinset Δ).erase a)) := by
      have hfac := isFacet_supportHull_erase hVaff hcard2 haV
      rw [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ] at hfac
      exact hfac.1
    have hAnegF : (Aneg : Set (Fin n → ℝ)) ⊆
        supportHull ((polytopeVerticesFinset Δ).erase a) := fun b hb ↦ by
      have hbΔ := hAneg_sub hb
      have h1 : ∑ u ∈ (polytopeVerticesFinset Δ).erase a,
          simplexBarycentricCoord Δ b u = 1 := by
        rw [← sum_simplexBarycentricCoord hΔ hbΔ]
        exact Finset.sum_subset (Finset.erase_subset _ _) fun u huV hu ↦ by
          have : u = a := by_contra fun hne ↦ hu (Finset.mem_erase.mpr ⟨hne, huV⟩)
          subst this; exact hzero b hb
      have hcomb : ∑ u ∈ (polytopeVerticesFinset Δ).erase a,
          simplexBarycentricCoord Δ b u • u = b := by
        conv_rhs => rw [← sum_simplexBarycentricCoord_smul hΔ hbΔ]
        exact Finset.sum_subset (Finset.erase_subset _ _) fun u huV hu ↦ by
          have : u = a := by_contra fun hne ↦ hu (Finset.mem_erase.mpr ⟨hne, huV⟩)
          subst this; rw [hzero b hb, zero_smul]
      rw [← hcomb, supportHull_def]
      exact (convex_convexHull ℝ _).sum_mem
        (fun u _ ↦ simplexBarycentricCoord_nonneg hΔ hbΔ u) h1
        fun u hu ↦ subset_convexHull ℝ _ hu
    have haF : a ∈ supportHull ((polytopeVerticesFinset Δ).erase a) :=
      Convex.faceCarrier_minimal hFface hAnegF haΓ
    have ha_aff : a ∈ affineSpan ℝ (((polytopeVerticesFinset Δ).erase a : Finset _) : Set _) := by
      rw [supportHull_def] at haF
      have ha_span := subset_affineSpan ℝ _ haF
      rwa [affineSpan_convexHull] at ha_span
    have hnot := hVaff.notMem_affineSpan_sdiff ⟨a, haV⟩ Set.univ
    rw [show (Subtype.val : ↥(polytopeVerticesFinset Δ) → (Fin n → ℝ)) ''
        (Set.univ \ {⟨a, haV⟩}) = ((polytopeVerticesFinset Δ).erase a : Set _) by
      ext x; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Finset.mem_coe, Finset.mem_erase, Subtype.exists]
      exact ⟨fun ⟨y, hy, hne, heq⟩ ↦ ⟨heq ▸ fun h ↦ hne (Subtype.ext h), heq ▸ hy⟩,
        fun ⟨hne, hx⟩ ↦ ⟨x, hx, fun h ↦ hne (congrArg Subtype.val h), rfl⟩⟩] at hnot
    exact hnot ha_aff
  · exact Convex.minimalFace_subset hΓface (Convex.subset_faceCarrier Δ ↑Aneg hb)
      ((simplexBarycentricCoord_pos_iff_mem_minimalFace hΔ (hAneg_sub hb) haV).mp hpos)

theorem mem_polytopeVerticesFinset_faceCarrier_iff {n : ℕ}
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    {a : Fin n → ℝ} :
    a ∈ polytopeVerticesFinset (Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ))) ↔
      a ∈ polytopeVerticesFinset Δ ∧ ∃ b ∈ Aneg, 0 < simplexBarycentricCoord Δ b a :=
  mem_polytopeVerticesFinset_faceCarrier_iff_aux hdisj hAne hΔ hAneg_sub

theorem isExtendedCircuit_polytopeVerticesFinset_faceCarrier {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ) :
    IsExtendedCircuit
      (polytopeVerticesFinset (Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ)))) Aneg := by
  set Γ := Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ))
  have hΔpoly := isPolytope_of_mem_dSimplices hΔ
  have hΓface : Convex.IsFace Δ Γ := Convex.isFace_faceCarrier hΔpoly hAneg_sub
  have hΓpoly : Convex.IsPolytope Γ := hΔpoly.of_isFace hΓface
  have hsubV : polytopeVerticesFinset Γ ⊆ polytopeVerticesFinset Δ := fun a ha ↦
    (mem_polytopeVerticesFinset_faceCarrier_iff hdisj hAne hΔ hAneg_sub).mp ha |>.1
  have hdisjΓ : Disjoint (polytopeVerticesFinset Γ) Aneg :=
    hdisj.mono_left (hsubV.trans (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ))
  have hhull : supportHull (polytopeVerticesFinset Γ) = Γ := by
    rw [supportHull_def, coe_polytopeVerticesFinset_of_isPolytope hΓpoly, polytopeVertices_def,
      ← hΓpoly.convexHull_extremePoints]
  have hΓne : Γ.Nonempty := Convex.faceCarrier_nonempty (Finset.coe_nonempty.mpr hAne)
  have hVΓne : (polytopeVerticesFinset Γ).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hhull
    exact hΓne.ne_empty hhull.symm
  have haff : AffineIndependent ℝ (Subtype.val : ↥(polytopeVerticesFinset Γ) → (Fin n → ℝ)) :=
    AffineIndepOn.mono (p := id) (affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ)
      (Finset.coe_subset.mpr hsubV)
  exact isExtendedCircuit_iff.mpr
    ⟨hdisjΓ, hVΓne, haff, hhull.symm ▸ Convex.subset_faceCarrier Δ ↑Aneg⟩

theorem nonseparableCircuitComponent_eq_faceCarrier_sum {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    (δj : ℝ) (c : ↑(Apos ∪ Aneg) → ℝ) :
    nonseparableCircuitComponent Apos Aneg Δ δj c =
      (∑ a ∈ polytopeVerticesFinset (Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ))),
        Finsupp.single a (δj * ∑ b : ↥Aneg, simplexBarycentricCoord Δ b.1 a *
          c ⟨b.1, Finset.mem_union_right _ b.2⟩)) -
      ∑ b : ↥Aneg, Finsupp.single b.1 (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩) := by
  classical
  ext x
  rw [nonseparableCircuitComponent_def, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hsubV : polytopeVerticesFinset (Convex.faceCarrier Δ ↑Aneg) ⊆ polytopeVerticesFinset Δ :=
    fun a ha ↦ (mem_polytopeVerticesFinset_faceCarrier_iff hdisj hAne hΔ hAneg_sub).mp ha |>.1
  by_cases hxV : x ∈ polytopeVerticesFinset Δ
  · have hx_not_neg : x ∉ Aneg :=
      Finset.disjoint_left.mp hdisj (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ hxV)
    have hleft : ∑ b : ↥Aneg, extendedCircuitComponent (polytopeVerticesFinset Δ)
          (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 x =
        δj * ∑ b : ↥Aneg, simplexBarycentricCoord Δ b.1 x *
          c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [extendedCircuitComponent_apply_of_mem _ (Finset.disjoint_right.mp
        (hdisj.mono_left (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ)) b.2) hxV,
        simplexBarycentricCoord_def]; ring
    have hsub_0 : ∑ b : ↥Aneg, (Finsupp.single b.1
        (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩)) x = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne' (fun h ↦ hx_not_neg (h ▸ b.2))
    rw [hleft, hsub_0, sub_zero]
    by_cases hxΓ : x ∈ polytopeVerticesFinset (Convex.faceCarrier Δ ↑Aneg)
    · rw [Finset.sum_eq_single x (fun a _ hne ↦ Finsupp.single_eq_of_ne' hne)
        (fun h ↦ absurd hxΓ h), Finsupp.single_eq_same]
    · have h0 : ∀ b ∈ Aneg, simplexBarycentricCoord Δ b x = 0 := fun b hb ↦ by
        by_contra hne
        have hpos := lt_of_le_of_ne (simplexBarycentricCoord_nonneg hΔ (hAneg_sub hb) x)
          (Ne.symm hne)
        exact hxΓ ((mem_polytopeVerticesFinset_faceCarrier_iff hdisj hAne hΔ hAneg_sub).mpr
          ⟨hxV, b, hb, hpos⟩)
      rw [Finset.sum_eq_zero fun a ha ↦
          Finsupp.single_eq_of_ne' (show a ≠ x from fun h ↦ hxΓ (h ▸ ha)),
        Finset.sum_eq_zero fun b _ ↦ by rw [h0 b.1 b.2, zero_mul], mul_zero]
  · have hxΓ : x ∉ polytopeVerticesFinset (Convex.faceCarrier Δ ↑Aneg) := fun h ↦ hxV (hsubV h)
    rw [Finset.sum_eq_zero fun a ha ↦
        Finsupp.single_eq_of_ne' (show a ≠ x from fun h ↦ hxΓ (h ▸ ha)), zero_sub]
    by_cases hxB : x ∈ Aneg
    · rw [Finset.sum_eq_single ⟨x, hxB⟩ (fun b _ hne ↦
          extendedCircuitComponent_apply_of_notMem _ hxV (fun h ↦ hne (Subtype.ext h.symm)))
          (fun h ↦ absurd (Finset.mem_univ _) h),
        extendedCircuitComponent_apply_self _ (Finset.disjoint_right.mp
          (hdisj.mono_left (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ)) hxB),
        Finset.sum_eq_single ⟨x, hxB⟩ (fun b _ hne ↦
          Finsupp.single_eq_of_ne' (fun h ↦ hne (Subtype.ext h)))
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun b _ ↦
          extendedCircuitComponent_apply_of_notMem _ hxV (fun h ↦ hxB (h ▸ b.2)),
        Finset.sum_eq_zero fun b _ ↦
          Finsupp.single_eq_of_ne' (show b.1 ≠ x from fun h ↦ hxB (h ▸ b.2)),
        neg_zero]

theorem hasSignedSupport_nonseparableCircuitComponent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    {δj : ℝ} (hδj : 0 < δj) {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc_neg : ∀ b : ↥Aneg, 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩) :
    HasSignedSupport (nonseparableCircuitComponent Apos Aneg Δ δj c)
      (polytopeVerticesFinset (Convex.faceCarrier Δ (Aneg : Set (Fin n → ℝ)))) Aneg := by
  classical
  have hext := isExtendedCircuit_polytopeVerticesFinset_faceCarrier hdisj hAne hΔ hAneg_sub
  have heq := nonseparableCircuitComponent_eq_faceCarrier_sum hdisj hAne hΔ hAneg_sub δj c
  rw [hasSignedSupport_iff]
  refine ⟨hext.disjoint, fun a ha ↦ ?_, fun b hb ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hfa := congrFun (congrArg DFunLike.coe heq) a
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single a (fun _ _ hne ↦ Finsupp.single_eq_of_ne' hne) (fun h ↦ absurd ha h),
      Finsupp.single_eq_same,
      Finset.sum_eq_zero (fun u _ ↦ Finsupp.single_eq_of_ne'
        (show u.1 ≠ a from fun h ↦ Finset.disjoint_left.mp hext.disjoint ha (h ▸ u.2))),
      sub_zero] at hfa
    rw [hfa]
    obtain ⟨haV, b₀, hb₀, hpos⟩ :=
      (mem_polytopeVerticesFinset_faceCarrier_iff hdisj hAne hΔ hAneg_sub).mp ha
    refine mul_pos hδj (Finset.sum_pos' (fun b _ ↦ mul_nonneg
      (simplexBarycentricCoord_nonneg hΔ (hAneg_sub b.2) a) (hc_neg b).le)
      ⟨⟨b₀, hb₀⟩, Finset.mem_univ _, mul_pos hpos (hc_neg ⟨b₀, hb₀⟩)⟩)
  · have hfb := congrFun (congrArg DFunLike.coe heq) b
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero (fun a ha ↦ Finsupp.single_eq_of_ne'
        (show a ≠ b from fun h ↦ Finset.disjoint_right.mp hext.disjoint hb (h ▸ ha))),
      zero_sub,
      Finset.sum_eq_single ⟨b, hb⟩ (fun _ _ hne ↦ Finsupp.single_eq_of_ne'
        (fun h ↦ hne (Subtype.ext h))) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finsupp.single_eq_same] at hfb
    rw [hfb, neg_lt_zero]
    exact mul_pos hδj (hc_neg ⟨b, hb⟩)
  · have hfx := congrFun (congrArg DFunLike.coe heq) x
    rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero (fun a ha ↦
        Finsupp.single_eq_of_ne' (show a ≠ x from fun h ↦ hx1 (h ▸ ha))),
      Finset.sum_eq_zero (fun b _ ↦
        Finsupp.single_eq_of_ne' (show b.1 ≠ x from fun h ↦ hx2 (h ▸ b.2))),
      sub_zero] at hfx
    exact hfx

theorem one_mem_posSingSet_nonseparableCircuitComponent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    {δj : ℝ} (hδj : 0 < δj) {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc_neg : ∀ b : ↥Aneg, 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩) :
    (1 : Fin n → ℝ) ∈ posSingSet (nonseparableCircuitComponent Apos Aneg Δ δj c) := by
  have hVaff := affineIndependent_polytopeVerticesFinset_of_mem_dSimplices hΔ
  have hnot : ∀ b : ↥Aneg, b.1 ∉ polytopeVerticesFinset Δ := fun b ↦
    Finset.disjoint_right.mp
      (hdisj.mono_left (polytopeVerticesFinset_subset_of_mem_dSimplices hΔ)) b.2
  have hq : ∀ b : ↥Aneg, (1 : Fin n → ℝ) ∈ posSingSet
      (extendedCircuitComponent (polytopeVerticesFinset Δ)
        (δj * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1) := fun b ↦
    one_mem_posSingSet_extendedCircuitComponent hVaff
      (by rw [supportHull_polytopeVerticesFinset_of_mem_dSimplices hΔ]; exact hAneg_sub b.2)
      (hnot b) (mul_pos hδj (hc_neg b))
  refine mem_posSingSet_iff.mpr ⟨Signomial.one_mem_posOrthant n, ?_, fun i ↦ ?_⟩
  · rw [nonseparableCircuitComponent_def, evalSignomial_finset_sum]
    exact Finset.sum_eq_zero fun b _ ↦ (mem_posSingSet_iff.mp (hq b)).2.1
  · rw [nonseparableCircuitComponent_def, toricGrad_finset_sum]
    exact Finset.sum_eq_zero fun b _ ↦ (mem_posSingSet_iff.mp (hq b)).2.2 i

theorem isSONC_nonseparableCircuitComponent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hAne : Aneg.Nonempty)
    {Δ : Set (Fin n → ℝ)} (hΔ : Δ ∈ dSimplices Apos) (hAneg_sub : (Aneg : Set (Fin n → ℝ)) ⊆ Δ)
    {δj : ℝ} (hδj : 0 < δj) {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc_neg : ∀ b : ↥Aneg, 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩) :
    IsSONC (nonseparableCircuitComponent Apos Aneg Δ δj c) := by
  have hext := isExtendedCircuit_polytopeVerticesFinset_faceCarrier hdisj hAne hΔ hAneg_sub
  have hsupp := hasSignedSupport_nonseparableCircuitComponent hdisj hAne hΔ hAneg_sub hδj hc_neg
  have h1 := one_mem_posSingSet_nonseparableCircuitComponent hdisj hΔ hAneg_sub hδj hc_neg
  exact isSONC_of_isExtendedCircuit_posSingSet_nonempty hext
    (mem_signomialSet_iff.mpr hsupp) ⟨1, h1⟩

/-- **Lemma 3.13(ii) (explicit extended-circuit and circuit decomposition)**
(`main.tex:1732-1765`): from any
solution $\delta \in \mathcal{Z}(\Lambda, c)$, setting $J = \{j \in [r] \mid \delta_j > 0\}$
gives a nonempty decomposition $f = \sum_{j \in J} q_j$ into SONC extended-circuit
components $q_j$ with $\mathbbm{1} \in \mathrm{Sing}_{>0}(q_j)$, formalized under standard Lean
axioms. -/
theorem exists_sonc_of_nonneg_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos)
    (hAneg_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f)
    {δ : Fin r → ℝ} (hδ : δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f)) :
    let c := nonsignedCoeff Apos Aneg f
    let J := Finset.univ.filter fun j : Fin r ↦ 0 < δ j
    let q : Fin r → RealSignomial n := fun j ↦ nonseparableCircuitComponent Apos Aneg (Δ j) (δ j) c
    J.Nonempty ∧ f = ∑ j ∈ J, q j ∧
      ∀ j ∈ J, HasSignedSupport (q j)
          (polytopeVerticesFinset (Convex.faceCarrier (Δ j) (Aneg : Set (Fin n → ℝ)))) Aneg ∧
        IsExtendedCircuit
          (polytopeVerticesFinset (Convex.faceCarrier (Δ j) (Aneg : Set (Fin n → ℝ)))) Aneg ∧
        (1 : Fin n → ℝ) ∈ posSingSet (q j) ∧ IsSONC (q j) := by
  classical
  intro c J q
  have hδ_nn : ∀ j : Fin r, 0 ≤ δ j := nonneg_of_mem_decompSolSet hδ
  have hf_supp := mem_signomialSet_iff.mp hf
  have hdisj := hf_supp.disjoint
  have hAne := neg_nonempty_of_one_mem_posSingSet hApos hf h1
  have hc_pos := nonsignedCoeff_pos_of_mem hf
  have hc_neg : ∀ b : ↥Aneg, 0 < c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
    fun b ↦ mem_posCoeffOrthant_iff.mp hc_pos _
  have hsum1 : ∑ j : Fin r, δ j = 1 :=
    sum_eq_one_of_mem_decompSolSet hApos hΔ hAneg_sub hf h1 hδ
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ j : Fin r, δ j = 0 := fun j ↦ le_antisymm (not_lt.mp fun hlt ↦ by
      have : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty j this) (hδ_nn j)
    simp [h0] at hsum1
  have hJ_sum_δ : ∑ j ∈ J, δ j = 1 := by
    rw [← hsum1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      rw [Finset.mem_filter] at hj
      exact le_antisymm (not_lt.mp fun hlt ↦ hj ⟨Finset.mem_univ j, hlt⟩) (hδ_nn j)
  have hfeq : f = ∑ j ∈ J, q j := by
    rw [← signomialOfNonsigned_nonsignedCoeff hf_supp]
    ext x
    rw [Finsupp.finsetSum_apply]
    by_cases hxA : x ∈ Apos
    · rw [signomialOfNonsigned_apply_of_mem_left c hxA]
      dsimp only [c]; rw [(mem_decompSolSet_iff.mp hδ).2 ⟨x, hxA⟩]
      have hq_val : ∀ j ∈ J, q j x = δ j * ∑ b : ↥Aneg,
          simplexBarycentricCoord (Δ j) b.1 x * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
        fun j _ ↦ by
          dsimp only [q]
          rw [nonseparableCircuitComponent_def, Finsupp.finsetSum_apply]
          have hnot_b : ∀ b : ↥Aneg, b.1 ∉ polytopeVerticesFinset (Δ j) := fun b ↦
            Finset.disjoint_right.mp (hdisj.mono_left
              (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ j))) b.2
          by_cases hxV : x ∈ polytopeVerticesFinset (Δ j)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [extendedCircuitComponent_apply_of_mem _ (hnot_b b) hxV,
              simplexBarycentricCoord_def]; ring
          · have h0 : ∀ b : ↥Aneg, simplexBarycentricCoord (Δ j) b.1 x = 0 := fun b ↦
              simplexBarycentricCoord_eq_zero_of_notMem hxV
            simp_rw [h0, zero_mul, Finset.sum_const_zero, mul_zero]
            exact Finset.sum_eq_zero fun b _ ↦ extendedCircuitComponent_apply_of_notMem _ hxV
              (fun h ↦ Finset.disjoint_left.mp hdisj hxA (h ▸ b.2))
      rw [Finset.sum_congr rfl hq_val]
      exact (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun j _ hj ↦ by
        rw [Finset.mem_filter] at hj
        have hdj : δ j = 0 :=
          le_antisymm (not_lt.mp fun hlt ↦ hj ⟨Finset.mem_univ j, hlt⟩) (hδ_nn j)
        simp [hdj]).symm
    · by_cases hxB : x ∈ Aneg
      · rw [signomialOfNonsigned_apply_of_mem_right hdisj c hxB]
        have hq_val : ∀ j ∈ J, q j x = -δ j * c ⟨x, Finset.mem_union_right _ hxB⟩ :=
          fun j _ ↦ by
            have heq := nonseparableCircuitComponent_eq_faceCarrier_sum hdisj hAne (hΔ j)
              (hAneg_sub j) (δ j) c
            have hval := congrFun (congrArg DFunLike.coe heq) x
            dsimp only [q]
            rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hval
            have hext := isExtendedCircuit_polytopeVerticesFinset_faceCarrier hdisj hAne (hΔ j)
              (hAneg_sub j)
            rw [Finset.sum_eq_zero (fun a ha ↦ Finsupp.single_eq_of_ne'
                (show a ≠ x from fun h ↦ Finset.disjoint_right.mp hext.disjoint hxB (h ▸ ha))),
              zero_sub,
              Finset.sum_eq_single ⟨x, hxB⟩ (fun _ _ hne ↦ Finsupp.single_eq_of_ne'
                (fun h ↦ hne (Subtype.ext h))) (fun h ↦ absurd (Finset.mem_univ _) h),
              Finsupp.single_eq_same] at hval
            rw [hval]; ring
        rw [Finset.sum_congr rfl hq_val, ← Finset.sum_mul, Finset.sum_neg_distrib, hJ_sum_δ,
          neg_one_mul]
      · rw [signomialOfNonsigned_apply_of_notMem c (Finset.notMem_union.mpr ⟨hxA, hxB⟩)]
        refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
        have hδj : 0 < δ j := (Finset.mem_filter.mp hj).2
        have hsupp := hasSignedSupport_nonseparableCircuitComponent hdisj hAne (hΔ j)
          (hAneg_sub j) hδj hc_neg
        have hnotΓ : x ∉ polytopeVerticesFinset (Convex.faceCarrier (Δ j) ↑Aneg) := fun h ↦
          hxA (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ j)
            ((mem_polytopeVerticesFinset_faceCarrier_iff hdisj hAne (hΔ j)
              (hAneg_sub j)).mp h |>.1))
        exact (hasSignedSupport_iff.mp hsupp).2.2.2 x hnotΓ hxB
  refine ⟨hJne, hfeq, fun j hj ↦ ?_⟩
  have hδj : 0 < δ j := (Finset.mem_filter.mp hj).2
  exact ⟨hasSignedSupport_nonseparableCircuitComponent hdisj hAne (hΔ j) (hAneg_sub j) hδj hc_neg,
    isExtendedCircuit_polytopeVerticesFinset_faceCarrier hdisj hAne (hΔ j) (hAneg_sub j),
    one_mem_posSingSet_nonseparableCircuitComponent hdisj (hΔ j) (hAneg_sub j) hδj hc_neg,
    isSONC_nonseparableCircuitComponent hdisj hAne (hΔ j) (hAneg_sub j) hδj hc_neg⟩

/-- Explicit double-sum circuit decomposition $f = \sum_{j \in J} \sum_{b \in \mathcal{A}_-}
q_{j,b}$ from a solution $\delta \in \mathcal{Z}(\Lambda, c)$, exposing each circuit
component $q_{j,b}$, $\mathbbm{1} \in \mathrm{Sing}_{>0}(q_{j,b})$, and nonnegative barycentric
coordinates $0 \le \lambda_{a,j}^b$, formalized under standard Lean axioms. -/
theorem sum_extendedCircuitComponent_eq_of_nonneg_mem_decompSolSet {n r : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos)
    (hAneg_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f)
    {δ : Fin r → ℝ} (hδ : δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f)) :
    let c := nonsignedCoeff Apos Aneg f
    let J := Finset.univ.filter fun j : Fin r ↦ 0 < δ j
    J.Nonempty ∧
      f = ∑ j ∈ J, ∑ b : ↥Aneg, extendedCircuitComponent (polytopeVerticesFinset (Δ j))
        (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 ∧
      ∀ j ∈ J, ∀ b : ↥Aneg,
        let qjb := extendedCircuitComponent (polytopeVerticesFinset (Δ j))
          (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1
        HasSignedSupport qjb
          (truncSupport (polytopeVerticesFinset (Δ j)) (Convex.minimalFace (Δ j) b.1)) {b.1} ∧
          IsCircuitSignomial qjb ∧ IsCopositive qjb ∧ (1 : Fin n → ℝ) ∈ posSingSet qjb ∧
          ∀ a : Fin n → ℝ, 0 ≤ simplexBarycentricCoord (Δ j) b.1 a := by
  intro c J
  obtain ⟨hJne, hfeq, _⟩ := exists_sonc_of_nonneg_mem_decompSolSet hApos hΔ hAneg_sub hf h1 hδ
  have hdisj := (mem_signomialSet_iff.mp hf).disjoint
  have hc_pos := nonsignedCoeff_pos_of_mem hf
  refine ⟨hJne, hfeq, fun j hj b ↦ ?_⟩
  have hδj : 0 < δ j := (Finset.mem_filter.mp hj).2
  have hcb : 0 < δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
    mul_pos hδj (mem_posCoeffOrthant_iff.mp hc_pos _)
  have hVaff := affineIndependent_polytopeVerticesFinset_of_mem_dSimplices (hΔ j)
  have hVhull := supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ j)
  have hbhull : b.1 ∈ supportHull (polytopeVerticesFinset (Δ j)) := by
    rw [hVhull]; exact hAneg_sub j b.2
  have hbnot : b.1 ∉ polytopeVerticesFinset (Δ j) := Finset.disjoint_right.mp
    (hdisj.mono_left (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ j))) b.2
  refine ⟨?_, isCircuitSignomial_extendedCircuitComponent hVaff hbhull hbnot hcb,
    isCopositive_extendedCircuitComponent hVaff hbhull hbnot hcb,
    one_mem_posSingSet_extendedCircuitComponent hVaff hbhull hbnot hcb,
    fun a ↦ simplexBarycentricCoord_nonneg (hΔ j) (hAneg_sub j b.2) a⟩
  simpa [hVhull] using hasSignedSupport_extendedCircuitComponent hVaff hbhull hbnot hcb

/-- **Lemma 3.13(ii) (SONC conclusion)**
(`main.tex:1732-1765`): if
$\mathcal{Z}(\Lambda, c) \neq \varnothing$, then $f$ is SONC, formalized under standard Lean
axioms. -/
theorem isSONC_of_nonneg_mem_decompSolSet {n r : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hApos : Apos.Nonempty)
    {Δ : Fin r → Set (Fin n → ℝ)} (hΔ : ∀ k : Fin r, Δ k ∈ dSimplices Apos)
    (hAneg_sub : ∀ k : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ k)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f)
    {δ : Fin r → ℝ} (hδ : δ ∈ decompSolSet Apos Aneg Δ (nonsignedCoeff Apos Aneg f)) :
    IsSONC f := by
  obtain ⟨hJne, hfeq, hq⟩ :=
    exists_sonc_of_nonneg_mem_decompSolSet hApos hΔ hAneg_sub hf h1 hδ
  rw [hfeq]
  exact isSONC_finset_sum hJne fun j hj ↦ (hq j hj).2.2.2

end Def312AndLemma313

end Papers.arxiv_2512_07373
