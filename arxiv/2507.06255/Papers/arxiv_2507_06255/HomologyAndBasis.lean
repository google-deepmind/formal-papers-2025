module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.AlgebraicTopology.Singular.Additivity

/-!
# Topological Basis Spaces, Singular Betti Numbers, and Laplace Generating Functions

This module formalizes Sections 3, 4A, and 5 of Pravabati Chingangbam, *On the statistical nature
of Betti numbers and Euler characteristic of smooth random fields* (`arXiv:2507.06255v1`):

1. **Finite disjoint-union additivity of singular Betti numbers (`bettiNumber_sigma`)**:
   using `TauCeti.isColimitCofanSingularHomology`, the `q`-th singular Betti number
   `TauCeti.bettiNumber k (Σ i, X i) q` over a field `k` is the sum of
   `TauCeti.bettiNumber k (X i) q` over any finite index type `ι`.
2. **Concrete 2D and 3D topological basis spaces (`BasisSpace2D`, `BasisSpace3D`)**:
   constructed as finite sphere wedges `TopCat.sphereWedge` (Figure 1, Figure 2),
   whose singular Betti numbers `TauCeti.bettiNumber ℝ` are computed directly from singular homology
   and match every entry of the Section 3 tables (lines 326 and 355–360).
3. **2D topological basis decomposition (Section 4A, lines 411–439)**:
   decomposition of `b₀`, `b₁`, Euler characteristic `χ = b₀ - b₁`, and Betti sum `b_sum = b₀ + b₁`
   in terms of basis multiplicities `m_j`, identification with `TauCeti.bettiNumber ℝ` of the
   disjoint-union decomposition `∐_j m_j Q_j`, sign characterization of `χ` (including the repaired
   zero-Euler-characteristic balance `m₀ = ∑_{j=2}^{j_max} (j - 1) m_j`), and discrete Laplace
   generating function `h(α) = ∑_j m_j e^{-j α}` (`HasDerivAt` and `α → 0` limits).
4. **3D topological basis decomposition (Section 5, lines 817–853)**:
   generalization to `Q_{i j₀ j₁ ... j_ℓ}`, Betti numbers `b₀, b₁, b₂`, Euler
   characteristic `χ = b₀ - b₁ + b₂`, Betti sum `b_sum = b₀ + b₁ + b₂`, multi-variable Laplace
   generating function `h(α⃗)` with exact partial derivatives at `0`, and the spherical-cavity
   specialization `ℓ = 0` (`Q_{ij}`, lines 846–853).

## Main declarations

* `Papers.arxiv_2507_06255.bettiNumber_sigma`: finite disjoint-union additivity of
  `TauCeti.bettiNumber`.
* `Papers.arxiv_2507_06255.BasisSpace2D`,
  `Papers.arxiv_2507_06255.bettiNumber_basisSpace2D_zero`,
  `Papers.arxiv_2507_06255.bettiNumber_basisSpace2D_one`,
  `Papers.arxiv_2507_06255.basisSpace2D_small_values`: 2D basis spaces `Q_j` and Section 3
  evaluations (`Q₀, Q₁, Q₂`).
* `Papers.arxiv_2507_06255.bettiZero2D`, `Papers.arxiv_2507_06255.bettiOne2D`,
  `Papers.arxiv_2507_06255.eulerChar2D`, `Papers.arxiv_2507_06255.bettiSum2D`,
  `Papers.arxiv_2507_06255.bettiNumber_union2D_zero`,
  `Papers.arxiv_2507_06255.bettiNumber_union2D_one`,
  `Papers.arxiv_2507_06255.eulerChar_2D_eq_zero_iff`,
  `Papers.arxiv_2507_06255.genFun2D`,
  `Papers.arxiv_2507_06255.hasDerivAt_genFun2D`,
  `Papers.arxiv_2507_06255.tendsto_genFun2D_zero`: 2D basis representations (Section 4A,
  lines 411–439) and generating function `h(α)`.
* `Papers.arxiv_2507_06255.BasisSpace3D`,
  `Papers.arxiv_2507_06255.bettiNumber_basisSpace3D_zero`,
  `Papers.arxiv_2507_06255.bettiNumber_basisSpace3D_one`,
  `Papers.arxiv_2507_06255.bettiNumber_basisSpace3D_two`,
  `Papers.arxiv_2507_06255.basisSpace3D_table_values`: 3D basis spaces `Q_{i j₀ j₁ ... j_ℓ}`
  and Section 3 table (`Q_{0000}, Q_{1000}, Q_{0100}, Q_{0010}, Q_{0001}`).
* `Papers.arxiv_2507_06255.UnionSpace3D`,
  `Papers.arxiv_2507_06255.bettiNumber_union3D_zero`,
  `Papers.arxiv_2507_06255.bettiNumber_union3D_one`,
  `Papers.arxiv_2507_06255.bettiNumber_union3D_two`,
  `Papers.arxiv_2507_06255.bettiZero3D`, `Papers.arxiv_2507_06255.bettiOne3D`,
  `Papers.arxiv_2507_06255.bettiTwo3D`, `Papers.arxiv_2507_06255.eulerChar3D`,
  `Papers.arxiv_2507_06255.bettiSum3D`, `Papers.arxiv_2507_06255.genFun3D`,
  `Papers.arxiv_2507_06255.genFun3D_zero_identities`,
  `Papers.arxiv_2507_06255.tendsto_genFun3D_zero`: 3D basis representations
  (Section 5, lines 817–835) and `ℓ = 0` specialization.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`, Sections 3, 4A, 5):

* Section 3 (lines 302–363): `BasisSpace2D`, `basisSpace2D_small_values`,
  `BasisSpace3D`, `basisSpace3D_table_values`.
* Section 4A (lines 374–439): `bettiZero2D`, `bettiOne2D`, `eulerChar2D`, `bettiSum2D`,
  `bettiNumber_union2D_zero`, `bettiNumber_union2D_one`, `eulerChar_2D_eq_zero_iff`, `genFun2D`,
  `hasDerivAt_genFun2D`, `tendsto_genFun2D_zero`.
* Section 5 (lines 804–853): `UnionSpace3D`,
  `bettiNumber_union3D_zero`, `bettiNumber_union3D_one`, `bettiNumber_union3D_two`,
  `bettiZero3D`, `bettiOne3D`, `bettiTwo3D`, `eulerChar3D`, `bettiSum3D`, `genFun3D`,
  `hasDerivAt_genFun3D_at_zero`, `genFun3D_zero_identities`, `tendsto_genFun3D_zero`.

## Formalization Notes

* In Section 4A (line 419), `χ = 0` requires `m₀ = ∑_{j=2}^{j_max} (j - 1) m_j` (and similarly
  `>` / `<` for `χ > 0` / `χ < 0`) rather than `∑_{j=2}^{j_max} j m_j` (`eulerChar_2D_eq_zero_iff`).
* In Section 5 (line 833), the `n`-th cavity contribution to `b₁` is
  `n * j_n` (obtained from `- ∂h / ∂α_n` at `α⃗ = 0`) rather than `(-1)^n ∂^n h / ∂α_n^n`.
See `Papers.arxiv_2507_06255.ErrataCounterexamples` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open CategoryTheory Limits Filter Topology

namespace Papers.arxiv_2507_06255

universe u

/-! ### Finite disjoint-union additivity of singular Betti numbers -/

private def singularHomologySigmaLinearEquiv {ι : Type u} [Fintype ι] (k : Type u) [Field k]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (q : ℕ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of (Σ i, X i))) ≃ₗ[k]
      ((i : ι) →
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
          (ModuleCat.of k k)).obj (TopCat.of (X i))) := by
  classical
  let H : ι → ModuleCat.{u} k := fun i ↦
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of (X i))
  have hcolim : IsColimit (Cofan.mk
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of (Σ i, X i)))
      (fun i ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).map (TopCat.sigmaι (fun j ↦ TopCat.of (X j)) i)) :
      Cofan H) :=
    TauCeti.isColimitCofanSingularHomology (fun j ↦ TopCat.of (X j))
      (ModuleCat.{u} k) (ModuleCat.of k k) q
  let isoCoprod :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of (Σ i, X i)) ≅ ∐ H :=
    hcolim.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor H))
  exact ((isoCoprod ≪≫ ModuleCat.coprodIsoDirectSum H).toLinearEquiv).trans
    (DirectSum.linearEquivFunOnFintype k ι fun i ↦ H i)

private lemma finite_singularHomology_sigma {ι : Type u} [Finite ι] (k : Type u) [Field k]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (q : ℕ)
    [∀ i, Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of (X i)))] :
    Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of (Σ i, X i))) := by
  have := Fintype.ofFinite ι
  exact Module.Finite.equiv (singularHomologySigmaLinearEquiv k X q).symm

/-- **Finite disjoint-union additivity of singular Betti numbers**: over any field `k`, the
`q`-th singular Betti number `TauCeti.bettiNumber k (Σ i, X i) q` of a finite disjoint union of
spaces with finite-dimensional `q`-th singular homology equals `∑ i, TauCeti.bettiNumber k (X i) q`.
-/
theorem bettiNumber_sigma {ι : Type u} [Fintype ι] (k : Type u) [Field k]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] (q : ℕ)
    [∀ i, Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) q).obj
        (ModuleCat.of k k)).obj (TopCat.of (X i)))] :
    TauCeti.bettiNumber k (Σ i, X i) q = ∑ i : ι, TauCeti.bettiNumber k (X i) q := by
  rw [TauCeti.bettiNumber_def, (singularHomologySigmaLinearEquiv k X q).finrank_eq,
    Module.finrank_pi_fintype]
  simp_rw [TauCeti.bettiNumber_def]

private lemma bettiNumber_sphereWedge {J : Type} [Fintype J] (k : Type) [Field k]
    (dim : J → ℕ) (q : ℕ) :
    TauCeti.bettiNumber k (TopCat.sphereWedge.{0} dim) q =
      (Finset.univ.filter fun i : J ↦ dim i = q).card + if q = 0 then 1 else 0 := by
  classical
  have : Module.Finite k
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of k k) 0).obj
        (TopCat.sphereWedge.{0} dim)) :=
    TopCat.finite_reducedSingularHomology_sphereWedge (K := k) dim 0
  rw [TauCeti.bettiNumber_def,
    ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
    TopCat.finrank_reducedSingularHomology_sphereWedge, Module.finrank_self]

/-! ### 2D topological basis spaces and excursion-set representations (Sections 3 & 4A) -/

/-- **2D topological basis space `Q_j`**: a connected component with `j` one-dimensional holes
(Section 3, Figure 1), realized up to homotopy as a bouquet of `j` circles `⋁_{a : Fin j} S¹`. -/
abbrev BasisSpace2D (j : ℕ) : Type :=
  TopCat.sphereWedge.{0} (fun _ : Fin j ↦ (1 : ℕ))

/-- `b₀(Q_j) = 1` for every 2D basis element `Q_j`. -/
theorem bettiNumber_basisSpace2D_zero (j : ℕ) :
    TauCeti.bettiNumber ℝ (BasisSpace2D j) 0 = 1 := by
  rw [bettiNumber_sphereWedge]
  simp

/-- `b₁(Q_j) = j` for every 2D basis element `Q_j`. -/
theorem bettiNumber_basisSpace2D_one (j : ℕ) :
    TauCeti.bettiNumber ℝ (BasisSpace2D j) 1 = j := by
  rw [bettiNumber_sphereWedge]
  simp

/-- Higher singular Betti numbers `b_q(Q_j)` vanish for `q ≥ 2`. -/
theorem bettiNumber_basisSpace2D_of_two_le (j : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    TauCeti.bettiNumber ℝ (BasisSpace2D j) q = 0 := by
  rw [bettiNumber_sphereWedge]
  have h2 : q ≠ 0 := by omega
  simp only [h2, ↓reduceIte, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ _ hq1
  omega

/-- **Section 3 basis evaluations (Figure 1, line 326)**:
- `Q₀` (solid disk): `b₀ = 1, b₁ = 0, χ = 1, b_sum = 1`;
- `Q₁` (annular disk with 1 hole): `b₀ = 1, b₁ = 1, χ = 0, b_sum = 2`;
- `Q₂` (disk with 2 holes): `b₀ = 1, b₁ = 2, χ = -1, b_sum = 3`. -/
theorem basisSpace2D_small_values :
    (TauCeti.bettiNumber ℝ (BasisSpace2D 0) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 0) 1 = 0 ∧
      (TauCeti.bettiNumber ℝ (BasisSpace2D 0) 0 : ℤ) -
        TauCeti.bettiNumber ℝ (BasisSpace2D 0) 1 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 0) 0 +
        TauCeti.bettiNumber ℝ (BasisSpace2D 0) 1 = 1) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace2D 1) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 1) 1 = 1 ∧
      (TauCeti.bettiNumber ℝ (BasisSpace2D 1) 0 : ℤ) -
        TauCeti.bettiNumber ℝ (BasisSpace2D 1) 1 = 0 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 1) 0 +
        TauCeti.bettiNumber ℝ (BasisSpace2D 1) 1 = 2) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace2D 2) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 2) 1 = 2 ∧
      (TauCeti.bettiNumber ℝ (BasisSpace2D 2) 0 : ℤ) -
        TauCeti.bettiNumber ℝ (BasisSpace2D 2) 1 = -1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace2D 2) 0 +
        TauCeti.bettiNumber ℝ (BasisSpace2D 2) 1 = 3) := by
  simp [bettiNumber_basisSpace2D_zero, bettiNumber_basisSpace2D_one]

/-- Disjoint-union topological model `∐_{j=0}^{j_max} m_j Q_j` of a 2D excursion set. -/
abbrev UnionSpace2D (j_max : ℕ) (m : Fin (j_max + 1) → ℕ) : Type :=
  Σ j : Fin (j_max + 1), Fin (m j) × BasisSpace2D j

/-- Zeroth Betti number `b₀ = ∑_{j=0}^{j_max} m_j` in the 2D topological basis. -/
@[expose] def bettiZero2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) : ℕ :=
  ∑ j : Fin (j_max + 1), m j

/-- Definitional unfolding of `bettiZero2D`. -/
theorem betti0_2D_def {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    bettiZero2D m = ∑ j : Fin (j_max + 1), m j :=
  rfl

/-- First Betti number `b₁ = ∑_{j=0}^{j_max} j * m_j` in the 2D topological basis. -/
@[expose] def bettiOne2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) : ℕ :=
  ∑ j : Fin (j_max + 1), (j : ℕ) * m j

/-- Definitional unfolding of `bettiOne2D`. -/
theorem betti1_2D_def {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    bettiOne2D m = ∑ j : Fin (j_max + 1), (j : ℕ) * m j :=
  rfl

/-- Two-dimensional Euler characteristic `χ = b₀ - b₁` in the 2D topological basis. -/
@[expose] def eulerChar2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) : ℤ :=
  (bettiZero2D m : ℤ) - (bettiOne2D m : ℤ)

/-- Definitional unfolding of `eulerChar2D`. -/
theorem eulerChar_2D_def {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    eulerChar2D m = (bettiZero2D m : ℤ) - (bettiOne2D m : ℤ) :=
  rfl

/-- Two-dimensional sum of Betti numbers `b_sum = b₀ + b₁` in the 2D topological basis. -/
@[expose] def bettiSum2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) : ℕ :=
  bettiZero2D m + bettiOne2D m

/-- Definitional unfolding of `bettiSum2D`. -/
theorem bettiSum_2D_def {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    bettiSum2D m = bettiZero2D m + bettiOne2D m :=
  rfl

private def finProdHomeomorphSigma (n : ℕ) (X : Type*) [TopologicalSpace X] :
    (Fin n × X) ≃ₜ (Σ _ : Fin n, X) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hnhds : {q : Fin n × X | q.1 = p.1} ∈ 𝓝 p :=
        ((isOpen_discrete ({p.1} : Set (Fin n))).preimage continuous_fst).mem_nhds rfl
      refine ((continuous_sigmaMk (i := p.1)).comp continuous_snd).continuousAt
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with q hq
      rcases q with ⟨a, b⟩
      dsimp at hq
      subst hq
      rfl
  continuous_invFun :=
    Continuous.prodMk
      (continuous_sigma_iff.mpr fun _ ↦ continuous_const)
      (continuous_sigma_iff.mpr fun _ ↦ continuous_id)

private lemma finite_singularHomology_fin_prod_basisSpace2D (n j q : ℕ) :
    Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin n × BasisSpace2D j))) := by
  let e : (Fin n × BasisSpace2D j) ≃ₜ (Σ _ : Fin n, BasisSpace2D j) :=
    finProdHomeomorphSigma n (BasisSpace2D j)
  have : ∀ _ : Fin n, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (BasisSpace2D j))) :=
    fun _ ↦ TopCat.finite_singularHomology_sphereWedge (K := ℝ) _ q
  have : Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Σ _ : Fin n, BasisSpace2D j))) :=
    finite_singularHomology_sigma ℝ (fun _ : Fin n ↦ BasisSpace2D j) q
  exact Module.Finite.equiv
    (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℝ ℝ) q).toLinearEquiv.symm

/-- The singular `b₀` of `∐_{j=0}^{j_max} m_j Q_j` equals `bettiZero2D m = ∑_{j=0}^{j_max} m_j`. -/
theorem bettiNumber_union2D_zero (j_max : ℕ) (m : Fin (j_max + 1) → ℕ) :
    TauCeti.bettiNumber ℝ (UnionSpace2D j_max m) 0 = bettiZero2D m := by
  have : ∀ j : Fin (j_max + 1), Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin (m j) × BasisSpace2D j))) :=
    fun j ↦ finite_singularHomology_fin_prod_basisSpace2D (m j) j 0
  have h1 : ∀ j : Fin (j_max + 1),
      TauCeti.bettiNumber ℝ (Fin (m j) × BasisSpace2D j) 0 = m j := by
    intro j
    let e : (Fin (m j) × BasisSpace2D j) ≃ₜ (Σ _ : Fin (m j), BasisSpace2D j) :=
      finProdHomeomorphSigma (m j) (BasisSpace2D j)
    have : ∀ _ : Fin (m j), Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of (BasisSpace2D j))) :=
      fun _ ↦ TopCat.finite_singularHomology_sphereWedge (K := ℝ) _ 0
    rw [e.toHomotopyEquiv.bettiNumber_eq ℝ 0, bettiNumber_sigma, bettiNumber_basisSpace2D_zero]
    simp
  rw [bettiNumber_sigma]
  simp [h1, bettiZero2D]

/-- The singular `b₁` of `∐_{j=0}^{j_max} m_j Q_j` equals
`bettiOne2D m = ∑_{j=0}^{j_max} j * m_j`. -/
theorem bettiNumber_union2D_one (j_max : ℕ) (m : Fin (j_max + 1) → ℕ) :
    TauCeti.bettiNumber ℝ (UnionSpace2D j_max m) 1 = bettiOne2D m := by
  have : ∀ j : Fin (j_max + 1), Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin (m j) × BasisSpace2D j))) :=
    fun j ↦ finite_singularHomology_fin_prod_basisSpace2D (m j) j 1
  have h1 : ∀ j : Fin (j_max + 1),
      TauCeti.bettiNumber ℝ (Fin (m j) × BasisSpace2D j) 1 = (j : ℕ) * m j := by
    intro j
    let e : (Fin (m j) × BasisSpace2D j) ≃ₜ (Σ _ : Fin (m j), BasisSpace2D j) :=
      finProdHomeomorphSigma (m j) (BasisSpace2D j)
    have : ∀ _ : Fin (m j), Module.Finite ℝ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
          (ModuleCat.of ℝ ℝ)).obj (TopCat.of (BasisSpace2D j))) :=
      fun _ ↦ TopCat.finite_singularHomology_sphereWedge (K := ℝ) _ 1
    rw [e.toHomotopyEquiv.bettiNumber_eq ℝ 1, bettiNumber_sigma, bettiNumber_basisSpace2D_one]
    simp [Nat.mul_comm]
  rw [bettiNumber_sigma]
  simp [h1, bettiOne2D]

/-- **2D Euler characteristic expanded form (Section 4A, lines 413–414)**:
`χ = ∑_{j=0}^{j_max} (1 - j) m_j = m₀ - ∑_{j=1}^{j_max} (j - 1) m_j` (where `j = 1` contributes
`0`). -/
theorem eulerChar_2D_eq_sum_sub {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    eulerChar2D m =
      ∑ j : Fin (j_max + 1), (1 - (j : ℤ)) * (m j : ℤ) := by
  simp only [eulerChar2D, bettiZero2D, bettiOne2D, Nat.cast_sum, Nat.cast_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **2D Betti-sum expanded form (Section 4A, line 415)**:
`b_sum = ∑_{j=0}^{j_max} (1 + j) m_j`. -/
theorem bettiSum_2D_eq_sum_add {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    bettiSum2D m = ∑ j : Fin (j_max + 1), (1 + (j : ℕ)) * m j := by
  simp only [bettiSum2D, bettiZero2D, bettiOne2D, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Repaired Euler-characteristic balance (Section 4A, line 419)**: separating `j = 0` and
`j = 1` gives `χ = m₀ - ∑_{i : Fin j_max} i * m_{i+1}` (where `i = 0`, i.e. `j = 1`, contributes
`0`, and `i ≥ 1`, i.e. `j = i + 1 ≥ 2`, contributes `(j - 1) m_j`). Thus `χ = 0` iff
`m₀ = ∑_{j=2}^{j_max} (j - 1) m_j`, and `χ > 0` iff `m₀ > ∑_{j=2}^{j_max} (j - 1) m_j`. -/
theorem eulerChar_2D_eq_m0_sub {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    eulerChar2D m =
      (m 0 : ℤ) - ∑ i : Fin j_max, (i : ℤ) * (m i.succ : ℤ) := by
  rw [eulerChar_2D_eq_sum_sub, Fin.sum_univ_succ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero, one_mul, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem eulerChar_2D_eq_zero_iff {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    eulerChar2D m = 0 ↔ m 0 = ∑ i : Fin j_max, (i : ℕ) * m i.succ := by
  rw [eulerChar_2D_eq_m0_sub, sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem eulerChar_2D_pos_iff {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    0 < eulerChar2D m ↔ ∑ i : Fin j_max, (i : ℕ) * m i.succ < m 0 := by
  rw [eulerChar_2D_eq_m0_sub, sub_pos]
  exact_mod_cast Iff.rfl

theorem eulerChar_2D_neg_iff {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    eulerChar2D m < 0 ↔ m 0 < ∑ i : Fin j_max, (i : ℕ) * m i.succ := by
  rw [eulerChar_2D_eq_m0_sub, sub_neg]
  exact_mod_cast Iff.rfl

/-! ### 2D discrete Laplace generating function `h(α)` (lines 427–439) -/

/-- Discrete Laplace generating function `h(α) = ∑_{j=0}^{j_max} m_j e^{-j α}` (line 427). -/
def genFun2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) (α : ℝ) : ℝ :=
  ∑ j : Fin (j_max + 1), (m j : ℝ) * Real.exp (-(j : ℝ) * α)

/-- Evaluation formula for `genFun2D`. -/
theorem genFun2D_apply {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) (α : ℝ) :
    genFun2D m α = ∑ j : Fin (j_max + 1), (m j : ℝ) * Real.exp (-(j : ℝ) * α) := by
  rfl

/-- Exact derivative `h'(α) = - ∑_{j=0}^{j_max} j m_j e^{-j α}` for all `α : ℝ`. -/
theorem hasDerivAt_genFun2D {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) (α : ℝ) :
    HasDerivAt (genFun2D m)
      (- ∑ j : Fin (j_max + 1), (j : ℝ) * (m j : ℝ) * Real.exp (-(j : ℝ) * α)) α := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (j_max + 1))),
      HasDerivAt (fun x : ℝ ↦ (m j : ℝ) * Real.exp (-(j : ℝ) * x))
        (-((j : ℝ) * (m j : ℝ) * Real.exp (-(j : ℝ) * α))) α := by
    intro j _
    have hexp : HasDerivAt (fun x : ℝ ↦ -(j : ℝ) * x) (-(j : ℝ)) α := by
      simpa using (hasDerivAt_id α).const_mul (-(j : ℝ))
    refine ((Real.hasDerivAt_exp (-(j : ℝ) * α)).comp α hexp |>.const_mul (m j : ℝ)).congr_deriv ?_
    ring
  have hsum := HasDerivAt.sum hterm
  rw [Finset.sum_neg_distrib] at hsum
  have hfun : (∑ j : Fin (j_max + 1), fun x : ℝ ↦ (m j : ℝ) * Real.exp (-(j : ℝ) * x)) =
      fun x : ℝ ↦ ∑ j : Fin (j_max + 1), (m j : ℝ) * Real.exp (-(j : ℝ) * x) :=
    funext fun x ↦ Finset.sum_apply x Finset.univ _
  rwa [hfun] at hsum

/-- Generating-function identities at `α = 0` and as `α → 0` (lines 432–439):
`h(0) = b₀`, `-h'(0) = b₁`, `h(0) + h'(0) = χ`, and `h(0) - h'(0) = b_sum`. -/
theorem genFun2D_zero_identities {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    genFun2D m 0 = (bettiZero2D m : ℝ) ∧
    - deriv (genFun2D m) 0 = (bettiOne2D m : ℝ) ∧
    genFun2D m 0 + deriv (genFun2D m) 0 = (eulerChar2D m : ℝ) ∧
    genFun2D m 0 - deriv (genFun2D m) 0 = (bettiSum2D m : ℝ) := by
  have h0 : genFun2D m 0 = (bettiZero2D m : ℝ) := by
    simp [genFun2D, bettiZero2D]
  have hd : deriv (genFun2D m) 0 = -(bettiOne2D m : ℝ) := by
    rw [(hasDerivAt_genFun2D m 0).deriv]
    simp [bettiOne2D]
  refine ⟨h0, ?_, ?_, ?_⟩
  · linarith
  · simp [eulerChar2D, h0, hd]; ring
  · simp [bettiSum2D, h0, hd]

/-- Limit forms `lim_{α → 0} h(α) = b₀` and `- lim_{α → 0} h'(α) = b₁` (lines 432–433). -/
theorem tendsto_genFun2D_zero {j_max : ℕ} (m : Fin (j_max + 1) → ℕ) :
    Tendsto (genFun2D m) (𝓝 0) (𝓝 (bettiZero2D m : ℝ)) ∧
      Tendsto (fun α ↦ - deriv (genFun2D m) α) (𝓝 0) (𝓝 (bettiOne2D m : ℝ)) := by
  have hcont0 : Continuous (genFun2D m) := by
    unfold genFun2D
    fun_prop
  have hderiv_eq : deriv (genFun2D m) =
      fun α ↦ - ∑ j : Fin (j_max + 1), (j : ℝ) * (m j : ℝ) * Real.exp (-(j : ℝ) * α) :=
    funext fun α ↦ (hasDerivAt_genFun2D m α).deriv
  have hcont1 : Continuous (fun α ↦ - deriv (genFun2D m) α) := by
    rw [hderiv_eq]
    fun_prop
  refine ⟨?_, ?_⟩
  · simpa [genFun2D_zero_identities m] using hcont0.tendsto 0
  · simpa [genFun2D_zero_identities m] using hcont1.tendsto 0

/-! ### 3D topological basis spaces and generating functions (Sections 3 & 5) -/

/-- Sphere dimension assignment for the 3D topological basis space `Q_{i j₀ j₁ ... j_ℓ}`:
`i` handles (`S¹`), `j₀` spherical cavities (`S²`), and for each `r : Fin ℓ` (`(r+1)`-multiply
connected cavities), `j r` cavities each contributing `r + 1` loops (`S¹`) and `1` shell (`S²`). -/
@[expose] def basisDim3D {ℓ : ℕ} (i j₀ : ℕ) (j : Fin ℓ → ℕ) :
    (Fin i ⊕ Fin j₀) ⊕ ((r : Fin ℓ) × Fin (j r) × Fin (r + 1)) ⊕
      ((r : Fin ℓ) × Fin (j r)) → ℕ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => 2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- **3D topological basis space `Q_{i j₀ j₁ ... j_ℓ}`** (Figure 2, Sections 3 & 5):
a connected 3D region with `i` handles, `j₀` spherical cavities, and `j_r` `(r+1)`-multiply
connected cavities (`r : Fin ℓ`). -/
abbrev BasisSpace3D {ℓ : ℕ} (i j₀ : ℕ) (j : Fin ℓ → ℕ) : Type :=
  TopCat.sphereWedge.{0} (basisDim3D i j₀ j)

/-- `b₀(Q_{i j₀ j₁ ... j_ℓ}) = 1` for every 3D basis element. -/
theorem bettiNumber_basisSpace3D_zero {ℓ : ℕ} (i j₀ : ℕ) (j : Fin ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (BasisSpace3D i j₀ j) 0 = 1 := by
  classical
  rw [bettiNumber_sphereWedge]
  have hne : ∀ x, basisDim3D i j₀ j x ≠ 0 := by
    rintro ((_ | _) | _ | _) <;> simp [basisDim3D]
  simp [hne]

/-- `b₁(Q_{i j₀ j₁ ... j_ℓ}) = i + ∑_{r=1}^ℓ r * j_r` for every 3D basis element. -/
theorem bettiNumber_basisSpace3D_one {ℓ : ℕ} (i j₀ : ℕ) (j : Fin ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (BasisSpace3D i j₀ j) 1 =
      i + ∑ r : Fin ℓ, ((r : ℕ) + 1) * j r := by
  classical
  rw [bettiNumber_sphereWedge]
  have hfilt : (Finset.univ.filter fun x ↦ basisDim3D i j₀ j x = 1) =
      Finset.univ.image (fun a : Fin i ↦ Sum.inl (Sum.inl a)) ∪
        Finset.univ.image
          (fun p : (r : Fin ℓ) × Fin (j r) × Fin (r + 1) ↦ Sum.inr (Sum.inl p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases x with (a | b) | p | q <;> simp [basisDim3D]
  have hdisj : Disjoint
      (Finset.univ.image (fun a : Fin i ↦
        (Sum.inl (Sum.inl a) : (Fin i ⊕ Fin j₀) ⊕
          ((r : Fin ℓ) × Fin (j r) × Fin (r + 1)) ⊕ ((r : Fin ℓ) × Fin (j r)))))
      (Finset.univ.image (fun p : (r : Fin ℓ) × Fin (j r) × Fin (r + 1) ↦
        Sum.inr (Sum.inl p))) := by
    rw [Finset.disjoint_left]
    simp
  rw [hfilt, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
  simp [Nat.mul_comm]

/-- `b₂(Q_{i j₀ j₁ ... j_ℓ}) = j₀ + ∑_{r=1}^ℓ j_r` for every 3D basis element. -/
theorem bettiNumber_basisSpace3D_two {ℓ : ℕ} (i j₀ : ℕ) (j : Fin ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (BasisSpace3D i j₀ j) 2 = j₀ + ∑ r : Fin ℓ, j r := by
  classical
  rw [bettiNumber_sphereWedge]
  have hfilt : (Finset.univ.filter fun x ↦ basisDim3D i j₀ j x = 2) =
      Finset.univ.image (fun b : Fin j₀ ↦ Sum.inl (Sum.inr b)) ∪
        Finset.univ.image (fun q : (r : Fin ℓ) × Fin (j r) ↦ Sum.inr (Sum.inr q)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    rcases x with (a | b) | p | q <;> simp [basisDim3D]
  have hdisj : Disjoint
      (Finset.univ.image (fun b : Fin j₀ ↦
        (Sum.inl (Sum.inr b) : (Fin i ⊕ Fin j₀) ⊕
          ((r : Fin ℓ) × Fin (j r) × Fin (r + 1)) ⊕ ((r : Fin ℓ) × Fin (j r)))))
      (Finset.univ.image (fun q : (r : Fin ℓ) × Fin (j r) ↦ Sum.inr (Sum.inr q))) := by
    rw [Finset.disjoint_left]
    simp
  rw [hfilt, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)),
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))]
  simp

/-- **Section 3 table evaluations (Figure 2, lines 355–360)**:
- `Q_{0000}`: `(b₀, b₁, b₂, χ, b_sum) = (1, 0, 0, 1, 1)`;
- `Q_{1000}`: `(b₀, b₁, b₂, χ, b_sum) = (1, 1, 0, 0, 2)`;
- `Q_{0100}`: `(b₀, b₁, b₂, χ, b_sum) = (1, 0, 1, 2, 2)`;
- `Q_{0010}`: `(b₀, b₁, b₂, χ, b_sum) = (1, 1, 1, 1, 3)`;
- `Q_{0001}`: `(b₀, b₁, b₂, χ, b_sum) = (1, 2, 1, 0, 4)`. -/
theorem basisSpace3D_table_values :
    (TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 0]) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 0]) 1 = 0 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 0]) 2 = 0) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace3D 1 0 ![0, 0]) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 1 0 ![0, 0]) 1 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 1 0 ![0, 0]) 2 = 0) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace3D 0 1 ![0, 0]) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 1 ![0, 0]) 1 = 0 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 1 ![0, 0]) 2 = 1) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![1, 0]) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![1, 0]) 1 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![1, 0]) 2 = 1) ∧
    (TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 1]) 0 = 1 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 1]) 1 = 2 ∧
      TauCeti.bettiNumber ℝ (BasisSpace3D 0 0 ![0, 1]) 2 = 1) := by
  simp [bettiNumber_basisSpace3D_zero, bettiNumber_basisSpace3D_one, bettiNumber_basisSpace3D_two,
    Fin.sum_univ_two]

/-- Multi-index `J⃗ = (i, j₀, j₁, ..., j_ℓ)` in `{0, ..., j_max}^{ℓ + 2}` for 3D basis elements
(Section 5, line 826). -/
structure BasisIndex3D (j_max ℓ : ℕ) where
  /-- Number of handles `i ∈ {0, ..., j_max}`. -/
  handles : Fin (j_max + 1)
  /-- Number of spherical cavities `j₀ ∈ {0, ..., j_max}`. -/
  sphericalCavities : Fin (j_max + 1)
  /-- Numbers `(j₁, ..., j_ℓ)` of `(r + 1)`-multiply connected cavities. -/
  multiplyConnectedCavities : Fin ℓ → Fin (j_max + 1)

deriving DecidableEq

noncomputable instance (j_max ℓ : ℕ) : Fintype (BasisIndex3D j_max ℓ) :=
  Fintype.ofEquiv
    (Fin (j_max + 1) × Fin (j_max + 1) × (Fin ℓ → Fin (j_max + 1)))
    { toFun := fun ⟨i, j₀, j⟩ ↦ ⟨i, j₀, j⟩
      invFun := fun J ↦ ⟨J.handles, J.sphericalCavities, J.multiplyConnectedCavities⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- 3D zeroth Betti number `b₀ = ∑_{J⃗} m_{J⃗}`. -/
@[expose] def bettiZero3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) : ℕ :=
  ∑ J : BasisIndex3D j_max ℓ, m J

/-- Definitional unfolding of `bettiZero3D`. -/
theorem betti0_3D_def {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    bettiZero3D m = ∑ J : BasisIndex3D j_max ℓ, m J :=
  rfl

/-- 3D first Betti number `b₁ = ∑_{J⃗} (i + j₁ + 2 j₂ + ... + ℓ j_ℓ) m_{J⃗}`. -/
@[expose] def bettiOne3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) : ℕ :=
  ∑ J : BasisIndex3D j_max ℓ,
    ((J.handles : ℕ) + ∑ r : Fin ℓ, ((r : ℕ) + 1) * (J.multiplyConnectedCavities r : ℕ)) * m J

/-- Definitional unfolding of `bettiOne3D`. -/
theorem betti1_3D_def {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    bettiOne3D m =
      ∑ J : BasisIndex3D j_max ℓ,
        ((J.handles : ℕ) + ∑ r : Fin ℓ, ((r : ℕ) + 1) * (J.multiplyConnectedCavities r : ℕ)) *
          m J :=
  rfl

/-- 3D second Betti number `b₂ = ∑_{J⃗} (j₀ + j₁ + ... + j_ℓ) m_{J⃗}`. -/
@[expose] def bettiTwo3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) : ℕ :=
  ∑ J : BasisIndex3D j_max ℓ,
    ((J.sphericalCavities : ℕ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℕ)) * m J

/-- Definitional unfolding of `bettiTwo3D`. -/
theorem betti2_3D_def {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    bettiTwo3D m =
      ∑ J : BasisIndex3D j_max ℓ,
        ((J.sphericalCavities : ℕ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℕ)) * m J :=
  rfl

/-- 3D Euler characteristic `χ = b₀ - b₁ + b₂` (line 343 & line 822). -/
@[expose] def eulerChar3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) : ℤ :=
  (bettiZero3D m : ℤ) - (bettiOne3D m : ℤ) + (bettiTwo3D m : ℤ)

/-- Definitional unfolding of `eulerChar3D`. -/
theorem eulerChar_3D_def {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    eulerChar3D m = (bettiZero3D m : ℤ) - (bettiOne3D m : ℤ) + (bettiTwo3D m : ℤ) :=
  rfl

/-- 3D sum of Betti numbers `b_sum = b₀ + b₁ + b₂` (line 347 & line 822). -/
@[expose] def bettiSum3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) : ℕ :=
  bettiZero3D m + bettiOne3D m + bettiTwo3D m

/-- Definitional unfolding of `bettiSum3D`. -/
theorem bettiSum_3D_def {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    bettiSum3D m = bettiZero3D m + bettiOne3D m + bettiTwo3D m :=
  rfl

/-- Disjoint-union topological model `∐_{J⃗} m_{J⃗} Q_{i j₀ j₁ ... j_ℓ}` of a 3D excursion set
(Section 5, lines 809–812). -/
abbrev UnionSpace3D (j_max ℓ : ℕ) (m : BasisIndex3D j_max ℓ → ℕ) : Type :=
  Σ J : BasisIndex3D j_max ℓ,
    Fin (m J) × BasisSpace3D (J.handles : ℕ) (J.sphericalCavities : ℕ)
      (fun r ↦ (J.multiplyConnectedCavities r : ℕ))

private lemma finite_singularHomology_fin_prod_basisSpace3D (n i j₀ : ℕ) {ℓ : ℕ}
    (j : Fin ℓ → ℕ) (q : ℕ) :
    Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin n × BasisSpace3D i j₀ j))) := by
  let e : (Fin n × BasisSpace3D i j₀ j) ≃ₜ (Σ _ : Fin n, BasisSpace3D i j₀ j) :=
    finProdHomeomorphSigma n (BasisSpace3D i j₀ j)
  have : ∀ _ : Fin n, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (BasisSpace3D i j₀ j))) :=
    fun _ ↦ TopCat.finite_singularHomology_sphereWedge (K := ℝ) _ q
  have : Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Σ _ : Fin n, BasisSpace3D i j₀ j))) :=
    finite_singularHomology_sigma ℝ (fun _ : Fin n ↦ BasisSpace3D i j₀ j) q
  exact Module.Finite.equiv
    (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℝ ℝ) q).toLinearEquiv.symm

private lemma bettiNumber_fin_prod_basisSpace3D (n i j₀ : ℕ) {ℓ : ℕ}
    (j : Fin ℓ → ℕ) (q : ℕ) :
    TauCeti.bettiNumber ℝ (Fin n × BasisSpace3D i j₀ j) q =
      TauCeti.bettiNumber ℝ (BasisSpace3D i j₀ j) q * n := by
  let e : (Fin n × BasisSpace3D i j₀ j) ≃ₜ (Σ _ : Fin n, BasisSpace3D i j₀ j) :=
    finProdHomeomorphSigma n (BasisSpace3D i j₀ j)
  have : ∀ _ : Fin n, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (BasisSpace3D i j₀ j))) :=
    fun _ ↦ TopCat.finite_singularHomology_sphereWedge (K := ℝ) _ q
  rw [e.toHomotopyEquiv.bettiNumber_eq ℝ q, bettiNumber_sigma]
  simp [Nat.mul_comm]

/-- The singular `b₀` of `∐_{J⃗} m_{J⃗} Q_{i j₀ j₁ ... j_ℓ}` equals
`bettiZero3D m = ∑_{J⃗} m_{J⃗}` (Section 5, line 817). -/
theorem bettiNumber_union3D_zero (j_max ℓ : ℕ) (m : BasisIndex3D j_max ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (UnionSpace3D j_max ℓ m) 0 = bettiZero3D m := by
  have : ∀ J : BasisIndex3D j_max ℓ, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 0).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin (m J) ×
          BasisSpace3D (J.handles : ℕ) (J.sphericalCavities : ℕ)
            (fun r ↦ (J.multiplyConnectedCavities r : ℕ))))) :=
    fun J ↦ finite_singularHomology_fin_prod_basisSpace3D (m J) _ _ _ 0
  rw [bettiNumber_sigma]
  simp [bettiNumber_fin_prod_basisSpace3D, bettiNumber_basisSpace3D_zero, bettiZero3D]

/-- The singular `b₁` of `∐_{J⃗} m_{J⃗} Q_{i j₀ j₁ ... j_ℓ}` equals
`bettiOne3D m = ∑_{J⃗} (i + ∑_r (r + 1) j_r) m_{J⃗}` (Section 5, line 818). -/
theorem bettiNumber_union3D_one (j_max ℓ : ℕ) (m : BasisIndex3D j_max ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (UnionSpace3D j_max ℓ m) 1 = bettiOne3D m := by
  have : ∀ J : BasisIndex3D j_max ℓ, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin (m J) ×
          BasisSpace3D (J.handles : ℕ) (J.sphericalCavities : ℕ)
            (fun r ↦ (J.multiplyConnectedCavities r : ℕ))))) :=
    fun J ↦ finite_singularHomology_fin_prod_basisSpace3D (m J) _ _ _ 1
  rw [bettiNumber_sigma]
  simp [bettiNumber_fin_prod_basisSpace3D, bettiNumber_basisSpace3D_one, bettiOne3D]

/-- The singular `b₂` of `∐_{J⃗} m_{J⃗} Q_{i j₀ j₁ ... j_ℓ}` equals
`bettiTwo3D m = ∑_{J⃗} (j₀ + ∑_r j_r) m_{J⃗}` (Section 5, line 819). -/
theorem bettiNumber_union3D_two (j_max ℓ : ℕ) (m : BasisIndex3D j_max ℓ → ℕ) :
    TauCeti.bettiNumber ℝ (UnionSpace3D j_max ℓ m) 2 = bettiTwo3D m := by
  have : ∀ J : BasisIndex3D j_max ℓ, Module.Finite ℝ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of (Fin (m J) ×
          BasisSpace3D (J.handles : ℕ) (J.sphericalCavities : ℕ)
            (fun r ↦ (J.multiplyConnectedCavities r : ℕ))))) :=
    fun J ↦ finite_singularHomology_fin_prod_basisSpace3D (m J) _ _ _ 2
  rw [bettiNumber_sigma]
  simp [bettiNumber_fin_prod_basisSpace3D, bettiNumber_basisSpace3D_two, bettiTwo3D]

/-- **Spherical-cavity specialization (`ℓ = 0`, `Q_{ij}`, lines 846–853)**: when multiply-connected
cavities vanish, `b₀ = ∑ m_{ij}`, `b₁ = ∑ i m_{ij}`, and `b₂ = ∑ j m_{ij}`. -/
theorem betti_3D_zero_multiplicity_cavities {j_max : ℕ} (m : BasisIndex3D j_max 0 → ℕ) :
    bettiZero3D m = ∑ J : BasisIndex3D j_max 0, m J ∧
    bettiOne3D m = ∑ J : BasisIndex3D j_max 0, (J.handles : ℕ) * m J ∧
    bettiTwo3D m = ∑ J : BasisIndex3D j_max 0, (J.sphericalCavities : ℕ) * m J := by
  refine ⟨betti0_3D_def m, ?_, ?_⟩
  · simp [betti1_3D_def m]
  · simp [betti2_3D_def m]

/-- 3D discrete multi-variable Laplace generating function
`h(α_{-1}, α₀, α₁, ..., α_ℓ) = ∑_{J⃗} m_{J⃗} exp(- (i α_{-1} + j₀ α₀ + ∑_r j_r α_r))`
(line 828). -/
@[expose] def genFun3D {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ)
    (α_handle α_0 : ℝ) (α_cav : Fin ℓ → ℝ) : ℝ :=
  ∑ J : BasisIndex3D j_max ℓ,
    (m J : ℝ) *
      Real.exp (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
        ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))

/-- Evaluation formula for `genFun3D`. -/
theorem genFun3D_apply {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ)
    (α_handle α_0 : ℝ) (α_cav : Fin ℓ → ℝ) :
    genFun3D m α_handle α_0 α_cav =
      ∑ J : BasisIndex3D j_max ℓ,
        (m J : ℝ) *
          Real.exp (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
            ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)) :=
  rfl

/-- Evaluation of `h(0)` recovers `b₀`. -/
@[simp]
theorem genFun3D_zero {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    genFun3D m 0 0 0 = (bettiZero3D m : ℝ) := by
  rw [genFun3D_apply m, betti0_3D_def m]
  simp

/-- Partial derivative `- ∂h / ∂α_{-1}` at `0` recovers the handle contribution to `b₁`, and
repaired cavity partial derivatives `- ∑_{n=1}^ℓ n * ∂h / ∂α_n` at `0` recover the cavity
contribution to `b₁`, while `- ∂h / ∂α₀ - ∑_{n=1}^ℓ ∂h / ∂α_n` at `0`
recovers `b₂`. -/
theorem hasDerivAt_genFun3D_at_zero {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    HasDerivAt (fun x ↦ genFun3D m x 0 0)
      (- ∑ J : BasisIndex3D j_max ℓ, (J.handles : ℝ) * (m J : ℝ)) 0 ∧
    HasDerivAt (fun x ↦ genFun3D m 0 x 0)
      (- ∑ J : BasisIndex3D j_max ℓ, (J.sphericalCavities : ℝ) * (m J : ℝ)) 0 ∧
    ∀ r : Fin ℓ, HasDerivAt (fun x ↦ genFun3D m 0 0 (Function.update 0 r x))
      (- ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ)) 0 := by
  refine ⟨?_, ?_, fun r ↦ ?_⟩
  · have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
        HasDerivAt (fun x : ℝ ↦ (m J : ℝ) * Real.exp (-((J.handles : ℝ) * x + 0 + 0)))
          (-((J.handles : ℝ) * (m J : ℝ))) 0 := by
      intro J _
      have hexp : HasDerivAt (fun x : ℝ ↦ -((J.handles : ℝ) * x + 0 + 0)) (-(J.handles : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (J.handles : ℝ)).fun_neg
      refine ((Real.hasDerivAt_exp _).comp (0 : ℝ) hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
      simp [mul_comm]
    have hsum := HasDerivAt.sum hterm
    rw [Finset.sum_neg_distrib] at hsum
    have hfun : (∑ J : BasisIndex3D j_max ℓ,
        fun x : ℝ ↦ (m J : ℝ) * Real.exp (-((J.handles : ℝ) * x + 0 + 0))) =
        fun x : ℝ ↦ ∑ J : BasisIndex3D j_max ℓ,
          (m J : ℝ) * Real.exp (-((J.handles : ℝ) * x + 0 + 0)) :=
      funext fun x ↦ Finset.sum_apply x Finset.univ _
    rw [hfun] at hsum
    simpa only [genFun3D, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using hsum
  · have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
        HasDerivAt (fun x : ℝ ↦ (m J : ℝ) * Real.exp (-(0 + (J.sphericalCavities : ℝ) * x + 0)))
          (-((J.sphericalCavities : ℝ) * (m J : ℝ))) 0 := by
      intro J _
      have hexp : HasDerivAt (fun x : ℝ ↦ -(0 + (J.sphericalCavities : ℝ) * x + 0))
          (-(J.sphericalCavities : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (J.sphericalCavities : ℝ)).fun_neg
      refine ((Real.hasDerivAt_exp _).comp (0 : ℝ) hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
      simp [mul_comm]
    have hsum := HasDerivAt.sum hterm
    rw [Finset.sum_neg_distrib] at hsum
    have hfun : (∑ J : BasisIndex3D j_max ℓ,
        fun x : ℝ ↦ (m J : ℝ) * Real.exp (-(0 + (J.sphericalCavities : ℝ) * x + 0))) =
        fun x : ℝ ↦ ∑ J : BasisIndex3D j_max ℓ,
          (m J : ℝ) * Real.exp (-(0 + (J.sphericalCavities : ℝ) * x + 0)) :=
      funext fun x ↦ Finset.sum_apply x Finset.univ _
    rw [hfun] at hsum
    simpa only [genFun3D, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using hsum
  · have hsum_upd : ∀ (J : BasisIndex3D j_max ℓ) (x : ℝ),
        (∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * Function.update (0 : Fin ℓ → ℝ) r x s) =
          (J.multiplyConnectedCavities r : ℝ) * x := by
      intro J x
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs
        simp [hs]
      · intro hr
        exact False.elim (hr (Finset.mem_univ r))
    have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
        HasDerivAt
          (fun x : ℝ ↦ (m J : ℝ) * Real.exp (-(0 + 0 + (J.multiplyConnectedCavities r : ℝ) * x)))
          (-((J.multiplyConnectedCavities r : ℝ) * (m J : ℝ))) 0 := by
      intro J _
      have hexp : HasDerivAt (fun x : ℝ ↦ -(0 + 0 + (J.multiplyConnectedCavities r : ℝ) * x))
          (-(J.multiplyConnectedCavities r : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (J.multiplyConnectedCavities r : ℝ)).fun_neg
      refine ((Real.hasDerivAt_exp _).comp (0 : ℝ) hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
      simp [mul_comm]
    have hsum := HasDerivAt.sum hterm
    rw [Finset.sum_neg_distrib] at hsum
    have hfun : (∑ J : BasisIndex3D j_max ℓ,
        fun x : ℝ ↦ (m J : ℝ) * Real.exp (-(0 + 0 + (J.multiplyConnectedCavities r : ℝ) * x))) =
        fun x : ℝ ↦ ∑ J : BasisIndex3D j_max ℓ,
          (m J : ℝ) * Real.exp (-(0 + 0 + (J.multiplyConnectedCavities r : ℝ) * x)) :=
      funext fun x ↦ Finset.sum_apply x Finset.univ _
    rw [hfun] at hsum
    simpa only [genFun3D, mul_zero, hsum_upd] using hsum

/-- Partial derivative `∂h / ∂α_{-1}` of `genFun3D` at an arbitrary point
`(α_handle, α_0, α_cav)`. -/
theorem hasDerivAt_genFun3D_handle {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ)
    (α_handle α_0 : ℝ) (α_cav : Fin ℓ → ℝ) :
    HasDerivAt (fun x ↦ genFun3D m x α_0 α_cav)
      (- ∑ J : BasisIndex3D j_max ℓ, (J.handles : ℝ) * (m J : ℝ) *
        Real.exp (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)))
      α_handle := by
  have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
      HasDerivAt
        (fun x : ℝ ↦ (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * x + (J.sphericalCavities : ℝ) * α_0 +
            ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)))
        (-((J.handles : ℝ) * (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
            ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))))
        α_handle := by
    intro J _
    have hexp : HasDerivAt
        (fun x : ℝ ↦ -((J.handles : ℝ) * x + (J.sphericalCavities : ℝ) * α_0 +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))
        (-(J.handles : ℝ)) α_handle := by
      simpa using ((((hasDerivAt_id α_handle).const_mul (J.handles : ℝ)).add_const
        ((J.sphericalCavities : ℝ) * α_0)).add_const
        (∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)).fun_neg
    refine ((Real.hasDerivAt_exp _).comp α_handle hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
    ring
  have hsum := HasDerivAt.sum hterm
  rw [Finset.sum_neg_distrib] at hsum
  have hfun : (∑ J : BasisIndex3D j_max ℓ, fun x : ℝ ↦ (m J : ℝ) * Real.exp
      (-((J.handles : ℝ) * x + (J.sphericalCavities : ℝ) * α_0 +
        ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))) =
      fun x : ℝ ↦ genFun3D m x α_0 α_cav := by
    ext x
    simp [genFun3D]
  rwa [hfun] at hsum

/-- Partial derivative `∂h / ∂α₀` of `genFun3D` at an arbitrary point
`(α_handle, α_0, α_cav)`. -/
theorem hasDerivAt_genFun3D_spherical {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ)
    (α_handle α_0 : ℝ) (α_cav : Fin ℓ → ℝ) :
    HasDerivAt (fun x ↦ genFun3D m α_handle x α_cav)
      (- ∑ J : BasisIndex3D j_max ℓ, (J.sphericalCavities : ℝ) * (m J : ℝ) *
        Real.exp (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)))
      α_0 := by
  have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
      HasDerivAt
        (fun x : ℝ ↦ (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * x +
            ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)))
        (-((J.sphericalCavities : ℝ) * (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
            ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))))
        α_0 := by
    intro J _
    have hexp : HasDerivAt
        (fun x : ℝ ↦ -((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * x +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))
        (-(J.sphericalCavities : ℝ)) α_0 := by
      simpa using ((((hasDerivAt_id α_0).const_mul (J.sphericalCavities : ℝ)).const_add
        ((J.handles : ℝ) * α_handle)).add_const
        (∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r)).fun_neg
    refine ((Real.hasDerivAt_exp _).comp α_0 hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
    ring
  have hsum := HasDerivAt.sum hterm
  rw [Finset.sum_neg_distrib] at hsum
  have hfun : (∑ J : BasisIndex3D j_max ℓ, fun x : ℝ ↦ (m J : ℝ) * Real.exp
      (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * x +
        ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * α_cav r))) =
      fun x : ℝ ↦ genFun3D m α_handle x α_cav := by
    ext x
    simp [genFun3D]
  rwa [hfun] at hsum

/-- Partial derivative `∂h / ∂α_{r+1}` of `genFun3D` at an arbitrary point
`(α_handle, α_0, α_cav)`. -/
theorem hasDerivAt_genFun3D_cav {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ)
    (α_handle α_0 : ℝ) (α_cav : Fin ℓ → ℝ) (r : Fin ℓ) :
    HasDerivAt (fun x ↦ genFun3D m α_handle α_0 (Function.update α_cav r x))
      (- ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) *
        Real.exp (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
          ∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * α_cav s)))
      (α_cav r) := by
  have hsum_upd : ∀ (J : BasisIndex3D j_max ℓ) (x : ℝ),
      (∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * Function.update α_cav r x s) =
        (J.multiplyConnectedCavities r : ℝ) * x +
          ∑ s ∈ Finset.univ.erase r, (J.multiplyConnectedCavities s : ℝ) * α_cav s := by
    intro J x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  have hterm : ∀ J ∈ (Finset.univ : Finset (BasisIndex3D j_max ℓ)),
      HasDerivAt
        (fun x : ℝ ↦ (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
            ((J.multiplyConnectedCavities r : ℝ) * x +
              ∑ s ∈ Finset.univ.erase r,
                (J.multiplyConnectedCavities s : ℝ) * α_cav s))))
        (-((J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) * Real.exp
          (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
            ∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * α_cav s))))
        (α_cav r) := by
    intro J _
    have hexp : HasDerivAt
        (fun x : ℝ ↦ -((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
          ((J.multiplyConnectedCavities r : ℝ) * x +
            ∑ s ∈ Finset.univ.erase r, (J.multiplyConnectedCavities s : ℝ) * α_cav s)))
        (-(J.multiplyConnectedCavities r : ℝ)) (α_cav r) := by
      simpa using ((((hasDerivAt_id (α_cav r)).const_mul
        (J.multiplyConnectedCavities r : ℝ)).add_const
        (∑ s ∈ Finset.univ.erase r, (J.multiplyConnectedCavities s : ℝ) * α_cav s)).const_add
        ((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0)).fun_neg
    refine ((Real.hasDerivAt_exp _).comp (α_cav r) hexp |>.const_mul (m J : ℝ)).congr_deriv ?_
    have hsplit := hsum_upd J (α_cav r)
    rw [Function.update_eq_self] at hsplit
    rw [← hsplit]
    ring
  have hsum := HasDerivAt.sum hterm
  rw [Finset.sum_neg_distrib] at hsum
  have hfun : (∑ J : BasisIndex3D j_max ℓ, fun x : ℝ ↦ (m J : ℝ) * Real.exp
      (-((J.handles : ℝ) * α_handle + (J.sphericalCavities : ℝ) * α_0 +
        ((J.multiplyConnectedCavities r : ℝ) * x +
          ∑ s ∈ Finset.univ.erase r,
            (J.multiplyConnectedCavities s : ℝ) * α_cav s)))) =
      fun x : ℝ ↦ genFun3D m α_handle α_0 (Function.update α_cav r x) := by
    ext x
    simp [genFun3D, hsum_upd]
  rwa [hfun] at hsum

/-- **Assembled 3D generating-function identities at `α⃗ = 0` (Section 5, lines 831–836)**:
with the repaired first-order cavity derivatives `- ∑_{n=1}^ℓ n ∂h / ∂α_n`,
`h(0) = b₀`, `- ∂h/∂α_{-1}(0) - ∑_{n=1}^ℓ n ∂h/∂α_n(0) = b₁`,
`- ∂h/∂α₀(0) - ∑_{n=1}^ℓ ∂h/∂α_n(0) = b₂`,
together with `χ = b₀ - b₁ + b₂` and `b_sum = b₀ + b₁ + b₂`. -/
theorem genFun3D_zero_identities {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    let dHandle : ℝ := deriv (fun x ↦ genFun3D m x 0 0) 0
    let dSpherical : ℝ := deriv (fun x ↦ genFun3D m 0 x 0) 0
    let dCav : Fin ℓ → ℝ := fun r ↦ deriv (fun x ↦ genFun3D m 0 0 (Function.update 0 r x)) 0
    let b0Expr : ℝ := genFun3D m 0 0 0
    let b1Expr : ℝ := - dHandle - ∑ r : Fin ℓ, ((r : ℝ) + 1) * dCav r
    let b2Expr : ℝ := - dSpherical - ∑ r : Fin ℓ, dCav r
    b0Expr = (bettiZero3D m : ℝ) ∧
    b1Expr = (bettiOne3D m : ℝ) ∧
    b2Expr = (bettiTwo3D m : ℝ) ∧
    b0Expr - b1Expr + b2Expr = (eulerChar3D m : ℝ) ∧
    b0Expr + b1Expr + b2Expr = (bettiSum3D m : ℝ) := by
  obtain ⟨hdH, hdS, hdC⟩ := hasDerivAt_genFun3D_at_zero m
  have h0 : genFun3D m 0 0 0 = (bettiZero3D m : ℝ) := genFun3D_zero m
  have h1 : - deriv (fun x ↦ genFun3D m x 0 0) 0 -
      ∑ r : Fin ℓ, ((r : ℝ) + 1) * deriv (fun x ↦ genFun3D m 0 0 (Function.update 0 r x)) 0 =
      (bettiOne3D m : ℝ) := by
    rw [hdH.deriv]
    simp_rw [fun r ↦ (hdC r).deriv]
    simp only [neg_neg, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, bettiOne3D, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hrhs :
        ∑ J : BasisIndex3D j_max ℓ,
          ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) *
            (m J : ℝ) =
        (∑ J : BasisIndex3D j_max ℓ, (J.handles : ℝ) * (m J : ℝ)) +
          ∑ r : Fin ℓ, ((r : ℝ) + 1) *
            ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) := by
      have h1' : ∀ J : BasisIndex3D j_max ℓ,
          ((J.handles : ℝ) + ∑ r : Fin ℓ, ((r : ℝ) + 1) * (J.multiplyConnectedCavities r : ℝ)) *
            (m J : ℝ) =
          (J.handles : ℝ) * (m J : ℝ) +
            ∑ r : Fin ℓ, ((r : ℝ) + 1) * ((J.multiplyConnectedCavities r : ℝ) * (m J : ℝ)) := by
        intro J
        rw [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      simp_rw [h1']
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
    exact hrhs.symm
  have h2 : - deriv (fun x ↦ genFun3D m 0 x 0) 0 -
      ∑ r : Fin ℓ, deriv (fun x ↦ genFun3D m 0 0 (Function.update 0 r x)) 0 =
      (bettiTwo3D m : ℝ) := by
    rw [hdS.deriv]
    simp_rw [fun r ↦ (hdC r).deriv]
    simp only [neg_neg, Finset.sum_neg_distrib, sub_neg_eq_add, bettiTwo3D, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_add]
    have hrhs :
        ∑ J : BasisIndex3D j_max ℓ,
          ((J.sphericalCavities : ℝ) + ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) *
            (m J : ℝ) =
        (∑ J : BasisIndex3D j_max ℓ, (J.sphericalCavities : ℝ) * (m J : ℝ)) +
          ∑ r : Fin ℓ,
            ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      calc
        ∑ J : BasisIndex3D j_max ℓ,
            (∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ)) * (m J : ℝ)
          = ∑ J : BasisIndex3D j_max ℓ,
              ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) := by
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ r : Fin ℓ,
              ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) := by
            rw [Finset.sum_comm]
    exact hrhs.symm
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · simp [eulerChar3D, h0, h1, h2]
  · simp [bettiSum3D, h0, h1, h2]

/-- **Limit forms as `α⃗ → 0` for `genFun3D` (Section 5, lines 831–836)**:
`h(α⃗) → b₀`, `- ∂h/∂α_{-1}(α⃗) - ∑_{n=1}^ℓ n ∂h/∂α_n(α⃗) → b₁`,
`- ∂h/∂α₀(α⃗) - ∑_{n=1}^ℓ ∂h/∂α_n(α⃗) → b₂`, together with the `χ` and `b_sum` limits. -/
theorem tendsto_genFun3D_zero {j_max ℓ : ℕ} (m : BasisIndex3D j_max ℓ → ℕ) :
    let b0Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦ genFun3D m p.1 p.2.1 p.2.2
    let b1Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦
      - deriv (fun x ↦ genFun3D m x p.2.1 p.2.2) p.1 -
        ∑ r : Fin ℓ, ((r : ℝ) + 1) *
          deriv (fun x ↦ genFun3D m p.1 p.2.1 (Function.update p.2.2 r x)) (p.2.2 r)
    let b2Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦
      - deriv (fun x ↦ genFun3D m p.1 x p.2.2) p.2.1 -
        ∑ r : Fin ℓ,
          deriv (fun x ↦ genFun3D m p.1 p.2.1 (Function.update p.2.2 r x)) (p.2.2 r)
    Tendsto b0Fun (𝓝 (0, 0, 0)) (𝓝 (bettiZero3D m : ℝ)) ∧
    Tendsto b1Fun (𝓝 (0, 0, 0)) (𝓝 (bettiOne3D m : ℝ)) ∧
    Tendsto b2Fun (𝓝 (0, 0, 0)) (𝓝 (bettiTwo3D m : ℝ)) ∧
    Tendsto (fun p ↦ b0Fun p - b1Fun p + b2Fun p) (𝓝 (0, 0, 0)) (𝓝 (eulerChar3D m : ℝ)) ∧
    Tendsto (fun p ↦ b0Fun p + b1Fun p + b2Fun p) (𝓝 (0, 0, 0)) (𝓝 (bettiSum3D m : ℝ)) := by
  let b0Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦ genFun3D m p.1 p.2.1 p.2.2
  let b1Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦
    - deriv (fun x ↦ genFun3D m x p.2.1 p.2.2) p.1 -
      ∑ r : Fin ℓ, ((r : ℝ) + 1) *
        deriv (fun x ↦ genFun3D m p.1 p.2.1 (Function.update p.2.2 r x)) (p.2.2 r)
  let b2Fun : ℝ × ℝ × (Fin ℓ → ℝ) → ℝ := fun p ↦
    - deriv (fun x ↦ genFun3D m p.1 x p.2.2) p.2.1 -
      ∑ r : Fin ℓ,
        deriv (fun x ↦ genFun3D m p.1 p.2.1 (Function.update p.2.2 r x)) (p.2.2 r)
  have hb0_cont : Continuous b0Fun := by
    dsimp [b0Fun, genFun3D]
    fun_prop
  have hb1_eq : b1Fun = fun p : ℝ × ℝ × (Fin ℓ → ℝ) ↦
      (∑ J : BasisIndex3D j_max ℓ, (J.handles : ℝ) * (m J : ℝ) *
        Real.exp (-((J.handles : ℝ) * p.1 + (J.sphericalCavities : ℝ) * p.2.1 +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * p.2.2 r))) +
      ∑ r : Fin ℓ, ((r : ℝ) + 1) *
        ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) *
          Real.exp (-((J.handles : ℝ) * p.1 + (J.sphericalCavities : ℝ) * p.2.1 +
            ∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * p.2.2 s)) := by
    ext p
    dsimp [b1Fun]
    rw [(hasDerivAt_genFun3D_handle m p.1 p.2.1 p.2.2).deriv]
    simp_rw [fun r ↦ (hasDerivAt_genFun3D_cav m p.1 p.2.1 p.2.2 r).deriv]
    simp only [neg_neg, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hb1_cont : Continuous b1Fun := by
    rw [hb1_eq]
    fun_prop
  have hb2_eq : b2Fun = fun p : ℝ × ℝ × (Fin ℓ → ℝ) ↦
      (∑ J : BasisIndex3D j_max ℓ, (J.sphericalCavities : ℝ) * (m J : ℝ) *
        Real.exp (-((J.handles : ℝ) * p.1 + (J.sphericalCavities : ℝ) * p.2.1 +
          ∑ r : Fin ℓ, (J.multiplyConnectedCavities r : ℝ) * p.2.2 r))) +
      ∑ r : Fin ℓ,
        ∑ J : BasisIndex3D j_max ℓ, (J.multiplyConnectedCavities r : ℝ) * (m J : ℝ) *
          Real.exp (-((J.handles : ℝ) * p.1 + (J.sphericalCavities : ℝ) * p.2.1 +
            ∑ s : Fin ℓ, (J.multiplyConnectedCavities s : ℝ) * p.2.2 s)) := by
    ext p
    dsimp [b2Fun]
    rw [(hasDerivAt_genFun3D_spherical m p.1 p.2.1 p.2.2).deriv]
    simp_rw [fun r ↦ (hasDerivAt_genFun3D_cav m p.1 p.2.1 p.2.2 r).deriv]
    simp only [neg_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hb2_cont : Continuous b2Fun := by
    rw [hb2_eq]
    fun_prop
  have hid := genFun3D_zero_identities m
  have ht0 : Tendsto b0Fun (𝓝 (0, 0, 0)) (𝓝 (bettiZero3D m : ℝ)) := by
    simpa [b0Fun, hid.1] using hb0_cont.tendsto (0, 0, 0)
  have ht1 : Tendsto b1Fun (𝓝 (0, 0, 0)) (𝓝 (bettiOne3D m : ℝ)) := by
    simpa [b1Fun, hid.2.1] using hb1_cont.tendsto (0, 0, 0)
  have ht2 : Tendsto b2Fun (𝓝 (0, 0, 0)) (𝓝 (bettiTwo3D m : ℝ)) := by
    simpa [b2Fun, hid.2.2.1] using hb2_cont.tendsto (0, 0, 0)
  refine ⟨ht0, ht1, ht2, ?_, ?_⟩
  · simpa [eulerChar3D] using (ht0.sub ht1).add ht2
  · simpa [bettiSum3D] using (ht0.add ht1).add ht2

end Papers.arxiv_2507_06255
