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

public import Papers.arxiv_2512_07373.PentagonExamples

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Figure 3.2 and 3D Simplex Separation Helpers (Section 3.1)

Formalization of Figure 3.2 together with shared 3D
simplex affine-independence and supporting-hyperplane lemmas used for Figure 3.3
(`OctahedronExample`) and the $d = 3$ Lemma 3.6 counterexample (`Lemma36Counterexample`) from
Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`), proved completely under standard Lean axioms.

## Main declarations

- **3D simplex and separation helpers**:
  `det3`, `affineIndependent_quad_of_det3_ne_zero`, `not_affineIndependent_quad_of_eq_sum`,
  `mem_interior_supportHull_quad_of_pos_weights`, `supportHull_quad_subset_dot_le`, and
  `supportHull_quad_subset_dot_ge`.
- **Figure 3.2 (`main.tex:1341-1392`)**:
  `pentagonCorrSimplices`, `pentagonCorrCell`, `pentagonCorrNegSupport`,
  `pentagonCorrCell_mem_topRegularCells`, `pentagonCorrCell_unique`,
  `isNonseparable_pentagon_corr`, and `simplexCorrespondence_pentagon_corr`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`).

- Figure 3.2 & Lemma 3.5 (`main.tex:1341-1392`): simplex correspondence map
  $\varphi_{\Delta_1}(a_2) = \Delta_2$, $\varphi_{\Delta_1}(a_5) = \Delta_3$.
-/

public section

open Set Filter Topology
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. 3D simplex and separation helpers -/

section Dim3Helpers

private lemma sum_coe_quad {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (f : ↥({a, b, c, d} : Finset α) → M) :
    ∑ x : ↥({a, b, c, d} : Finset α), f x =
      f ⟨a, by simp⟩ + f ⟨b, by simp⟩ + f ⟨c, by simp⟩ + f ⟨d, by simp⟩ := by
  let g : α → M := fun y ↦ if hy : y ∈ ({a, b, c, d} : Finset α) then f ⟨y, hy⟩ else 0
  have heq :
      ∑ x : ↥({a, b, c, d} : Finset α), f x = ∑ y ∈ ({a, b, c, d} : Finset α), g y := by
    rw [← Finset.sum_coe_sort ({a, b, c, d} : Finset α)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [g, x.2, ↓reduceDIte]
  rw [heq, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  simp only [g, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceDIte]
  abel

/-- Determinant of three vectors in $\mathbb{R}^3$. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

theorem det3_def (u v w : Fin 3 → ℝ) :
    det3 u v w = u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by rfl

/-- Four points in $\mathbb{R}^3$ with nonzero edge determinant are affinely independent. -/
lemma affineIndependent_quad_of_det3_ne_zero {v₀ v₁ v₂ v₃ : Fin 3 → ℝ}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0) :
    AffineIndependent ℝ
      (Subtype.val : ↥({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) := by
  have h01 : v₀ ≠ v₁ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h02 : v₀ ≠ v₂ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h03 : v₀ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h12 : v₁ ≠ v₂ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  have h13 : v₁ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  have h23 : v₂ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb x
  rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum] at hw_comb
  rw [sum_coe_quad h01 h02 h03 h12 h13 h23] at hw_sum hw_comb
  let w₀ := w ⟨v₀, by simp⟩; let w₁ := w ⟨v₁, by simp⟩
  let w₂ := w ⟨v₂, by simp⟩; let w₃ := w ⟨v₃, by simp⟩
  let u₁ := v₁ - v₀; let u₂ := v₂ - v₀; let u₃ := v₃ - v₀
  have hcoord (k : Fin 3) : w₁ * u₁ k + w₂ * u₂ k + w₃ * u₃ k = 0 := by
    have hk := congrFun hw_comb k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    change w₀ * v₀ k + w₁ * v₁ k + w₂ * v₂ k + w₃ * v₃ k = 0 at hk
    have hw_eq : w₀ + w₁ + w₂ + w₃ = 0 := hw_sum
    dsimp [u₁, u₂, u₃]
    linear_combination hk - v₀ k * hw_eq
  have e0 := hcoord 0; have e1 := hcoord 1; have e2 := hcoord 2
  have hw1_det : w₁ * det3 u₁ u₂ u₃ = 0 := by
    rw [det3_def]
    linear_combination (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) * e0 -
      (u₂ 0 * u₃ 2 - u₂ 2 * u₃ 0) * e1 + (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0) * e2
  have hw2_det : w₂ * det3 u₁ u₂ u₃ = 0 := by
    rw [det3_def]
    linear_combination -(u₁ 1 * u₃ 2 - u₁ 2 * u₃ 1) * e0 +
      (u₁ 0 * u₃ 2 - u₁ 2 * u₃ 0) * e1 - (u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0) * e2
  have hw3_det : w₃ * det3 u₁ u₂ u₃ = 0 := by
    rw [det3_def]
    linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * e0 -
      (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * e1 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * e2
  have h₁ : w₁ = 0 := (mul_eq_zero.mp hw1_det).resolve_right hdet
  have h₂ : w₂ = 0 := (mul_eq_zero.mp hw2_det).resolve_right hdet
  have h₃ : w₃ = 0 := (mul_eq_zero.mp hw3_det).resolve_right hdet
  have h₀ : w₀ = 0 := by
    have hs : w₀ + w₁ + w₂ + w₃ = 0 := hw_sum
    linarith
  rcases x with ⟨y, hy⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- Four distinct points satisfying `a + b = c + d` are affinely dependent. -/
lemma not_affineIndependent_quad_of_eq_sum {a b c d : Fin 3 → ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : a + b = c + d) :
    ¬ AffineIndependent ℝ
      (Subtype.val : ↥({a, b, c, d} : Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) := by
  intro haff
  rw [affineIndependent_iff_of_fintype] at haff
  let w : ↥({a, b, c, d} : Finset (Fin 3 → ℝ)) → ℝ :=
    fun x ↦ if x.1 = a ∨ x.1 = b then 1 else -1
  have hw_sum : Finset.univ.sum w = 0 := by
    rw [sum_coe_quad hab hac had hbc hbd hcd]
    simp only [↓reduceIte, true_or, or_true, hac.symm, hbc.symm, had.symm, hbd.symm, or_self]
    ring
  have hw_comb : Finset.univ.weightedVSub Subtype.val w = 0 := by
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum,
      sum_coe_quad hab hac had hbc hbd hcd]
    simp only [w, ↓reduceIte, true_or, or_true, hac.symm, hbc.symm, had.symm, hbd.symm, or_self,
      one_smul, neg_smul]
    ext i
    have hi := congrFun heq i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have h0 := haff w hw_sum hw_comb ⟨a, by simp⟩
  simp [w] at h0

/-- A strictly positive barycentric combination of four non-coplanar vertices lies in the
interior of their convex hull. -/
lemma mem_interior_supportHull_quad_of_pos_weights {v₀ v₁ v₂ v₃ p : Fin 3 → ℝ}
    (hdet : det3 (v₁ - v₀) (v₂ - v₀) (v₃ - v₀) ≠ 0)
    {w₀ w₁ w₂ w₃ : ℝ} (hw0 : 0 < w₀) (hw1 : 0 < w₁) (hw2 : 0 < w₂) (hw3 : 0 < w₃)
    (hsum : w₀ + w₁ + w₂ + w₃ = 1) (hcomb : w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃ = p) :
    p ∈ interior (supportHull {v₀, v₁, v₂, v₃}) := by
  have h01 : v₀ ≠ v₁ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h02 : v₀ ≠ v₂ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h03 : v₀ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def])
  have h12 : v₁ ≠ v₂ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  have h13 : v₁ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  have h23 : v₂ ≠ v₃ := fun h ↦ hdet (by subst h; simp [det3_def]; ring)
  have haff := affineIndependent_quad_of_det3_ne_zero hdet
  have hcard : ({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdim : Convex.affineDim (supportHull ({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ))) = 3 := by
    rw [← supportDim_def, supportDim_eq_affineDim_coe, Convex.affineDim_def,
      ← show Set.range (Subtype.val : ↥({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) =
        (({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) : Set _) from Subtype.range_coe]
    exact haff.finrank_vectorSpan (n := 3) (by simp [hcard])
  rw [interior_eq_intrinsicInterior_local ⟨v₀, subset_supportHull _ (by simp)⟩ hdim,
    supportHull_def,
    ← show Set.range (Subtype.val : ↥({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) → (Fin 3 → ℝ)) =
      (({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) : Set _) from Subtype.range_coe,
    AffineIndependent.mem_intrinsicInterior_convexHull_iff haff]
  let w : ↥({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)) → ℝ := fun v ↦
    if v.1 = v₀ then w₀ else if v.1 = v₁ then w₁ else if v.1 = v₂ then w₂ else w₃
  have hw_sum : ∑ v : ↥({v₀, v₁, v₂, v₃} : Finset (Fin 3 → ℝ)), w v = 1 := by
    rw [sum_coe_quad h01 h02 h03 h12 h13 h23]
    dsimp only [w]
    simp only [↓reduceIte, h01.symm, h02.symm, h12.symm, h03.symm, h13.symm, h23.symm]
    exact hsum
  refine ⟨w, fun v ↦ by dsimp [w]; split_ifs <;> assumption, hw_sum, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum,
    sum_coe_quad h01 h02 h03 h12 h13 h23]
  dsimp only [w]
  simp only [↓reduceIte, h01.symm, h02.symm, h12.symm, h03.symm, h13.symm, h23.symm]
  exact hcomb

private lemma dot_le_convex {n : ℕ} (u : Fin n → ℝ) (α : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ∑ i : Fin n, x i * u i ≤ α} := fun x hx y hy a b ha hb hab ↦ by
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hexp : (∑ i : Fin n, (a * x i + b * y i) * u i) =
      a * (∑ i : Fin n, x i * u i) + b * (∑ i : Fin n, y i * u i) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : a * ∑ i : Fin n, x i * u i ≤ a * α := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * ∑ i : Fin n, y i * u i ≤ b * α := mul_le_mul_of_nonneg_left hy hb
  linarith [show a * α + b * α = α by linear_combination α * hab]

private lemma dot_ge_convex {n : ℕ} (u : Fin n → ℝ) (α : ℝ) :
    Convex ℝ {x : Fin n → ℝ | α ≤ ∑ i : Fin n, x i * u i} := fun x hx y hy a b ha hb hab ↦ by
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hexp : (∑ i : Fin n, (a * x i + b * y i) * u i) =
      a * (∑ i : Fin n, x i * u i) + b * (∑ i : Fin n, y i * u i) := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : a * α ≤ a * ∑ i : Fin n, x i * u i := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * α ≤ b * ∑ i : Fin n, y i * u i := mul_le_mul_of_nonneg_left hy hb
  linarith [show a * α + b * α = α by linear_combination α * hab]

/-- Linear upper bound on a 4-vertex convex hull from its four vertices. -/
lemma supportHull_quad_subset_dot_le {v₀ v₁ v₂ v₃ u : Fin 3 → ℝ} {α : ℝ}
    (h0 : ∑ i : Fin 3, v₀ i * u i ≤ α) (h1 : ∑ i : Fin 3, v₁ i * u i ≤ α)
    (h2 : ∑ i : Fin 3, v₂ i * u i ≤ α) (h3 : ∑ i : Fin 3, v₃ i * u i ≤ α) :
    ∀ x ∈ supportHull {v₀, v₁, v₂, v₃}, ∑ i : Fin 3, x i * u i ≤ α := by
  rw [supportHull_def]
  exact convexHull_min (fun z hz ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> assumption) (dot_le_convex u α)

/-- Linear lower bound on a 4-vertex convex hull from its four vertices. -/
lemma supportHull_quad_subset_dot_ge {v₀ v₁ v₂ v₃ u : Fin 3 → ℝ} {α : ℝ}
    (h0 : α ≤ ∑ i : Fin 3, v₀ i * u i) (h1 : α ≤ ∑ i : Fin 3, v₁ i * u i)
    (h2 : α ≤ ∑ i : Fin 3, v₂ i * u i) (h3 : α ≤ ∑ i : Fin 3, v₃ i * u i) :
    ∀ y ∈ supportHull {v₀, v₁, v₂, v₃}, α ≤ ∑ i : Fin 3, y i * u i := by
  rw [supportHull_def]
  exact convexHull_min (fun z hz ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> assumption) (dot_ge_convex u α)

end Dim3Helpers

/-! ### 2. Figure 3.2: Simplex correspondence example on the regular pentagon -/

section Fig32

/-- The 3 simplices $\Delta_1 = \{0, 2, 3\}$, $\Delta_2 = \{1, 2, 3\}$, $\Delta_3 = \{2, 3, 4\}$
forming the chamber $D$ in Figure 3.2 (`main.tex:1352-1390`). -/
noncomputable def pentagonCorrSimplices : Finset (Set (Fin 2 → ℝ)) :=
  {pentagonTri 0 2 3, pentagonTri 1 2 3, pentagonTri 2 3 4}

theorem pentagonCorrSimplices_def :
    pentagonCorrSimplices = {pentagonTri 0 2 3, pentagonTri 1 2 3, pentagonTri 2 3 4} := by rfl

/-- Regular pentagon chamber $D = \Delta_1 \cap \Delta_2 \cap \Delta_3$ from Figure 3.2
(`main.tex:1368`). -/
noncomputable def pentagonCorrCell : Set (Fin 2 → ℝ) :=
  ⋂ Δ ∈ pentagonCorrSimplices, Δ

theorem pentagonCorrCell_def :
    pentagonCorrCell = ⋂ Δ ∈ pentagonCorrSimplices, Δ := by rfl

/-- Negative support $\mathcal{A}_- = \{(-0.22, -0.55), (0.22, -0.55)\}$ from Figure 3.2
(`main.tex:1364-1365`). -/
noncomputable def pentagonCorrNegSupport : Finset (Fin 2 → ℝ) :=
  {![-(22 / 100), -(55 / 100)], ![22 / 100, -(55 / 100)]}

theorem pentagonCorrNegSupport_def :
    pentagonCorrNegSupport = {![-(22 / 100), -(55 / 100)], ![22 / 100, -(55 / 100)]} := by rfl

private lemma pentagonCorr_pt_in_interior {x : ℝ} (hx : x = -(22 / 100) ∨ x = 22 / 100) :
    (![x, -(55 / 100)] : Fin 2 → ℝ) ∈ ⋂ Δ ∈ pentagonCorrSimplices, interior Δ := by
  obtain ⟨hl, hu⟩ := sqrt5_bounds
  obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have htri (i j k : Fin 5) (hij : i < j) (hjk : j < k)
      (h1 : cross2 (pentagonVertex i) (pentagonVertex j) ![x, -(55 / 100)] < 0)
      (h2 : cross2 (pentagonVertex j) (pentagonVertex k) ![x, -(55 / 100)] < 0)
      (h3 : cross2 (pentagonVertex k) (pentagonVertex i) ![x, -(55 / 100)] < 0) :
      (![x, -(55 / 100)] : Fin 2 → ℝ) ∈ interior (pentagonTri i j k) := by
    rw [pentagonTri_def]
    exact mem_interior_supportHull_triple_of_cross2_neg (cross2_pentagonVertex_neg hij hjk) h1 h2 h3
  rw [mem_iInter₂]
  intro Δ hΔ
  simp only [pentagonCorrSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with rfl | rfl | rfl
  · refine htri 0 2 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;> nlinarith
  · refine htri 1 2 3 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;>
          · generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
            ring_nf; (try simp only [hsq5]); nlinarith
  · refine htri 2 3 4 (by decide) (by decide) ?_ ?_ ?_ <;>
      · simp only [cross2_def, pentagonVertex_two, pentagonVertex_three, pentagonVertex_four,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with rfl | rfl <;>
          · generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
            ring_nf; (try simp only [hsq5]); nlinarith

/-- **Figure 3.2 (`main.tex:1341-1392`)**: the chamber
`pentagonCorrCell` belongs to `topRegularCells pentagonPosSupport` with containing simplices
`{pentagonTri 0 2 3, pentagonTri 1 2 3, pentagonTri 2 3 4}`, under standard Lean axioms. -/
theorem pentagonCorrCell_mem_topRegularCells :
    pentagonCorrCell ∈ topRegularCells pentagonPosSupport ∧
      containingSimplices pentagonPosSupport pentagonCorrCell = pentagonCorrSimplices := by
  have hSsub : pentagonCorrSimplices ⊆ dSimplices pentagonPosSupport := by
    intro Δ hΔ
    simp only [pentagonCorrSimplices_def, Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl | rfl <;> exact pentagonTri_mem_dSimplices (by decide) (by decide)
  refine topRegularCell_of_simplex_set (by simp [pentagonCorrSimplices_def]) hSsub
    supportDim_pentagonPosSupport (pentagonCorr_pt_in_interior (Or.inl rfl)) fun Δ hΔ hnot ↦ ?_
  rw [dSimplices_pentagonPosSupport_eq, Finset.mem_image] at hΔ
  obtain ⟨T, hT, rfl⟩ := hΔ
  obtain ⟨i, j, k, hij, hjk, rfl⟩ := mem_pentagonIndexTriples_iff hT
  have himg : ({i, j, k} : Finset (Fin 5)).image pentagonVertex =
      {pentagonVertex i, pentagonVertex j, pentagonVertex k} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg] at hnot ⊢
  obtain ⟨hl, hu⟩ := sqrt5_bounds; obtain ⟨hsl, hsu⟩ := sin_pi_div_five_bounds
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hssq : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := sin_pi_div_five_sq
  have hsep_chord_opp (u w : Fin 5) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonCorrSimplices)
      (hΓc : ∀ x ∈ Γ, 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) x)
      (hva : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex i) ≤ 0)
      (hvb : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex j) ≤ 0)
      (hvc : cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex k) ≤ 0) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ pentagonCorrCell, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign_opp (pentagonVertex_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) cross2_le_convex hy
  have hsep_chord (u w : Fin 5) (huw : u ≠ w) (Γ : Set (Fin 2 → ℝ))
      (hΓ : Γ ∈ pentagonCorrSimplices)
      (hΓc : ∀ x ∈ Γ, cross2 (pentagonVertex u) (pentagonVertex w) x ≤ 0)
      (hva : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex i))
      (hvb : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex j))
      (hvc : 0 ≤ cross2 (pentagonVertex u) (pentagonVertex w) (pentagonVertex k)) :
      ∃ (v : Fin 2 → ℝ) (α : ℝ), v ≠ 0 ∧
        (∀ x ∈ pentagonCorrCell, ∑ l, x l * v l ≤ α) ∧
        (∀ y ∈ supportHull {pentagonVertex i, pentagonVertex j, pentagonVertex k},
          α ≤ ∑ l, y l * v l) := by
    refine sep_of_cross2_sign (pentagonVertex_injective.ne huw)
      (fun x hx ↦ hΓc x (mem_iInter₂.mp hx Γ hΓ)) fun y hy ↦ ?_
    rw [supportHull_def] at hy
    exact convexHull_min (fun z hz ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) cross2_ge_convex hy
  rcases fin5_lt3_cases hij hjk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine hsep_chord 0 2 (by decide) (pentagonTri 0 2 3)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      exact ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))).mp hx).1
    all_goals simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · refine hsep_chord_opp 1 3 (by decide) (pentagonTri 1 2 3)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide))).mp hx).2.2
      rw [cross2_def] at hx' ⊢; linarith
    all_goals
      simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_three,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith
  · refine hsep_chord_opp 1 4 (by decide) (pentagonTri 1 2 3)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def, supportHull_def] at hx
      refine convexHull_min (fun z hz ↦ ?_) cross2_ge_convex hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
      rcases hz with rfl | rfl | rfl <;>
        · simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_three,
            pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]
          generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
          ring_nf; (try simp only [hsq5]); nlinarith
    all_goals
      simp only [cross2_def, pentagonVertex_zero, pentagonVertex_one, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith
  · exact absurd (by simp [pentagonCorrSimplices_def, pentagonTri_def]) hnot
  · refine hsep_chord_opp 2 4 (by decide) (pentagonTri 2 3 4)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (2 : Fin 5) < 3) (by decide))).mp hx).2.2
      rw [cross2_def] at hx' ⊢; linarith
    all_goals
      simp only [cross2_def, pentagonVertex_zero, pentagonVertex_two, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith
  · refine hsep_chord_opp 0 3 (by decide) (pentagonTri 0 2 3)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (0 : Fin 5) < 2) (by decide))).mp hx).2.2
      rw [cross2_def] at hx' ⊢; linarith
    all_goals simp only [cross2_def, pentagonVertex_zero, pentagonVertex_three,
      pentagonVertex_four, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · exact absurd (by simp [pentagonCorrSimplices_def, pentagonTri_def]) hnot
  · refine hsep_chord_opp 2 4 (by decide) (pentagonTri 2 3 4)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (2 : Fin 5) < 3) (by decide))).mp hx).2.2
      rw [cross2_def] at hx' ⊢; linarith
    all_goals
      simp only [cross2_def, pentagonVertex_one, pentagonVertex_two, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith
  · refine hsep_chord_opp 1 3 (by decide) (pentagonTri 1 2 3)
      (by simp [pentagonCorrSimplices_def]) ?_ ?_ ?_ ?_
    · intro x hx
      rw [pentagonTri_def] at hx
      have hx' := ((mem_supportHull_triple_iff_of_cross2_neg
        (cross2_pentagonVertex_neg (by decide : (1 : Fin 5) < 2) (by decide))).mp hx).2.2
      rw [cross2_def] at hx' ⊢; linarith
    all_goals
      simp only [cross2_def, pentagonVertex_one, pentagonVertex_three, pentagonVertex_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      generalize Real.sin (Real.pi / 5) = S at hsl hsu ⊢
      ring_nf; (try simp only [hsq5]); nlinarith
  · exact absurd (by simp [pentagonCorrSimplices_def, pentagonTri_def]) hnot

/-- **Figure 3.2 uniqueness**: `pentagonCorrCell` is the unique top-dimensional cell in
`topRegularCells pentagonPosSupport` containing `pentagonCorrNegSupport`, under standard Lean
axioms. -/
theorem pentagonCorrCell_unique :
    ∀ D ∈ topRegularCells pentagonPosSupport,
      (pentagonCorrNegSupport : Set (Fin 2 → ℝ)) ⊆ D → D = pentagonCorrCell := by
  intro D hD hsub
  by_contra hne
  have hp1_int : (![-(22 / 100), -(55 / 100)] : Fin 2 → ℝ) ∈ interior pentagonCorrCell := by
    have hp := pentagonCorr_pt_in_interior (Or.inl rfl)
    have hsub_int : (⋂ Δ ∈ pentagonCorrSimplices, interior Δ) ⊆ pentagonCorrCell := by
      rw [pentagonCorrCell_def]
      exact fun y hy ↦ mem_iInter₂.mpr fun Δ hΔ ↦ interior_subset (mem_iInter₂.mp hy Δ hΔ)
    exact interior_maximal hsub_int (isOpen_biInter_finset fun _ _ ↦ isOpen_interior) hp
  have hp1_D : (![-(22 / 100), -(55 / 100)] : Fin 2 → ℝ) ∈ D :=
    hsub (by simp [pentagonCorrNegSupport_def])
  obtain ⟨hDconv, hDne, _, hDdim, _, _⟩ := mem_topRegularCells_iff_simplex_chamber.mp hD
  have hDpoly :=
    (isPolyhedralSubdivision_commonRegularRefinement pentagonPosSupport).isPolytope_of_mem
      (mem_topRegularCells_iff.mp hD).1
  have hDint_eq : interior D = intrinsicInterior ℝ D :=
    interior_eq_intrinsicInterior_local hDne (hDdim.trans supportDim_pentagonPosSupport)
  have hp1_cl : (![-(22 / 100), -(55 / 100)] : Fin 2 → ℝ) ∈ closure (interior D) := by
    rw [hDint_eq, Convex.closure_intrinsicInterior_eq_of_isClosed hDconv hDpoly.isCompact.isClosed]
    exact hp1_D
  obtain ⟨z, hz_intC, hz_intD⟩ := mem_closure_iff.mp hp1_cl (interior pentagonCorrCell)
    isOpen_interior hp1_int
  have hCint_eq : interior pentagonCorrCell = intrinsicInterior ℝ pentagonCorrCell := by
    have hCdim := (mem_topRegularCells_iff_simplex_chamber.mp
      pentagonCorrCell_mem_topRegularCells.1).2.2.2.1.trans supportDim_pentagonPosSupport
    exact interior_eq_intrinsicInterior_local
      ⟨![-(22 / 100), -(55 / 100)], interior_subset hp1_int⟩ hCdim
  exact Set.disjoint_left.mp
    ((isPolyhedralSubdivision_commonRegularRefinement pentagonPosSupport).disjoint_intrinsicInterior
      (mem_topRegularCells_iff.mp hD).1
      (mem_topRegularCells_iff.mp pentagonCorrCell_mem_topRegularCells.1).1 hne)
    (hDint_eq ▸ hz_intD) (hCint_eq ▸ hz_intC)

/-- **Figure 3.2 (nonseparability)**: the pair
`(pentagonPosSupport, pentagonCorrNegSupport)` is nonseparable, under standard Lean axioms. -/
theorem isNonseparable_pentagon_corr :
    IsNonseparable pentagonPosSupport pentagonCorrNegSupport := by
  have hp_not {q : Fin 2 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 < 1) : q ∉ pentagonPosSupport := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_pentagonPosSupport_iff.mp h
    have hsq := pentagonVertex_norm_sq i; rw [hi] at hsq; linarith
  have hp_hull {x : ℝ} (hx : x = -(22 / 100) ∨ x = 22 / 100) :
      (![x, -(55 / 100)] : Fin 2 → ℝ) ∈ supportHull pentagonPosSupport :=
    pentagonTri_subset_posSupport 0 2 3 (interior_subset (mem_iInter₂.mp
      (pentagonCorr_pt_in_interior hx) (pentagonTri 0 2 3)
      (by simp [pentagonCorrSimplices_def])))
  refine isNonseparable_iff.mpr ⟨Finset.disjoint_right.mpr fun b hb ↦ ?_, fun b hb ↦ ?_,
    pentagonCorrCell, pentagonCorrCell_mem_topRegularCells.1, fun b hb ↦ ?_⟩
  · rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hp_not (by norm_num)
    · rw [Finset.mem_singleton.mp hb]; exact hp_not (by norm_num)
  · simp only [pentagonCorrNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact hp_hull (Or.inl rfl)
    · exact hp_hull (Or.inr rfl)
  · simp only [pentagonCorrNegSupport_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · rw [pentagonCorrCell_def]
      exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (pentagonCorr_pt_in_interior (Or.inl rfl)) Δ hΔ)
    · rw [pentagonCorrCell_def]
      exact mem_iInter₂.mpr fun Δ hΔ ↦
        interior_subset (mem_iInter₂.mp (pentagonCorr_pt_in_interior (Or.inr rfl)) Δ hΔ)

/-- **Figure 3.2 caption (`main.tex:1389-1390`)**: for $\Delta_1 = \mathrm{conv}\{v_0, v_2, v_3\}$
and shared edge $\Gamma = \mathrm{conv}\{v_2, v_3\}$, the Lemma 3.5 correspondence $\varphi_1$ maps
$v_1 \mapsto \Delta_2 = \mathrm{conv}\{v_1, v_2, v_3\}$ and
$v_4 \mapsto \Delta_3 = \mathrm{conv}\{v_2, v_3, v_4\}$, under standard Lean axioms. -/
theorem simplexCorrespondence_pentagon_corr :
    let hD := pentagonCorrCell_mem_topRegularCells.1
    let hΔ₁ : pentagonTri 0 2 3 ∈ containingSimplices pentagonPosSupport pentagonCorrCell := by
      rw [pentagonCorrCell_mem_topRegularCells.2]; simp [pentagonCorrSimplices_def]
    let hnot₁ : pentagonVertex 1 ∈
        pentagonPosSupport \ polytopeVerticesFinset (pentagonTri 0 2 3) :=
      Finset.mem_sdiff.mpr ⟨mem_pentagonPosSupport_iff.mpr ⟨1, rfl⟩, fun hm ↦ by
        rw [mem_polytopeVerticesFinset_iff_of_isPolytope
            (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ₁).1),
          pentagonTri_def, polytopeVertices_supportHull_of_affineIndependent
            (pentagonTri_affineIndependent (by decide : (0 : Fin 5) < 2) (by decide))] at hm
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd (pentagonVertex_injective h) (by decide)
        · exact absurd (pentagonVertex_injective h) (by decide)
        · exact absurd (pentagonVertex_injective h) (by decide)⟩
    let hnot₄ : pentagonVertex 4 ∈
        pentagonPosSupport \ polytopeVerticesFinset (pentagonTri 0 2 3) :=
      Finset.mem_sdiff.mpr ⟨mem_pentagonPosSupport_iff.mpr ⟨4, rfl⟩, fun hm ↦ by
        rw [mem_polytopeVerticesFinset_iff_of_isPolytope
            (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ₁).1),
          pentagonTri_def, polytopeVertices_supportHull_of_affineIndependent
            (pentagonTri_affineIndependent (by decide : (0 : Fin 5) < 2) (by decide))] at hm
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd (pentagonVertex_injective h) (by decide)
        · exact absurd (pentagonVertex_injective h) (by decide)
        · exact absurd (pentagonVertex_injective h) (by decide)⟩
    (simplexCorrespondence hD hΔ₁ ⟨pentagonVertex 1, hnot₁⟩ : Set (Fin 2 → ℝ)) =
        pentagonTri 1 2 3 ∧
      (simplexCorrespondence hD hΔ₁ ⟨pentagonVertex 4, hnot₄⟩ : Set (Fin 2 → ℝ)) =
        pentagonTri 2 3 4 := by
  classical
  intro hD hΔ₁ hnot₁ hnot₄
  let V : Finset (Fin 2 → ℝ) := {pentagonVertex 0, pentagonVertex 2, pentagonVertex 3}
  have hVaff :=
    pentagonTri_affineIndependent (by decide : (0 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3)
  have hVcard : V.card = 3 := by
    rw [Finset.card_insert_of_notMem (by
        simp [pentagonVertex_injective.ne (by decide : (0 : Fin 5) ≠ 2),
          pentagonVertex_injective.ne (by decide : (0 : Fin 5) ≠ 3)]),
      Finset.card_insert_of_notMem (by
        simp [pentagonVertex_injective.ne (by decide : (2 : Fin 5) ≠ 3)]),
      Finset.card_singleton]
  let Γ : Set (Fin 2 → ℝ) := supportHull {pentagonVertex 2, pentagonVertex 3}
  have hΓ_eq : Γ = supportHull (V.erase (pentagonVertex 0)) := by
    dsimp [Γ]
    congr 1; ext x
    simp only [V, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨pentagonVertex_injective.ne (by decide), Or.inr (Or.inl rfl)⟩
      · exact ⟨pentagonVertex_injective.ne (by decide), Or.inr (Or.inr rfl)⟩
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hΓ_fac : Convex.IsFacet (pentagonTri 0 2 3) Γ := by
    rw [pentagonTri_def, hΓ_eq]
    exact isFacet_supportHull_erase hVaff (by rw [hVcard]; decide) (by simp)
  have hcone (i : Fin 5) : convexHull ℝ (Γ ∪ {pentagonVertex i}) =
      supportHull {pentagonVertex i, pentagonVertex 2, pentagonVertex 3} := by
    dsimp [Γ]
    rw [supportHull_def, supportHull_def]
    refine Subset.antisymm (convexHull_min (Set.union_subset
      (convexHull_mono fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        tauto)
      (Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ (by simp)))) (convex_convexHull ℝ _))
      (convexHull_mono fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (subset_convexHull ℝ _ (by simp))
        · exact Or.inl (subset_convexHull ℝ _ (by simp)))
  have htri123 : supportHull {pentagonVertex 1, pentagonVertex 2, pentagonVertex 3} =
      pentagonTri 1 2 3 := by rw [pentagonTri_def]
  have htri234 : supportHull {pentagonVertex 4, pentagonVertex 2, pentagonVertex 3} =
      pentagonTri 2 3 4 := by
    rw [pentagonTri_def, supportHull_def, supportHull_def]; congr 2; ext x; simp; tauto
  constructor
  · have ha₁ : pentagonVertex 1 ∈ pentagonPosSupport := mem_pentagonPosSupport_iff.mpr ⟨1, rfl⟩
    have ha₁_not : pentagonVertex 1 ∉ polytopeVertices (pentagonTri 0 2 3) := by
      rw [← mem_polytopeVerticesFinset_iff_of_isPolytope
        (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ₁).1)]
      exact (Finset.mem_sdiff.mp hnot₁).2
    have hmem123 : convexHull ℝ (Γ ∪ {pentagonVertex 1}) ∈
        containingSimplices pentagonPosSupport pentagonCorrCell := by
      rw [hcone 1, htri123, pentagonCorrCell_mem_topRegularCells.2]
      simp [pentagonCorrSimplices_def]
    have hfac_eq : simplexCorrespondenceFacet hD hΔ₁ ha₁ ha₁_not = Γ :=
      (existsUnique_facet_cone_mem_containingSimplices hD hΔ₁ ha₁ ha₁_not).unique
        ⟨isFacet_simplexCorrespondenceFacet hD hΔ₁ ha₁ ha₁_not,
         convexHull_simplexCorrespondenceFacet_mem_containingSimplices hD hΔ₁ ha₁ ha₁_not⟩
        ⟨hΓ_fac, hmem123⟩
    rw [(simplexCorrespondence_spec hD hΔ₁ ⟨pentagonVertex 1, hnot₁⟩).1, hfac_eq,
      hcone 1, htri123]
  · have ha₄ : pentagonVertex 4 ∈ pentagonPosSupport := mem_pentagonPosSupport_iff.mpr ⟨4, rfl⟩
    have ha₄_not : pentagonVertex 4 ∉ polytopeVertices (pentagonTri 0 2 3) := by
      rw [← mem_polytopeVerticesFinset_iff_of_isPolytope
        (isPolytope_of_mem_dSimplices (mem_containingSimplices_iff.mp hΔ₁).1)]
      exact (Finset.mem_sdiff.mp hnot₄).2
    have hmem234 : convexHull ℝ (Γ ∪ {pentagonVertex 4}) ∈
        containingSimplices pentagonPosSupport pentagonCorrCell := by
      rw [hcone 4, htri234, pentagonCorrCell_mem_topRegularCells.2]
      simp [pentagonCorrSimplices_def]
    have hfac_eq : simplexCorrespondenceFacet hD hΔ₁ ha₄ ha₄_not = Γ :=
      (existsUnique_facet_cone_mem_containingSimplices hD hΔ₁ ha₄ ha₄_not).unique
        ⟨isFacet_simplexCorrespondenceFacet hD hΔ₁ ha₄ ha₄_not,
         convexHull_simplexCorrespondenceFacet_mem_containingSimplices hD hΔ₁ ha₄ ha₄_not⟩
        ⟨hΓ_fac, hmem234⟩
    rw [(simplexCorrespondence_spec hD hΔ₁ ⟨pentagonVertex 4, hnot₄⟩).1, hfac_eq,
      hcone 4, htri234]

end Fig32

end Papers.arxiv_2512_07373
