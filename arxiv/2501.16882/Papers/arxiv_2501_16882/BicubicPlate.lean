module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bogner–Fox–Schmit Bicubic Finite Element Space

This module formalizes the 16-dimensional Bogner–Fox–Schmit bicubic `Q_3` finite element
polynomial space used for the Kirchhoff plate benchmark in Section 4.2.1 of Burman, Hansbo, and
Larson, *Hybridized Augmented Lagrangian Methods for Contact Problems* (`arXiv:2501.16882v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_16882.bfsMonomial`: monomial basis functions `x_0^a x_1^b` (`a, b < 4`).
* `Papers.arxiv_2501_16882.bfsPolyEval`: linear coefficient evaluation map.
* `Papers.arxiv_2501_16882.bognerFoxSchmitSubmodule`: the `16`-dimensional bicubic `Q_3` space.
* `Papers.arxiv_2501_16882.contDiff_of_mem_bognerFoxSchmitSubmodule`: `C^∞` regularity.
* `Papers.arxiv_2501_16882.bfsPolyEval_injective`,
  `Papers.arxiv_2501_16882.finrank_bognerFoxSchmitSubmodule`: linear independence and exact
  dimension `16`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 4.2.1 (line 746, Bogner–Fox–Schmit plate discretization):
  `bfsMonomial`, `bfsPolyEval`, `bognerFoxSchmitSubmodule`,
  `contDiff_of_mem_bognerFoxSchmitSubmodule`, `bfsPolyEval_injective`,
  `finrank_bognerFoxSchmitSubmodule`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open scoped ContDiff

/-! ### Bogner–Fox–Schmit bicubic `Q_3` finite element polynomial space -/

/-- Monomial basis function `x ↦ x_0^a x_1^b` (`a, b ∈ Fin 4`) of the bicubic `Q_3` space. -/
@[expose]
def bfsMonomial (ab : Fin 4 × Fin 4) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ (ab.1 : ℕ) * (x 1) ^ (ab.2 : ℕ)

/-- Definitional unfolding of `bfsMonomial`. -/
@[simp, grind =]
theorem bfsMonomial_def (ab : Fin 4 × Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    bfsMonomial ab x = (x 0) ^ (ab.1 : ℕ) * (x 1) ^ (ab.2 : ℕ) := rfl

/-- Linear evaluation map `(Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ)`. -/
@[expose]
def bfsPolyEval : (Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun c x := ∑ ab : Fin 4 × Fin 4, c ab * bfsMonomial ab x
  map_add' c₁ c₂ := by funext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by funext x; simp [mul_assoc, Finset.mul_sum]

/-- Bogner–Fox–Schmit planar bicubic `Q_3` polynomial submodule (`dim = 16`). -/
@[expose]
def bognerFoxSchmitSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  LinearMap.range bfsPolyEval

/-- Every polynomial in `bognerFoxSchmitSubmodule` is globally `C^∞`. -/
theorem contDiff_of_mem_bognerFoxSchmitSubmodule {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ bognerFoxSchmitSubmodule) : ContDiff ℝ ∞ p := by
  rcases hp with ⟨c, rfl⟩
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let coord1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
    ∑ ab : Fin 4 × Fin 4, c ab * ((coord0 x) ^ (ab.1 : ℕ) * (coord1 x) ^ (ab.2 : ℕ)))
  exact ContDiff.sum fun ab _ ↦ contDiff_const.mul ((coord0.contDiff.pow _).mul
    (coord1.contDiff.pow _))

/-- Linear independence of the 16 bicubic monomials (`bfsPolyEval` is injective). -/
theorem bfsPolyEval_injective : Function.Injective bfsPolyEval := by
  intro c₁ c₂ h; set d := c₁ - c₂
  have hd : ∀ x : EuclideanSpace ℝ (Fin 2), bfsPolyEval d x = 0 := fun x ↦ by
    have hx := congrFun h x; simp only [d, map_sub, Pi.sub_apply, hx, sub_self]
  let pt (s t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, t]
  have h1D : ∀ v : Fin 4 → ℝ, (∀ s : ℝ, ∑ a : Fin 4, v a * s ^ (a : ℕ) = 0) →
      ∀ a : Fin 4, v a = 0 := fun v hv ↦ by
    have e0 := hv 0; have e1 := hv 1; have em1 := hv (-1); have e2 := hv 2
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl] at e0 e1 em1 e2
    norm_num at e0 e1 em1 e2
    have hv0 : v 0 = 0 := e0
    have hv2 : v 2 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    intro a; fin_cases a
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  funext ⟨a, b⟩
  have hinner : ∀ a' : Fin 4, ∀ t : ℝ, ∑ b' : Fin 4, d (a', b') * t ^ (b' : ℕ) = 0 := fun a' t ↦ by
    refine h1D (fun i ↦ ∑ b' : Fin 4, d (i, b') * t ^ (b' : ℕ)) (fun s ↦ ?_) a'
    have hpt := hd (pt s t)
    simp only [bfsPolyEval, bfsMonomial, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
      pt, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul] at hpt ⊢
    convert hpt using 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact sub_eq_zero.mp (h1D (fun b' ↦ d (a, b')) (hinner a) b)

/-- Exact dimension `dim(Q_3) = 16` of the Bogner–Fox–Schmit bicubic space. -/
theorem finrank_bognerFoxSchmitSubmodule : Module.finrank ℝ bognerFoxSchmitSubmodule = 16 := by
  rw [bognerFoxSchmitSubmodule, LinearMap.finrank_range_of_inj bfsPolyEval_injective,
    Module.finrank_pi]; decide

end Papers.arxiv_2501_16882
