module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kazimierz Chomicz, Miłosz Płatek, Konstanty Smolira, Dylan Wyrzykowski, "A Family of Eight-Point
Conics Associated with the Cyclic Quadrilateral", arXiv:2511.13298 (v1),
https://arxiv.org/abs/2511.13298. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_13298.Defs
public import Papers.arxiv_2511_13298.BarycentricTools
public import Papers.arxiv_2511_13298.ProjectivePrelims

/-!
# Algebraic Pencil Projectivity for Circumconic Pencils (Lemma 2.9)

Formalization of the algebraic pencil projectivity in `arXiv:2511.13298v1`, Section 2.3:

* Homogeneous line submodule `ProjLineSubmodule` and four-point circumconic pencil
  `CircumconicPencil` in `Matrix (Fin 3) (Fin 3) ℝ`.
* Explicit pencil projectivity `lemksLinearMap`, `lemksLinearEquiv`, and `lemksProjEquiv`
  mapping points on a line `ℓ` to circumconics through `X` and the isogonal conjugate of `p`,
  together with evaluations at the point at infinity of `ℓ` (circumcircle) and at the
  circumcenter (rectangular hyperbola).
* Planar Euclidean lift `euclideanLemksMap` via `baryConicToCartesianMatrix` and rectangular
  hyperbola characterization at the circumcenter.

## Main declarations
* `ProjLineSubmodule`, `CircumconicPencil`, `mem_circumconicPencil_iff_isSymm_isOnConic`.
* `lemksLinearMap`, `lemksLinearMap_mem_circumconicPencil`,
  `lemksLinearMap_isOnConic_projIsogonal`, `lemksLinearMap_inj_on_line`, `lemksLinearEquiv`,
  `lemksProjEquiv`, `lemksLinearMap_at_infinity_circumcircle`,
  `lemksLinearMap_at_circumcenter_rectangular`.
* `euclideanLemksMap`, `euclideanLemksMap_isAffineOnConic_vertices_and_target`,
  `euclideanLemksMap_isAffineOnConic_isogonalConjugate`,
  `euclideanLemksMap_at_circumcenter_isRectangularHyperbola`.

## Source correspondence
* `A_Family_of_Eight-Point_Conics_arXiv.tex` (`arXiv:2511.13298v1`),
  Section 2.3, Lemma 2.9.

## Formalization Notes
None.
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_13298

local notation "P2" => EuclideanSpace ℝ (Fin 2)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Homogeneous Line Submodule and Circumconic Pencil -/

section Submodules

/-- Submodule of homogeneous coordinate vectors `(p 0, p 1, p 2)` lying on the projective line
`u * x + v * y + w * z = 0`. -/
def ProjLineSubmodule (u v w : ℝ) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {p | u * p 0 + v * p 1 + w * p 2 = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hp hq ⊢; linear_combination hp + hq
  smul_mem' r {p} hp := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hp ⊢; linear_combination r * hp

/-- Definitional unfolding of `ProjLineSubmodule`. -/
theorem projLineSubmodule_def (u v w : ℝ) :
    (ProjLineSubmodule u v w : Set (Fin 3 → ℝ)) = {p | u * p 0 + v * p 1 + w * p 2 = 0} := by
  rfl

/-- Membership characterization for `ProjLineSubmodule`. -/
@[simp, grind =] theorem mem_projLineSubmodule_iff (u v w : ℝ) (p : Fin 3 → ℝ) :
    p ∈ ProjLineSubmodule u v w ↔ u * p 0 + v * p 1 + w * p 2 = 0 := by rfl

/-- Membership in `ProjLineSubmodule u v w` is equivalent to `dotProduct ![u, v, w] p = 0`. -/
theorem mem_projLineSubmodule_iff_dotProduct (u v w : ℝ) (p : Fin 3 → ℝ) :
    p ∈ ProjLineSubmodule u v w ↔ dotProduct ![u, v, w] p = 0 := by
  simp [mem_projLineSubmodule_iff, dotProduct, Fin.sum_univ_three]

/-- Pencil of symmetric $3 \times 3$ circumconic matrices `circumconicMatrix α β γ` passing
through the reference vertices `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and `(x₀, y₀, z₀)`. -/
def CircumconicPencil (x₀ y₀ z₀ : ℝ) : Submodule ℝ M3 where
  carrier := {M | ∃ α β γ : ℝ,
    α * y₀ * z₀ + β * z₀ * x₀ + γ * x₀ * y₀ = 0 ∧ M = circumconicMatrix α β γ}
  zero_mem' := ⟨0, 0, 0, by ring, by
    rw [circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨α₁, β₁, γ₁, h₁, rfl⟩ ⟨α₂, β₂, γ₂, h₂, rfl⟩
    refine ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, by linear_combination h₁ + h₂, ?_⟩
    rw [circumconicMatrix_def, circumconicMatrix_def, circumconicMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  smul_mem' := by
    rintro r _ ⟨α, β, γ, h, rfl⟩
    refine ⟨r * α, r * β, r * γ, by linear_combination r * h, ?_⟩
    rw [circumconicMatrix_def, circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Membership characterization for `CircumconicPencil`. -/
@[simp, grind =] theorem mem_circumconicPencil_iff (x₀ y₀ z₀ : ℝ) (M : M3) :
    M ∈ CircumconicPencil x₀ y₀ z₀ ↔
      ∃ α β γ : ℝ, α * y₀ * z₀ + β * z₀ * x₀ + γ * x₀ * y₀ = 0 ∧ M = circumconicMatrix α β γ := by
  rfl

/-- A matrix `M` belongs to `CircumconicPencil x₀ y₀ z₀` if and only if `M` is symmetric and
passes through `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, and `(x₀, y₀, z₀)`. -/
theorem mem_circumconicPencil_iff_isSymm_isOnConic (x₀ y₀ z₀ : ℝ) (M : M3) :
    M ∈ CircumconicPencil x₀ y₀ z₀ ↔
      M.IsSymm ∧ IsOnConic M ![1, 0, 0] ∧ IsOnConic M ![0, 1, 0] ∧
        IsOnConic M ![0, 0, 1] ∧ IsOnConic M ![x₀, y₀, z₀] := by
  constructor
  · rintro ⟨α, β, γ, hX, rfl⟩
    refine ⟨circumconicMatrix_isSymm α β γ, (circumconicMatrix_vertices α β γ).1,
      (circumconicMatrix_vertices α β γ).2.1, (circumconicMatrix_vertices α β γ).2.2, ?_⟩
    rw [isOnConic_circumconicMatrix_iff]; exact hX
  · rintro ⟨hMsym, h0, h1, h2, hX⟩
    have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
    have h00 : M 0 0 = 0 := by
      simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
    have h11 : M 1 1 = 0 := by
      simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
    have h22 : M 2 2 = 0 := by
      simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2
    refine ⟨M 1 2, M 0 2, M 0 1, ?_, ?_⟩
    · rw [isOnConic_iff] at hX
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hX
      rw [h00, h11, h22, hs 0 1, hs 0 2, hs 1 2] at hX; linear_combination (1 / 2 : ℝ) * hX
    · rw [circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [h00, h11, h22, hs 0 1, hs 0 2, hs 1 2]

end Submodules

/-! ### Explicit Pencil Projectivity -/

section PencilMap

/-- Explicit linear map sending a homogeneous point `p = (p 0, p 1, p 2)` to the circumconic
through `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, `X = (x₀, y₀, z₀)`, and the projective isogonal
conjugate `projIsogonal a₂ b₂ c₂ p`. -/
def lemksLinearMap (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] M3 where
  toFun p := circumconicMatrix (a₂ * x₀ * (c₂ * y₀ * p 1 - b₂ * z₀ * p 2))
    (b₂ * y₀ * (a₂ * z₀ * p 2 - c₂ * x₀ * p 0)) (c₂ * z₀ * (b₂ * x₀ * p 0 - a₂ * y₀ * p 1))
  map_add' p q := by
    rw [circumconicMatrix_def, circumconicMatrix_def, circumconicMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r p := by
    rw [circumconicMatrix_def, circumconicMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Definitional unfolding of `lemksLinearMap`. -/
theorem lemksLinearMap_def (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) (p : Fin 3 → ℝ) :
    lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p = circumconicMatrix
      (a₂ * x₀ * (c₂ * y₀ * p 1 - b₂ * z₀ * p 2)) (b₂ * y₀ * (a₂ * z₀ * p 2 - c₂ * x₀ * p 0))
      (c₂ * z₀ * (b₂ * x₀ * p 0 - a₂ * y₀ * p 1)) := by rfl

/-- `lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p` is always symmetric. -/
theorem lemksLinearMap_isSymm (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) (p : Fin 3 → ℝ) :
    (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p).IsSymm := circumconicMatrix_isSymm _ _ _

/-- For every `p`, `lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p` lands in `CircumconicPencil x₀ y₀ z₀`. -/
theorem lemksLinearMap_mem_circumconicPencil (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) (p : Fin 3 → ℝ) :
    lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p ∈ CircumconicPencil x₀ y₀ z₀ := ⟨_, _, _, by ring, rfl⟩

/-- `lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p` passes through the three reference vertices and
`![x₀, y₀, z₀]`. -/
theorem lemksLinearMap_isOnConic_vertices_and_target (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) (p : Fin 3 → ℝ) :
    IsOnConic (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p) ![1, 0, 0] ∧
      IsOnConic (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p) ![0, 1, 0] ∧
      IsOnConic (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p) ![0, 0, 1] ∧
      IsOnConic (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p) ![x₀, y₀, z₀] :=
  ((mem_circumconicPencil_iff_isSymm_isOnConic x₀ y₀ z₀ _).mp
    (lemksLinearMap_mem_circumconicPencil a₂ b₂ c₂ x₀ y₀ z₀ p)).2

/-- **Incidence of the projective isogonal conjugate**: for every `p`,
`projIsogonal a₂ b₂ c₂ p` lies on `lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p`. -/
theorem lemksLinearMap_isOnConic_projIsogonal (a₂ b₂ c₂ x₀ y₀ z₀ : ℝ) (p : Fin 3 → ℝ) :
    IsOnConic (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p) (projIsogonal a₂ b₂ c₂ p) := by
  rw [lemksLinearMap_def, isOnConic_circumconicMatrix_iff]
  simp only [projIsogonal_zero, projIsogonal_one, projIsogonal_two]; ring

/-- Kernel characterization: when `a₂, b₂, c₂, x₀, y₀, z₀ ≠ 0`, `lemksLinearMap` vanishes at `p`
if and only if `p` is proportional to `projIsogonal a₂ b₂ c₂ ![x₀, y₀, z₀]`. -/
theorem lemksLinearMap_eq_zero_iff {a₂ b₂ c₂ x₀ y₀ z₀ : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hc : c₂ ≠ 0) (hy : y₀ ≠ 0) (hz : z₀ ≠ 0) (p : Fin 3 → ℝ) :
    lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p = 0 ↔
      ∃ t : ℝ, p = t • projIsogonal a₂ b₂ c₂ ![x₀, y₀, z₀] := by
  constructor
  · intro h0
    have h02 : b₂ * y₀ * (a₂ * z₀ * p 2 - c₂ * x₀ * p 0) = 0 := by
      simpa [lemksLinearMap_def, circumconicMatrix_def] using congrFun (congrFun h0 0) 2
    have h01 : c₂ * z₀ * (b₂ * x₀ * p 0 - a₂ * y₀ * p 1) = 0 := by
      simpa [lemksLinearMap_def, circumconicMatrix_def] using congrFun (congrFun h0 0) 1
    have eq2 : a₂ * z₀ * p 2 = c₂ * x₀ * p 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h02).resolve_left (mul_ne_zero hb hy))
    have eq3 : b₂ * x₀ * p 0 = a₂ * y₀ * p 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_left (mul_ne_zero hc hz))
    have hayz : a₂ * y₀ * z₀ ≠ 0 := mul_ne_zero (mul_ne_zero ha hy) hz
    refine ⟨p 0 / (a₂ * y₀ * z₀), ?_⟩; rw [projIsogonal_def]; ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hayz]
    · change p 1 = p 0 / (a₂ * y₀ * z₀) * (b₂ * z₀ * x₀)
      rw [div_mul_eq_mul_div, eq_div_iff hayz]; linear_combination -z₀ * eq3
    · change p 2 = p 0 / (a₂ * y₀ * z₀) * (c₂ * x₀ * y₀)
      rw [div_mul_eq_mul_div, eq_div_iff hayz]; linear_combination y₀ * eq2
  · rintro ⟨t, rfl⟩; rw [lemksLinearMap_def, circumconicMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Pi.smul_apply, projIsogonal_zero, projIsogonal_one, projIsogonal_two,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        smul_eq_mul, Matrix.zero_apply] <;> ring

/-- **Injectivity on a line avoiding `I(X)`**: when `a₂, b₂, c₂, x₀, y₀, z₀ ≠ 0` and
`u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀ ≠ 0`, `lemksLinearMap` has trivial kernel
on `ProjLineSubmodule u v w`. -/
theorem lemksLinearMap_inj_on_line {a₂ b₂ c₂ x₀ y₀ z₀ u v w : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hc : c₂ ≠ 0) (_hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (hz : z₀ ≠ 0)
    (hne : u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ ProjLineSubmodule u v w)
    (hmap : lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p = 0) : p = 0 := by
  obtain ⟨t, rfl⟩ := (lemksLinearMap_eq_zero_iff ha hb hc hy hz p).mp hmap
  rw [mem_projLineSubmodule_iff] at hp
  simp only [Pi.smul_apply, projIsogonal_zero, projIsogonal_one, projIsogonal_two,
    Matrix.cons_val, smul_eq_mul] at hp
  have ht : t = 0 := (mul_eq_zero.mp (by linear_combination hp :
    t * (u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀) = 0)).resolve_right hne
  simp [ht]

/-- **Lemma 2.9, Linear Equivalence**: when `a₂, b₂, c₂, x₀, y₀, z₀ ≠ 0` and
`u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀ ≠ 0`, `lemksLinearMap` restricts to a
linear equivalence `ProjLineSubmodule u v w ≃ₗ[ℝ] CircumconicPencil x₀ y₀ z₀`. -/
noncomputable def lemksLinearEquiv {a₂ b₂ c₂ x₀ y₀ z₀ u v w : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hc : c₂ ≠ 0) (_hx : x₀ ≠ 0) (_hy : y₀ ≠ 0) (_hz : z₀ ≠ 0)
    (hne : u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀ ≠ 0) :
    ProjLineSubmodule u v w ≃ₗ[ℝ] CircumconicPencil x₀ y₀ z₀ :=
  let D := u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀
  { toFun p := ⟨lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1,
      lemksLinearMap_mem_circumconicPencil a₂ b₂ c₂ x₀ y₀ z₀ p.1⟩
    map_add' p q := Subtype.ext (map_add _ p.1 q.1)
    map_smul' r p := Subtype.ext (map_smul _ r p.1)
    invFun M :=
      let α := M.1 1 2; let β := M.1 0 2; let γ := M.1 0 1
      ⟨![(v * γ / c₂ - w * β / b₂) / D,
         (w * α / a₂ - u * γ / c₂) / D, (u * β / b₂ - v * α / a₂) / D], by
        rw [mem_projLineSubmodule_iff]
        simp only [Matrix.cons_val]
        field_simp [ha, hb, hc, hne]
        ring⟩
    left_inv p := by
      ext i; have hp : u * p.1 0 + v * p.1 1 + w * p.1 2 = 0 := p.2
      fin_cases i
      · change (v * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 0 1) / c₂ -
          w * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 0 2) / b₂) / D = p.1 0
        rw [div_eq_iff hne]
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        field_simp [hb, hc]; linear_combination (-a₂ * y₀ * z₀) * hp
      · change (w * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 1 2) / a₂ -
          u * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 0 1) / c₂) / D = p.1 1
        rw [div_eq_iff hne]
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        field_simp [ha, hc]; linear_combination (-b₂ * z₀ * x₀) * hp
      · change (u * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 0 2) / b₂ -
          v * (lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p.1 1 2) / a₂) / D = p.1 2
        rw [div_eq_iff hne]
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        field_simp [ha, hb]; linear_combination (-c₂ * x₀ * y₀) * hp
    right_inv M := by
      rcases M with ⟨_, α, β, γ, hX, rfl⟩
      ext i j
      have h12 : lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀
          ![(v * γ / c₂ - w * β / b₂) / D, (w * α / a₂ - u * γ / c₂) / D,
            (u * β / b₂ - v * α / a₂) / D] 1 2 = α := by
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        rw [show a₂ * x₀ * (c₂ * y₀ * ((w * α / a₂ - u * γ / c₂) / D) -
            b₂ * z₀ * ((u * β / b₂ - v * α / a₂) / D)) =
          (a₂ * x₀ * (c₂ * y₀ * (w * α / a₂ - u * γ / c₂) -
            b₂ * z₀ * (u * β / b₂ - v * α / a₂))) / D by ring, div_eq_iff hne]
        field_simp [ha, hb, hc]; linear_combination (-a₂ * u) * hX
      have h02 : lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀
          ![(v * γ / c₂ - w * β / b₂) / D, (w * α / a₂ - u * γ / c₂) / D,
            (u * β / b₂ - v * α / a₂) / D] 0 2 = β := by
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        rw [show b₂ * y₀ * (a₂ * z₀ * ((u * β / b₂ - v * α / a₂) / D) -
            c₂ * x₀ * ((v * γ / c₂ - w * β / b₂) / D)) =
          (b₂ * y₀ * (a₂ * z₀ * (u * β / b₂ - v * α / a₂) -
            c₂ * x₀ * (v * γ / c₂ - w * β / b₂))) / D by ring, div_eq_iff hne]
        field_simp [ha, hb, hc]; linear_combination (-b₂ * v) * hX
      have h01 : lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀
          ![(v * γ / c₂ - w * β / b₂) / D, (w * α / a₂ - u * γ / c₂) / D,
            (u * β / b₂ - v * α / a₂) / D] 0 1 = γ := by
        simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        rw [show c₂ * z₀ * (b₂ * x₀ * ((v * γ / c₂ - w * β / b₂) / D) -
            a₂ * y₀ * ((w * α / a₂ - u * γ / c₂) / D)) =
          (c₂ * z₀ * (b₂ * x₀ * (v * γ / c₂ - w * β / b₂) -
            a₂ * y₀ * (w * α / a₂ - u * γ / c₂))) / D by ring, div_eq_iff hne]
        field_simp [ha, hb, hc]; linear_combination (-c₂ * w) * hX
      simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]
        at h12 h02 h01
      fin_cases i <;> fin_cases j <;>
        simp [lemksLinearMap_def, circumconicMatrix_def, h01, h02, h12] }

/-- **Lemma 2.9, Projectivity**: induced projective equivalence between
`ℙ ℝ (ProjLineSubmodule u v w)` and `ℙ ℝ (CircumconicPencil x₀ y₀ z₀)`. -/
noncomputable def lemksProjEquiv {a₂ b₂ c₂ x₀ y₀ z₀ u v w : ℝ}
    (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) (hc : c₂ ≠ 0) (hx : x₀ ≠ 0) (hy : y₀ ≠ 0) (hz : z₀ ≠ 0)
    (hne : u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀ ≠ 0) :
    ℙ ℝ (ProjLineSubmodule u v w) ≃ ℙ ℝ (CircumconicPencil x₀ y₀ z₀) :=
  let e := lemksLinearEquiv ha hb hc hx hy hz hne
  { toFun := Projectivization.map e.toLinearMap e.injective
    invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
    left_inv x := by
      induction x using Projectivization.ind with
      | h v _ =>
        simp only [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, by simp⟩
    right_inv y := by
      induction y using Projectivization.ind with
      | h w _ =>
        simp only [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
        exact ⟨1, by simp⟩ }

/-- **Lemma 2.9, Claim 1 (Point at Infinity)**: whenever `X = (x₀, y₀, z₀)` lies on the
circumcircle `a₂ * y₀ * z₀ + b₂ * z₀ * x₀ + c₂ * x₀ * y₀ = 0`, evaluating `lemksLinearMap` at the
point at infinity `![v - w, w - u, u - v]` of `ℓ` yields
`(u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀) • circumconicMatrix a₂ b₂ c₂`. -/
theorem lemksLinearMap_at_infinity_circumcircle {a₂ b₂ c₂ x₀ y₀ z₀ : ℝ}
    (hcirc : a₂ * y₀ * z₀ + b₂ * z₀ * x₀ + c₂ * x₀ * y₀ = 0) (u v w : ℝ) :
    lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ ![v - w, w - u, u - v] =
      (u * a₂ * y₀ * z₀ + v * b₂ * z₀ * x₀ + w * c₂ * x₀ * y₀) • circumconicMatrix a₂ b₂ c₂ := by
  rw [lemksLinearMap_def, circumconicMatrix_def, circumconicMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val]
  exacts [by ring, by linear_combination -c₂ * w * hcirc, by linear_combination -b₂ * v * hcirc,
    by linear_combination -c₂ * w * hcirc, by ring, by linear_combination -a₂ * u * hcirc,
    by linear_combination -b₂ * v * hcirc, by linear_combination -a₂ * u * hcirc, by ring]

/-- General form of Claim 1 for any homogeneous point at infinity `(p 0, p 1, p 2)` with
`p 0 + p 1 + p 2 = 0`: when `X` lies on the circumcircle, `lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p` is
a scalar multiple of `circumconicMatrix a₂ b₂ c₂`. -/
theorem lemksLinearMap_of_sum_eq_zero_circumcircle {a₂ b₂ c₂ x₀ y₀ z₀ : ℝ}
    (hcirc : a₂ * y₀ * z₀ + b₂ * z₀ * x₀ + c₂ * x₀ * y₀ = 0) {p : Fin 3 → ℝ}
    (hp : p 0 + p 1 + p 2 = 0) :
    ∃ k : ℝ, lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ p = k • circumconicMatrix a₂ b₂ c₂ := by
  refine ⟨p 0 * b₂ * z₀ * x₀ - p 1 * a₂ * y₀ * z₀, ?_⟩
  rw [lemksLinearMap_def, circumconicMatrix_def, circumconicMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val]
  exacts [by ring, by ring, by linear_combination b₂ * y₀ * a₂ * z₀ * hp - b₂ * p 0 * hcirc,
    by ring, by ring, by linear_combination -a₂ * x₀ * b₂ * z₀ * hp + a₂ * p 1 * hcirc,
    by linear_combination b₂ * y₀ * a₂ * z₀ * hp - b₂ * p 0 * hcirc,
    by linear_combination -a₂ * x₀ * b₂ * z₀ * hp + a₂ * p 1 * hcirc, by ring]

/-- **Lemma 2.9, Claim 2 (Circumcenter → Rectangular Hyperbola)**: evaluating `lemksLinearMap` at
the circumcenter coordinates `![a₂ * S_A, b₂ * S_B, c₂ * S_C]` produces a circumconic whose
coefficients satisfy the rectangular hyperbola condition `α * S_A + β * S_B + γ * S_C = 0`. -/
theorem lemksLinearMap_at_circumcenter_rectangular (a₂ b₂ c₂ x₀ y₀ z₀ S_A S_B S_C : ℝ) :
    let M := lemksLinearMap a₂ b₂ c₂ x₀ y₀ z₀ ![a₂ * S_A, b₂ * S_B, c₂ * S_C]
    M 1 2 * S_A + M 0 2 * S_B + M 0 1 * S_C = 0 := by
  simp only [lemksLinearMap_def, circumconicMatrix_def, Matrix.of_apply, Matrix.cons_val]; ring

end PencilMap

/-! ### Planar Euclidean Lift of Lemma 2.9 -/

section EuclideanLift

/-- Planar Cartesian lift of `lemksLinearMap` relative to an affinely independent triangle
`(A, B, C)` in `EuclideanSpace ℝ (Fin 2)` and target point `X`. -/
noncomputable def euclideanLemksMap {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (X P : P2) : M3 :=
  baryConicToCartesianMatrix A B C
    (lemksLinearMap (dist B C ^ 2) (dist C A ^ 2) (dist A B ^ 2)
      (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X)
      (baryToProj hABC P))

/-- Definitional unfolding of `euclideanLemksMap`. -/
theorem euclideanLemksMap_def {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (X P : P2) :
    euclideanLemksMap hABC X P =
      baryConicToCartesianMatrix A B C
        (lemksLinearMap (dist B C ^ 2) (dist C A ^ 2) (dist A B ^ 2)
          (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X)
          (baryToProj hABC P)) := by rfl

/-- `euclideanLemksMap hABC X P` is always symmetric. -/
theorem euclideanLemksMap_isSymm {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (X P : P2) :
    (euclideanLemksMap hABC X P).IsSymm :=
  baryConicToCartesianMatrix_isSymm A B C (lemksLinearMap_isSymm _ _ _ _ _ _ _)

/-- `euclideanLemksMap hABC X P` passes through `A`, `B`, `C`, and `X`. -/
theorem euclideanLemksMap_isAffineOnConic_vertices_and_target {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (X P : P2) :
    IsAffineOnConic (euclideanLemksMap hABC X P) A ∧
      IsAffineOnConic (euclideanLemksMap hABC X P) B ∧
      IsAffineOnConic (euclideanLemksMap hABC X P) C ∧
      IsAffineOnConic (euclideanLemksMap hABC X P) X := by
  have hv := lemksLinearMap_isOnConic_vertices_and_target
    (dist B C ^ 2) (dist C A ^ 2) (dist A B ^ 2)
    (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X)
    (baryToProj hABC P)
  have hA : ![orthBaryCoord hABC 0 A, orthBaryCoord hABC 1 A, orthBaryCoord hABC 2 A] =
      ![1, 0, 0] := by ext i; fin_cases i <;> simp
  have hB : ![orthBaryCoord hABC 0 B, orthBaryCoord hABC 1 B, orthBaryCoord hABC 2 B] =
      ![0, 1, 0] := by ext i; fin_cases i <;> simp
  have hC : ![orthBaryCoord hABC 0 C, orthBaryCoord hABC 1 C, orthBaryCoord hABC 2 C] =
      ![0, 0, 1] := by ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAffineOnConic_iff, euclideanLemksMap_def,
      isOnConic_baryConicToCartesianMatrix_iff hABC, hA]; exact hv.1
  · rw [isAffineOnConic_iff, euclideanLemksMap_def,
      isOnConic_baryConicToCartesianMatrix_iff hABC, hB]; exact hv.2.1
  · rw [isAffineOnConic_iff, euclideanLemksMap_def,
      isOnConic_baryConicToCartesianMatrix_iff hABC, hC]; exact hv.2.2.1
  · rw [isAffineOnConic_iff, euclideanLemksMap_def,
      isOnConic_baryConicToCartesianMatrix_iff hABC]; exact hv.2.2.2

/-- Whenever `P` does not lie on the circumcircle of `△ABC`, `isogonalConjugate hABC P` lies on
`euclideanLemksMap hABC X P`. -/
theorem euclideanLemksMap_isAffineOnConic_isogonalConjugate {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (X P : P2)
    (hcirc : dist P (Affine.Simplex.mk ![A, B, C] hABC).circumcenter ≠
      (Affine.Simplex.mk ![A, B, C] hABC).circumradius) :
    IsAffineOnConic (euclideanLemksMap hABC X P) (isogonalConjugate hABC P) := by
  set u := orthBaryCoord hABC 0 P; set v := orthBaryCoord hABC 1 P
  set w := orthBaryCoord hABC 2 P
  have hsum : u + v + w = 1 := by
    simpa only [Fin.sum_univ_three, add_assoc] using sum_orthBaryCoord hABC P
  have hsum_ne : u + v + w ≠ 0 := hsum ▸ one_ne_zero
  have hP : P = baryPoint A B C u v w := (baryPoint_orthBaryCoord_eq_self hABC P).symm
  have hden : dist B C ^ 2 * v * w + dist C A ^ 2 * u * w + dist A B ^ 2 * u * v ≠ 0 := by
    intro h0; apply hcirc; rw [hP]
    refine (dist_baryPoint_circumcenter_eq_circumradius_iff
      (Affine.Simplex.mk ![A, B, C] hABC) hsum_ne).mpr ?_
    simpa only [dist_eq_norm_vsub P2, Matrix.cons_val] using h0
  rw [isAffineOnConic_iff, euclideanLemksMap_def, isogonalConjugate_def, paramIsogonalPoint_def,
    ← dist_eq_norm_vsub P2 B C, ← dist_eq_norm_vsub P2 C A, ← dist_eq_norm_vsub P2 A B,
    isOnConic_baryConicToCartesianMatrix_baryPoint_iff hABC _ hden]
  have hproj : ![dist B C ^ 2 * v * w, dist C A ^ 2 * u * w, dist A B ^ 2 * u * v] =
      projIsogonal (dist B C ^ 2) (dist C A ^ 2) (dist A B ^ 2) (baryToProj hABC P) := by
    rw [projIsogonal_def]
    ext i; fin_cases i <;>
      simp only [u, v, w, baryToProj_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cons_val_zero, cons_val_one, cons_val_two] <;> ring
  rw [hproj]
  exact lemksLinearMap_isOnConic_projIsogonal (dist B C ^ 2) (dist C A ^ 2) (dist A B ^ 2)
    (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X)
    (baryToProj hABC P)

/-- Exact Cartesian trace identity for a barycentric circumconic:
`doubleAreaSq a b c * (M 0 0 + M 1 1) = -2 * (α * S_A + β * S_B + γ * S_C)` where
`M = baryConicToCartesianMatrix A B C (circumconicMatrix α β γ)`. -/
theorem trace_baryConicToCartesianMatrix_circumconic {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) (α β γ : ℝ) :
    let M := baryConicToCartesianMatrix A B C (circumconicMatrix α β γ)
    let a := dist B C; let b := dist C A; let c := dist A B
    doubleAreaSq a b c * (M 0 0 + M 1 1) =
      -2 * (α * halfConwaySA a b c + β * halfConwaySB a b c + γ * halfConwaySC a b c) := by
  dsimp only
  set M := baryConicToCartesianMatrix A B C (circumconicMatrix α β γ)
  have hs01 : M 1 0 = M 0 1 := congrFun
    (congrFun (baryConicToCartesianMatrix_isSymm A B C (circumconicMatrix_isSymm α β γ)) 0) 1
  have hinv : projToBaryMatrix A B C * baryToProjMatrix A B C = 1 := by
    rw [projToBaryMatrix_def]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (baryToProjMatrix_det_ne_zero hABC))
  have heval (w : Fin 3 → ℝ) :
      dotProduct ((baryToProjMatrix A B C).mulVec w)
        (M.mulVec ((baryToProjMatrix A B C).mulVec w)) =
        dotProduct w ((circumconicMatrix α β γ).mulVec w) := by
    have hconj : (baryToProjMatrix A B C)ᵀ * M * baryToProjMatrix A B C =
        circumconicMatrix α β γ := by
      calc _ = (projToBaryMatrix A B C * baryToProjMatrix A B C)ᵀ * circumconicMatrix α β γ *
                (projToBaryMatrix A B C * baryToProjMatrix A B C) := by
              simp only [M, baryConicToCartesianMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = circumconicMatrix α β γ := by
              rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    simp only [← hconj, mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.transpose_apply]; ring
  have hedge (w : Fin 3 → ℝ) (P Q : P2)
      (hw : (baryToProjMatrix A B C).mulVec w = ![Q 0 - P 0, Q 1 - P 1, 0]) :
      M 0 0 * (Q 0 - P 0) ^ 2 + 2 * M 0 1 * (Q 0 - P 0) * (Q 1 - P 1) +
        M 1 1 * (Q 1 - P 1) ^ 2 = dotProduct w ((circumconicMatrix α β γ).mulVec w) := by
    have h := heval w; rw [hw] at h
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val, hs01] at h ⊢
    linear_combination h
  have hwa : M 0 0 * (C 0 - B 0) ^ 2 + 2 * M 0 1 * (C 0 - B 0) * (C 1 - B 1) +
      M 1 1 * (C 1 - B 1) ^ 2 = -2 * α := by
    rw [hedge ![0, -1, 1] B C (by ext i; fin_cases i <;>
      simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring)]
    simp [mulVec, dotProduct, Fin.sum_univ_three, circumconicMatrix_def]; ring
  have hwb : M 0 0 * (A 0 - C 0) ^ 2 + 2 * M 0 1 * (A 0 - C 0) * (A 1 - C 1) +
      M 1 1 * (A 1 - C 1) ^ 2 = -2 * β := by
    rw [hedge ![1, 0, -1] C A (by ext i; fin_cases i <;>
      simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring)]
    simp [mulVec, dotProduct, Fin.sum_univ_three, circumconicMatrix_def]; ring
  have hwc : M 0 0 * (B 0 - A 0) ^ 2 + 2 * M 0 1 * (B 0 - A 0) * (B 1 - A 1) +
      M 1 1 * (B 1 - A 1) ^ 2 = -2 * γ := by
    rw [hedge ![-1, 1, 0] A B (by ext i; fin_cases i <;>
      simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring)]
    simp [mulVec, dotProduct, Fin.sum_univ_three, circumconicMatrix_def]; ring
  have hdist_sq (P Q : P2) : dist P Q ^ 2 = (Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2 := by
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hpoly : doubleAreaSq (dist B C) (dist C A) (dist A B) * (M 0 0 + M 1 1) =
      halfConwaySA (dist B C) (dist C A) (dist A B) * (M 0 0 * (C 0 - B 0) ^ 2 +
        2 * M 0 1 * (C 0 - B 0) * (C 1 - B 1) + M 1 1 * (C 1 - B 1) ^ 2) +
      halfConwaySB (dist B C) (dist C A) (dist A B) * (M 0 0 * (A 0 - C 0) ^ 2 +
        2 * M 0 1 * (A 0 - C 0) * (A 1 - C 1) + M 1 1 * (A 1 - C 1) ^ 2) +
      halfConwaySC (dist B C) (dist C A) (dist A B) * (M 0 0 * (B 0 - A 0) ^ 2 +
        2 * M 0 1 * (B 0 - A 0) * (B 1 - A 1) + M 1 1 * (B 1 - A 1) ^ 2) := by
    simp only [doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply, halfConwaySB_apply,
      halfConwaySC_apply, show dist B C ^ 4 = (dist B C ^ 2) ^ 2 by ring,
      show dist C A ^ 4 = (dist C A ^ 2) ^ 2 by ring,
      show dist A B ^ 4 = (dist A B ^ 2) ^ 2 by ring, hdist_sq B C, hdist_sq C A, hdist_sq A B]
    ring
  rw [hpoly, hwa, hwb, hwc]; ring

/-- Evaluating `euclideanLemksMap` at the circumcenter `O` produces a rectangular hyperbola
matrix whenever `X` does not lie on the sidelines of `△ABC` and `X ≠ H`. -/
theorem euclideanLemksMap_at_circumcenter_isRectangularHyperbola {A B C : P2}
    (hABC : AffineIndependent ℝ ![A, B, C]) {X : P2}
    (_hx0 : orthBaryCoord hABC 0 X ≠ 0) (hx1 : orthBaryCoord hABC 1 X ≠ 0)
    (hx2 : orthBaryCoord hABC 2 X ≠ 0)
    (hXH : X ≠ Affine.Triangle.orthocenter ⟨![A, B, C], hABC⟩) :
    IsRectangularHyperbolaMatrix
      (euclideanLemksMap hABC X (Affine.Simplex.mk ![A, B, C] hABC).circumcenter) := by
  set T : Affine.Triangle ℝ P2 := ⟨![A, B, C], hABC⟩
  set a := dist B C; set b := dist C A; set c := dist A B; set S2 := doubleAreaSq a b c
  have hS2 : S2 ≠ 0 := (doubleAreaSq_dist_pos hABC).ne'
  have hO_eq : T.circumcenter =
      baryPoint A B C (a ^ 2 * halfConwaySA a b c) (b ^ 2 * halfConwaySB a b c)
        (c ^ 2 * halfConwaySC a b c) := by
    rw [← baryCircumcenter_eq_circumcenter T, baryCircumcenter_def]
    simp only [T, Matrix.cons_val, ← dist_eq_norm_vsub P2]
    rw [← halfConwaySA_dist A B C, ← halfConwaySB_dist A B C, ← halfConwaySC_dist A B C]
  have hOsum : a ^ 2 * halfConwaySA a b c + b ^ 2 * halfConwaySB a b c +
      c ^ 2 * halfConwaySC a b c = 2 * S2 := by
    simp only [S2, doubleAreaSq_apply, heronPoly16_apply, halfConwaySA_apply, halfConwaySB_apply,
      halfConwaySC_apply]; ring
  have hOproj : baryToProj hABC T.circumcenter =
      (2 * S2)⁻¹ • ![a ^ 2 * halfConwaySA a b c, b ^ 2 * halfConwaySB a b c,
        c ^ 2 * halfConwaySC a b c] := by
    rw [hO_eq, baryToProj_baryPoint hABC (hOsum ▸ mul_ne_zero (by norm_num) hS2)]
    ext i; fin_cases i <;>
      simp only [baryWeights_zero, baryWeights_one, baryWeights_two, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] <;> rw [hOsum]
  set N := lemksLinearMap (a ^ 2) (b ^ 2) (c ^ 2)
    (orthBaryCoord hABC 0 X) (orthBaryCoord hABC 1 X) (orthBaryCoord hABC 2 X)
    ![a ^ 2 * halfConwaySA a b c, b ^ 2 * halfConwaySB a b c, c ^ 2 * halfConwaySC a b c]
  have ha_ne : a ≠ 0 := dist_ne_zero.mpr (hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb_ne : b ≠ 0 := dist_ne_zero.mpr (hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  have hc_ne : c ≠ 0 := dist_ne_zero.mpr (hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hN_ne : N ≠ 0 := by
    intro h0; apply hXH
    obtain ⟨t, ht⟩ := (lemksLinearMap_eq_zero_iff
      (pow_ne_zero 2 ha_ne) (pow_ne_zero 2 hb_ne) (pow_ne_zero 2 hc_ne) hx1 hx2
      ![a ^ 2 * halfConwaySA a b c, b ^ 2 * halfConwaySB a b c,
        c ^ 2 * halfConwaySC a b c]).mp h0
    have ha0 := congrFun ht 0; have hb0 := congrFun ht 1; have hc0 := congrFun ht 2
    simp only [Pi.smul_apply, projIsogonal_zero, projIsogonal_one, projIsogonal_two,
      Matrix.cons_val, smul_eq_mul] at ha0 hb0 hc0
    have hSA : halfConwaySA a b c = t * orthBaryCoord hABC 1 X * orthBaryCoord hABC 2 X :=
      mul_left_cancel₀ (pow_ne_zero 2 ha_ne) (by linear_combination ha0)
    have hSB : halfConwaySB a b c = t * orthBaryCoord hABC 2 X * orthBaryCoord hABC 0 X :=
      mul_left_cancel₀ (pow_ne_zero 2 hb_ne) (by linear_combination hb0)
    have hSC : halfConwaySC a b c = t * orthBaryCoord hABC 0 X * orthBaryCoord hABC 1 X :=
      mul_left_cancel₀ (pow_ne_zero 2 hc_ne) (by linear_combination hc0)
    have ht0 : t ≠ 0 := by
      intro htz; apply hS2
      rw [show S2 = doubleAreaSq a b c from rfl, doubleAreaSq_eq_sum_mul_halfConway,
        hSA, hSB, hSC, htz]; ring
    have hx0 : orthBaryCoord hABC 0 X ≠ 0 := by
      intro hx0z; apply hS2
      rw [show S2 = doubleAreaSq a b c from rfl, doubleAreaSq_eq_sum_mul_halfConway,
        hSA, hSB, hSC, hx0z]; ring
    set k := t ^ 2 * orthBaryCoord hABC 0 X * orthBaryCoord hABC 1 X * orthBaryCoord hABC 2 X
    have hk : k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) hx0) hx1) hx2
    have hX_eq : X = baryPoint A B C (halfConwaySB a b c * halfConwaySC a b c)
        (halfConwaySC a b c * halfConwaySA a b c) (halfConwaySA a b c * halfConwaySB a b c) := by
      rw [← baryPoint_orthBaryCoord_eq_self hABC X, ← baryPoint_smul A B C hk,
        show k * orthBaryCoord hABC 0 X = halfConwaySB a b c * halfConwaySC a b c by
          rw [hSB, hSC]; dsimp only [k]; ring,
        show k * orthBaryCoord hABC 1 X = halfConwaySC a b c * halfConwaySA a b c by
          rw [hSC, hSA]; dsimp only [k]; ring,
        show k * orthBaryCoord hABC 2 X = halfConwaySA a b c * halfConwaySB a b c by
          rw [hSA, hSB]; dsimp only [k]; ring]
    rw [hX_eq, ← baryOrthocenter_eq_orthocenter T, baryOrthocenter_def]
    simp only [T, Matrix.cons_val]
    rw [← halfConwaySA_dist A B C, ← halfConwaySB_dist A B C, ← halfConwaySC_dist A B C]
  set M := euclideanLemksMap hABC X T.circumcenter
  have hM_eq : M = (2 * S2)⁻¹ • baryConicToCartesianMatrix A B C N := by
    rw [show M = euclideanLemksMap hABC X T.circumcenter from rfl, euclideanLemksMap_def,
      hOproj, map_smul, baryConicToCartesianMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      baryConicToCartesianMatrix_def]
  have hM_ne : M ≠ 0 := by
    rw [hM_eq]; exact smul_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num) hS2))
      ((baryConicToCartesianMatrix_ne_zero_iff hABC N).mpr hN_ne)
  have htr0 : M 0 0 + M 1 1 = 0 := by
    rw [hM_eq]; simp only [Matrix.smul_apply, smul_eq_mul, ← mul_add]
    refine mul_eq_zero_of_right _ (mul_left_cancel₀ hS2 ?_); rw [mul_zero]
    have htr := trace_baryConicToCartesianMatrix_circumconic hABC (N 1 2) (N 0 2) (N 0 1)
    dsimp only at htr; have hNsym : N.IsSymm := lemksLinearMap_isSymm _ _ _ _ _ _ _
    have hN00 : N 0 0 = 0 := by simp [N, lemksLinearMap_def, circumconicMatrix_def]
    have hN11 : N 1 1 = 0 := by simp [N, lemksLinearMap_def, circumconicMatrix_def]
    have hN22 : N 2 2 = 0 := by simp [N, lemksLinearMap_def, circumconicMatrix_def]
    have hNeq : circumconicMatrix (N 1 2) (N 0 2) (N 0 1) = N := by
      rw [circumconicMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hN00, hN11, hN22, (congrFun (congrFun hNsym 0) 1).symm,
          (congrFun (congrFun hNsym 0) 2).symm, (congrFun (congrFun hNsym 1) 2).symm]
    rw [hNeq] at htr; rw [htr, lemksLinearMap_at_circumcenter_rectangular]; ring
  have hMsym : M.IsSymm := euclideanLemksMap_isSymm hABC X T.circumcenter
  rw [isRectangularHyperbolaMatrix_iff]
  refine ⟨hMsym, htr0, ?_⟩
  by_contra h00; push Not at h00; apply hM_ne
  have hs01 : M 1 0 = M 0 1 := congrFun (congrFun hMsym 0) 1
  have hs02 : M 2 0 = M 0 2 := congrFun (congrFun hMsym 0) 2
  have hs12 : M 2 1 = M 1 2 := congrFun (congrFun hMsym 1) 2
  have h11 : M 1 1 = 0 := by linarith
  have h10 : M 1 0 = 0 := by rw [hs01, h00.2]
  obtain ⟨hAon, hBon, hCon, _⟩ :=
    euclideanLemksMap_isAffineOnConic_vertices_and_target hABC X T.circumcenter
  change IsAffineOnConic M A at hAon; change IsAffineOnConic M B at hBon
  change IsAffineOnConic M C at hCon
  rw [isAffineOnConic_iff_of_isSymm hMsym] at hAon hBon hCon
  rw [h00.1, h00.2, h11] at hAon hBon hCon
  simp only [zero_mul, mul_zero, add_zero, zero_add] at hAon hBon hCon
  have hsys : (baryToProjMatrix A B C)ᵀ.mulVec ![2 * M 0 2, 2 * M 1 2, M 2 2] = 0 := by
    ext i; fin_cases i <;>
      simp [baryToProjMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hinv2 : ((baryToProjMatrix A B C)ᵀ)⁻¹ * (baryToProjMatrix A B C)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (by rw [Matrix.det_transpose]; exact baryToProjMatrix_det_ne_zero hABC))
  have hvec0 := congrArg ((baryToProjMatrix A B C)ᵀ)⁻¹.mulVec hsys
  rw [mulVec_mulVec, hinv2, one_mulVec, mulVec_zero] at hvec0
  have h02 : M 0 2 = 0 := by simpa using congrFun hvec0 0
  have h12 : M 1 2 = 0 := by simpa using congrFun hvec0 1
  have h22 : M 2 2 = 0 := by simpa using congrFun hvec0 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00.1, h00.2, h10, h11, h02, h12, h22, hs02, hs12]

end EuclideanLift

end Papers.arxiv_2511_13298
