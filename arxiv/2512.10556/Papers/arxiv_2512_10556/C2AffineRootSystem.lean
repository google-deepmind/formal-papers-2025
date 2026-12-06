module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The $C_2^{(1)}$ Affine Root System and Admissible Weights

This module formalizes the Cartan subalgebra (`C2Cartan`), normalized invariant bilinear form
(`c2Inner`), basis elements (`Λ₀_def`, `δ_def`, `α₁_def`, `α₂_def`, `α₀_def`, `α₁₂_def`, `α₁₂_eq`,
`θ_def`, `θ_eq`, `α₀_add_two_α₁_add_α₂`, `Λ₁_def`, `Λ₂_def`, `ρ_def`, `ρ_eq`, `ρ_eq_orth`),
coroots (`α₀_coroot_eq`, `α₁_coroot_eq`, `α₂_coroot_eq`, `α₁₂_coroot_eq_two_smul`,
`α₁₂_coroot_eq`, `θ_coroot_eq_θ`, `θ_coroot_eq`, `c_eq_δ`), real roots and coroots, Weyl
reflections (`c2Refl`), Kac translations (`c2Trans`), and the classification of non-principal and
non-coprincipal admissible weights of type $S_{(u)}^{\vee}$ for the affine Lie algebra
$C_2^{(1)}$, following Minoru Wakimoto (`arXiv:2512.10556`).

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10556

/-! ### Cartan subalgebra, bilinear form, simple roots, coroots, and fundamental weights -/

/-- The Cartan subalgebra `ℂ · Λ₀ ⊕ (ℂ · α₁ ⊕ ℂ · (α₁ + α₂)) ⊕ ℂ · δ` of `C₂⁽¹⁾`,
identified with its dual via the invariant bilinear form. -/
abbrev C2Cartan := ℂ × (Fin 2 → ℂ) × ℂ

private lemma c2_ext {x y : C2Cartan} (h1 : x.1 = y.1) (hv0 : x.2.1 0 = y.2.1 0)
    (hv1 : x.2.1 1 = y.2.1 1) (h2 : x.2.2 = y.2.2) : x = y := by
  refine Prod.ext h1 (Prod.ext ?_ h2); funext i; fin_cases i <;> assumption

/-- Normalized invariant bilinear form on the `C₂⁽¹⁾` Cartan subalgebra. -/
def c2Inner : LinearMap.BilinForm ℂ C2Cartan :=
  LinearMap.mk₂ ℂ
    (fun x y : C2Cartan => x.1 * y.2.2 + x.2.2 * y.1 + x.2.1 0 * y.2.1 0 + x.2.1 1 * y.2.1 1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

theorem c2Inner_def (x y : C2Cartan) :
    c2Inner x y = x.1 * y.2.2 + x.2.2 * y.1 + x.2.1 0 * y.2.1 0 + x.2.1 1 * y.2.1 1 := by rfl

@[simp] theorem c2Inner_apply (a b a' b' : ℂ) (v v' : Fin 2 → ℂ) :
    c2Inner (a, v, b) (a', v', b') = a * b' + b * a' + v 0 * v' 0 + v 1 * v' 1 := by rfl

/-- Symmetry of the `C₂⁽¹⁾` Cartan bilinear form. -/
theorem c2Inner_comm (x y : C2Cartan) : c2Inner x y = c2Inner y x := by
  rw [c2Inner_def, c2Inner_def]; ring

/-- The `C₂⁽¹⁾` Cartan bilinear form is symmetric. -/
theorem c2Inner_symm : c2Inner.IsSymm := ⟨c2Inner_comm⟩

/-- Nondegeneracy of the `C₂⁽¹⁾` Cartan bilinear form. -/
theorem c2Inner_nondegenerate : c2Inner.Nondegenerate := by
  have hsep : c2Inner.SeparatingLeft := by
    rintro ⟨a, v, b⟩ hx
    have h1 := hx (0, 0, 1); have h2 := hx (1, 0, 0)
    have h3 := hx (0, ![1, 0], 0); have h4 := hx (0, ![0, 1], 0)
    simp only [c2Inner_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    exact c2_ext h1 h3 h4 h2
  exact ⟨hsep, fun y hy => hsep y fun x => by rw [c2Inner_comm]; exact hy x⟩

/-- Squared norm `|x|² = (x | x)` on the `C₂⁽¹⁾` Cartan subalgebra. -/
def c2NormSq (x : C2Cartan) : ℂ := c2Inner x x
theorem c2NormSq_def (x : C2Cartan) : c2NormSq x = c2Inner x x := by rfl
@[simp] theorem c2NormSq_mk (a b : ℂ) (v : Fin 2 → ℂ) :
    c2NormSq (a, v, b) = 2 * a * b + v 0 * v 0 + v 1 * v 1 := by
  rw [c2NormSq_def, c2Inner_apply]; ring

/-- Basic fundamental weight `Λ₀`. -/
def Λ₀ : C2Cartan := (1, 0, 0)
theorem Λ₀_def : Λ₀ = (1, 0, 0) := by rfl
/-- Primitive imaginary root `δ`. -/
def δ : C2Cartan := (0, 0, 1)
theorem δ_def : δ = (0, 0, 1) := by rfl
/-- Short simple root `α₁` of `C₂`. -/
def α₁ : C2Cartan := (0, ![1, 0], 0)
theorem α₁_def : α₁ = (0, ![1, 0], 0) := by rfl
/-- Long simple root `α₂` of `C₂`. -/
def α₂ : C2Cartan := (0, ![-1, 1], 0)
theorem α₂_def : α₂ = (0, ![-1, 1], 0) := by rfl
/-- Affine simple root `α₀ = δ - (2 α₁ + α₂)`. -/
def α₀ : C2Cartan := (0, ![-1, -1], 1)
theorem α₀_def : α₀ = (0, ![-1, -1], 1) := by rfl
/-- Short positive root `α₁ + α₂`. -/
def α₁₂ : C2Cartan := α₁ + α₂
theorem α₁₂_def : α₁₂ = α₁ + α₂ := by rfl
theorem α₁₂_eq : α₁₂ = (0, ![0, 1], 0) := by
  rw [α₁₂_def, α₁_def, α₂_def]; apply c2_ext <;> simp
/-- Highest root `θ = 2 α₁ + α₂` of `C₂`. -/
def θ : C2Cartan := (2 : ℂ) • α₁ + α₂
theorem θ_def : θ = (2 : ℂ) • α₁ + α₂ := by rfl
theorem θ_eq : θ = (0, ![1, 1], 0) := by
  rw [θ_def, α₁_def, α₂_def]; apply c2_ext <;> simp; norm_num
/-- The primitive imaginary root relation `α₀ + 2 α₁ + α₂ = δ`. -/
theorem α₀_add_two_α₁_add_α₂ : α₀ + (2 : ℂ) • α₁ + α₂ = δ := by
  rw [α₀_def, α₁_def, α₂_def, δ_def]; apply c2_ext <;> simp; norm_num

/-- Projection `x ↦ x̄` onto the finite Cartan subalgebra `ℂ · α₁ ⊕ ℂ · α₂`. -/
def finitePart (x : C2Cartan) : C2Cartan := (0, x.2.1, 0)
theorem finitePart_def (x : C2Cartan) : finitePart x = (0, x.2.1, 0) := by rfl
@[simp] theorem finitePart_mk (a b : ℂ) (v : Fin 2 → ℂ) :
    finitePart (a, v, b) = (0, v, 0) := by rfl
@[simp] theorem finitePart_add (x y : C2Cartan) :
    finitePart (x + y) = finitePart x + finitePart y := by
  rcases x with ⟨a, v, b⟩; rcases y with ⟨a', v', b'⟩; simp [finitePart_mk]
@[simp] theorem finitePart_smul (c : ℂ) (x : C2Cartan) :
    finitePart (c • x) = c • finitePart x := by
  rcases x with ⟨a, v, b⟩; simp [finitePart_mk]
@[simp] theorem finitePart_Λ₀ : finitePart Λ₀ = 0 := by rw [Λ₀_def, finitePart_mk]; rfl
@[simp] theorem finitePart_δ : finitePart δ = 0 := by rw [δ_def, finitePart_mk]; rfl
@[simp] theorem finitePart_α₁ : finitePart α₁ = α₁ := by rw [α₁_def, finitePart_mk]
@[simp] theorem finitePart_α₂ : finitePart α₂ = α₂ := by rw [α₂_def, finitePart_mk]

/-- The coroot `α^∨ = (2 / |α|²) • α` of a non-isotropic element `α`. -/
def coroot (α : C2Cartan) : C2Cartan := (2 / c2NormSq α) • α
theorem coroot_def (α : C2Cartan) : coroot α = (2 / c2NormSq α) • α := by rfl
/-- Simple coroot `α₀^∨`. -/
def α₀_coroot : C2Cartan := coroot α₀
/-- Simple coroot `α₁^∨`. -/
def α₁_coroot : C2Cartan := coroot α₁
/-- Simple coroot `α₂^∨`. -/
def α₂_coroot : C2Cartan := coroot α₂
/-- Coroot `(α₁ + α₂)^∨`. -/
def α₁₂_coroot : C2Cartan := coroot α₁₂
/-- Coroot `(2 α₁ + α₂)^∨`. -/
def θ_coroot : C2Cartan := coroot θ

theorem α₀_coroot_def : α₀_coroot = coroot α₀ := by rfl
theorem α₁_coroot_def : α₁_coroot = coroot α₁ := by rfl
theorem α₂_coroot_def : α₂_coroot = coroot α₂ := by rfl
theorem α₁₂_coroot_def : α₁₂_coroot = coroot α₁₂ := by rfl
theorem θ_coroot_def : θ_coroot = coroot θ := by rfl
theorem α₀_coroot_eq : α₀_coroot = α₀ := by
  rw [α₀_coroot_def, coroot_def, α₀_def, c2NormSq_mk]; norm_num
theorem α₁_coroot_eq : α₁_coroot = (2 : ℂ) • α₁ := by
  rw [α₁_coroot_def, coroot_def, α₁_def, c2NormSq_mk]; norm_num
theorem α₂_coroot_eq : α₂_coroot = α₂ := by
  rw [α₂_coroot_def, coroot_def, α₂_def, c2NormSq_mk]; norm_num
theorem α₁₂_coroot_eq_two_smul : α₁₂_coroot = (2 : ℂ) • α₁₂ := by
  rw [α₁₂_coroot_def, coroot_def, α₁₂_eq, c2NormSq_mk]; norm_num
theorem α₁₂_coroot_eq : α₁₂_coroot = α₁_coroot + (2 : ℂ) • α₂_coroot := by
  rw [α₁₂_coroot_eq_two_smul, α₁₂_def, α₁_coroot_eq, α₂_coroot_eq, smul_add]
theorem θ_coroot_eq_θ : θ_coroot = θ := by
  rw [θ_coroot_def, coroot_def, θ_eq, c2NormSq_mk]; norm_num
theorem θ_coroot_eq : θ_coroot = α₁_coroot + α₂_coroot := by
  rw [θ_coroot_eq_θ, θ_def, α₁_coroot_eq, α₂_coroot_eq]
/-- The central element `c = α₀^∨ + α₁^∨ + α₂^∨` coincides with `δ`. -/
theorem c_eq_δ : α₀_coroot + α₁_coroot + α₂_coroot = δ := by
  rw [α₀_coroot_eq, α₁_coroot_eq, α₂_coroot_eq, α₀_add_two_α₁_add_α₂]

/-- Fundamental weight `Λ₁`. -/
def Λ₁ : C2Cartan := (1, ![1 / 2, 1 / 2], 0)
theorem Λ₁_def : Λ₁ = (1, ![1 / 2, 1 / 2], 0) := by rfl
/-- Fundamental weight `Λ₂`. -/
def Λ₂ : C2Cartan := (1, ![0, 1], 0)
theorem Λ₂_def : Λ₂ = (1, ![0, 1], 0) := by rfl
/-- Weyl vector `ρ = Λ₀ + Λ₁ + Λ₂`. -/
def ρ : C2Cartan := Λ₀ + Λ₁ + Λ₂
theorem ρ_def : ρ = Λ₀ + Λ₁ + Λ₂ := by rfl
private lemma ρ_val : ρ = (3, ![1 / 2, 3 / 2], 0) := by
  rw [ρ_def, Λ₀_def, Λ₁_def, Λ₂_def]; apply c2_ext <;> simp <;> norm_num
/-- Explicit expansion `ρ = 3 Λ₀ + 2 α₁ + (3/2) α₂`. -/
theorem ρ_eq : ρ = (3 : ℂ) • Λ₀ + (2 : ℂ) • α₁ + (3 / 2 : ℂ) • α₂ := by
  rw [ρ_val, Λ₀_def, α₁_def, α₂_def]; apply c2_ext <;> simp; norm_num
/-- Orthogonal expansion `ρ = 3 Λ₀ + (1/2) α₁ + (3/2) (α₁ + α₂)`. -/
theorem ρ_eq_orth : ρ = (3 : ℂ) • Λ₀ + (1 / 2 : ℂ) • α₁ + (3 / 2 : ℂ) • (α₁ + α₂) := by
  rw [ρ_val, Λ₀_def, ← α₁₂_def, α₁_def, α₁₂_eq]; apply c2_ext <;> simp
/-- Squared norm `|ρ|² = 5/2`. -/
theorem c2NormSq_ρ : c2NormSq ρ = 5 / 2 := by rw [ρ_val, c2NormSq_mk]; norm_num
/-- Dual Coxeter number `h^∨ = (ρ | δ) = 3`. -/
@[simp] theorem c2Inner_ρ_δ : c2Inner ρ δ = 3 := by rw [ρ_val, δ_def, c2Inner_apply]; norm_num

/-- Indexed tuple of simple roots `(α₀, α₁, α₂)`. -/
def simpleRoot : Fin 3 → C2Cartan := ![α₀, α₁, α₂]
/-- Indexed tuple of simple coroots `(α₀^∨, α₁^∨, α₂^∨)`. -/
def simpleCoroot : Fin 3 → C2Cartan := ![α₀_coroot, α₁_coroot, α₂_coroot]
/-- Indexed tuple of fundamental weights `(Λ₀, Λ₁, Λ₂)`. -/
def fundWeight : Fin 3 → C2Cartan := ![Λ₀, Λ₁, Λ₂]
theorem simpleRoot_def : simpleRoot = ![α₀, α₁, α₂] := by rfl
theorem simpleCoroot_def : simpleCoroot = ![α₀_coroot, α₁_coroot, α₂_coroot] := by rfl
theorem fundWeight_def : fundWeight = ![Λ₀, Λ₁, Λ₂] := by rfl

/-- The Gram matrix `((αᵢ | αⱼ))_{i,j=0,1,2}` of the simple roots of `C₂⁽¹⁾`. -/
theorem simpleRoot_gram :
    Matrix.of (fun i j : Fin 3 => c2Inner (simpleRoot i) (simpleRoot j)) =
      !![(2 : ℂ), -1, 0; -1, 1, -1; 0, -1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [simpleRoot_def, α₀_def, α₁_def, α₂_def] <;> norm_num

/-- The Gram matrix `((αᵢ^∨ | αⱼ^∨))_{i,j=0,1,2}` of the simple coroots of `C₂⁽¹⁾`. -/
theorem simpleCoroot_gram :
    Matrix.of (fun i j : Fin 3 => c2Inner (simpleCoroot i) (simpleCoroot j)) =
      !![(2 : ℂ), -2, 0; -2, 4, -2; 0, -2, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [simpleCoroot_def, α₀_coroot_eq, α₁_coroot_eq, α₂_coroot_eq, α₀_def, α₁_def, α₂_def] <;>
    norm_num

/-- Fundamental weights are dual to the simple coroots: `(Λᵢ | αⱼ^∨) = δᵢⱼ`. -/
theorem c2Inner_fundWeight_simpleCoroot (i j : Fin 3) :
    c2Inner (fundWeight i) (simpleCoroot j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [fundWeight_def, simpleCoroot_def, Λ₀_def, Λ₁_def, Λ₂_def, α₀_coroot_eq, α₁_coroot_eq,
      α₂_coroot_eq, α₀_def, α₁_def, α₂_def]; norm_num

/-- All fundamental weights are orthogonal to `Λ₀`: `(Λᵢ | Λ₀) = 0`. -/
theorem c2Inner_fundWeight_Λ₀ (i : Fin 3) : c2Inner (fundWeight i) Λ₀ = 0 := by
  fin_cases i <;> simp [fundWeight_def, Λ₀_def, Λ₁_def, Λ₂_def]

/-- Basic fundamental weight pairing with simple roots: `(Λ₀ | αⱼ) = δ_{j,0}`. -/
theorem c2Inner_Λ₀_simpleRoot (j : Fin 3) :
    c2Inner Λ₀ (simpleRoot j) = if j = 0 then 1 else 0 := by
  fin_cases j <;> simp [simpleRoot_def, Λ₀_def, α₀_def, α₁_def, α₂_def]

@[simp] theorem c2Inner_Λ₀_δ : c2Inner Λ₀ δ = 1 := by rw [Λ₀_def, δ_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_δ_Λ₀ : c2Inner δ Λ₀ = 1 := by rw [c2Inner_comm, c2Inner_Λ₀_δ]
@[simp] theorem c2Inner_Λ₀_Λ₀ : c2Inner Λ₀ Λ₀ = 0 := by rw [Λ₀_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_δ_δ : c2Inner δ δ = 0 := by rw [δ_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_α₁_δ : c2Inner α₁ δ = 0 := by rw [α₁_def, δ_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_α₂_δ : c2Inner α₂ δ = 0 := by rw [α₂_def, δ_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_α₁_Λ₀ : c2Inner α₁ Λ₀ = 0 := by rw [α₁_def, Λ₀_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_α₂_Λ₀ : c2Inner α₂ Λ₀ = 0 := by rw [α₂_def, Λ₀_def, c2Inner_apply]; norm_num
@[simp] theorem c2Inner_ρ_α₁_coroot : c2Inner ρ α₁_coroot = 1 := by
  rw [ρ_val, α₁_coroot_eq, α₁_def]; simp
@[simp] theorem c2Inner_ρ_α₂_coroot : c2Inner ρ α₂_coroot = 1 := by
  rw [ρ_val, α₂_coroot_eq, α₂_def]; simp; norm_num

private lemma α₁_coroot_val : α₁_coroot = (0, ![2, 0], 0) := by
  rw [α₁_coroot_eq, α₁_def]; apply c2_ext <;> simp
private lemma α₂_coroot_val : α₂_coroot = (0, ![-1, 1], 0) := by rw [α₂_coroot_eq, α₂_def]
private lemma α₁₂_coroot_val : α₁_coroot + (2 : ℂ) • α₂_coroot = (0, ![0, 2], 0) := by
  rw [← α₁₂_coroot_eq, α₁₂_coroot_eq_two_smul, α₁₂_eq]; apply c2_ext <;> simp
private lemma θ_coroot_val : α₁_coroot + α₂_coroot = (0, ![1, 1], 0) := by
  rw [← θ_coroot_eq, θ_coroot_eq_θ, θ_eq]

/-! ### Roots, coroots, reflections, and Kac translations -/

/-- The set of positive roots of the finite root system `C₂`. -/
def finitePosRoots : Set C2Cartan := {α₁, α₂, α₁ + α₂, (2 : ℂ) • α₁ + α₂}
theorem finitePosRoots_def : finitePosRoots = {α₁, α₂, α₁ + α₂, (2 : ℂ) • α₁ + α₂} := by rfl
/-- The set of all roots of the finite root system `C₂`. -/
def finiteRoots : Set C2Cartan := finitePosRoots ∪ (Neg.neg '' finitePosRoots)
theorem finiteRoots_def : finiteRoots = finitePosRoots ∪ (Neg.neg '' finitePosRoots) := by rfl
/-- The set `Δ^{re}` of all real roots of `C₂⁽¹⁾`. -/
def realRoots : Set C2Cartan :=
  {β | ∃ (n : ℤ) (α : C2Cartan), α ∈ finiteRoots ∧ β = (n : ℂ) • δ + α}
theorem realRoots_def :
    realRoots = {β | ∃ (n : ℤ) (α : C2Cartan), α ∈ finiteRoots ∧ β = (n : ℂ) • δ + α} := by rfl
/-- The set `Δ^{∨ re}` of all real coroots of `C₂⁽¹⁾`. -/
def realCoroots : Set C2Cartan := coroot '' realRoots
theorem realCoroots_def : realCoroots = coroot '' realRoots := by rfl

private lemma coroot_shift_finite (n : ℤ) {α : C2Cartan} (hα : c2Inner α δ = 0) :
    coroot ((n : ℂ) • δ + α) = ((2 / c2NormSq α) * n : ℂ) • δ + coroot α := by
  have hnorm : c2NormSq ((n : ℂ) • δ + α) = c2NormSq α := by
    simp only [c2NormSq_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, c2Inner_δ_δ, hα, c2Inner_comm δ α]; ring
  rw [coroot_def, coroot_def, hnorm, smul_add, smul_smul]

private lemma coroot_neg_shift (n : ℤ) {α : C2Cartan} (hα : c2Inner α δ = 0) :
    coroot ((n : ℂ) • δ + -α) = ((2 / c2NormSq α) * n : ℂ) • δ - coroot α := by
  have hnorm : c2NormSq (-α) = c2NormSq α := by
    simp only [c2NormSq_def, map_neg, LinearMap.neg_apply, neg_neg]
  rw [coroot_shift_finite n (by simp [hα]), hnorm, coroot_def, hnorm, smul_neg, ← coroot_def,
    sub_eq_add_neg]

private lemma mem_realCoroots_of_finite (n : ℤ) {α : C2Cartan} (hα : α ∈ finiteRoots) :
    coroot ((n : ℂ) • δ + α) ∈ realCoroots := ⟨_, ⟨n, α, hα, rfl⟩, rfl⟩

/-- Explicit characterization of the set of all real coroots of `C₂⁽¹⁾`. -/
theorem mem_realCoroots_iff (γ : C2Cartan) :
    γ ∈ realCoroots ↔
      ∃ n : ℤ,
        γ = (2 * n : ℂ) • δ + α₁_coroot ∨ γ = (2 * n : ℂ) • δ - α₁_coroot ∨
        γ = (2 * n : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot) ∨
        γ = (2 * n : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot) ∨
        γ = (n : ℂ) • δ + α₂_coroot ∨ γ = (n : ℂ) • δ - α₂_coroot ∨
        γ = (n : ℂ) • δ + (α₁_coroot + α₂_coroot) ∨
        γ = (n : ℂ) • δ - (α₁_coroot + α₂_coroot) := by
  have hn₁ : c2NormSq α₁ = 1 := by rw [α₁_def, c2NormSq_mk]; norm_num
  have hn₂ : c2NormSq α₂ = 2 := by rw [α₂_def, c2NormSq_mk]; norm_num
  have hn₁₂ : c2NormSq (α₁ + α₂) = 1 := by rw [← α₁₂_def, α₁₂_eq, c2NormSq_mk]; norm_num
  have hnθ : c2NormSq ((2 : ℂ) • α₁ + α₂) = 2 := by rw [← θ_def, θ_eq, c2NormSq_mk]; norm_num
  have hδ₁₂ : c2Inner (α₁ + α₂) δ = 0 := by simp
  have hδθ : c2Inner ((2 : ℂ) • α₁ + α₂) δ = 0 := by simp
  have hc₁₂ : coroot (α₁ + α₂) = α₁_coroot + (2 : ℂ) • α₂_coroot := by
    rw [← α₁₂_def, ← α₁₂_coroot_def, α₁₂_coroot_eq]
  have hcθ : coroot ((2 : ℂ) • α₁ + α₂) = α₁_coroot + α₂_coroot := by
    rw [← θ_def, ← θ_coroot_def, θ_coroot_eq]
  have h1p (n : ℤ) : coroot ((n : ℂ) • δ + α₁) = (2 * n : ℂ) • δ + α₁_coroot := by
    rw [coroot_shift_finite n c2Inner_α₁_δ, hn₁, ← α₁_coroot_def]; norm_num
  have h1m (n : ℤ) : coroot ((n : ℂ) • δ + -α₁) = (2 * n : ℂ) • δ - α₁_coroot := by
    rw [coroot_neg_shift n c2Inner_α₁_δ, hn₁, ← α₁_coroot_def]; norm_num
  have h2p (n : ℤ) : coroot ((n : ℂ) • δ + α₂) = (n : ℂ) • δ + α₂_coroot := by
    rw [coroot_shift_finite n c2Inner_α₂_δ, hn₂, ← α₂_coroot_def]; norm_num
  have h2m (n : ℤ) : coroot ((n : ℂ) • δ + -α₂) = (n : ℂ) • δ - α₂_coroot := by
    rw [coroot_neg_shift n c2Inner_α₂_δ, hn₂, ← α₂_coroot_def]; norm_num
  have h12p (n : ℤ) :
      coroot ((n : ℂ) • δ + (α₁ + α₂)) = (2 * n : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot) := by
    rw [coroot_shift_finite n hδ₁₂, hn₁₂, hc₁₂]; norm_num
  have h12m (n : ℤ) :
      coroot ((n : ℂ) • δ + -(α₁ + α₂)) = (2 * n : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot) := by
    rw [coroot_neg_shift n hδ₁₂, hn₁₂, hc₁₂]; norm_num
  have hθp (n : ℤ) :
      coroot ((n : ℂ) • δ + ((2 : ℂ) • α₁ + α₂)) = (n : ℂ) • δ + (α₁_coroot + α₂_coroot) := by
    rw [coroot_shift_finite n hδθ, hnθ, hcθ]; norm_num
  have hθm (n : ℤ) :
      coroot ((n : ℂ) • δ + -((2 : ℂ) • α₁ + α₂)) = (n : ℂ) • δ - (α₁_coroot + α₂_coroot) := by
    rw [coroot_neg_shift n hδθ, hnθ, hcθ]; norm_num
  constructor
  · rintro ⟨_, ⟨n, α, (rfl | rfl | rfl | rfl) | ⟨α', rfl | rfl | rfl | rfl, rfl⟩, rfl⟩, rfl⟩
    · exact ⟨n, Or.inl (h1p n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (h2p n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inl (h12p n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (hθp n)⟩
    · exact ⟨n, Or.inr <| Or.inl (h1m n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl (h2m n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inl (h12m n)⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (hθm n)⟩
  · rintro ⟨n, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact h1p n ▸ mem_realCoroots_of_finite n (Or.inl (by simp [finitePosRoots_def]))
    · exact h1m n ▸ mem_realCoroots_of_finite n (Or.inr ⟨α₁, by simp [finitePosRoots_def], rfl⟩)
    · exact h12p n ▸ mem_realCoroots_of_finite n (Or.inl (by simp [finitePosRoots_def]))
    · exact h12m n ▸ mem_realCoroots_of_finite n
        (Or.inr ⟨α₁ + α₂, by simp [finitePosRoots_def], rfl⟩)
    · exact h2p n ▸ mem_realCoroots_of_finite n (Or.inl (by simp [finitePosRoots_def]))
    · exact h2m n ▸ mem_realCoroots_of_finite n (Or.inr ⟨α₂, by simp [finitePosRoots_def], rfl⟩)
    · exact hθp n ▸ mem_realCoroots_of_finite n (Or.inl (by simp [finitePosRoots_def]))
    · exact hθm n ▸ mem_realCoroots_of_finite n
        (Or.inr ⟨(2 : ℂ) • α₁ + α₂, by simp [finitePosRoots_def], rfl⟩)

/-- The set `Δ_+^{re}` of positive real roots of `C₂⁽¹⁾`. -/
def posRealRoots : Set C2Cartan := {β ∈ realRoots | ∃ r : ℝ, c2Inner ρ β = r ∧ 0 < r}
theorem posRealRoots_def :
    posRealRoots = {β ∈ realRoots | ∃ r : ℝ, c2Inner ρ β = r ∧ 0 < r} := by rfl
/-- The set `Δ_+^{∨ re}` of positive real coroots of `C₂⁽¹⁾`. -/
def posRealCoroots : Set C2Cartan := {γ ∈ realCoroots | ∃ r : ℝ, c2Inner ρ γ = r ∧ 0 < r}
theorem posRealCoroots_def :
    posRealCoroots = {γ ∈ realCoroots | ∃ r : ℝ, c2Inner ρ γ = r ∧ 0 < r} := by rfl

private lemma int_cast_eq_ofReal_pos {k : ℤ} :
    (∃ r : ℝ, (k : ℂ) = (r : ℂ) ∧ 0 < r) ↔ 0 < k := by
  constructor
  · rintro ⟨r, hr, hpos⟩
    have hkr : (k : ℝ) = r := by exact_mod_cast hr
    exact_mod_cast (hkr.symm ▸ hpos : (0 : ℝ) < (k : ℝ))
  · intro hk; exact ⟨(k : ℝ), by norm_cast, by exact_mod_cast hk⟩

/-- Explicit characterization of positive real coroots of `C₂⁽¹⁾`. -/
theorem mem_posRealCoroots_iff (γ : C2Cartan) :
    γ ∈ posRealCoroots ↔
      ∃ n : ℤ,
        (0 ≤ n ∧ γ = (2 * n : ℂ) • δ + α₁_coroot) ∨
        (0 < n ∧ γ = (2 * n : ℂ) • δ - α₁_coroot) ∨
        (0 ≤ n ∧ γ = (2 * n : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot)) ∨
        (0 < n ∧ γ = (2 * n : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot)) ∨
        (0 ≤ n ∧ γ = (n : ℂ) • δ + α₂_coroot) ∨ (0 < n ∧ γ = (n : ℂ) • δ - α₂_coroot) ∨
        (0 ≤ n ∧ γ = (n : ℂ) • δ + (α₁_coroot + α₂_coroot)) ∨
        (0 < n ∧ γ = (n : ℂ) • δ - (α₁_coroot + α₂_coroot)) := by
  have hρ : ∀ {x : C2Cartan} {k : ℤ}, c2Inner ρ x = (k : ℂ) →
      ((∃ r : ℝ, c2Inner ρ x = (r : ℂ) ∧ 0 < r) ↔ 0 < k) := fun hx => by
    rw [hx, int_cast_eq_ofReal_pos]
  constructor
  · rintro ⟨hmem, hpos⟩; rw [mem_realCoroots_iff] at hmem
    rcases hmem with ⟨n, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact ⟨n, Or.inl ⟨by have := (hρ (k := 6 * n + 1) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inl
        ⟨by have := (hρ (k := 6 * n - 1) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inl
        ⟨by have := (hρ (k := 6 * n + 3) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨by have := (hρ (k := 6 * n - 3) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨by have := (hρ (k := 3 * n + 1) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨by have := (hρ (k := 3 * n - 1) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨by have := (hρ (k := 3 * n + 2) (by simp; ring)).mp hpos; omega, rfl⟩⟩
    · exact ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨by have := (hρ (k := 3 * n - 2) (by simp; ring)).mp hpos; omega, rfl⟩⟩
  · rintro ⟨n, ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ |
        ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩
    · exact ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inl rfl⟩,
        (hρ (k := 6 * n + 1) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inr <| Or.inl rfl⟩,
        (hρ (k := 6 * n - 1) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inr <| Or.inr <| Or.inl rfl⟩,
        (hρ (k := 6 * n + 3) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inl rfl⟩,
        (hρ (k := 6 * n - 3) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl⟩,
        (hρ (k := 3 * n + 1) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr
        ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl⟩,
        (hρ (k := 3 * n - 1) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr
        ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl⟩,
        (hρ (k := 3 * n + 2) (by simp; ring)).mpr (by omega)⟩
    · exact ⟨(mem_realCoroots_iff _).mpr
        ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl⟩,
        (hρ (k := 3 * n - 2) (by simp; ring)).mpr (by omega)⟩

/-- The coroot subsystem `Δ_{(u)}^{∨ re}` of type `A₁⁽¹⁾ ⊕ A₁⁽¹⁾` indexed by `u : ℕ`. -/
def subCoroots (u : ℕ) : Set C2Cartan :=
  {γ | ∃ n : ℤ,
    γ = (2 * n * u : ℂ) • δ + α₁_coroot ∨ γ = (2 * n * u : ℂ) • δ - α₁_coroot ∨
    γ = (2 * n * u : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot) ∨
    γ = (2 * n * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot)}
theorem subCoroots_def (u : ℕ) :
    subCoroots u = {γ | ∃ n : ℤ,
      γ = (2 * n * u : ℂ) • δ + α₁_coroot ∨ γ = (2 * n * u : ℂ) • δ - α₁_coroot ∨
      γ = (2 * n * u : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot) ∨
      γ = (2 * n * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot)} := by rfl
@[simp] theorem mem_subCoroots_iff (u : ℕ) (γ : C2Cartan) :
    γ ∈ subCoroots u ↔ ∃ n : ℤ,
      γ = (2 * n * u : ℂ) • δ + α₁_coroot ∨ γ = (2 * n * u : ℂ) • δ - α₁_coroot ∨
      γ = (2 * n * u : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot) ∨
      γ = (2 * n * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot) := by rfl

/-- The simple coroot system `S_{(u)}^∨` of `Δ_{(u)}^{∨ re}`. -/
def simpleSubCoroots (u : ℕ) : Set C2Cartan :=
  {(2 * u : ℂ) • δ - α₁_coroot, α₁_coroot,
    (2 * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot), α₁_coroot + (2 : ℂ) • α₂_coroot}
theorem simpleSubCoroots_def (u : ℕ) :
    simpleSubCoroots u = {(2 * u : ℂ) • δ - α₁_coroot, α₁_coroot,
      (2 * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot),
      α₁_coroot + (2 : ℂ) • α₂_coroot} := by rfl

/-- For `u > 0`, every simple coroot in `S_{(u)}^∨` is a positive coroot in `Δ_{(u)}^{∨ re}`. -/
theorem simpleSubCoroots_subset {u : ℕ} (hu : 0 < u) :
    simpleSubCoroots u ⊆ subCoroots u ∩ posRealCoroots := by
  intro γ hγ; rw [simpleSubCoroots_def] at hγ
  rcases hγ with rfl | rfl | rfl | rfl
  · exact ⟨⟨1, Or.inr <| Or.inl (by simp)⟩,
      (mem_posRealCoroots_iff _).mpr
        ⟨u, Or.inr <| Or.inl ⟨by exact_mod_cast hu, by push_cast; rfl⟩⟩⟩
  · exact ⟨⟨0, Or.inl (by simp)⟩, (mem_posRealCoroots_iff _).mpr ⟨0, Or.inl ⟨le_rfl, by simp⟩⟩⟩
  · exact ⟨⟨1, Or.inr <| Or.inr <| Or.inr (by simp)⟩,
      (mem_posRealCoroots_iff _).mpr
        ⟨u, Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by exact_mod_cast hu, by push_cast; rfl⟩⟩⟩
  · exact ⟨⟨0, Or.inr <| Or.inr <| Or.inl (by simp)⟩,
      (mem_posRealCoroots_iff _).mpr ⟨0, Or.inr <| Or.inr <| Or.inl ⟨le_rfl, by simp⟩⟩⟩

/-- Kac translation `t_α(λ) = λ + (λ | δ) α - ((|α|² / 2)(λ | δ) + (λ | α)) δ`. -/
def c2Trans (α : C2Cartan) : C2Cartan →ₗ[ℂ] C2Cartan where
  toFun x := x + c2Inner x δ • α - (c2NormSq α / 2 * c2Inner x δ + c2Inner x α) • δ
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul, mul_add]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_add,
      smul_smul]; congr 1; congr 1; ring

@[simp] theorem c2Trans_apply (α x : C2Cartan) :
    c2Trans α x = x + c2Inner x δ • α - (c2NormSq α / 2 * c2Inner x δ + c2Inner x α) • δ := by
  rfl

/-- Translation by `0` is the identity map. -/
theorem c2Trans_zero : c2Trans 0 = LinearMap.id := by
  apply LinearMap.ext; intro x; simp [c2Trans_apply, c2NormSq_def]

/-- Additivity `t_{α + β} = t_α ∘ t_β` for vectors orthogonal to `δ`. -/
theorem c2Trans_add {α β : C2Cartan} (hα : c2Inner α δ = 0) (hβ : c2Inner β δ = 0) :
    c2Trans (α + β) = (c2Trans α).comp (c2Trans β) := by
  apply LinearMap.ext; intro x
  have hδα : c2Inner δ α = 0 := by rw [c2Inner_comm, hα]
  have hnorm : c2NormSq (α + β) = c2NormSq α + c2NormSq β + 2 * c2Inner β α := by
    simp only [c2NormSq_def, map_add, LinearMap.add_apply]; rw [c2Inner_comm α β]; ring
  rw [LinearMap.comp_apply, c2Trans_apply, c2Trans_apply, c2Trans_apply]
  have h1 : c2Inner (x + c2Inner x δ • β - (c2NormSq β / 2 * c2Inner x δ + c2Inner x β) • δ) δ =
      c2Inner x δ := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hβ, c2Inner_δ_δ, mul_zero, add_zero, sub_zero]
  have h2 : c2Inner (x + c2Inner x δ • β - (c2NormSq β / 2 * c2Inner x δ + c2Inner x β) • δ) α =
      c2Inner x α + c2Inner x δ * c2Inner β α := by
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hδα, mul_zero, sub_zero]
  have h3 : c2Inner x (α + β) = c2Inner x α + c2Inner x β := map_add (c2Inner x) α β
  rw [h1, h2, h3, hnorm, smul_add]
  have hc :
      (c2NormSq α + c2NormSq β + 2 * c2Inner β α) / 2 * c2Inner x δ + (c2Inner x α + c2Inner x β) =
      (c2NormSq β / 2 * c2Inner x δ + c2Inner x β) +
        (c2NormSq α / 2 * c2Inner x δ + (c2Inner x α + c2Inner x δ * c2Inner β α)) := by ring
  rw [hc, add_smul]; abel

private lemma two_smul_orth_val (j k : ℂ) :
    (2 * j) • α₁ + (2 * k) • (α₁ + α₂) = (0, ![2 * j, 2 * k], 0) := by
  rw [← α₁₂_def, α₁_def, α₁₂_eq]; apply c2_ext <;> simp

/-- Action of `t_{2j α₁ + 2k (α₁ + α₂)}` on `Λ₀`. -/
theorem c2Trans_Λ₀ (j k : ℂ) :
    c2Trans ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) Λ₀ =
      Λ₀ + (2 * j) • α₁ + (2 * k) • (α₁ + α₂) - (2 * (j ^ 2 + k ^ 2)) • δ := by
  rw [c2Trans_apply, c2Inner_Λ₀_δ, one_smul, mul_one]
  have h1 : c2Inner Λ₀ ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) = 0 := by
    rw [two_smul_orth_val, Λ₀_def, c2Inner_apply]; simp
  have h2 : c2NormSq ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) / 2 = 2 * (j ^ 2 + k ^ 2) := by
    rw [two_smul_orth_val, c2NormSq_mk]; simp; ring
  rw [h1, h2, add_zero, add_assoc]

/-- Action of `t_{2j α₁ + 2k (α₁ + α₂)}` on `α₁`. -/
theorem c2Trans_α₁ (j k : ℂ) :
    c2Trans ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) α₁ = α₁ - (2 * j) • δ := by
  rw [c2Trans_apply, c2Inner_α₁_δ, zero_smul, add_zero, mul_zero, zero_add,
    two_smul_orth_val, α₁_def, c2Inner_apply]; simp

/-- Action of `t_{2j α₁ + 2k (α₁ + α₂)}` on `α₁ + α₂`. -/
theorem c2Trans_α₁₂ (j k : ℂ) :
    c2Trans ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) (α₁ + α₂) = (α₁ + α₂) - (2 * k) • δ := by
  have h1 : c2Inner (α₁ + α₂) δ = 0 := by simp
  have h2 : c2Inner (α₁ + α₂) ((2 * j) • α₁ + (2 * k) • (α₁ + α₂)) = 2 * k := by
    rw [two_smul_orth_val, ← α₁₂_def, α₁₂_eq, c2Inner_apply]; simp
  rw [c2Trans_apply, h1, h2]; simp

/-- Translations preserve `δ` whenever `(α | δ) = 0`. -/
theorem c2Trans_δ {α : C2Cartan} (hα : c2Inner α δ = 0) : c2Trans α δ = δ := by
  rw [c2Trans_apply, c2Inner_δ_δ, zero_smul, add_zero, mul_zero, zero_add, c2Inner_comm, hα,
    zero_smul, sub_zero]

/-- Translations by vectors orthogonal to `δ` preserve the invariant bilinear form. -/
theorem c2Inner_c2Trans {α : C2Cartan} (hα : c2Inner α δ = 0) (x y : C2Cartan) :
    c2Inner (c2Trans α x) (c2Trans α y) = c2Inner x y := by
  have hδα : c2Inner δ α = 0 := by rw [c2Inner_comm, hα]
  simp only [c2Trans_apply, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, c2Inner_δ_δ, hα, hδα, mul_zero, add_zero, sub_zero,
    c2NormSq_def]
  rw [c2Inner_comm α y, c2Inner_comm δ y]; ring

/-- Weyl reflection `r_α(λ) = λ - (λ | α^∨) α`. -/
def c2Refl (α : C2Cartan) : C2Cartan →ₗ[ℂ] C2Cartan where
  toFun x := x - c2Inner x (coroot α) • α
  map_add' x y := by simp only [map_add, LinearMap.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

@[simp] theorem c2Refl_apply (α x : C2Cartan) : c2Refl α x = x - c2Inner x (coroot α) • α := by
  rfl

/-- Any reflection in a non-isotropic vector is an involution. -/
theorem c2Refl_involutive {α : C2Cartan} (hα : c2NormSq α ≠ 0) (x : C2Cartan) :
    c2Refl α (c2Refl α x) = x := by
  have hαα : c2Inner α (coroot α) = 2 := by
    rw [coroot_def, map_smul, smul_eq_mul, ← c2NormSq_def]; field_simp [hα]
  have h1 : c2Inner (x - c2Inner x (coroot α) • α) (coroot α) = -c2Inner x (coroot α) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hαα]; ring
  rw [c2Refl_apply, c2Refl_apply, h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The reflection `r_{α₁}` is an involution. -/
theorem c2Refl_α₁_involutive (x : C2Cartan) : c2Refl α₁ (c2Refl α₁ x) = x :=
  c2Refl_involutive (by rw [α₁_def, c2NormSq_mk]; norm_num) x

/-- The reflection `r_{α₁ + α₂}` is an involution. -/
theorem c2Refl_α₁₂_involutive (x : C2Cartan) : c2Refl (α₁ + α₂) (c2Refl (α₁ + α₂) x) = x :=
  c2Refl_involutive (by rw [← α₁₂_def, α₁₂_eq, c2NormSq_mk]; norm_num) x

private lemma c2Refl_α₁_mk (a b : ℂ) (v : Fin 2 → ℂ) :
    c2Refl α₁ (a, v, b) = (a, ![-v 0, v 1], b) := by
  rw [c2Refl_apply, ← α₁_coroot_def, α₁_coroot_val, α₁_def]
  apply c2_ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, c2Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

private lemma c2Refl_α₁₂_mk (a b : ℂ) (v : Fin 2 → ℂ) :
    c2Refl (α₁ + α₂) (a, v, b) = (a, ![v 0, -v 1], b) := by
  rw [c2Refl_apply, ← α₁₂_def, ← α₁₂_coroot_def, α₁₂_coroot_eq, α₁₂_coroot_val, α₁₂_eq]
  apply c2_ext <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, c2Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

/-- The reflections `r_{α₁}` and `r_{α₁ + α₂}` commute. -/
theorem c2Refl_α₁_comm_α₁₂ :
    (c2Refl α₁).comp (c2Refl (α₁ + α₂)) = (c2Refl (α₁ + α₂)).comp (c2Refl α₁) := by
  apply LinearMap.ext; rintro ⟨a, v, b⟩
  simp only [LinearMap.comp_apply, c2Refl_α₁_mk, c2Refl_α₁₂_mk]; apply c2_ext <;> simp

/-- Reflection `r_{α₁}(α₁) = -α₁`. -/
theorem c2Refl_α₁_α₁ : c2Refl α₁ α₁ = -α₁ := by
  have h := c2Refl_α₁_mk 0 0 ![1, 0]; rw [← α₁_def] at h; rw [h, α₁_def]; apply c2_ext <;> simp
/-- Reflection `r_{α₁}(α₁ + α₂) = α₁ + α₂`. -/
theorem c2Refl_α₁_α₁₂ : c2Refl α₁ (α₁ + α₂) = α₁ + α₂ := by
  have h := c2Refl_α₁_mk 0 0 ![0, 1]; rw [← α₁₂_eq, α₁₂_def] at h
  rw [h, ← α₁₂_def, α₁₂_eq]; apply c2_ext <;> simp
/-- Reflection `r_{α₁+α₂}(α₁) = α₁`. -/
theorem c2Refl_α₁₂_α₁ : c2Refl (α₁ + α₂) α₁ = α₁ := by
  have h := c2Refl_α₁₂_mk 0 0 ![1, 0]; rw [← α₁_def] at h; rw [h, α₁_def]; apply c2_ext <;> simp
/-- Reflection `r_{α₁+α₂}(α₁ + α₂) = -(α₁ + α₂)`. -/
theorem c2Refl_α₁₂_α₁₂ : c2Refl (α₁ + α₂) (α₁ + α₂) = -(α₁ + α₂) := by
  have h := c2Refl_α₁₂_mk 0 0 ![0, 1]; rw [← α₁₂_eq, α₁₂_def] at h
  rw [h, ← α₁₂_def, α₁₂_eq]; apply c2_ext <;> simp
/-- Reflection `r_{α₁}(Λ₀) = Λ₀`. -/
theorem c2Refl_α₁_Λ₀ : c2Refl α₁ Λ₀ = Λ₀ := by
  rw [Λ₀_def, c2Refl_α₁_mk]; apply c2_ext <;> simp
/-- Reflection `r_{α₁}(δ) = δ`. -/
theorem c2Refl_α₁_δ : c2Refl α₁ δ = δ := by
  rw [δ_def, c2Refl_α₁_mk]; apply c2_ext <;> simp
/-- Reflection `r_{α₁+α₂}(Λ₀) = Λ₀`. -/
theorem c2Refl_α₁₂_Λ₀ : c2Refl (α₁ + α₂) Λ₀ = Λ₀ := by
  rw [Λ₀_def, c2Refl_α₁₂_mk]; apply c2_ext <;> simp
/-- Reflection `r_{α₁+α₂}(δ) = δ`. -/
theorem c2Refl_α₁₂_δ : c2Refl (α₁ + α₂) δ = δ := by
  rw [δ_def, c2Refl_α₁₂_mk]; apply c2_ext <;> simp

/-- The set `Δ_Λ^{∨ re} = {γ ∈ Δ^{∨ re} | (Λ + ρ | γ) ∈ ℤ}` of integral coroots for `Λ`. -/
def integralCoroots (Λ : C2Cartan) : Set C2Cartan :=
  {γ ∈ realCoroots | ∃ k : ℤ, c2Inner (Λ + ρ) γ = k}
theorem integralCoroots_def (Λ : C2Cartan) :
    integralCoroots Λ = {γ ∈ realCoroots | ∃ k : ℤ, c2Inner (Λ + ρ) γ = k} := by rfl
@[simp] theorem mem_integralCoroots_iff (Λ γ : C2Cartan) :
    γ ∈ integralCoroots Λ ↔ γ ∈ realCoroots ∧ ∃ k : ℤ, c2Inner (Λ + ρ) γ = k := by rfl

/-! ### Admissible weights of type `S_{(u)}^∨` and their classification -/

/-- Parametrized weight `Λ_{n₁, n₂}^{[K]} = K Λ₀ + ((n₁ - 1)/2) α₁ + ((n₂ - 3)/2) (α₁ + α₂)`. -/
def admissibleWeight (K : ℚ) (n₁ n₂ : ℕ) : C2Cartan :=
  (K : ℂ) • Λ₀ + (((n₁ : ℂ) - 1) / 2) • α₁ + (((n₂ : ℂ) - 3) / 2) • (α₁ + α₂)
theorem admissibleWeight_def (K : ℚ) (n₁ n₂ : ℕ) :
    admissibleWeight K n₁ n₂ =
      (K : ℂ) • Λ₀ + (((n₁ : ℂ) - 1) / 2) • α₁ + (((n₂ : ℂ) - 3) / 2) • (α₁ + α₂) := by rfl

/-- Shifted admissible weight formula
`Λ_{n₁, n₂}^{[K]} + ρ = (K + 3) Λ₀ + (n₁ / 2) α₁ + (n₂ / 2) (α₁ + α₂)`. -/
theorem admissibleWeight_add_ρ (K : ℚ) (n₁ n₂ : ℕ) :
    admissibleWeight K n₁ n₂ + ρ =
      ((K : ℂ) + 3) • Λ₀ + ((n₁ : ℂ) / 2) • α₁ + ((n₂ : ℂ) / 2) • (α₁ + α₂) := by
  rw [admissibleWeight_def, ρ_eq_orth, ← α₁₂_def, Λ₀_def, α₁_def, α₁₂_eq]
  apply c2_ext <;> simp <;> ring

private lemma admissibleWeight_add_ρ_val (K : ℚ) (n₁ n₂ : ℕ) :
    admissibleWeight K n₁ n₂ + ρ = ((K : ℂ) + 3, ![(n₁ : ℂ) / 2, (n₂ : ℂ) / 2], 0) := by
  rw [admissibleWeight_add_ρ, ← α₁₂_def, Λ₀_def, α₁_def, α₁₂_eq]; apply c2_ext <;> simp

/-- Squared norm of the finite part of `Λ_{n₁, n₂}^{[K]} + ρ`. -/
theorem c2NormSq_finitePart_admissibleWeight_add_ρ (K : ℚ) (n₁ n₂ : ℕ) :
    c2NormSq (finitePart (admissibleWeight K n₁ n₂ + ρ)) = ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / 4 := by
  rw [admissibleWeight_add_ρ_val, finitePart_mk, c2NormSq_mk]; simp; ring

@[simp] theorem c2Inner_admissibleWeight_δ (K : ℚ) (n₁ n₂ : ℕ) :
    c2Inner (admissibleWeight K n₁ n₂) δ = (K : ℂ) := by rw [admissibleWeight_def]; simp
@[simp] theorem c2Inner_admissibleWeight_Λ₀ (K : ℚ) (n₁ n₂ : ℕ) :
    c2Inner (admissibleWeight K n₁ n₂) Λ₀ = 0 := by rw [admissibleWeight_def]; simp

/-- Injectivity of `(n₁, n₂) ↦ Λ_{n₁, n₂}^{[K]}` for fixed level `K`. -/
theorem admissibleWeight_injective (K : ℚ) {n₁ n₂ m₁ m₂ : ℕ}
    (h : admissibleWeight K n₁ n₂ = admissibleWeight K m₁ m₂) : n₁ = m₁ ∧ n₂ = m₂ := by
  have hρ : admissibleWeight K n₁ n₂ + ρ = admissibleWeight K m₁ m₂ + ρ := congrArg (· + ρ) h
  rw [admissibleWeight_add_ρ_val, admissibleWeight_add_ρ_val] at hρ
  have h0 := congrArg (fun x : C2Cartan => x.2.1 0) hρ
  have h1 := congrArg (fun x : C2Cartan => x.2.1 1) hρ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨Nat.cast_injective (R := ℂ) (show (n₁ : ℂ) = (m₁ : ℂ) by linear_combination 2 * h0),
    Nat.cast_injective (R := ℂ) (show (n₂ : ℂ) = (m₂ : ℂ) by linear_combination 2 * h1)⟩

/-- The three admissibility conditions for a weight `Λ` of type `S_{(u)}^∨` and level `K`. -/
def SatisfiesAdmissibleConds (u : ℕ) (K : ℚ) (Λ : C2Cartan) : Prop :=
  (∀ γ ∈ posRealCoroots, ¬ ∃ k : ℤ, k ≤ 0 ∧ c2Inner (Λ + ρ) γ = k) ∧
    integralCoroots Λ = subCoroots u ∧ c2Inner Λ δ = (K : ℂ)
theorem satisfiesAdmissibleConds_iff (u : ℕ) (K : ℚ) (Λ : C2Cartan) :
    SatisfiesAdmissibleConds u K Λ ↔
      (∀ γ ∈ posRealCoroots, ¬ ∃ k : ℤ, k ≤ 0 ∧ c2Inner (Λ + ρ) γ = k) ∧
        integralCoroots Λ = subCoroots u ∧ c2Inner Λ δ = (K : ℂ) := by rfl

/-- Normalized admissible weights of type `S_{(u)}^∨` and level `K` (with `(Λ | Λ₀) = 0`). -/
def IsAdmissibleWeight (u : ℕ) (K : ℚ) (Λ : C2Cartan) : Prop :=
  SatisfiesAdmissibleConds u K Λ ∧ c2Inner Λ Λ₀ = 0
theorem isAdmissibleWeight_iff (u : ℕ) (K : ℚ) (Λ : C2Cartan) :
    IsAdmissibleWeight u K Λ ↔ SatisfiesAdmissibleConds u K Λ ∧ c2Inner Λ Λ₀ = 0 := by rfl

/-- The set `P_K^+(S_{(u)}^∨)` of normalized admissible weights of type `S_{(u)}^∨` and
level `K`. -/
def admissibleWeightSet (u : ℕ) (K : ℚ) : Set C2Cartan := {Λ | IsAdmissibleWeight u K Λ}
theorem admissibleWeightSet_def (u : ℕ) (K : ℚ) :
    admissibleWeightSet u K = {Λ | IsAdmissibleWeight u K Λ} := by rfl
@[simp] theorem mem_admissibleWeightSet_iff (u : ℕ) (K : ℚ) (Λ : C2Cartan) :
    Λ ∈ admissibleWeightSet u K ↔ IsAdmissibleWeight u K Λ := by rfl

private lemma shift_α₂_coroot_not_mem_subCoroots (u : ℕ) (n : ℤ) :
    (n : ℂ) • δ + α₂_coroot ∉ subCoroots u := by
  rintro ⟨m, h | h | h | h⟩
  · have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h
    simp [δ_def, α₁_coroot_val, α₂_coroot_val] at h0; norm_num at h0
  · have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h
    simp [δ_def, α₁_coroot_val, α₂_coroot_val] at h0
  · have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h
    simp [δ_def, α₁_coroot_val, α₂_coroot_val] at h0
  · have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h
    simp [δ_def, α₁_coroot_val, α₂_coroot_val] at h0

private lemma two_mul_sub_α₁_mem_subCoroots_iff {u : ℕ} (m : ℤ) :
    (2 * m : ℂ) • δ - α₁_coroot ∈ subCoroots u ↔ (u : ℤ) ∣ m := by
  constructor
  · rintro ⟨n, h | h | h | h⟩
    · have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h
      simp [δ_def, α₁_coroot_val] at h0; norm_num at h0
    · have hδ : (2 * m : ℂ) = (2 * n * u : ℂ) := by
        simpa [δ_def, α₁_coroot_val] using congrArg (fun x : C2Cartan => x.2.2) h
      have hm : (m : ℂ) = ((n * u : ℤ) : ℂ) := by push_cast; linear_combination hδ / 2
      exact ⟨n, by rw [mul_comm]; exact Int.cast_injective hm⟩
    · rw [α₁₂_coroot_val] at h
      have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h; simp [δ_def, α₁_coroot_val] at h0
    · rw [α₁₂_coroot_val] at h
      have h0 := congrArg (fun x : C2Cartan => x.2.1 0) h; simp [δ_def, α₁_coroot_val] at h0
  · rintro ⟨n, rfl⟩; exact ⟨n, Or.inr <| Or.inl (by push_cast; ring_nf)⟩

/-- Necessary arithmetic and structural conditions for a weight satisfying the three
admissibility conditions of type `S_{(u)}^∨` and level `K` (retaining `(Λ | Λ₀) • δ`). -/
theorem lemma_admissible_weight_general {Λ : C2Cartan} {u : ℕ} (hu : 0 < u) {K : ℚ}
    (h : SatisfiesAdmissibleConds u K Λ) :
    Odd u ∧
      ∃ p : ℕ, 2 ≤ p ∧ Nat.Coprime u p ∧ (K : ℚ) + 3 = (p : ℚ) / (u : ℚ) ∧
        ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ < 2 * p ∧ n₂ < 2 * p ∧ n₁ % 2 ≠ n₂ % 2 ∧
          Λ + ρ =
            ((K : ℂ) + 3) • Λ₀ + ((n₁ : ℂ) / 2) • α₁ + ((n₂ : ℂ) / 2) • (α₁ + α₂) +
              c2Inner Λ Λ₀ • δ := by
  rcases h with ⟨hpos, hint, hK⟩
  let L : C2Cartan →ₗ[ℂ] ℂ := c2Inner (Λ + ρ)
  have hL_δ : L δ = (K : ℂ) + 3 := by simp [L, map_add, hK]
  have hpos_int : ∀ (γ : C2Cartan), γ ∈ simpleSubCoroots u → ∃ n : ℕ, 0 < n ∧ L γ = (n : ℂ) := by
    intro γ hγ; have ⟨hsub, hγpos⟩ := simpleSubCoroots_subset hu hγ
    obtain ⟨_, k, hk⟩ := (hint.symm ▸ hsub : γ ∈ integralCoroots Λ)
    have hk_pos : 0 < k := by
      by_contra hle; push Not at hle; exact hpos γ hγpos ⟨k, hle, hk⟩
    exact ⟨k.toNat, by omega, by
      rw [show L γ = (k : ℂ) from hk, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]⟩
  obtain ⟨n₁, hn₁_pos, hk₁⟩ := hpos_int α₁_coroot (by simp [simpleSubCoroots_def])
  obtain ⟨n₂, hn₂_pos, hk₂⟩ :=
    hpos_int (α₁_coroot + (2 : ℂ) • α₂_coroot) (by simp [simpleSubCoroots_def])
  obtain ⟨m₁, hm₁_pos, hm₁⟩ :=
    hpos_int ((2 * u : ℂ) • δ - α₁_coroot) (by simp [simpleSubCoroots_def])
  obtain ⟨m₂, hm₂_pos, hm₂⟩ :=
    hpos_int ((2 * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot)) (by simp [simpleSubCoroots_def])
  set p' : ℕ := m₁ + n₁
  have hp'C : (2 * u : ℂ) * ((K : ℂ) + 3) = (p' : ℂ) := by
    have hsub : L ((2 * u : ℂ) • δ - α₁_coroot) = (2 * u : ℂ) * ((K : ℂ) + 3) - (n₁ : ℂ) := by
      rw [map_sub, map_smul, smul_eq_mul, hL_δ, hk₁]
    rw [hm₁] at hsub; push_cast [p']; linear_combination -hsub
  have hn₂_lt : n₂ < p' := by
    have hsub : (m₂ : ℂ) = (p' : ℂ) - (n₂ : ℂ) := by
      rw [← hm₂, map_sub, map_smul, smul_eq_mul, hL_δ, hk₂, hp'C]
    have hN : m₂ + n₂ = p' := Nat.cast_injective (R := ℂ) (by push_cast; linear_combination hsub)
    omega
  have hα₂_val : L α₂_coroot = ((n₂ : ℂ) - (n₁ : ℂ)) / 2 := by
    have h2 := hk₂; rw [map_add, map_smul, smul_eq_mul, hk₁] at h2; linear_combination h2 / 2
  have hnot_int_α₂ : ∀ n : ℤ, ¬ ∃ k : ℤ, L ((n : ℂ) • δ + α₂_coroot) = k := by
    intro n ⟨k, hk⟩
    exact shift_α₂_coroot_not_mem_subCoroots u n (hint ▸
      ⟨(mem_realCoroots_iff _).mpr ⟨n, Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl⟩, k, hk⟩)
  have hpar : n₁ % 2 ≠ n₂ % 2 := by
    intro heq; obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) := by omega
    apply hnot_int_α₂ 0; refine ⟨q, ?_⟩
    simp only [Int.cast_zero, zero_smul, zero_add, hα₂_val]
    have hqC : ((n₂ : ℂ) - (n₁ : ℂ)) = 2 * (q : ℂ) := by exact_mod_cast hq
    linear_combination hqC / 2
  have hp'_even : Even p' := by
    by_contra hodd; have hmod : p' % 2 = 1 := (Nat.not_even_iff).mp hodd
    obtain ⟨q, hq⟩ : (2 : ℤ) ∣ ((p' : ℤ) + (n₂ : ℤ) - (n₁ : ℤ)) := by omega
    apply hnot_int_α₂ u; refine ⟨q, ?_⟩
    have huK : (u : ℂ) * ((K : ℂ) + 3) = (p' : ℂ) / 2 := by linear_combination hp'C / 2
    rw [map_add, map_smul, smul_eq_mul, Int.cast_natCast, hL_δ, hα₂_val, huK]
    have hqC : (p' : ℂ) + (n₂ : ℂ) - (n₁ : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
    linear_combination hqC / 2
  obtain ⟨p, hp'eq⟩ := hp'_even
  have hcop' : Nat.Coprime u p' := by
    set d := Nat.gcd u p'
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p' hu
    obtain ⟨u₀, hu₀⟩ := Nat.gcd_dvd_left u p'; obtain ⟨p₀, hp₀⟩ := Nat.gcd_dvd_right u p'
    have hu₀_pos : 0 < u₀ := by
      rcases Nat.eq_zero_or_pos u₀ with rfl | h0 <;> [simp at hu₀; exact h0]; omega
    have h2u₀ : (2 * (u₀ : ℂ)) * ((K : ℂ) + 3) = (p₀ : ℂ) := by
      apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd_pos.ne')
      have huC : (u : ℂ) = (d : ℂ) * (u₀ : ℂ) := by exact_mod_cast hu₀
      have hpC : (p' : ℂ) = (d : ℂ) * (p₀ : ℂ) := by exact_mod_cast hp₀
      rw [huC, hpC] at hp'C; linear_combination hp'C
    have hval : L ((2 * (u₀ : ℤ) : ℂ) • δ - α₁_coroot) = ((p₀ - n₁ : ℤ) : ℂ) := by
      rw [map_sub, map_smul, smul_eq_mul, hL_δ, hk₁, Int.cast_natCast]; push_cast
      linear_combination h2u₀
    have hmem : (2 * (u₀ : ℤ) : ℂ) • δ - α₁_coroot ∈ subCoroots u :=
      hint ▸ ⟨(mem_realCoroots_iff _).mpr ⟨u₀, Or.inr <| Or.inl rfl⟩, p₀ - n₁, hval⟩
    have hu_le : u ≤ u₀ :=
      Nat.le_of_dvd hu₀_pos
        (Int.natCast_dvd_natCast.mp ((two_mul_sub_α₁_mem_subCoroots_iff _).mp hmem))
    nlinarith
  have hodd_u : Odd u := by
    have hcop2 : Nat.Coprime u 2 := hcop'.coprime_dvd_right ⟨p, by omega⟩
    rw [Nat.odd_iff]; by_contra h0
    have h1 : 2 ∣ Nat.gcd u 2 := Nat.dvd_gcd (by omega) (dvd_refl 2)
    rw [hcop2.gcd_eq_one] at h1; omega
  have hK_eq : (K : ℚ) + 3 = (p : ℚ) / (u : ℚ) := by
    have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
    have h2Q : (2 * (u : ℚ)) * (K + 3) = 2 * (p : ℚ) :=
      Rat.cast_injective (α := ℂ) (by push_cast; rw [hp'C, hp'eq]; push_cast; ring)
    field_simp [huQ]; linarith
  have hΛρ_eq :
      Λ + ρ =
        ((K : ℂ) + 3) • Λ₀ + ((n₁ : ℂ) / 2) • α₁ + ((n₂ : ℂ) / 2) • (α₁ + α₂) +
          c2Inner Λ Λ₀ • δ := by
    rcases Λ with ⟨a, v, b⟩
    have ha : a = (K : ℂ) := by simpa [δ_def, c2Inner_apply] using hK
    have hb : c2Inner (a, v, b) Λ₀ = b := by simp [Λ₀_def, c2Inner_apply]
    have hv0 : ((a, v, b) + ρ).2.1 0 = (n₁ : ℂ) / 2 := by
      have h1 : c2Inner ((a, v, b) + ρ) α₁_coroot = (n₁ : ℂ) := hk₁
      rw [α₁_coroot_val, c2Inner_def] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        add_zero, zero_add] at h1
      linear_combination h1 / 2
    have hv1 : ((a, v, b) + ρ).2.1 1 = (n₂ : ℂ) / 2 := by
      have h2 : c2Inner ((a, v, b) + ρ) (α₁_coroot + (2 : ℂ) • α₂_coroot) = (n₂ : ℂ) := hk₂
      rw [α₁₂_coroot_val, c2Inner_def] at h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        add_zero, zero_add] at h2
      linear_combination h2 / 2
    rw [hb, ← α₁₂_def]
    apply c2_ext
    · simp [ρ_val, Λ₀_def, α₁_def, α₁₂_eq, δ_def, ha]
    · simpa [Λ₀_def, α₁_def, α₁₂_eq, δ_def] using hv0
    · simpa [Λ₀_def, α₁_def, α₁₂_eq, δ_def] using hv1
    · simp [ρ_val, Λ₀_def, α₁_def, α₁₂_eq, δ_def]
  exact ⟨hodd_u, p, by omega, hcop'.coprime_dvd_right ⟨2, by omega⟩, hK_eq,
    n₁, n₂, hn₁_pos, hn₂_pos, by omega, by omega, hpar, hΛρ_eq⟩

/-- Necessary conditions for a normalized admissible weight of type `S_{(u)}^∨` and level `K`. -/
theorem lemma_admissible_weight {Λ : C2Cartan} {u : ℕ} (hu : 0 < u) {K : ℚ}
    (h : IsAdmissibleWeight u K Λ) :
    Odd u ∧
      ∃ p : ℕ, 2 ≤ p ∧ Nat.Coprime u p ∧ (K : ℚ) + 3 = (p : ℚ) / (u : ℚ) ∧
        ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ < 2 * p ∧ n₂ < 2 * p ∧ n₁ % 2 ≠ n₂ % 2 ∧
          Λ + ρ = ((K : ℂ) + 3) • Λ₀ + ((n₁ : ℂ) / 2) • α₁ + ((n₂ : ℂ) / 2) • (α₁ + α₂) := by
  obtain ⟨hodd, p, hp, hcop, hK, n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, hΛρ⟩ :=
    lemma_admissible_weight_general hu h.1
  rw [h.2, zero_smul, add_zero] at hΛρ
  exact ⟨hodd, p, hp, hcop, hK, n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, hΛρ⟩

private lemma int_dvd_of_two_mul_rat_eq {u p : ℤ} (hu : u ≠ 0) (hcop : IsCoprime u (2 * p))
    (m k : ℤ) (h : ((2 * m : ℤ) : ℂ) * ((p : ℂ) / (u : ℂ)) = (k : ℂ)) : u ∣ m := by
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hmul : (2 * m) * p = k * u := Int.cast_injective (α := ℂ) (by
    push_cast
    have h1 := congrArg (· * (u : ℂ)) h
    rw [mul_assoc, div_mul_cancel₀ _ huC] at h1; push_cast at h1; exact h1)
  exact hcop.dvd_of_dvd_mul_left ⟨k, by linarith⟩

private lemma long_coroot_not_int (u p : ℕ) (m k c : ℤ) (hu : (u : ℂ) ≠ 0) (hodd : Odd u)
    (hc : c % 2 ≠ 0)
    (h : (m : ℂ) * ((p : ℂ) / (u : ℂ)) + (c : ℂ) / 2 = (k : ℂ)) : False := by
  have h2u : ((2 * m * (p : ℤ) + (u : ℤ) * c : ℤ) : ℂ) = ((2 * (u : ℤ) * k : ℤ) : ℂ) := by
    push_cast; field_simp [hu] at h; linear_combination h
  have hZ : 2 * m * (p : ℤ) + (u : ℤ) * c = 2 * (u : ℤ) * k := Int.cast_injective h2u
  have hmod := congrArg (· % 2) hZ
  have hu2 : (u : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hodd
  simp [Int.add_emod, Int.mul_emod, hu2] at hmod; omega

private lemma admissibleWeight_mem_admissibleWeightSet {u p n₁ n₂ : ℕ} {K : ℚ}
    (hu : 0 < u) (hodd : Odd u) (hcop : Nat.Coprime u p) (hK : (u : ℚ) * (K + 3) = (p : ℚ))
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hlt₁ : n₁ < 2 * p) (hlt₂ : n₂ < 2 * p)
    (hpar : n₁ % 2 ≠ n₂ % 2) :
    admissibleWeight K n₁ n₂ ∈ admissibleWeightSet u K := by
  have huZ : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hK3 : (K : ℂ) + 3 = (p : ℂ) / (u : ℂ) := by
    have hKC : (u : ℂ) * ((K : ℂ) + 3) = (p : ℂ) := by exact_mod_cast hK
    rw [eq_div_iff huC, mul_comm]; exact hKC
  have hcop2pZ : IsCoprime (u : ℤ) (2 * (p : ℤ)) := by
    have hcop2 : Nat.Coprime u 2 := by
      rcases hodd with ⟨r, rfl⟩
      rw [Nat.coprime_comm, show 2 * r + 1 = 1 + r * 2 by ring]
      exact (Nat.coprime_add_mul_right_right 2 1 r).mpr (Nat.coprime_one_right 2)
    exact_mod_cast (hcop2.mul_right hcop).isCoprime
  let L : C2Cartan →ₗ[ℂ] ℂ := c2Inner (admissibleWeight K n₁ n₂ + ρ)
  have hL_δ : L δ = (p : ℂ) / (u : ℂ) := by
    simp only [L, admissibleWeight_add_ρ_val, δ_def, c2Inner_apply]; simp [hK3]
  have hL_α₁ : L α₁_coroot = (n₁ : ℂ) := by
    simp only [L, admissibleWeight_add_ρ_val, α₁_coroot_val, c2Inner_apply]; simp
  have hL_α₁₂ : L (α₁_coroot + (2 : ℂ) • α₂_coroot) = (n₂ : ℂ) := by
    simp only [L, admissibleWeight_add_ρ_val, α₁₂_coroot_val, c2Inner_apply]; simp
  have hL_α₂ : L α₂_coroot = ((n₂ : ℂ) - (n₁ : ℂ)) / 2 := by
    simp only [L, admissibleWeight_add_ρ_val, α₂_coroot_val, c2Inner_apply]; simp; ring
  have hL_θ : L (α₁_coroot + α₂_coroot) = ((n₁ : ℂ) + (n₂ : ℂ)) / 2 := by
    simp only [L, admissibleWeight_add_ρ_val, θ_coroot_val, c2Inner_apply]; simp; ring
  have hint : integralCoroots (admissibleWeight K n₁ n₂) = subCoroots u := by
    ext γ; simp only [mem_integralCoroots_iff, mem_subCoroots_iff]
    constructor
    · rintro ⟨hreal, k, hk⟩; have hkL : L γ = (k : ℂ) := hk
      rw [mem_realCoroots_iff] at hreal
      rcases hreal with ⟨m, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
      · obtain ⟨n, rfl⟩ := int_dvd_of_two_mul_rat_eq huZ hcop2pZ m (k - n₁) (by
          rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁] at hkL
          push_cast; linear_combination hkL)
        exact ⟨n, Or.inl (by push_cast; ring_nf)⟩
      · obtain ⟨n, rfl⟩ := int_dvd_of_two_mul_rat_eq huZ hcop2pZ m (k + n₁) (by
          rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁] at hkL
          push_cast; linear_combination hkL)
        exact ⟨n, Or.inr <| Or.inl (by push_cast; ring_nf)⟩
      · obtain ⟨n, rfl⟩ := int_dvd_of_two_mul_rat_eq huZ hcop2pZ m (k - n₂) (by
          rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁₂] at hkL
          push_cast; linear_combination hkL)
        exact ⟨n, Or.inr <| Or.inr <| Or.inl (by push_cast; ring_nf)⟩
      · obtain ⟨n, rfl⟩ := int_dvd_of_two_mul_rat_eq huZ hcop2pZ m (k + n₂) (by
          rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁₂] at hkL
          push_cast; linear_combination hkL)
        exact ⟨n, Or.inr <| Or.inr <| Or.inr (by push_cast; ring_nf)⟩
      · exact (long_coroot_not_int u p m k ((n₂ : ℤ) - n₁) huC hodd (by omega) (by
          rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₂] at hkL
          push_cast; linear_combination hkL)).elim
      · exact (long_coroot_not_int u p m k ((n₁ : ℤ) - n₂) huC hodd (by omega) (by
          rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₂] at hkL
          push_cast; linear_combination hkL)).elim
      · exact (long_coroot_not_int u p m k ((n₁ : ℤ) + n₂) huC hodd (by omega) (by
          rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_θ] at hkL
          push_cast; linear_combination hkL)).elim
      · exact (long_coroot_not_int u p m k (-((n₁ : ℤ) + n₂)) huC hodd (by omega) (by
          rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_θ] at hkL
          push_cast; linear_combination hkL)).elim
    · rintro ⟨n, rfl | rfl | rfl | rfl⟩
      · refine ⟨(mem_realCoroots_iff _).mpr ⟨n * u, Or.inl (by push_cast; ring_nf)⟩,
          2 * n * (p : ℤ) + n₁, ?_⟩
        change L _ = _; rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁]
        push_cast; field_simp [huC]
      · refine ⟨(mem_realCoroots_iff _).mpr ⟨n * u, Or.inr <| Or.inl (by push_cast; ring_nf)⟩,
          2 * n * (p : ℤ) - n₁, ?_⟩
        change L _ = _; rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁]
        push_cast; field_simp [huC]
      · refine ⟨(mem_realCoroots_iff _).mpr
          ⟨n * u, Or.inr <| Or.inr <| Or.inl (by push_cast; ring_nf)⟩, 2 * n * (p : ℤ) + n₂, ?_⟩
        change L _ = _; rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁₂]
        push_cast; field_simp [huC]
      · refine ⟨(mem_realCoroots_iff _).mpr
          ⟨n * u, Or.inr <| Or.inr <| Or.inr <| Or.inl (by push_cast; ring_nf)⟩,
          2 * n * (p : ℤ) - n₂, ?_⟩
        change L _ = _; rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁₂]
        push_cast; field_simp [huC]
  rw [mem_admissibleWeightSet_iff]
  refine ⟨⟨?_, hint, c2Inner_admissibleWeight_δ K n₁ n₂⟩, c2Inner_admissibleWeight_Λ₀ K n₁ n₂⟩
  intro γ hγ ⟨k, hkle, hk⟩
  have hu1 : (1 : ℤ) ≤ (u : ℤ) := by omega
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by omega
  rcases (hint ▸ ⟨hγ.1, k, hk⟩ : γ ∈ subCoroots u) with ⟨n, rfl | rfl | rfl | rfl⟩
  · have hρ : 0 < 6 * n * (u : ℤ) + 1 := int_cast_eq_ofReal_pos.mp
      ((show c2Inner ρ ((2 * n * u : ℂ) • δ + α₁_coroot) = ((6 * n * u + 1 : ℤ) : ℂ) by
        simp; ring) ▸ hγ.2)
    have hn0 : 0 ≤ n := by nlinarith
    have hk_eq : k = 2 * n * (p : ℤ) + n₁ := Int.cast_injective (α := ℂ) (by
      rw [← hk]; change L _ = _; rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁]
      push_cast; field_simp [huC])
    nlinarith
  · have hρ : 0 < 6 * n * (u : ℤ) - 1 := int_cast_eq_ofReal_pos.mp
      ((show c2Inner ρ ((2 * n * u : ℂ) • δ - α₁_coroot) = ((6 * n * u - 1 : ℤ) : ℂ) by
        simp; ring) ▸ hγ.2)
    have hn1 : 1 ≤ n := by nlinarith
    have hk_eq : k = 2 * n * (p : ℤ) - n₁ := Int.cast_injective (α := ℂ) (by
      rw [← hk]; change L _ = _; rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁]
      push_cast; field_simp [huC])
    nlinarith
  · have hρ : 0 < 6 * n * (u : ℤ) + 3 := int_cast_eq_ofReal_pos.mp
      ((show c2Inner ρ ((2 * n * u : ℂ) • δ + (α₁_coroot + (2 : ℂ) • α₂_coroot)) =
        ((6 * n * u + 3 : ℤ) : ℂ) by simp; ring) ▸ hγ.2)
    have hn0 : 0 ≤ n := by nlinarith
    have hk_eq : k = 2 * n * (p : ℤ) + n₂ := Int.cast_injective (α := ℂ) (by
      rw [← hk]; change L _ = _; rw [map_add, map_smul, smul_eq_mul, hL_δ, hL_α₁₂]
      push_cast; field_simp [huC])
    nlinarith
  · have hρ : 0 < 6 * n * (u : ℤ) - 3 := int_cast_eq_ofReal_pos.mp
      ((show c2Inner ρ ((2 * n * u : ℂ) • δ - (α₁_coroot + (2 : ℂ) • α₂_coroot)) =
        ((6 * n * u - 3 : ℤ) : ℂ) by simp; ring) ▸ hγ.2)
    have hn1 : 1 ≤ n := by nlinarith
    have hk_eq : k = 2 * n * (p : ℤ) - n₂ := Int.cast_injective (α := ℂ) (by
      rw [← hk]; change L _ = _; rw [map_sub, map_smul, smul_eq_mul, hL_δ, hL_α₁₂]
      push_cast; field_simp [huC])
    nlinarith

/-- Nonemptiness criterion for the set `P_K^+(S_{(u)}^∨)` of admissible weights. -/
theorem prop_admissibleWeightSet_nonempty_iff {u : ℕ} (hu : 0 < u) (K : ℚ) :
    (admissibleWeightSet u K).Nonempty ↔
      Odd u ∧ ∃ p : ℕ, 2 ≤ p ∧ Nat.Coprime u p ∧ (u : ℚ) * (K + 3) = (p : ℚ) := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    obtain ⟨hodd, p, hp, hcop, hK, _⟩ := lemma_admissible_weight hu hΛ
    have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
    exact ⟨hodd, p, hp, hcop, by rw [hK]; field_simp [huQ]⟩
  · rintro ⟨hodd, p, hp, hcop, hK⟩
    exact ⟨admissibleWeight K 1 2, admissibleWeight_mem_admissibleWeightSet hu hodd hcop hK
      (by omega) (by omega) (by omega) (by omega) (by decide)⟩

/-- Explicit parametrization of `P_K^+(S_{(u)}^∨)` by pairs `(n₁, n₂)` of opposite parity. -/
theorem prop_admissibleWeightSet_eq {u p : ℕ} {K : ℚ} (hu : 0 < u) (hodd : Odd u)
    (hp : 2 ≤ p) (hcop : Nat.Coprime u p) (hK : (u : ℚ) * (K + 3) = (p : ℚ)) :
    admissibleWeightSet u K =
      {Λ | ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ < 2 * p ∧ n₂ < 2 * p ∧ n₁ % 2 ≠ n₂ % 2 ∧
        Λ = admissibleWeight K n₁ n₂} := by
  ext Λ; simp only [mem_admissibleWeightSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hΛ
    obtain ⟨_, p', _, _, hK', n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, hΛρ⟩ :=
      lemma_admissible_weight hu hΛ
    have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
    have hpp' : p' = p := Nat.cast_injective (R := ℚ) (by
      have h1 : (u : ℚ) * (K + 3) = (p' : ℚ) := by rw [hK']; field_simp [huQ]
      linarith)
    subst hpp'
    exact ⟨n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar,
      add_right_cancel (by rw [hΛρ, admissibleWeight_add_ρ])⟩
  · rintro ⟨n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, rfl⟩
    exact (mem_admissibleWeightSet_iff u K _).mp
      (admissibleWeight_mem_admissibleWeightSet hu hodd hcop hK hn₁ hn₂ hlt₁ hlt₂ hpar)

/-- Involution symmetries of `P_K^+(S_{(u)}^∨)` under `n₁ ↦ 2u(K+3) - n₁` and
`n₂ ↦ 2u(K+3) - n₂`. -/
theorem prop_admissibleWeightSet_symm {u p n₁ n₂ : ℕ} {K : ℚ} (hu : 0 < u)
    (hp : (u : ℚ) * (K + 3) = (p : ℚ))
    (h : admissibleWeight K n₁ n₂ ∈ admissibleWeightSet u K) :
    admissibleWeight K (2 * p - n₁) n₂ ∈ admissibleWeightSet u K ∧
      admissibleWeight K n₁ (2 * p - n₂) ∈ admissibleWeightSet u K ∧
      admissibleWeight K (2 * p - n₁) (2 * p - n₂) ∈ admissibleWeightSet u K := by
  obtain ⟨hodd, p', hp', hcop', hK'⟩ := (prop_admissibleWeightSet_nonempty_iff hu K).mp ⟨_, h⟩
  have hpp' : p' = p := Nat.cast_injective (R := ℚ) (hK'.symm.trans hp)
  subst hpp'
  rw [prop_admissibleWeightSet_eq hu hodd hp' hcop' hp] at h ⊢
  obtain ⟨m₁, m₂, hm₁, hm₂, hlt₁, hlt₂, hpar, heq⟩ := h
  obtain ⟨rfl, rfl⟩ := admissibleWeight_injective K heq
  exact ⟨⟨2 * p' - n₁, n₂, by omega, hm₂, by omega, hlt₂, by omega, rfl⟩,
    ⟨n₁, 2 * p' - n₂, hm₁, by omega, hlt₁, by omega, by omega, rfl⟩,
    ⟨2 * p' - n₁, 2 * p' - n₂, by omega, by omega, by omega, by omega, by omega, rfl⟩⟩

/-- For `u = 1`, `P_K^+(S_{(1)}^∨)` is nonempty if and only if `K` is an integer `≥ -1`. -/
theorem admissibleWeightSet_one_nonempty_iff (K : ℚ) :
    (admissibleWeightSet 1 K).Nonempty ↔ ∃ k : ℤ, -1 ≤ k ∧ K = (k : ℚ) := by
  rw [prop_admissibleWeightSet_nonempty_iff (by norm_num)]
  constructor
  · rintro ⟨_, p, hp, _, hK⟩
    refine ⟨(p : ℤ) - 3, by omega, ?_⟩
    have hK' : K + 3 = (p : ℚ) := by simpa using hK
    push_cast; linarith
  · rintro ⟨k, hk, rfl⟩
    refine ⟨odd_one, (k + 3).toNat, by omega, Nat.coprime_one_left _, ?_⟩
    have hto : ((k + 3).toNat : ℤ) = k + 3 := Int.toNat_of_nonneg (by omega)
    have htoQ : ((k + 3).toNat : ℚ) = (k : ℚ) + 3 := by exact_mod_cast hto
    rw [htoQ]; ring

/-- Explicit membership characterization for `P_K^+(S_{(1)}^∨)` at integer level `K ≥ -1`. -/
theorem mem_admissibleWeightSet_one_iff {K : ℤ} (hK : -1 ≤ K) (Λ : C2Cartan) :
    Λ ∈ admissibleWeightSet 1 (K : ℚ) ↔
      ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ 0 < n₂ ∧ n₁ < 2 * (K + 3).toNat ∧ n₂ < 2 * (K + 3).toNat ∧
        n₁ % 2 ≠ n₂ % 2 ∧ Λ = admissibleWeight (K : ℚ) n₁ n₂ := by
  have hto : ((K + 3).toNat : ℤ) = K + 3 := Int.toNat_of_nonneg (by omega)
  have htoQ : (1 : ℚ) * ((K : ℚ) + 3) = ((K + 3).toNat : ℚ) := by
    have h1 : ((K + 3).toNat : ℚ) = (K : ℚ) + 3 := by exact_mod_cast hto
    linarith
  rw [prop_admissibleWeightSet_eq (by norm_num) odd_one (by omega) (Nat.coprime_one_left _) htoQ]
  rfl

end Papers.arxiv_2512_10556

end
end
