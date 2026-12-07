module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.SymmetryHamiltonian

import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Multi-Quasi-Hamiltonian Family from `s ≥ 6` Symmetries (Theorem 3.3)

Formalization of Theorem 3.3 (`main.tex:638-653`) from Section 3 of C. Sardón and
X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`),
proved under standard Lean axioms.

For `s = k + 6 ≥ 6` and each prefix index `i : Fin (k + 2)` (`1 ≤ i ≤ s - 4`), deleting `X_i`
yields `k + 2` non-decomposable, non-Nambu–Poisson, generalized `(s - 2)`-Poisson structures
`removedSymmetryMultivector Γ X i`, each making `Γ` multi-quasi-Hamiltonian with `Γ`-invariant
multiplier `removedSymmetryMultiplier X h i`, together with a globally rescaled generalized
Hamiltonian structure `rescaledRemovedSymmetryMultivector Γ X h i hne` wherever the multiplier is
nowhere vanishing.

## Main declarations

- `removedSymmetryMultivector`, `removedSymmetryMultivector_eq_wedgeVectorFields_add`,
  `removedSymmetryMultiplier`, `rescaledRemovedSymmetryMultivector`.
- `not_isDecomposable_and_not_isNambuPoisson_removedSymmetryMultivector`,
  `isGeneralizedPoisson_removedSymmetryMultivector`, `lieDeriv_removedSymmetryMultivector`,
  `hamiltonianVectorFieldOf_and_isConstantOfMotion_removedSymmetryMultivector`,
  `isQuasiGeneralizedHamiltonian_removedSymmetryMultivector`,
  `isGeneralizedPoisson_and_hamiltonian_rescaledRemovedSymmetryMultivector`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 3, Theorem 3.3, `main.tex:638-653`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

open SmoothMultivector (IsConstantOfMotion)

noncomputable section

section MultiConstruction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions
variable [IsManifold I ∞ M]

/-- The `i`-th reduced `(s - 2)`-multivector field `𝒩_i` (`s = k + 6 ≥ 6`, `i : Fin (k + 2)`
corresponding to `1 ≤ i ≤ s - 4`, order `k + 4 = s - 2`) of Theorem 3.3 (`main.tex:638-641`),
obtained by removing `X_i` from the common prefix `X₁, …, X_{s-4}`. -/
def removedSymmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (k + 2)) : SmoothMultivector I M (k + 4) :=
  symmetryMultivector Γ ((Fin.castAdd 4 i).removeNth X)

/-- Definitional formula for `removedSymmetryMultivector`. -/
theorem removedSymmetryMultivector_def {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (k + 2)) :
    removedSymmetryMultivector Γ X i =
      symmetryMultivector Γ ((Fin.castAdd 4 i).removeNth X) := by rfl

/-- Explicit wedge-sum formula for `removedSymmetryMultivector Γ X i` matching `main.tex:641`. -/
theorem removedSymmetryMultivector_eq_wedgeVectorFields_add {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (k + 2)) :
    removedSymmetryMultivector Γ X i =
      SmoothMultivector.wedgeVectorFields
          (Fin.cons Γ (Fin.append (i.removeNth fun j : Fin (k + 2) ↦ X (Fin.castAdd 4 j))
            ![X (Fin.natAdd (k + 2) (0 : Fin 4)), X (Fin.natAdd (k + 2) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _)) +
        SmoothMultivector.wedgeVectorFields
          (Fin.cons Γ (Fin.append (i.removeNth fun j : Fin (k + 2) ↦ X (Fin.castAdd 4 j))
            ![X (Fin.natAdd (k + 2) (2 : Fin 4)), X (Fin.natAdd (k + 2) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _)) := by
  rw [removedSymmetryMultivector_def, symmetryMultivector_def]
  have hpre : (fun r : Fin (k + 1) ↦ ((Fin.castAdd 4 i).removeNth X) (Fin.castAdd 4 r)) =
      i.removeNth fun j : Fin (k + 2) ↦ X (Fin.castAdd 4 j) := by
    ext r; simp only [Fin.removeNth, Fin.succAbove]; split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd h1 h2 | exact absurd h2 h1
  have htail (l : Fin 4) :
      ((Fin.castAdd 4 i).removeNth X) (Fin.natAdd (k + 1) l) = X (Fin.natAdd (k + 2) l) := by
    have hle : Fin.castAdd 4 i ≤ (Fin.natAdd (k + 1) l).castSucc := by
      change i.1 ≤ (k + 1) + l.1; have := i.2; omega
    simp only [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hle]
    exact congrArg X (Fin.ext (by simp; omega))
  rw [hpre, htail 0, htail 1, htail 2, htail 3]

/-- The `i`-th reduced multiplier (`i : Fin (k + 2)`) obtained by contracting the reduced
`(s - 3)`-multivector with `dh₁ ∧ ⋯ ∧ dĥ_i ∧ ⋯ ∧ dh_{s-2}` (`main.tex:649, 852`). -/
def removedSymmetryMultiplier {k : ℕ}
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2)) : C^∞⟮I, M; ℝ⟯ :=
  symmetryMultiplier ((Fin.castAdd 4 i).removeNth X) ((Fin.castAdd 2 i).removeNth h)

/-- Definitional formula for `removedSymmetryMultiplier`. -/
theorem removedSymmetryMultiplier_def {k : ℕ}
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2)) :
    removedSymmetryMultiplier X h i =
      symmetryMultiplier ((Fin.castAdd 4 i).removeNth X) ((Fin.castAdd 2 i).removeNth h) := by rfl

/-- Pointwise evaluation formula for `removedSymmetryMultiplier`. -/
@[simp, grind =]
theorem removedSymmetryMultiplier_apply {k : ℕ}
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2)) (x : M) :
    removedSymmetryMultiplier X h i x =
      symmetryMultiplier ((Fin.castAdd 4 i).removeNth X) ((Fin.castAdd 2 i).removeNth h) x := by
  rfl

/-- The rescaled `(s - 2)`-multivector field `𝒥_i` of Theorem 3.3 (`main.tex:649`)
for `s = k + 6 ≥ 6` and `i : Fin (k + 2)` when `removedSymmetryMultiplier X h i` is nowhere
vanishing. -/
def rescaledRemovedSymmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2))
    (hne : ∀ x : M, removedSymmetryMultiplier X h i x ≠ 0) : SmoothMultivector I M (k + 4) :=
  rescaledSymmetryMultivector Γ ((Fin.castAdd 4 i).removeNth X)
    ((Fin.castAdd 2 i).removeNth h)
    (fun x ↦ by simpa only [removedSymmetryMultiplier_apply] using hne x)

/-- Definitional formula for `rescaledRemovedSymmetryMultivector`. -/
theorem rescaledRemovedSymmetryMultivector_def {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2))
    (hne : ∀ x : M, removedSymmetryMultiplier X h i x ≠ 0) :
    rescaledRemovedSymmetryMultivector Γ X h i hne =
      rescaledSymmetryMultivector Γ ((Fin.castAdd 4 i).removeNth X)
        ((Fin.castAdd 2 i).removeNth h)
        (fun x ↦ by simpa only [removedSymmetryMultiplier_apply] using hne x) := by rfl

/-- Pointwise evaluation formula for `rescaledRemovedSymmetryMultivector`. -/
@[simp, grind =]
theorem rescaledRemovedSymmetryMultivector_apply {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯) (i : Fin (k + 2))
    (hne : ∀ x : M, removedSymmetryMultiplier X h i x ≠ 0) (x : M) :
    rescaledRemovedSymmetryMultivector Γ X h i hne x =
      ((-1 : ℝ) ^ (k + 3) * (removedSymmetryMultiplier X h i x)⁻¹) •
        removedSymmetryMultivector Γ X i x := by
  rw [rescaledRemovedSymmetryMultivector_def, rescaledSymmetryMultivector_apply,
    removedSymmetryMultiplier_apply, removedSymmetryMultivector_def]

end Definitions

section Theorem33
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
private lemma wedge_cons_removeNth_ne_zero {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x₀ : M}
    (hx₀ : (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0) (i : Fin (k + 2)) :
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ ((Fin.castAdd 4 i).removeNth X))) x₀ ≠ 0 := by
  let GX : Fin (k + 7) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := Fin.cons Γ X
  let GX' : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Fin.cons Γ ((Fin.castAdd 4 i).removeNth X)
  change (SmoothMultivector.wedgeVectorFields GX) x₀ ≠ 0 at hx₀
  change (SmoothMultivector.wedgeVectorFields GX') x₀ ≠ 0
  rw [SmoothMultivector.wedgeVectorFields_apply, exteriorPower.ιMulti_ne_zero_iff] at hx₀ ⊢
  have hcomp : (fun j : Fin (k + 6) ↦ GX' j x₀) =
      (fun j : Fin (k + 7) ↦ GX j x₀) ∘ ((Fin.castAdd 4 i).succ).succAbove := by
    ext j; cases j using Fin.cases with
    | zero => rfl
    | succ r => simp only [GX, GX', Fin.cons_succ, Function.comp_apply, Fin.succ_succAbove_succ,
        Fin.removeNth]
  rw [hcomp]; exact hx₀.comp _ Fin.succAbove_right_injective

/-- **Theorem 3.3, non-decomposability (`main.tex:644`)**: for `s = k + 6 ≥ 6` and
`i : Fin (k + 2)`, if `Γ ∧ X₁ ∧ ⋯ ∧ X_s ≢ 0`, then `removedSymmetryMultivector Γ X i` is
non-decomposable and not Nambu–Poisson. -/
theorem not_isDecomposable_and_not_isNambuPoisson_removedSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0)
    (i : Fin (k + 2)) :
    ¬ (removedSymmetryMultivector Γ X i).IsDecomposable ∧
      ¬ (removedSymmetryMultivector Γ X i).IsNambuPoisson := by
  obtain ⟨x₀, hx₀⟩ := hlin; have hi := wedge_cons_removeNth_ne_zero hx₀ i
  rw [removedSymmetryMultivector_def]
  exact ⟨not_isDecomposable_symmetryMultivector ⟨x₀, hi⟩,
    not_isNambuPoisson_symmetryMultivector ⟨x₀, hi⟩⟩

/-- **Theorem 3.3, generalized `(s - 2)`-Poisson property (`main.tex:639-644`)**:
for `s = k + 6 ≥ 6` and every `i : Fin (k + 2)` (`1 ≤ i ≤ s - 4`), under commuting symmetries of
`Γ`, `removedSymmetryMultivector Γ X i` defines a generalized `(k + 4)`-Poisson structure on `M`. -/
theorem isGeneralizedPoisson_removedSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ j : Fin (k + 6), VectorField.mlieBracket I (X j) Γ = 0)
    (hXX : ∀ j l : Fin (k + 6), VectorField.mlieBracket I (X j) (X l) = 0) (i : Fin (k + 2)) :
    (removedSymmetryMultivector Γ X i).IsGeneralizedPoisson := by
  rw [removedSymmetryMultivector_def]
  exact isGeneralizedPoisson_symmetryMultivector
    (IsRelaxedSymmetryFamily.of_commuting (fun _ ↦ hΓ _) (fun _ _ ↦ hXX _ _))

/-- Flow invariance `L_Γ (removedSymmetryMultivector Γ X i) = 0` (`main.tex:638-650`). -/
theorem lieDeriv_removedSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ j : Fin (k + 6), VectorField.mlieBracket I (X j) Γ = 0) (i : Fin (k + 2)) :
    (removedSymmetryMultivector Γ X i).lieDeriv Γ = 0 := by
  rw [removedSymmetryMultivector_def]; exact lieDeriv_symmetryMultivector fun _ ↦ hΓ _

/-- **Theorem 3.3, contraction and conserved multiplier (`main.tex:643-645`)**:
for every `i : Fin (k + 2)`, `hamiltonianVectorFieldOf` of `(h₁, …, ĥ_i, …, h_{s-2})` with respect
to `removedSymmetryMultivector Γ X i` equals `((-1)^{k+3} • removedSymmetryMultiplier X h i) • Γ`,
and `removedSymmetryMultiplier X h i` is a constant of motion of `Γ`. -/
theorem hamiltonianVectorFieldOf_and_isConstantOfMotion_removedSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ j : Fin (k + 6), VectorField.mlieBracket I (X j) Γ = 0)
    {h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 4), IsConstantOfMotion Γ (h r))
    (i : Fin (k + 2)) :
    (removedSymmetryMultivector Γ X i).hamiltonianVectorFieldOf ((Fin.castAdd 2 i).removeNth h) =
        (((-1 : ℝ) ^ (k + 3)) • removedSymmetryMultiplier X h i) • Γ ∧
      IsConstantOfMotion Γ (removedSymmetryMultiplier X h i) := by
  rw [removedSymmetryMultivector_def, removedSymmetryMultiplier_def]
  exact ⟨hamiltonianVectorFieldOf_symmetryMultivector Γ _ (fun _ ↦ hh _),
    isConstantOfMotion_symmetryMultiplier (fun _ ↦ hΓ _)
      (h := (Fin.castAdd 2 i).removeNth h) (fun _ ↦ hh _)⟩

/-- **Theorem 3.3, multi-quasi-Hamiltonian dynamics (`main.tex:643-645`)**: for every
`i : Fin (k + 2)` such that `removedSymmetryMultiplier X h i` is nonvanishing on an open dense
subset of the nonempty manifold `M`, `Γ` is quasi-generalized Hamiltonian with respect to
`removedSymmetryMultivector Γ X i` and `(h₁, …, ĥ_i, …, h_{s-2})`, and
`removedSymmetryMultiplier X h i` is a constant of motion of `Γ`. -/
theorem isQuasiGeneralizedHamiltonian_removedSymmetryMultivector [Nonempty M] {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ j : Fin (k + 6), VectorField.mlieBracket I (X j) Γ = 0)
    {h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 4), IsConstantOfMotion Γ (h r))
    (i : Fin (k + 2)) (hdense : Dense {x : M | removedSymmetryMultiplier X h i x ≠ 0}) :
    (removedSymmetryMultivector Γ X i).hamiltonianVectorFieldOf ((Fin.castAdd 2 i).removeNth h) =
        (((-1 : ℝ) ^ (k + 3)) • removedSymmetryMultiplier X h i) • Γ ∧
      (removedSymmetryMultivector Γ X i).IsQuasiGeneralizedHamiltonian Γ ∧
      IsConstantOfMotion Γ (removedSymmetryMultiplier X h i) := by
  have hpair :=
    hamiltonianVectorFieldOf_and_isConstantOfMotion_removedSymmetryMultivector hΓ hh i
  refine ⟨hpair.1, ?_, hpair.2⟩
  rw [removedSymmetryMultivector_def]
  exact isQuasiGeneralizedHamiltonian_symmetryMultivector Γ _
    (h := (Fin.castAdd 2 i).removeNth h) (fun _ ↦ hh _)
    (by simpa only [removedSymmetryMultiplier_apply] using hdense)

/-- **Repaired Theorem 3.3 rescaling (`main.tex:649`)**: for `s = k + 6 ≥ 6` and
`i : Fin (k + 2)`, wherever `removedSymmetryMultiplier X h i` is nowhere vanishing,
`rescaledRemovedSymmetryMultivector Γ X h i hne` is a non-decomposable generalized `(s - 2)`-Poisson
structure under which `Γ` is the Hamiltonian vector field of `(h₁, …, ĥ_i, …, h_{s-2})`. -/
theorem isGeneralizedPoisson_and_hamiltonian_rescaledRemovedSymmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 6) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0)
    (hΓ : ∀ j : Fin (k + 6), VectorField.mlieBracket I (X j) Γ = 0)
    (hXX : ∀ j l : Fin (k + 6), VectorField.mlieBracket I (X j) (X l) = 0)
    {h : Fin (k + 4) → C^∞⟮I, M; ℝ⟯} (hh : ∀ r : Fin (k + 4), IsConstantOfMotion Γ (h r))
    (i : Fin (k + 2)) (hne : ∀ x : M, removedSymmetryMultiplier X h i x ≠ 0) :
    (rescaledRemovedSymmetryMultivector Γ X h i hne).IsGeneralizedPoisson ∧
      (rescaledRemovedSymmetryMultivector Γ X h i hne).hamiltonianVectorFieldOf
        ((Fin.castAdd 2 i).removeNth h) = Γ ∧
      (rescaledRemovedSymmetryMultivector Γ X h i hne).IsGeneralizedHamiltonian Γ ∧
      ¬ (rescaledRemovedSymmetryMultivector Γ X h i hne).IsDecomposable ∧
      ¬ (rescaledRemovedSymmetryMultivector Γ X h i hne).IsNambuPoisson := by
  obtain ⟨x₀, hx₀⟩ := hlin; have hi := wedge_cons_removeNth_ne_zero hx₀ i
  have hrel := IsRelaxedSymmetryFamily.of_commuting
    (Γ := Γ) (X := (Fin.castAdd 4 i).removeNth X) (fun _ ↦ hΓ _) (fun _ _ ↦ hXX _ _)
  let hne' : ∀ x : M,
      symmetryMultiplier ((Fin.castAdd 4 i).removeNth X) ((Fin.castAdd 2 i).removeNth h) x ≠ 0 :=
    fun x ↦ by simpa only [removedSymmetryMultiplier_apply] using hne x
  have hnd := not_isDecomposable_and_not_isNambuPoisson_rescaledSymmetryMultivector hne' ⟨x₀, hi⟩
  rw [rescaledRemovedSymmetryMultivector_def]
  exact ⟨isGeneralizedPoisson_rescaledSymmetryMultivector hrel (fun _ ↦ hh _) hne',
    hamiltonianVectorFieldOf_rescaledSymmetryMultivector Γ _ (fun _ ↦ hh _) hne',
    isGeneralizedHamiltonian_rescaledSymmetryMultivector Γ _ (fun _ ↦ hh _) hne',
    hnd.1, hnd.2⟩

end Theorem33
end MultiConstruction
end
end Papers.arxiv_2510_08307
