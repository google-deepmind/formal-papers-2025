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

public import Papers.arxiv_2510_08307.OddOrderCriteria
public import Papers.arxiv_2510_08307.SchoutenGradedIdentities
public import Papers.arxiv_2510_08307.CoordinateSpace

import PaperLib.LinearAlgebra.ExteriorPower.WeitzenbockDecomposability
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Higher-Order Non-Decomposable Generalized Poisson Structures from Symmetries

Formalization of the symmetry multivector construction, non-decomposability, Lie-derivative
invariance, and generalized `(s - 1)`-Poisson criteria in Theorem 3.1
(`main.tex:351-482`), Remark 3.1 (`main.tex:485-495`), and Remark 3.4 (`main.tex:633-635`) from
Section 3 of C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson
Geometry* (`arXiv:2510.08307v1`), proved under standard Lean axioms. See `SymmetryHamiltonian`,
`SymmetryMultiConstruction`, and `SymmetryCounterexamples` for quasi-Hamiltonian / rescaled
dynamics, Theorem 3.3, and boundary counterexamples.

## Main declarations

- `symmetryReducedMultivector`, `symmetryMultivector`, `symmetryMultiplier`,
  `IsRelaxedSymmetryFamily`, `IsRelaxedSymmetryFamily.of_commuting`.
- `not_isPointwiseDecomposableAt_symmetryMultivector`, `not_isDecomposable_symmetryMultivector`,
  `not_isNambuPoisson_symmetryMultivector`.
- `coe_symmetryMultivector_eq_wedge`, `symmetryMultivector_eq_ofVectorField_wedge`,
  `satisfiesPluckerCondition_symmetryMultivector`, `lieDeriv_symmetryReducedMultivector`,
  `lieDeriv_symmetryMultivector`, `schoutenBracket_symmetryMultivector_self`,
  `satisfiesCoordLieDerivCondition_symmetryMultivector`, `isGeneralizedPoisson_symmetryMultivector`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 3, Theorem 3.1 `main.tex:351-461`,
  Remark 3.1 `main.tex:485-495`, and Remark 3.4 `main.tex:633-635`).

## Formalization notes

See `README.md#formalization-notes` and `SymmetryCounterexamples` for boundary discrepancies in
`arXiv:2510.08307v1`.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

/-! ### Private algebraic, index, and manifold helpers -/

section Helpers

private lemma fin2_eq (l : Fin 2) : l = 0 ∨ l = 1 := by fin_cases l <;> simp

private lemma interiorCovector_eq_interiorDual {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {r : ℕ} (α : Dual R V) (θ : ⋀[R]^(r + 1) V) :
    interiorCovector α θ = exteriorPower.interiorDual R r α θ :=
  Subtype.ext ((coe_interiorCovector α θ).trans (exteriorPower.coe_interiorDual α θ).symm)

private lemma interiorCovector_add_theta {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {r : ℕ} (α : Dual R V) (θ₁ θ₂ : ⋀[R]^(r + 1) V) :
    interiorCovector α (θ₁ + θ₂) = interiorCovector α θ₁ + interiorCovector α θ₂ := by
  simp_rw [interiorCovector_eq_interiorDual]; exact map_add _ _ _

private lemma exists_prefix_ne_pair {k : ℕ} (hk : 1 ≤ k) (j l : Fin (k + 4)) :
    ∃ c : Fin (k + 2), Fin.castAdd 2 c ≠ j ∧ Fin.castAdd 2 c ≠ l := by
  obtain ⟨n, hn, hnj, hnl⟩ : ∃ n : ℕ, n < 3 ∧ n ≠ j.1 ∧ n ≠ l.1 := by
    by_cases h0 : 0 ≠ j.1 ∧ 0 ≠ l.1
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : 1 ≠ j.1 ∧ 1 ≠ l.1
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  exact ⟨⟨n, by omega⟩, fun h ↦ hnj (congrArg Fin.val h), fun h ↦ hnl (congrArg Fin.val h)⟩

private lemma plucker_wedge_of_common_prefix {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (hk : 1 ≤ k) {u w : Fin (k + 4) → V}
    (hpre : ∀ c : Fin (k + 2), u (Fin.castAdd 2 c) = w (Fin.castAdd 2 c)) (α β : Dual ℝ V) :
    exteriorPower.wedge ℝ V (k + 3) (k + 3)
      (interiorCovector α (exteriorPower.ιMulti ℝ (k + 4) u))
      (interiorCovector β (exteriorPower.ιMulti ℝ (k + 4) w)) = 0 := by
  rw [interiorCovector_ιMulti, interiorCovector_ιMulti, map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul (exteriorPower.wedge ℝ V (k + 3) (k + 3)), LinearMap.smul_apply, map_smul,
    smul_eq_zero]
  refine Or.inr (smul_eq_zero.mpr (Or.inr ?_)); rw [exteriorPower.wedge_ιMulti]
  obtain ⟨c, hcj, hcl⟩ := exists_prefix_ne_pair hk j l
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hcj; obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hcl
  have hne : Fin.castAdd (k + 3) a ≠ Fin.natAdd (k + 3) b := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have heq : Fin.append (j.removeNth u) (l.removeNth w) (Fin.castAdd (k + 3) a) =
      Fin.append (j.removeNth u) (l.removeNth w) (Fin.natAdd (k + 3) b) := by
    rw [Fin.append_left, Fin.append_right]; simp only [Fin.removeNth, ha, hb, hpre c]
  exact (exteriorPower.ιMulti ℝ ((k + 3) + (k + 3))).map_eq_zero_of_eq _ heq hne

section ManifoldBase
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma coe_castDegree {m₁ m₂ : ℕ} (h : m₁ = m₂) (P : SmoothMultivector I M m₁) (x : M) :
    ((P.castDegree h) x : ExteriorAlgebra ℝ (TangentSpace I x)) =
      (P x : ExteriorAlgebra ℝ (TangentSpace I x)) := by
  rw [SmoothMultivector.castDegree_def]; subst h; rfl

private lemma sum_apply_pt {α : Type*} {m : ℕ} (s : Finset α)
    (P : α → SmoothMultivector I M m) (x : M) : (∑ i ∈ s, P i) x = ∑ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothMultivector.coe_add, ih]

private lemma sum_vec_apply {α : Type*} [IsManifold I ∞ M] (s : Finset α)
    (W : α → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i ∈ s, W i) x = ∑ i ∈ s, W i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (⇑(W a + ∑ i ∈ t, W i)) x = _
    rw [ContMDiffSection.coe_add, Pi.add_apply, ih]

end ManifoldBase

section ManifoldHelpers
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private lemma lieDeriv_add {m : ℕ} (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (P Q : SmoothMultivector I M m) : (P + Q).lieDeriv V = P.lieDeriv V + Q.lieDeriv V := by
  refine SmoothMultivector.ext_of_bracket_eq fun f ↦ ?_
  simp only [SmoothMultivector.bracket_add, SmoothMultivector.bracket_lieDeriv, map_add,
    Finset.sum_add_distrib]; abel

private lemma isPointwiseDecomposableAt_of_isNambuPoisson {r : ℕ} (hr : 2 ≤ r)
    {N : SmoothMultivector I M (r + 1)} (hN : N.IsNambuPoisson) (x₀ : M) :
    N.IsPointwiseDecomposableAt x₀ := by
  have : NeZero r := ⟨by omega⟩; change N x₀ ∈ Set.range (exteriorPower.ιMulti ℝ (r + 1))
  refine exteriorPower.mem_range_ιMulti_of_contract_wedge_interiorDual_add_eq_zero hr ?_
  intro α δ i; simp_rw [← interiorCovector_eq_interiorDual]
  by_cases hi : i = 0
  · subst hi; exact hN.contract_wedge_interiorCovector_add_eq_zero x₀ α δ
  · let σ : Equiv.Perm (Fin r) := Equiv.swap 0 i
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (Ne.symm hi)
    let δ' : Fin r → Dual ℝ (TangentSpace I x₀) := δ ∘ σ
    have hδ0 : δ' 0 = δ i := by simp [δ', σ]
    have hupd : Function.update δ' 0 α = (Function.update δ i α) ∘ σ := by
      ext k; by_cases hk0 : k = 0
      · subst hk0; simp [δ', σ]
      · have hσk : σ k ≠ i := fun h ↦ hk0 (σ.injective (by simpa [σ] using h))
        simp [δ', hk0, hσk]
    have h0 := hN.contract_wedge_interiorCovector_add_eq_zero x₀ α δ'
    have hι1 : exteriorPower.ιMulti ℝ r δ' = -exteriorPower.ιMulti ℝ r δ := by
      dsimp only [δ']; rw [AlternatingMap.map_perm, hsign, Units.neg_smul, one_smul]
    have hι2 : exteriorPower.ιMulti ℝ r (Function.update δ' 0 α) =
        -exteriorPower.ιMulti ℝ r (Function.update δ i α) := by
      rw [hupd, AlternatingMap.map_perm, hsign, Units.neg_smul, one_smul]
    rw [hδ0, hι1, hι2] at h0
    simp only [map_neg, LinearMap.neg_apply, ← neg_add, neg_eq_zero] at h0; exact h0

end ManifoldHelpers
end Helpers

/-! ### Construction of `𝒩` and multiplier `h̃` (Theorem 3.1, `main.tex:351-371`) -/

section SymmetryConstruction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Definitions
variable [IsManifold I ∞ M]

private def symPair {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l₁ l₂ : Fin 4) :
    Fin ((k + 1) + 2) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
    ![X (Fin.natAdd (k + 1) l₁), X (Fin.natAdd (k + 1) l₂)]

private lemma symPair_castAdd {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l₁ l₂ : Fin 4)
    (i : Fin (k + 1)) : symPair X l₁ l₂ (Fin.castAdd 2 i) = X (Fin.castAdd 4 i) :=
  Fin.append_left _ _ i

private lemma symPair_natAdd {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l₁ l₂ : Fin 4) (r : Fin 2) :
    symPair X l₁ l₂ (Fin.natAdd (k + 1) r) =
      ![X (Fin.natAdd (k + 1) l₁), X (Fin.natAdd (k + 1) l₂)] r := Fin.append_right _ _ r

private lemma cons_symPair_eq_append {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (l₁ l₂ : Fin 4) (x : M) :
    (fun j : Fin ((k + 2) + 2) ↦ (Fin.cons Γ (symPair X l₁ l₂) : Fin (k + 4) → _) j x) =
      Fin.append
        (fun r : Fin (k + 2) ↦ (Fin.cons Γ X : Fin ((k + 2) + 4) → _) (Fin.castAdd 4 r) x)
        ![(Fin.cons Γ X : Fin ((k + 2) + 4) → _) (Fin.natAdd (k + 2) l₁) x,
          (Fin.cons Γ X : Fin ((k + 2) + 4) → _) (Fin.natAdd (k + 2) l₂) x] := by
  ext j; cases j using Fin.addCases (m := k + 2) (n := 2) with
  | left r =>
    rw [Fin.append_left]; cases r using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [show Fin.castAdd 2 i.succ = (Fin.castAdd 2 i).succ from Fin.ext rfl, Fin.cons_succ,
        symPair_castAdd, show Fin.castAdd 4 i.succ = (Fin.castAdd 4 i).succ from Fin.ext rfl,
        Fin.cons_succ]
  | right l =>
    rw [Fin.append_right, show Fin.natAdd (k + 2) l = (Fin.natAdd (k + 1) l).succ from
      Fin.ext (by simp; omega), Fin.cons_succ, symPair_natAdd]
    rcases fin2_eq l with rfl | rfl
    · simp only [Matrix.cons_val_zero, show Fin.natAdd (k + 2) l₁ = (Fin.natAdd (k + 1) l₁).succ
        from Fin.ext (by simp; omega), Fin.cons_succ]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, show Fin.natAdd (k + 2) l₂ =
        (Fin.natAdd (k + 1) l₂).succ from Fin.ext (by simp; omega), Fin.cons_succ]

/-- The reduced `(s - 2)`-multivector field (`s = k + 5`, order `k + 3`)
`X₁ ∧ ⋯ ∧ X_{s-4} ∧ X_{s-3} ∧ X_{s-2} + X₁ ∧ ⋯ ∧ X_{s-4} ∧ X_{s-1} ∧ X_s`
from Condition 3 of Theorem 3.1 (`main.tex:362`). -/
def symmetryReducedMultivector {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothMultivector I M (k + 3) :=
  SmoothMultivector.wedgeVectorFields
      (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
        Fin ((k + 1) + 2) → _) +
    SmoothMultivector.wedgeVectorFields
      (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
        Fin ((k + 1) + 2) → _)

/-- Definitional formula for `symmetryReducedMultivector`. -/
theorem symmetryReducedMultivector_def {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    symmetryReducedMultivector X =
      SmoothMultivector.wedgeVectorFields
          (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _) +
        SmoothMultivector.wedgeVectorFields
          (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _) := by rfl

/-- Pointwise evaluation formula for `symmetryReducedMultivector`. -/
theorem symmetryReducedMultivector_apply {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    symmetryReducedMultivector X x =
      exteriorPower.ιMulti ℝ (k + 3)
          (fun j ↦ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _) j x) +
        exteriorPower.ιMulti ℝ (k + 3)
          (fun j ↦ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _) j x) := by rfl

/-- The `(s - 1)`-multivector field `𝒩` (`s = k + 5`, order `k + 4`) constructed in Theorem 3.1
(`main.tex:366`):
`𝒩 = Γ ∧ X₁ ∧ ⋯ ∧ X_{s-4} ∧ X_{s-3} ∧ X_{s-2} + Γ ∧ X₁ ∧ ⋯ ∧ X_{s-4} ∧ X_{s-1} ∧ X_s`. -/
def symmetryMultivector {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothMultivector I M (k + 4) :=
  SmoothMultivector.wedgeVectorFields
      (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
        Fin ((k + 1) + 2) → _)) +
    SmoothMultivector.wedgeVectorFields
      (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
        Fin ((k + 1) + 2) → _))

/-- Definitional formula for `symmetryMultivector`. -/
theorem symmetryMultivector_def {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    symmetryMultivector Γ X =
      SmoothMultivector.wedgeVectorFields
          (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _)) +
        SmoothMultivector.wedgeVectorFields
          (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _)) := by rfl

/-- Pointwise evaluation formula for `symmetryMultivector`. -/
theorem symmetryMultivector_apply {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    symmetryMultivector Γ X x =
      exteriorPower.ιMulti ℝ (k + 4)
          (fun j ↦ (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _) : Fin (k + 4) → _) j x) +
        exteriorPower.ιMulti ℝ (k + 4)
          (fun j ↦ (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _) : Fin (k + 4) → _) j x) := by rfl

/-- The smooth multiplier `h̃ ∈ C^∞(M)` (`main.tex:362, 425-440`) obtained by contracting
`symmetryReducedMultivector X` against `dh₁ ∧ ⋯ ∧ dh_{s-2}`. -/
def symmetryMultiplier {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  (symmetryReducedMultivector X).bracket h

/-- Definitional formula for `symmetryMultiplier`. -/
theorem symmetryMultiplier_def {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯) :
    symmetryMultiplier X h = (symmetryReducedMultivector X).bracket h := by rfl

/-- Explicit sum-of-two-determinants formula for `symmetryMultiplier` (`main.tex:425-440`). -/
theorem symmetryMultiplier_apply {k : ℕ}
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : Fin (k + 3) → C^∞⟮I, M; ℝ⟯) (x : M) :
    symmetryMultiplier X h x =
      (Matrix.of fun r c : Fin (k + 3) ↦
        vectorFieldDerivation
          ((Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
            Fin ((k + 1) + 2) → _) r) (h c) x).det +
      (Matrix.of fun r c : Fin (k + 3) ↦
        vectorFieldDerivation
          ((Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
            ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
            Fin ((k + 1) + 2) → _) r) (h c) x).det := by
  rw [symmetryMultiplier_def, symmetryReducedMultivector_def, SmoothMultivector.bracket_add,
    ContMDiffMap.coe_add, Pi.add_apply, SmoothMultivector.bracket_wedgeVectorFields_apply,
    SmoothMultivector.bracket_wedgeVectorFields_apply]
  congr 1 <;> exact (Matrix.det_transpose _).symm

/-- **Relaxed symmetry family (Remark 3.1, `main.tex:485-495`)**: `X₁, …, X_s` (`s = k + 5`) are
infinitesimal symmetries of `Γ` (`[X_i, Γ] = 0`) such that the tail vector fields `X_{s-3}, …, X_s`
commute with one another and with `X₁, …, X_{s-4}`, while for `i ≠ j` in `{1, …, s - 4}`,
`[X_i, X_j]` lies in the `C^∞(M)`-span of `{X_m | m ∈ {1, …, s - 4} \ {i, j}}`. -/
def IsRelaxedSymmetryFamily {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  (∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0) ∧
  (∀ (i : Fin (k + 1)) (l : Fin 4),
    VectorField.mlieBracket I (X (Fin.castAdd 4 i)) (X (Fin.natAdd (k + 1) l)) = 0) ∧
  (∀ l m : Fin 4,
    VectorField.mlieBracket I (X (Fin.natAdd (k + 1) l)) (X (Fin.natAdd (k + 1) m)) = 0) ∧
  (∀ i j : Fin (k + 1), i ≠ j →
    ∃ a : Fin (k + 1) → C^∞⟮I, M; ℝ⟯, a i = 0 ∧ a j = 0 ∧
      VectorField.mlieBracket I (X (Fin.castAdd 4 i)) (X (Fin.castAdd 4 j)) =
        ⇑(∑ m : Fin (k + 1), a m • X (Fin.castAdd 4 m)))

/-- Definitional characterization of `IsRelaxedSymmetryFamily`. -/
theorem isRelaxedSymmetryFamily_iff {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsRelaxedSymmetryFamily Γ X ↔
      (∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0) ∧
      (∀ (i : Fin (k + 1)) (l : Fin 4),
        VectorField.mlieBracket I (X (Fin.castAdd 4 i)) (X (Fin.natAdd (k + 1) l)) = 0) ∧
      (∀ l m : Fin 4,
        VectorField.mlieBracket I (X (Fin.natAdd (k + 1) l)) (X (Fin.natAdd (k + 1) m)) = 0) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        ∃ a : Fin (k + 1) → C^∞⟮I, M; ℝ⟯, a i = 0 ∧ a j = 0 ∧
          VectorField.mlieBracket I (X (Fin.castAdd 4 i)) (X (Fin.castAdd 4 j)) =
            ⇑(∑ m : Fin (k + 1), a m • X (Fin.castAdd 4 m))) := by rfl

/-- Any pairwise commuting family of infinitesimal symmetries of `Γ` (`main.tex:356`) satisfies the
relaxed symmetry hypothesis `IsRelaxedSymmetryFamily` of Remark 3.1. -/
theorem IsRelaxedSymmetryFamily.of_commuting {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0)
    (hXX : ∀ i j : Fin (k + 5), VectorField.mlieBracket I (X i) (X j) = 0) :
    IsRelaxedSymmetryFamily Γ X :=
  ⟨hΓ, fun _ _ ↦ hXX _ _, fun _ _ ↦ hXX _ _, fun _ _ _ ↦ ⟨0, rfl, rfl, by simp [hXX]⟩⟩

/-! ### Non-decomposability of `symmetryMultivector` -/

/-- At any point `x₀ : M` where `Γ ∧ X₁ ∧ ⋯ ∧ X_s` is nonzero, `symmetryMultivector Γ X` is not
pointwise decomposable (`main.tex:368, 401, 501-505`). -/
theorem not_isPointwiseDecomposableAt_symmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {x₀ : M}
    (hlin : (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0) :
    ¬ (symmetryMultivector Γ X).IsPointwiseDecomposableAt x₀ := by
  let v : Fin ((k + 2) + 4) → TangentSpace I x₀ :=
    fun j ↦ (Fin.cons Γ X : Fin ((k + 2) + 4) → _) j x₀
  have hlin' : LinearIndependent ℝ v := by
    rwa [SmoothMultivector.wedgeVectorFields_apply, exteriorPower.ιMulti_ne_zero_iff] at hlin
  have hnot := exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti (k := k + 2) hlin'
  have hA := cons_symPair_eq_append Γ X 0 1 x₀
  have hB := cons_symPair_eq_append Γ X 2 3 x₀
  rintro ⟨w, hw⟩; apply hnot; refine ⟨w, ?_⟩
  rw [← hA, ← hB]; dsimp only [symPair]; rw [← symmetryMultivector_apply Γ X x₀]; exact hw

/-- **Theorem 3.1, non-decomposability (`main.tex:368, 401`)**: if
`Γ ∧ X₁ ∧ ⋯ ∧ X_s ≢ 0`, then `symmetryMultivector Γ X` is non-decomposable. -/
theorem not_isDecomposable_symmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0) :
    ¬ (symmetryMultivector Γ X).IsDecomposable :=
  let ⟨_, hx₀⟩ := hlin
  SmoothMultivector.not_isDecomposable_of_not_isPointwiseDecomposableAt
    (not_isPointwiseDecomposableAt_symmetryMultivector hx₀)

end Definitions

/-! ### Factorization, Lie invariance, and Generalized Poisson theorem -/

section Theorem31
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise exterior-algebra factorization of `symmetryMultivector Γ X` as
`Γ ∧ symmetryReducedMultivector X`. -/
theorem coe_symmetryMultivector_eq_wedge {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ((symmetryMultivector Γ X) x : ExteriorAlgebra ℝ (TangentSpace I x)) =
      (((SmoothMultivector.ofVectorField Γ).wedge (symmetryReducedMultivector X)) x :
        ExteriorAlgebra ℝ (TangentSpace I x)) := by
  rw [symmetryMultivector_apply, SmoothMultivector.wedge_apply, exteriorPower.coe_wedge,
    SmoothMultivector.ofVectorField_apply, exteriorPower.oneEquiv_symm_apply,
    symmetryReducedMultivector_apply, Submodule.coe_add, Submodule.coe_add, mul_add]
  simp only [exteriorPower.ιMulti_apply_coe]
  have hcons (U : Fin (k + 3) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ExteriorAlgebra.ιMulti ℝ (k + 4) (fun j ↦ (Fin.cons Γ U : Fin (k + 4) → _) j x) =
        ExteriorAlgebra.ιMulti ℝ 1 (fun _ ↦ Γ x) *
          ExteriorAlgebra.ιMulti ℝ (k + 3) (fun j ↦ U j x) := by
    have h1 : (fun j : Fin (k + 4) ↦ (Fin.cons Γ U : Fin (k + 4) → _) j x) =
        Fin.cons (Γ x) (fun j : Fin (k + 3) ↦ U j x) := by
      ext j; cases j using Fin.cases <;> rfl
    have h1x : ExteriorAlgebra.ιMulti ℝ 1 (fun _ : Fin 1 ↦ Γ x) = ExteriorAlgebra.ι ℝ (Γ x) := by
      rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one]
    rw [h1, ExteriorAlgebra.ιMulti_succ_apply, h1x]; rfl
  rw [hcons, hcons]

/-- Factorization `symmetryMultivector Γ X = Γ ∧ symmetryReducedMultivector X`. -/
theorem symmetryMultivector_eq_ofVectorField_wedge {k : ℕ}
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    symmetryMultivector Γ X =
      ((SmoothMultivector.ofVectorField Γ).wedge
        (symmetryReducedMultivector X)).castDegree (by omega : 1 + (k + 3) = k + 4) := by
  ext x; exact (coe_symmetryMultivector_eq_wedge Γ X x).trans (coe_castDegree _ _ x).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- For `1 ≤ k` (`s ≥ 6`), `symmetryMultivector Γ X` satisfies the Plücker condition
(`main.tex:456`). -/
theorem satisfiesPluckerCondition_symmetryMultivector {k : ℕ} (hk : 1 ≤ k)
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (symmetryMultivector Γ X).SatisfiesPluckerCondition := by
  intro x α β; rw [symmetryMultivector_apply]
  change (exteriorPower.wedge ℝ (TangentSpace I x) (k + 3) (k + 3))
      (interiorCovector α (_ + _)) (interiorCovector β (_ + _)) = 0
  rw [interiorCovector_add_theta, interiorCovector_add_theta, map_add]
  simp only [LinearMap.add_apply, map_add]
  have hpreAB : ∀ c : Fin (k + 2),
      (Fin.cons Γ (symPair X 0 1) : Fin (k + 4) → _) (Fin.castAdd 2 c) x =
        (Fin.cons Γ (symPair X 2 3) : Fin (k + 4) → _) (Fin.castAdd 2 c) x := fun c ↦ by
    cases c using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [show Fin.castAdd 2 i.succ = (Fin.castAdd 2 i).succ from Fin.ext rfl, Fin.cons_succ,
        Fin.cons_succ, symPair_castAdd, symPair_castAdd]
  have h01 : (fun j ↦ (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
      ![X (Fin.natAdd (k + 1) (0 : Fin 4)), X (Fin.natAdd (k + 1) (1 : Fin 4))] :
      Fin ((k + 1) + 2) → _) : Fin (k + 4) → _) j x) =
      fun j ↦ (Fin.cons Γ (symPair X 0 1) : Fin (k + 4) → _) j x := rfl
  have h23 : (fun j ↦ (Fin.cons Γ (Fin.append (fun i : Fin (k + 1) ↦ X (Fin.castAdd 4 i))
      ![X (Fin.natAdd (k + 1) (2 : Fin 4)), X (Fin.natAdd (k + 1) (3 : Fin 4))] :
      Fin ((k + 1) + 2) → _) : Fin (k + 4) → _) j x) =
      fun j ↦ (Fin.cons Γ (symPair X 2 3) : Fin (k + 4) → _) j x := rfl
  rw [h01, h23, plucker_wedge_of_common_prefix hk (fun _ ↦ rfl) α β,
    plucker_wedge_of_common_prefix hk (fun c ↦ (hpreAB c).symm) α β,
    plucker_wedge_of_common_prefix hk hpreAB α β,
    plucker_wedge_of_common_prefix hk (fun _ ↦ rfl) α β]; simp

section Boundaryless
variable [BoundarylessManifold I M]

/-- **Remark 3.4 (`main.tex:633-635`)**: whenever `Γ ∧ X₁ ∧ ⋯ ∧ X_s ≢ 0`,
`symmetryMultivector Γ X` is not a Nambu–Poisson tensor. -/
theorem not_isNambuPoisson_symmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hlin : ∃ x₀ : M, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x₀ ≠ 0) :
    ¬ (symmetryMultivector Γ X).IsNambuPoisson := by
  obtain ⟨x₀, hx₀⟩ := hlin; intro hN
  exact not_isPointwiseDecomposableAt_symmetryMultivector hx₀
    (isPointwiseDecomposableAt_of_isNambuPoisson (by omega : 2 ≤ k + 3) hN x₀)

private lemma lieDeriv_wedgeVectorFields_eq_zero_of_comm {r : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {Y : Fin (r + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hY : ∀ j : Fin (r + 1), VectorField.mlieBracket I Γ (Y j) = 0) :
    (SmoothMultivector.wedgeVectorFields Y).lieDeriv Γ = 0 := by
  rw [SmoothMultivector.lieDeriv_wedgeVectorFields]
  refine Finset.sum_eq_zero fun j _ ↦ SmoothMultivector.ext (funext fun x ↦ ?_)
  rw [SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.coe_zero_apply]
  exact (exteriorPower.ιMulti ℝ (r + 1)).map_coord_zero j (by simp [hY j])

/-- Flow invariance of the reduced multivector (`main.tex:449`): if `[X_i, Γ] = 0` for all `i`,
then `L_Γ (symmetryReducedMultivector X) = 0`. -/
theorem lieDeriv_symmetryReducedMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0) :
    (symmetryReducedMultivector X).lieDeriv Γ = 0 := by
  rw [symmetryReducedMultivector_def, lieDeriv_add]
  have hcomm (i : Fin (k + 5)) : VectorField.mlieBracket I Γ (X i) = 0 := by
    rw [VectorField.mlieBracket_swap, hΓ i, neg_zero]
  have hpair (l₁ l₂ : Fin 4) : ∀ j : Fin (k + 3),
      VectorField.mlieBracket I Γ (symPair X l₁ l₂ j) = 0 := fun j ↦ by
    cases j using Fin.addCases (m := k + 1) (n := 2) with
    | left i => rw [symPair_castAdd]; exact hcomm _
    | right r => rw [symPair_natAdd]; rcases fin2_eq r with rfl | rfl <;> exact hcomm _
  change (SmoothMultivector.wedgeVectorFields (symPair X 0 1)).lieDeriv Γ +
    (SmoothMultivector.wedgeVectorFields (symPair X 2 3)).lieDeriv Γ = 0
  rw [lieDeriv_wedgeVectorFields_eq_zero_of_comm (hpair 0 1),
    lieDeriv_wedgeVectorFields_eq_zero_of_comm (hpair 2 3), add_zero]

/-- **Flow invariance (`main.tex:402-406`)**: if `[X_i, Γ] = 0` for all `i`, then
`L_Γ (symmetryMultivector Γ X) = 0`. -/
theorem lieDeriv_symmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hΓ : ∀ i : Fin (k + 5), VectorField.mlieBracket I (X i) Γ = 0) :
    (symmetryMultivector Γ X).lieDeriv Γ = 0 := by
  rw [symmetryMultivector_def, lieDeriv_add]
  have hcomm (i : Fin (k + 5)) : VectorField.mlieBracket I Γ (X i) = 0 := by
    rw [VectorField.mlieBracket_swap, hΓ i, neg_zero]
  have hpair (l₁ l₂ : Fin 4) : ∀ j : Fin (k + 4),
      VectorField.mlieBracket I Γ ((Fin.cons Γ (symPair X l₁ l₂) : Fin (k + 4) → _) j) = 0 := by
    intro j; cases j using Fin.cases with
    | zero => exact VectorField.mlieBracket_self
    | succ r =>
      rw [Fin.cons_succ]; cases r using Fin.addCases (m := k + 1) (n := 2) with
      | left i => rw [symPair_castAdd]; exact hcomm _
      | right l => rw [symPair_natAdd]; rcases fin2_eq l with rfl | rfl <;> exact hcomm _
  change (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 0 1))).lieDeriv Γ +
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 2 3))).lieDeriv Γ = 0
  rw [lieDeriv_wedgeVectorFields_eq_zero_of_comm (hpair 0 1),
    lieDeriv_wedgeVectorFields_eq_zero_of_comm (hpair 2 3), add_zero]

private lemma schoutenBracket_symTuple_eq_zero {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hrel : IsRelaxedSymmetryFamily Γ X) (l₁ l₂ m₁ m₂ : Fin 4) :
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X l₁ l₂))).schoutenBracket
      (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X m₁ m₂))) = 0 := by
  obtain ⟨hΓ, hpre_tail, htail, hpre_pre⟩ := hrel
  let YA : Fin (k + 4) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := Fin.cons Γ (symPair X l₁ l₂)
  let YB : Fin (k + 4) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := Fin.cons Γ (symPair X m₁ m₂)
  have hcons_Γ (p₁ p₂ : Fin 4) (b : Fin ((k + 3) + 1)) :
      VectorField.mlieBracket I
        ((Fin.cons Γ (symPair X p₁ p₂) : Fin (k + 4) → _) b) Γ = 0 := by
    cases b using Fin.cases with
    | zero => exact VectorField.mlieBracket_self
    | succ r =>
      rw [Fin.cons_succ]; cases r using Fin.addCases (m := k + 1) (n := 2) with
      | left _ => rw [symPair_castAdd]; exact hΓ _
      | right l => rw [symPair_natAdd]; rcases fin2_eq l with rfl | rfl <;> exact hΓ _
  have htail_YB (t : Fin 4) (b : Fin ((k + 3) + 1)) :
      VectorField.mlieBracket I (X (Fin.natAdd (k + 1) t)) (YB b) = 0 := by
    cases b using Fin.cases with
    | zero => exact hΓ _
    | succ r =>
      dsimp only [YB]; rw [Fin.cons_succ]; cases r using Fin.addCases (m := k + 1) (n := 2) with
      | left j => rw [symPair_castAdd, VectorField.mlieBracket_swap, hpre_tail j t, neg_zero]
      | right l => rw [symPair_natAdd]; rcases fin2_eq l with rfl | rfl <;> exact htail _ _
  rw [SmoothMultivector.schoutenBracket_wedgeVectorFields]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  let W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨VectorField.mlieBracket I (YA a) (YB b),
      contMDiff_mlieBracket (YA a).contMDiff (YB b).contMDiff⟩
  let Z : Fin (((k + 3) + (k + 3)) + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Fin.cons W (Fin.append (a.removeNth YA) (b.removeNth YB))
  suffices hZ0 : SmoothMultivector.wedgeVectorFields Z = 0 by rw [hZ0, smul_zero]
  have hzero (h0 : VectorField.mlieBracket I (YA a) (YB b) = 0) :
      SmoothMultivector.wedgeVectorFields Z = 0 := by
    refine SmoothMultivector.ext (funext fun x ↦ ?_)
    rw [SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.coe_zero_apply]
    exact (exteriorPower.ιMulti ℝ (((k + 3) + (k + 3)) + 1)).map_coord_zero 0 (by simp [Z, W, h0])
  cases a using Fin.cases with
  | zero =>
    exact hzero (by
      dsimp only [YA, YB]
      rw [Fin.cons_zero, VectorField.mlieBracket_swap, hcons_Γ m₁ m₂ b, neg_zero])
  | succ ra =>
    cases b using Fin.cases with
    | zero => exact hzero (by dsimp only [YA, YB]; rw [Fin.cons_zero]; exact hcons_Γ l₁ l₂ ra.succ)
    | succ rb =>
      cases ra using Fin.addCases (m := k + 1) (n := 2) with
      | right la =>
        refine hzero ?_; have hYAl : YA (Fin.natAdd (k + 1) la).succ =
            ![X (Fin.natAdd (k + 1) l₁), X (Fin.natAdd (k + 1) l₂)] la := by
          simp [YA, symPair_natAdd]
        rw [hYAl]; rcases fin2_eq la with rfl | rfl <;> exact htail_YB _ rb.succ
      | left i =>
        have hYA_i : YA (Fin.castAdd 2 i).succ = X (Fin.castAdd 4 i) := by
          simp [YA, symPair_castAdd]
        cases rb using Fin.addCases (m := k + 1) (n := 2) with
        | right lb =>
          refine hzero ?_; have hYBl : YB (Fin.natAdd (k + 1) lb).succ =
              ![X (Fin.natAdd (k + 1) m₁), X (Fin.natAdd (k + 1) m₂)] lb := by
            simp [YB, symPair_natAdd]
          rw [hYA_i, hYBl]; rcases fin2_eq lb with rfl | rfl <;> exact hpre_tail i _
        | left j =>
          have hYB_j : YB (Fin.castAdd 2 j).succ = X (Fin.castAdd 4 j) := by
            simp [YB, symPair_castAdd]
          by_cases hij : i = j
          · subst hij; exact hzero (by rw [hYA_i, hYB_j]; exact VectorField.mlieBracket_self)
          · obtain ⟨c, hci, _, hc_eq⟩ := hpre_pre i j hij
            refine SmoothMultivector.ext (funext fun x ↦ ?_)
            rw [SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.coe_zero_apply]
            have hW_x : W x = ∑ m : Fin (k + 1), c m x • X (Fin.castAdd 4 m) x := by
              change VectorField.mlieBracket I (YA (Fin.castAdd 2 i).succ)
                (YB (Fin.castAdd 2 j).succ) x = _
              rw [hYA_i, hYB_j, congrFun hc_eq x, sum_vec_apply]
              simp_rw [ContMDiffSection.smul_apply]
            let zVec : Fin (((k + 3) + (k + 3)) + 1) → TangentSpace I x := fun q ↦ Z q x
            have hz_upd : zVec =
                Function.update zVec 0 (∑ m : Fin (k + 1), c m x • X (Fin.castAdd 4 m) x) := by
              ext q; cases q using Fin.cases with
              | zero => simp [zVec, Z, hW_x]
              | succ _ => simp [zVec]
            change exteriorPower.ιMulti ℝ (((k + 3) + (k + 3)) + 1) zVec = 0
            rw [hz_upd, (exteriorPower.ιMulti ℝ (((k + 3) + (k + 3)) + 1)).map_update_sum]
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            rw [(exteriorPower.ιMulti ℝ (((k + 3) + (k + 3)) + 1)).map_update_smul]
            by_cases hmi : m = i
            · subst hmi; simp [hci]
            · have hne_a : (Fin.castAdd 2 m).succ ≠ (Fin.castAdd 2 i).succ := fun h ↦
                hmi ((Fin.castAdd_injective (k + 1) 2) (Fin.succ_inj.mp h))
              obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hne_a
              let idx : Fin (((k + 3) + (k + 3)) + 1) := (Fin.castAdd (k + 3) r₀).succ
              have h0_ne : (0 : Fin (((k + 3) + (k + 3)) + 1)) ≠ idx := (Fin.succ_ne_zero _).symm
              have heq_vec : Function.update zVec 0 (X (Fin.castAdd 4 m) x) 0 =
                  Function.update zVec 0 (X (Fin.castAdd 4 m) x) idx := by
                rw [Function.update_self, Function.update_of_ne h0_ne.symm]
                simp only [zVec, Z, idx, Fin.cons_succ, Fin.append_left, Fin.removeNth, hr₀, YA,
                  symPair_castAdd]
              rw [(exteriorPower.ιMulti ℝ (((k + 3) + (k + 3)) + 1)).map_eq_zero_of_eq _
                heq_vec h0_ne, smul_zero]

/-- **Vanishing self-Schouten bracket (`main.tex:389-400, 775`)**: under `IsRelaxedSymmetryFamily`,
`[symmetryMultivector Γ X, symmetryMultivector Γ X]_S = 0` for every `k : ℕ`. -/
theorem schoutenBracket_symmetryMultivector_self {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hrel : IsRelaxedSymmetryFamily Γ X) :
    (symmetryMultivector Γ X).schoutenBracket (symmetryMultivector Γ X) = 0 := by
  rw [symmetryMultivector_def]
  change (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 0 1)) +
      SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 2 3))).schoutenBracket
    (SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 0 1)) +
      SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 2 3))) = 0
  rw [SmoothMultivector.schoutenBracket_add_left, SmoothMultivector.schoutenBracket_add_right,
    SmoothMultivector.schoutenBracket_add_right,
    SmoothMultivector.schoutenBracket_self_eq_zero_of_wedgeVectorFields (by omega : k + 3 ≠ 1),
    SmoothMultivector.schoutenBracket_self_eq_zero_of_wedgeVectorFields (by omega : k + 3 ≠ 1),
    schoutenBracket_symTuple_eq_zero hrel 0 1 2 3,
    schoutenBracket_symTuple_eq_zero hrel 2 3 0 1]; simp

/-- For `1 ≤ k` (`s ≥ 6`), `symmetryMultivector Γ X` satisfies the coordinate Lie-derivative
condition `(B)` (`main.tex:459`). -/
theorem satisfiesCoordLieDerivCondition_symmetryMultivector {k : ℕ} (hk : 1 ≤ k)
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (symmetryMultivector Γ X).SatisfiesCoordLieDerivCondition := by
  intro x₀; let b := Module.finBasis ℝ E; let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
  let Vsec (u : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨V u, hV_smooth u⟩
  let coord (u : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨((b.coord u).toContinuousLinearMap) ∘ F,
      ((b.coord u).toContinuousLinearMap).contMDiff.comp F.contMDiff⟩
  refine ⟨Vsec, coord, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_all.mpr hV_eq] with x hx u using hx u
  · filter_upwards [hF.eventuallyEq_nhds] with x hx u v
    have hFd : MDiffAt F x := F.contMDiff.mdifferentiable (by simp) x
    rw [covectorOfFunction_apply, show (coord u : M → ℝ) =
        ((b.coord u).toContinuousLinearMap) ∘ F from rfl, ← hx.mvfderiv_eq,
      mvfderiv_comp x ((b.coord u).toContinuousLinearMap).mdifferentiableAt hFd,
      ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      ((b.coord u).toContinuousLinearMap).fderiv, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', mvfderiv_apply_eq_mfderiv_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply]
  · rw [sum_apply_pt]; refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hint_add (P Q : SmoothMultivector I M (k + 4)) : (P + Q).interiorFunction (coord u) x₀ =
        P.interiorFunction (coord u) x₀ + Q.interiorFunction (coord u) x₀ := by
      simp only [SmoothMultivector.interiorFunction_apply, SmoothMultivector.coe_add,
        interiorCovector_add_theta]
    have hpair_zero (YA YB : Fin (k + 4) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hpre : ∀ c : Fin (k + 2), YA (Fin.castAdd 2 c) x₀ = YB (Fin.castAdd 2 c) x₀) :
        exteriorPower.wedge ℝ (TangentSpace I x₀) (k + 3) (k + 4)
          ((SmoothMultivector.wedgeVectorFields YA).interiorFunction (coord u) x₀)
          (((SmoothMultivector.wedgeVectorFields YB).lieDeriv (Vsec u)) x₀) = 0 := by
      rw [SmoothMultivector.interiorFunction_wedgeVectorFields,
        SmoothMultivector.lieDeriv_wedgeVectorFields, sum_apply_pt, sum_apply_pt,
        map_sum (exteriorPower.wedge ℝ (TangentSpace I x₀) (k + 3) (k + 4)), LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_sum]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [SmoothMultivector.coe_smul_smooth,
        map_smul (exteriorPower.wedge ℝ (TangentSpace I x₀) (k + 3) (k + 4)),
        LinearMap.smul_apply, smul_eq_zero]; refine Or.inr ?_
      rw [SmoothMultivector.wedgeVectorFields_apply, SmoothMultivector.wedgeVectorFields_apply,
        exteriorPower.wedge_ιMulti]
      obtain ⟨c, hcj, hcl⟩ := exists_prefix_ne_pair hk j l
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hcj
      have hne : Fin.castAdd (k + 4) a ≠ Fin.natAdd (k + 3) (Fin.castAdd 2 c) := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      have heq :
          Fin.append (fun p ↦ YA (j.succAbove p) x₀)
            (fun q ↦ Function.update YB l
              ⟨VectorField.mlieBracket I (Vsec u) (YB l),
                contMDiff_mlieBracket (Vsec u).contMDiff (YB l).contMDiff⟩ q x₀)
            (Fin.castAdd (k + 4) a) =
          Fin.append (fun p ↦ YA (j.succAbove p) x₀)
            (fun q ↦ Function.update YB l
              ⟨VectorField.mlieBracket I (Vsec u) (YB l),
                contMDiff_mlieBracket (Vsec u).contMDiff (YB l).contMDiff⟩ q x₀)
            (Fin.natAdd (k + 3) (Fin.castAdd 2 c)) := by
        rw [Fin.append_left, Fin.append_right, ha, Function.update_of_ne hcl, hpre c]
      exact (exteriorPower.ιMulti ℝ ((k + 3) + (k + 4))).map_eq_zero_of_eq _ heq hne
    have hpreAB : ∀ c : Fin (k + 2),
        (Fin.cons Γ (symPair X 0 1) : Fin (k + 4) → _) (Fin.castAdd 2 c) x₀ =
          (Fin.cons Γ (symPair X 2 3) : Fin (k + 4) → _) (Fin.castAdd 2 c) x₀ := fun c ↦ by
      cases c using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [show Fin.castAdd 2 i.succ = (Fin.castAdd 2 i).succ from Fin.ext rfl, Fin.cons_succ,
          Fin.cons_succ, symPair_castAdd, symPair_castAdd]
    change (((symmetryMultivector Γ X).interiorFunction (coord u)).wedge
        (SmoothMultivector.lieDeriv (Vsec u) (symmetryMultivector Γ X))) x₀ = 0
    rw [SmoothMultivector.wedge_apply, symmetryMultivector_def]
    change (exteriorPower.wedge ℝ (TangentSpace I x₀) (k + 3) (k + 4))
        ((SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 0 1)) +
          SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 2 3))).interiorFunction
          (coord u) x₀)
        (((SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 0 1)) +
          SmoothMultivector.wedgeVectorFields (Fin.cons Γ (symPair X 2 3))).lieDeriv
          (Vsec u)) x₀) = 0
    rw [hint_add, lieDeriv_add, SmoothMultivector.coe_add]
    simp only [map_add, LinearMap.add_apply]
    rw [hpair_zero _ _ (fun _ ↦ rfl), hpair_zero _ _ hpreAB,
      hpair_zero _ _ (fun c ↦ (hpreAB c).symm), hpair_zero _ _ (fun _ ↦ rfl)]; simp

/-- **Theorem 3.1 & Remark 3.1, generalized Poisson property (`main.tex:368, 485`)**:
for every `k : ℕ` (`s = k + 5 ≥ 5`, both odd and even `s`), if `IsRelaxedSymmetryFamily Γ X` holds,
then `symmetryMultivector Γ X` defines a generalized `(k + 4)`-Poisson structure on `M`. -/
theorem isGeneralizedPoisson_symmetryMultivector {k : ℕ}
    {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {X : Fin (k + 5) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hrel : IsRelaxedSymmetryFamily Γ X) :
    (symmetryMultivector Γ X).IsGeneralizedPoisson := by
  rw [SmoothMultivector.isGeneralizedPoisson_iff]
  rcases Nat.even_or_odd (k + 3) with hp_even | hp_odd
  · have hk1 : 1 ≤ k := by rcases hp_even with ⟨m, hm⟩; omega
    exact Or.inr ⟨hp_even, satisfiesPluckerCondition_symmetryMultivector hk1 Γ X,
      satisfiesCoordLieDerivCondition_symmetryMultivector hk1 Γ X⟩
  · exact Or.inl ⟨hp_odd, schoutenBracket_symmetryMultivector_self hrel⟩

end Boundaryless
end Theorem31
end SymmetryConstruction
end
end Papers.arxiv_2510_08307
