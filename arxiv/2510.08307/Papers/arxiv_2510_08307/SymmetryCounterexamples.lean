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

public import Papers.arxiv_2510_08307.SymmetryMultiConstruction

import Papers.arxiv_2510_08307.NambuStructures
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Genuine-Carrier Counterexamples for Section 3 Boundary Discrepancies

Explicit finite-dimensional manifold counterexamples establishing the boundary discrepancies
documented in `README.md#formalization-notes` for Theorems 3.1 and 3.3 of C. Sardón and
X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`),
proved under standard Lean axioms.

## Main declarations

- `theorem31_global_rescaling_counterexample`: on `ℝ⁷` with `s = 6` (`2s = 12 > n + 4 = 11`),
  open-dense nonvanishing of `symmetryMultiplier X h` and globally independent differentials `dh_r`
  do not guarantee a global smooth rescaled multivector `𝒥` proportional to `𝒩` recovering `Γ`.
- `theorem33_s_eq_five_counterexample`: on `ℝ⁶` with `s = 5`, the `s = 5` formula
  `𝒩₁ = Γ ∧ X₂ ∧ X₃ + Γ ∧ X₄ ∧ X₅` violates the Plücker condition and fails to be generalized
  `3`-Poisson (`s ≥ 6` is sharp).
- `theorem33_index_range_counterexample`: on `ℝ⁷` with `s = 6` and nowhere-vanishing
  `symmetryMultiplier X h = -1`, `removedSymmetryMultiplier X h 0` can vanish identically so no
  rescaling `𝒥₀` proportional to `removedSymmetryMultivector Γ X 0` recovers `Γ` (and the index
  range in `main.tex:649` is `1 ≤ i ≤ s - 4`, not `1 ≤ i ≤ s - 2`).

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 3, Theorem 3.1 `main.tex:370, 480` and Theorem 3.3
  `main.tex:639-649`).

## Formalization notes

See `README.md#formalization-notes` items 1–3.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

open SmoothMultivector (IsConstantOfMotion)

noncomputable section

section Counterexamples

private lemma cex_interiorCovector_add_theta {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {r : ℕ} (α : Dual R V) (θ₁ θ₂ : ⋀[R]^(r + 1) V) :
    interiorCovector α (θ₁ + θ₂) = interiorCovector α θ₁ + interiorCovector α θ₂ := by
  simp_rw [interiorCovector_eq_interiorDual]; exact map_add _ _ _

private def permLastCastSucc (d : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  Fin.cons (Fin.last d) Fin.castSucc

private lemma permLastCastSucc_injective (d : ℕ) : Function.Injective (permLastCastSucc d) := by
  intro a b hab; cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => rfl
    | succ jb => exact absurd hab.symm (Fin.castSucc_ne_last jb)
  | succ ja => cases b using Fin.cases with
    | zero => exact absurd hab (Fin.castSucc_ne_last ja)
    | succ jb => exact congrArg Fin.succ (Fin.castSucc_inj.mp hab)

private lemma vfd_coord_pt (d : ℕ) (i j : Fin d) (x : Fin d → ℝ) :
    vectorFieldDerivation (coordVec d i) (coordFun d j) x = if j = i then 1 else 0 := by
  rw [vectorFieldDerivation_coordVec_coordFun]; split_ifs <;> simp

private lemma covector_coord_pt (d : ℕ) (j i : Fin d) (x : Fin d → ℝ) :
    covectorOfFunction (coordFun d j) x (coordVec d i x) = if j = i then 1 else 0 := by
  rw [covectorOfFunction_apply, ← ContMDiffSection.vectorFieldDerivation_apply_apply]
  exact vfd_coord_pt d i j x

private lemma symmetry_wedge_coordVec_ne_zero (d : ℕ) :
    ∀ x : Fin (d + 1) → ℝ, (SmoothMultivector.wedgeVectorFields
      (Fin.cons (coordVec (d + 1) (Fin.last d))
        (fun j : Fin d ↦ coordVec (d + 1) j.castSucc))) x ≠ 0 := fun x ↦ by
  have hcons : (Fin.cons (coordVec (d + 1) (Fin.last d))
      (fun j : Fin d ↦ coordVec (d + 1) j.castSucc) : Fin (d + 1) → _) =
      fun j ↦ coordVec (d + 1) (permLastCastSucc d j) := by
    ext j; cases j using Fin.cases <;> rfl
  rw [hcons]; exact wedgeVectorFields_coordVec_comp_ne_zero (permLastCastSucc_injective d) x

private lemma trivector_plucker_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin 6 → V) (α : Fin 6 → Dual ℝ V)
    (hdual : ∀ i j : Fin 6, α i (v j) = if i = j then 1 else 0) :
    exteriorPower.wedge ℝ V 2 2
      (interiorCovector (α 5)
        (exteriorPower.ιMulti ℝ 3 ![v 5, v 1, v 2] +
         exteriorPower.ιMulti ℝ 3 ![v 5, v 3, v 4]))
      (interiorCovector (α 5)
        (exteriorPower.ιMulti ℝ 3 ![v 5, v 1, v 2] +
         exteriorPower.ιMulti ℝ 3 ![v 5, v 3, v 4])) ≠ 0 := by
  intro hw
  have hint_pair (a b : Fin 6) (ha : a ≠ 5) (hb : b ≠ 5) :
      interiorCovector (α 5) (exteriorPower.ιMulti ℝ 3 ![v 5, v a, v b]) =
        exteriorPower.ιMulti ℝ 2 ![v a, v b] := by
    rw [interiorCovector_ιMulti, Fin.sum_univ_three]
    rw [show ![v 5, v a, v b] (0 : Fin 3) = v 5 from rfl,
      show ![v 5, v a, v b] (1 : Fin 3) = v a from rfl,
      show ![v 5, v a, v b] (2 : Fin 3) = v b from rfl, hdual 5 5, hdual 5 a, hdual 5 b,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha.symm,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb.symm]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_smul, add_zero,
      ↓reduceIte, one_smul]
    exact congrArg (exteriorPower.ιMulti ℝ 2) (funext fun r ↦ by fin_cases r <;> rfl)
  have heval0 : multivectorEval 4
      (exteriorPower.wedge ℝ V 2 2
        (exteriorPower.ιMulti ℝ 2 ![v 1, v 2] + exteriorPower.ιMulti ℝ 2 ![v 3, v 4])
        (exteriorPower.ιMulti ℝ 2 ![v 1, v 2] + exteriorPower.ιMulti ℝ 2 ![v 3, v 4]))
      (fun r : Fin 4 ↦ α (![1, 2, 3, 4] r)) = 0 := by
    have h := congrArg (fun θ ↦ multivectorEval 4 θ (fun r : Fin 4 ↦ α (![1, 2, 3, 4] r))) hw
    rw [cex_interiorCovector_add_theta, hint_pair 1 2 (by decide) (by decide),
      hint_pair 3 4 (by decide) (by decide)] at h
    simpa [multivectorEval_zero] using h
  simp only [map_add, LinearMap.add_apply, exteriorPower.wedge_ιMulti, multivectorEval_add,
    multivectorEval_ιMulti] at heval0
  have hd (u : Fin 4 → Fin 6) :
      (Matrix.of fun i j : Fin 4 ↦ α (![1, 2, 3, 4] i) (v (u j))).det =
        (Matrix.of fun i j : Fin 4 ↦
          if (![1, 2, 3, 4] : Fin 4 → Fin 6) i = u j then (1 : ℝ) else 0).det := by
    congr 1; ext i j; exact hdual _ _
  have h11 : (Matrix.of fun i j : Fin 4 ↦
      α (![1, 2, 3, 4] i) (Fin.append ![v 1, v 2] ![v 1, v 2] j)).det = 0 := by
    rw [show (fun i j : Fin 4 ↦ α (![1, 2, 3, 4] i) (Fin.append ![v 1, v 2] ![v 1, v 2] j)) =
      fun i j ↦ α (![1, 2, 3, 4] i) (v (![1, 2, 1, 2] j)) from
      funext₂ fun i j ↦ congrArg (α _) (by fin_cases j <;> rfl), hd]
    exact Matrix.det_eq_zero_of_row_eq_zero 2 fun j ↦ by fin_cases j <;> simp
  have h44 : (Matrix.of fun i j : Fin 4 ↦
      α (![1, 2, 3, 4] i) (Fin.append ![v 3, v 4] ![v 3, v 4] j)).det = 0 := by
    rw [show (fun i j : Fin 4 ↦ α (![1, 2, 3, 4] i) (Fin.append ![v 3, v 4] ![v 3, v 4] j)) =
      fun i j ↦ α (![1, 2, 3, 4] i) (v (![3, 4, 3, 4] j)) from
      funext₂ fun i j ↦ congrArg (α _) (by fin_cases j <;> rfl), hd]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by fin_cases j <;> simp
  have h12 : (Matrix.of fun i j : Fin 4 ↦
      α (![1, 2, 3, 4] i) (Fin.append ![v 1, v 2] ![v 3, v 4] j)).det = 1 := by
    rw [show (fun i j : Fin 4 ↦ α (![1, 2, 3, 4] i) (Fin.append ![v 1, v 2] ![v 3, v 4] j)) =
      fun i j ↦ α (![1, 2, 3, 4] i) (v (![1, 2, 3, 4] j)) from
      funext₂ fun i j ↦ congrArg (α _) (by fin_cases j <;> rfl), hd,
      show (Matrix.of fun i j : Fin 4 ↦
        if (![1, 2, 3, 4] : Fin 4 → Fin 6) i = ![1, 2, 3, 4] j then (1 : ℝ) else 0) = 1 from by
        ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.det_one]
  have h34 : (Matrix.of fun i j : Fin 4 ↦
      α (![1, 2, 3, 4] i) (Fin.append ![v 3, v 4] ![v 1, v 2] j)).det = 1 := by
    rw [show (fun i j : Fin 4 ↦ α (![1, 2, 3, 4] i) (Fin.append ![v 3, v 4] ![v 1, v 2] j)) =
      fun i j ↦ α (![1, 2, 3, 4] i) (v (![3, 4, 1, 2] j)) from
      funext₂ fun i j ↦ congrArg (α _) (by fin_cases j <;> rfl), hd,
      show (Matrix.of fun i j : Fin 4 ↦
        if (![1, 2, 3, 4] : Fin 4 → Fin 6) i = ![3, 4, 1, 2] j then (1 : ℝ) else 0) =
        !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp, Matrix.det_fin_four]
    norm_num
  rw [h11, h44, h12, h34] at heval0; norm_num at heval0

/-- **Counterexample 1 (`README.md#formalization-notes`, Theorem 3.1 global rescaling)**:
On `M = ℝ⁷` (`Fin 7 → ℝ`, `n = 7`) with `s = 6` (`k = 1`, `2s = 12 > n + 4 = 11`), the commuting
coordinate vector fields `Γ = ∂₆`, `X_i = ∂_i` (`i < 6`) and four smooth first integrals
`h = (x₀, x₁, x₂ + x₄, x₃ + x₀ x₅)` satisfy **all** hypotheses (1)–(3) of Theorem 3.1 —
including everywhere-nonvanishing `Γ ∧ X₁ ∧ ⋯ ∧ X₆`, everywhere-linearly-independent differentials
`dh₁, …, dh₄`, and open-dense nonvanishing of `symmetryMultiplier X h` (`h̃(x) = 1 + x₀`) — yet
**no** smooth `5`-multivector field `𝒥` on `ℝ⁷` proportional to `symmetryMultivector Γ X` (even
pointwise) can make `Γ` the generalized Hamiltonian vector field of `h`. -/
theorem theorem31_global_rescaling_counterexample :
    let Γ := coordVec 7 6
    let X : Fin 6 → Cₛ^∞⟮𝓘(ℝ, Fin 7 → ℝ); Fin 7 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) : (Fin 7 → ℝ) → Type _)⟯ :=
      fun i ↦ coordVec 7 i.castSucc
    let h : Fin 4 → C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯ :=
      ![coordFun 7 0, coordFun 7 1, coordFun 7 2 + coordFun 7 4,
        coordFun 7 3 + coordFun 7 0 * coordFun 7 5]
    (∀ x : Fin 7 → ℝ, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x ≠ 0) ∧
    (∀ i : Fin 6, VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (X i) Γ = 0) ∧
    (∀ i j : Fin 6, VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (X i) (X j) = 0) ∧
    (∀ r : Fin 4, IsConstantOfMotion Γ (h r)) ∧
    (∀ x : Fin 7 → ℝ, LinearIndependent ℝ (fun r : Fin 4 ↦ covectorOfFunction (h r) x)) ∧
    Dense {x : Fin 7 → ℝ | symmetryMultiplier X h x ≠ 0} ∧
    Module.finrank ℝ (Fin 7 → ℝ) + 4 < 2 * 6 ∧
    ¬ ∃ 𝒥 : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 5,
        (∀ x : Fin 7 → ℝ, ∃ c : ℝ, 𝒥 x = c • symmetryMultivector Γ X x) ∧
        Γ = 𝒥.hamiltonianVectorFieldOf h := by
  intro Γ X h
  have h0 (i : Fin 7) (x : Fin 7 → ℝ) :
      vectorFieldDerivation (coordVec 7 i) (h 0) x = if (0 : Fin 7) = i then 1 else 0 :=
    vfd_coord_pt 7 i 0 x
  have h1 (i : Fin 7) (x : Fin 7 → ℝ) :
      vectorFieldDerivation (coordVec 7 i) (h 1) x = if (1 : Fin 7) = i then 1 else 0 :=
    vfd_coord_pt 7 i 1 x
  have h2 (i : Fin 7) (x : Fin 7 → ℝ) :
      vectorFieldDerivation (coordVec 7 i) (h 2) x =
        (if (2 : Fin 7) = i then 1 else 0) + (if (4 : Fin 7) = i then 1 else 0) := by
    change vectorFieldDerivation (coordVec 7 i) (coordFun 7 2 + coordFun 7 4) x = _
    rw [map_add, ContMDiffMap.coe_add, Pi.add_apply, vfd_coord_pt, vfd_coord_pt]
  have h3 (i : Fin 7) (x : Fin 7 → ℝ) :
      vectorFieldDerivation (coordVec 7 i) (h 3) x =
        (if (3 : Fin 7) = i then 1 else 0) +
          x 0 * (if (5 : Fin 7) = i then 1 else 0) +
          x 5 * (if (0 : Fin 7) = i then 1 else 0) := by
    change vectorFieldDerivation (coordVec 7 i) (coordFun 7 3 + coordFun 7 0 * coordFun 7 5) x = _
    rw [map_add, Derivation.leibniz, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_add,
      Pi.add_apply, smul_eq_mul, smul_eq_mul, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply, Pi.mul_apply]; simp only [vfd_coord_pt, coordFun_apply]; ring
  have hh_const : ∀ r : Fin 4, IsConstantOfMotion Γ (h r) := fun r ↦ by
    change vectorFieldDerivation (coordVec 7 6) (h r) = 0; ext x
    fin_cases r <;> simp [h0, h1, h2, h3]
  have hmult : ∀ x : Fin 7 → ℝ, symmetryMultiplier X h x = 1 + x 0 := fun x ↦ by
    rw [symmetryMultiplier_apply]
    have hA : (Fin.append (fun i : Fin 2 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 2 (0 : Fin 4)), X (Fin.natAdd 2 (1 : Fin 4))] : Fin 4 → _) =
        fun r ↦ coordVec 7 (![0, 1, 2, 3] r) := by ext r; fin_cases r <;> rfl
    have hB : (Fin.append (fun i : Fin 2 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 2 (2 : Fin 4)), X (Fin.natAdd 2 (3 : Fin 4))] : Fin 4 → _) =
        fun r ↦ coordVec 7 (![0, 1, 4, 5] r) := by ext r; fin_cases r <;> rfl
    have hM1 : (Matrix.of fun r c : Fin 4 ↦
        vectorFieldDerivation (coordVec 7 (![0, 1, 2, 3] r)) (h c) x) =
        !![1, 0, 0, x 5; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      ext r c; rw [Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> simp [Fin.isValue, h0, h1, h2, h3]
    have hM2 : (Matrix.of fun r c : Fin 4 ↦
        vectorFieldDerivation (coordVec 7 (![0, 1, 4, 5] r)) (h c) x) =
        !![1, 0, 0, x 5; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, x 0] := by
      ext r c; rw [Matrix.of_apply]
      fin_cases r <;> fin_cases c <;> simp [Fin.isValue, h0, h1, h2, h3]
    rw [hA, hB, hM1, hM2, Matrix.det_of_isUpperTriangular, Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_four]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨symmetry_wedge_coordVec_ne_zero 6, fun i ↦ mlieBracket_coordVec 7 i.castSucc 6,
    fun i j ↦ mlieBracket_coordVec 7 i.castSucc j.castSucc, hh_const, ?_, ?_, ?_, ?_⟩
  · intro x; rw [Fintype.linearIndependent_iff]; intro g hg r
    have heval (i : Fin 7) :
        g 0 * vectorFieldDerivation (coordVec 7 i) (h 0) x +
          g 1 * vectorFieldDerivation (coordVec 7 i) (h 1) x +
          g 2 * vectorFieldDerivation (coordVec 7 i) (h 2) x +
          g 3 * vectorFieldDerivation (coordVec 7 i) (h 3) x = 0 := by
      simpa [Fin.sum_univ_four, LinearMap.sum_apply, LinearMap.smul_apply, covectorOfFunction_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply] using
        congrArg (fun α : Dual ℝ _ ↦ α (coordVec 7 i x)) hg
    have e1 := heval 1; simp [h0, h1, h2, h3] at e1
    have e2 := heval 4; simp [h0, h1, h2, h3] at e2
    have e3 := heval 3; simp [h0, h1, h2, h3] at e3
    have e0 := heval 0; simp [h0, h1, h2, h3, e3] at e0
    fin_cases r <;> assumption
  · rw [Metric.dense_iff]; intro x ε hε; by_cases hx : 1 + x 0 ≠ 0
    · exact ⟨x, Metric.mem_ball_self hε, by simpa [hmult x] using hx⟩
    · refine ⟨Function.update x 0 (x 0 + ε / 2), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro j; by_cases hj : j = 0
        · subst hj; simp only [Function.update_self, Real.dist_eq, add_sub_cancel_left,
            abs_of_pos (half_pos hε)]; linarith
        · simp [hj, hε]
      · have hx0 : x 0 = -1 := by linarith [not_not.mp hx]
        simp only [Set.mem_ofPred_eq, hmult, Function.update_self, hx0]; linarith
  · simp
  · rintro ⟨𝒥, hprop, hham⟩; let x₀ : Fin 7 → ℝ := Function.update 0 0 (-1)
    obtain ⟨c, hc⟩ := hprop x₀
    have ha : vectorFieldDerivation Γ (coordFun 7 6) x₀ = 1 := by simp [Γ]
    have hb : vectorFieldDerivation (𝒥.hamiltonianVectorFieldOf h) (coordFun 7 6) x₀ = 0 := by
      rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf,
        SmoothMultivector.bracket_apply, hc, multivectorEval_smul,
        ← SmoothMultivector.bracket_apply,
        DFunLike.congr_fun (bracket_symmetryMultivector_snoc Γ X hh_const (coordFun 7 6)) x₀]
      simp [hmult x₀, x₀]
    rw [hham, hb] at ha; exact zero_ne_one ha

/-- **Counterexample 2 (`README.md#formalization-notes`, Theorem 3.3 fails at `s = 5`)**:
On `M = ℝ⁶` (`Fin 6 → ℝ`, `n = 6`) with `s = 5` (`5 ≤ s ≤ n - 1`), the coordinate vector fields
`Γ = ∂₅`, `X_j = ∂_j` (`j < 5`) and first integrals `h = (x₀, x₁, x₂)` satisfy **all** hypotheses
(1)–(3) of Theorem 3.1 (with `symmetryMultiplier X h = 1` globally nonvanishing on `ℝ⁶`), yet the
`s = 5` specialization `𝒩₁ = Γ ∧ X₂ ∧ X₃ + Γ ∧ X₄ ∧ X₅` of `main.tex:641` violates the Plücker
condition and is **not** a generalized `3`-Poisson tensor. -/
theorem theorem33_s_eq_five_counterexample :
    let Γ := coordVec 6 5
    let X : Fin 5 → Cₛ^∞⟮𝓘(ℝ, Fin 6 → ℝ); Fin 6 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) : (Fin 6 → ℝ) → Type _)⟯ :=
      fun j ↦ coordVec 6 j.castSucc
    let h : Fin 3 → C^∞⟮𝓘(ℝ, Fin 6 → ℝ), Fin 6 → ℝ; ℝ⟯ :=
      ![coordFun 6 0, coordFun 6 1, coordFun 6 2]
    let 𝒩₁ : SmoothMultivector 𝓘(ℝ, Fin 6 → ℝ) (Fin 6 → ℝ) 3 :=
      SmoothMultivector.wedgeVectorFields ![Γ, X 1, X 2] +
        SmoothMultivector.wedgeVectorFields ![Γ, X 3, X 4]
    (∀ x : Fin 6 → ℝ, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x ≠ 0) ∧
    (∀ j : Fin 5, VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) (X j) Γ = 0) ∧
    (∀ j l : Fin 5, VectorField.mlieBracket 𝓘(ℝ, Fin 6 → ℝ) (X j) (X l) = 0) ∧
    (∀ r : Fin 3, IsConstantOfMotion Γ (h r)) ∧
    (∀ x : Fin 6 → ℝ, symmetryMultiplier X h x = 1) ∧
    ¬ 𝒩₁.SatisfiesPluckerCondition ∧
    ¬ 𝒩₁.IsGeneralizedPoisson := by
  intro Γ X h 𝒩₁
  have hnot_plucker : ¬ 𝒩₁.SatisfiesPluckerCondition := by
    intro hP; let x₀ : Fin 6 → ℝ := 0
    let v : Fin 6 → TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀ := fun i ↦ coordVec 6 i x₀
    let α : Fin 6 → Dual ℝ (TangentSpace 𝓘(ℝ, Fin 6 → ℝ) x₀) :=
      fun i ↦ covectorOfFunction (coordFun 6 i) x₀
    have h1 : SmoothMultivector.wedgeVectorFields ![Γ, X 1, X 2] x₀ =
        exteriorPower.ιMulti ℝ 3 ![v 5, v 1, v 2] := by
      rw [SmoothMultivector.wedgeVectorFields_apply]
      exact congrArg (exteriorPower.ιMulti ℝ 3) (funext fun r ↦ by fin_cases r <;> rfl)
    have h2 : SmoothMultivector.wedgeVectorFields ![Γ, X 3, X 4] x₀ =
        exteriorPower.ιMulti ℝ 3 ![v 5, v 3, v 4] := by
      rw [SmoothMultivector.wedgeVectorFields_apply]
      exact congrArg (exteriorPower.ιMulti ℝ 3) (funext fun r ↦ by fin_cases r <;> rfl)
    have hN : 𝒩₁ x₀ = exteriorPower.ιMulti ℝ 3 ![v 5, v 1, v 2] +
        exteriorPower.ιMulti ℝ 3 ![v 5, v 3, v 4] := by
      dsimp only [𝒩₁]; rw [SmoothMultivector.coe_add, h1, h2]
    have hw := hP x₀ (α 5) (α 5); rw [hN] at hw
    exact trivector_plucker_ne_zero v α (fun i j ↦ covector_coord_pt 6 i j x₀) hw
  refine ⟨symmetry_wedge_coordVec_ne_zero 5, fun j ↦ mlieBracket_coordVec 6 j.castSucc 5,
    fun j l ↦ mlieBracket_coordVec 6 j.castSucc l.castSucc, ?_, ?_, hnot_plucker, fun hGP ↦
    hnot_plucker ((SmoothMultivector.isGeneralizedPoisson_iff_plucker_and_coordLieDeriv
      (p := 2) (by decide) 𝒩₁).mp hGP).1⟩
  · intro r; change vectorFieldDerivation (coordVec 6 5) (h r) = 0; ext x; fin_cases r <;> simp [h]
  · intro x; rw [symmetryMultiplier_apply]
    have hA : (Fin.append (fun i : Fin 1 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 1 (0 : Fin 4)), X (Fin.natAdd 1 (1 : Fin 4))] : Fin 3 → _) =
        fun r ↦ coordVec 6 (![0, 1, 2] r) := by ext r; fin_cases r <;> rfl
    have hB : (Fin.append (fun i : Fin 1 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 1 (2 : Fin 4)), X (Fin.natAdd 1 (3 : Fin 4))] : Fin 3 → _) =
        fun r ↦ coordVec 6 (![0, 3, 4] r) := by ext r; fin_cases r <;> rfl
    have hM1 : (Matrix.of fun r c : Fin 3 ↦
        vectorFieldDerivation (coordVec 6 (![0, 1, 2] r)) (h c) x) = 1 := by
      ext r c; rw [Matrix.of_apply]; fin_cases r <;> fin_cases c <;> simp [h]
    have hM2 : (Matrix.of fun r c : Fin 3 ↦
        vectorFieldDerivation (coordVec 6 (![0, 3, 4] r)) (h c) x).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 1 fun c ↦ ?_
      rw [Matrix.of_apply]; fin_cases c <;> simp [h]
    rw [hA, hB, hM1, Matrix.det_one, hM2, add_zero]

/-- **Counterexample 3 (`README.md#formalization-notes`, Theorem 3.3 rescaling & index-range
obstruction)**:
On `M = ℝ⁷` (`Fin 7 → ℝ`, `n = 7`) with `s = 6` (`k = 0`, `2s = 12 > n + 4 = 11`), the coordinate
vector fields `Γ = ∂₆`, `X_j = ∂_j` (`j < 6`) and first integrals `h = (x₁, x₀, x₂, x₃)` satisfy
**all** hypotheses (1)–(3) of Theorem 3.1 with `symmetryMultiplier X h = -1` nowhere vanishing on
`ℝ⁷`, yet for `i = 0 : Fin 2` (`i = 1 ∈ {1, …, s - 4}`), `removedSymmetryMultiplier X h 0 = 0`
identically, so `(removedSymmetryMultivector Γ X 0).hamiltonianVectorFieldOf (ĥ₁) = 0` and **no**
`4`-multivector field `𝒥₀` proportional to `removedSymmetryMultivector Γ X 0` can recover `Γ`. -/
theorem theorem33_index_range_counterexample :
    let Γ := coordVec 7 6
    let X : Fin 6 → Cₛ^∞⟮𝓘(ℝ, Fin 7 → ℝ); Fin 7 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) : (Fin 7 → ℝ) → Type _)⟯ :=
      fun j ↦ coordVec 7 j.castSucc
    let h : Fin 4 → C^∞⟮𝓘(ℝ, Fin 7 → ℝ), Fin 7 → ℝ; ℝ⟯ :=
      ![coordFun 7 1, coordFun 7 0, coordFun 7 2, coordFun 7 3]
    (∀ x : Fin 7 → ℝ, (SmoothMultivector.wedgeVectorFields (Fin.cons Γ X)) x ≠ 0) ∧
    (∀ j : Fin 6, VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (X j) Γ = 0) ∧
    (∀ j l : Fin 6, VectorField.mlieBracket 𝓘(ℝ, Fin 7 → ℝ) (X j) (X l) = 0) ∧
    (∀ r : Fin 4, IsConstantOfMotion Γ (h r)) ∧
    (∀ x : Fin 7 → ℝ, symmetryMultiplier X h x = -1) ∧
    Module.finrank ℝ (Fin 7 → ℝ) + 4 < 2 * 6 ∧
    removedSymmetryMultiplier X h 0 = 0 ∧
    ¬ ∃ 𝒥₀ : SmoothMultivector 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ) 4,
        (∀ x : Fin 7 → ℝ, ∃ c : ℝ, 𝒥₀ x = c • removedSymmetryMultivector Γ X 0 x) ∧
        Γ = 𝒥₀.hamiltonianVectorFieldOf ((0 : Fin 4).removeNth h) := by
  intro Γ X h
  have hh_const : ∀ r : Fin 4, IsConstantOfMotion Γ (h r) := fun r ↦ by
    change vectorFieldDerivation (coordVec 7 6) (h r) = 0; ext x; fin_cases r <;> simp [h]
  have hrem0 : removedSymmetryMultiplier X h 0 = 0 := by
    ext x; rw [removedSymmetryMultiplier_apply, symmetryMultiplier_apply, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    have hA : (Fin.append (fun a : Fin 1 ↦
          ((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.castAdd 4 a))
        ![((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.natAdd 1 (0 : Fin 4)),
          ((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.natAdd 1 (1 : Fin 4))] :
          Fin 3 → _) = fun r ↦ coordVec 7 (![1, 2, 3] r) := by ext r; fin_cases r <;> rfl
    have hB : (Fin.append (fun a : Fin 1 ↦
          ((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.castAdd 4 a))
        ![((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.natAdd 1 (2 : Fin 4)),
          ((Fin.castAdd 4 (0 : Fin 2)).removeNth X) (Fin.natAdd 1 (3 : Fin 4))] :
          Fin 3 → _) = fun r ↦ coordVec 7 (![1, 4, 5] r) := by ext r; fin_cases r <;> rfl
    have hh0 : ((Fin.castAdd 2 (0 : Fin 2)).removeNth h) 0 = coordFun 7 0 := rfl
    have hd1 : (Matrix.of fun r c : Fin 3 ↦
        vectorFieldDerivation (coordVec 7 (![1, 2, 3] r))
          (((Fin.castAdd 2 (0 : Fin 2)).removeNth h) c) x).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ ?_; rw [Matrix.of_apply, hh0]
      fin_cases r <;> simp
    have hd2 : (Matrix.of fun r c : Fin 3 ↦
        vectorFieldDerivation (coordVec 7 (![1, 4, 5] r))
          (((Fin.castAdd 2 (0 : Fin 2)).removeNth h) c) x).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ ?_; rw [Matrix.of_apply, hh0]
      fin_cases r <;> simp
    rw [hA, hB, hd1, hd2, add_zero]
  refine ⟨symmetry_wedge_coordVec_ne_zero 6, fun j ↦ mlieBracket_coordVec 7 j.castSucc 6,
    fun j l ↦ mlieBracket_coordVec 7 j.castSucc l.castSucc, hh_const, ?_, ?_, hrem0, ?_⟩
  · intro x; rw [symmetryMultiplier_apply]
    have hA : (Fin.append (fun i : Fin 2 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 2 (0 : Fin 4)), X (Fin.natAdd 2 (1 : Fin 4))] : Fin 4 → _) =
        fun r ↦ coordVec 7 (![0, 1, 2, 3] r) := by ext r; fin_cases r <;> rfl
    have hB : (Fin.append (fun i : Fin 2 ↦ X (Fin.castAdd 4 i))
        ![X (Fin.natAdd 2 (2 : Fin 4)), X (Fin.natAdd 2 (3 : Fin 4))] : Fin 4 → _) =
        fun r ↦ coordVec 7 (![0, 1, 4, 5] r) := by ext r; fin_cases r <;> rfl
    have hM1 : (Matrix.of fun r c : Fin 4 ↦
        vectorFieldDerivation (coordVec 7 (![0, 1, 2, 3] r)) (h c) x) =
        !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      ext r c; rw [Matrix.of_apply]; fin_cases r <;> fin_cases c <;> simp [h]
    have hM2 : (Matrix.of fun r c : Fin 4 ↦
        vectorFieldDerivation (coordVec 7 (![0, 1, 4, 5] r)) (h c) x).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero 2 fun c ↦ ?_
      rw [Matrix.of_apply]; fin_cases c <;> simp [h]
    rw [hA, hB, hM1, hM2, add_zero, Matrix.det_fin_four]; norm_num
  · simp
  · rintro ⟨𝒥₀, hprop, hham⟩; let x₀ : Fin 7 → ℝ := 0; obtain ⟨c, hc⟩ := hprop x₀
    have ha : vectorFieldDerivation Γ (coordFun 7 6) x₀ = 1 := by simp [Γ]
    have hb : vectorFieldDerivation
        (𝒥₀.hamiltonianVectorFieldOf ((0 : Fin 4).removeNth h)) (coordFun 7 6) x₀ = 0 := by
      rw [SmoothMultivector.vectorFieldDerivation_hamiltonianVectorFieldOf,
        SmoothMultivector.bracket_apply, hc, multivectorEval_smul,
        ← SmoothMultivector.bracket_apply, removedSymmetryMultivector_def]
      let X' := (Fin.castAdd 4 (0 : Fin 2)).removeNth X
      let h' := (Fin.castAdd 2 (0 : Fin 2)).removeNth h
      have hrem_eq : ((0 : Fin 4).removeNth h) = h' := rfl
      have hsnoc := DFunLike.congr_fun
        (bracket_symmetryMultivector_snoc Γ X' (h := h') (fun r ↦ hh_const _) (coordFun 7 6)) x₀
      rw [hrem_eq]
      change c * ((symmetryMultivector Γ X').bracket (Fin.snoc h' (coordFun 7 6))) x₀ = 0
      have hmult0 : symmetryMultiplier X' h' x₀ = 0 := by
        simpa only [removedSymmetryMultiplier_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
          X', h'] using DFunLike.congr_fun hrem0 x₀
      rw [hsnoc]; simp [hmult0]
    rw [hham, hb] at ha; exact zero_ne_one ha

end Counterexamples
end
end Papers.arxiv_2510_08307
