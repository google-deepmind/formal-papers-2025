module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.UncertaintyAndEpigraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Decision Rules, Box Strong Duality, and Proposition 2 LP Structures (`arXiv:2509.07387`)

Formalization of Section 4.3 and Appendix B.2 of Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi
Shi, *Dynamic Redeployment
of Nurses Across Hospitals: A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Affine linear decision rule classes (`LdrScalar`, `LdrTensor`)**: parameter spaces and
   non-anticipative evaluations `evalLdrScalar`, `evalLdrTensor` matching `\mathscr{L}_b`,
   `\mathscr{L}_x`, `\mathscr{L}_y`, together with `evalLdrTensor_isNonanticipative` and
   `evalLdrScalar_isNonanticipative`.
2. **Box linear optimization strong duality**: exact dual multiplier characterizations
   `forall_box_linear_le_iff_exists_dual`, `forall_sroUncertaintySet_linear_le_iff_exists_dual`
   (showing sample-independence of `(ν, ψ)`), and polyhedron duality bridge
   `forall_sroUncertaintySet_linear_le_via_robustDuality` via
   `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`.
3. **Deterministic LP dual bundle and feasibility (`SroLdrDualVars`, `IsLdrLpFeasible`)**: dual
   multiplier bundle, epigraph intercept/slope (`ldrEpigraphConst`, `ldrEpigraphSlope`), LP
   objective `ldrLpObj`, self-transfer diagonal exclusion `IsLdrDiagZero`, and the repaired
   feasibility predicate `IsLdrLpFeasible`.

## Main declarations

- `Papers.arxiv_2509_07387.LdrScalar`, `Papers.arxiv_2509_07387.LdrTensor`,
  `Papers.arxiv_2509_07387.evalLdrScalar`, `Papers.arxiv_2509_07387.evalLdrTensor`,
  `Papers.arxiv_2509_07387.evalLdrTensor_isNonanticipative`,
  `Papers.arxiv_2509_07387.evalLdrScalar_isNonanticipative`.
- `Papers.arxiv_2509_07387.forall_box_linear_le_iff_exists_dual`,
  `Papers.arxiv_2509_07387.forall_sroUncertaintySet_linear_le_iff_exists_dual`,
  `Papers.arxiv_2509_07387.forall_sroUncertaintySet_linear_le_via_robustDuality`.
- `Papers.arxiv_2509_07387.SroLdrDualVars`, `Papers.arxiv_2509_07387.ldrEpigraphConst`,
  `Papers.arxiv_2509_07387.ldrEpigraphSlope`, `Papers.arxiv_2509_07387.ldrLpObj`,
  `Papers.arxiv_2509_07387.IsLdrDiagZero`, `Papers.arxiv_2509_07387.evalLdrTensor_diag_eq_zero`,
  `Papers.arxiv_2509_07387.IsLdrLpFeasible`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 4.3 and Appendix B.2:
  - LDR classes `\mathscr{L}_b, \mathscr{L}_x, \mathscr{L}_y` (L1256–1289): `LdrTensor`,
    `LdrScalar`, `evalLdrTensor`, `evalLdrScalar`.
  - Box strong duality (L2702–2717): `forall_sroUncertaintySet_linear_le_iff_exists_dual`.
  - Proposition 2 LP variables and constraints (L1318–1378, proof L2551–2776):
    `SroLdrDualVars`, `ldrEpigraphConst`, `ldrEpigraphSlope`,
    `ldrLpObj`, `IsLdrDiagZero`, `IsLdrLpFeasible`.

## Formalization Notes

- For the sign, missing `ζ` absorption, spurious `ζ` slope factors, and omitted `(ν^{nnx}, ψ^{nnx})`
  nonnegativity declarations in literal Proposition 2, see `Discrepancies.lean` and
  `README.md#formalization-notes`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

/-! ### 1. Linear Decision Rule (LDR) Spaces and Box Strong Duality -/

section LinearDecisionRules

variable {L T : ℕ}

/-- Scalar-per-location-day LDR parameter `(y⁰, y¹)` where `y⁰ t i` is the intercept and
`y¹ t k l i` is the sensitivity coefficient to demand `ζ k l` (with non-anticipativity
`k ≤ t`). Used for shortage auxiliary variables `y ∈ \mathscr{L}_y`. -/
@[ext]
structure LdrScalar (L T : ℕ) where
  /-- Intercept `y_t^{0,i}`. -/
  const : Fin T → Fin L → ℝ
  /-- Linear sensitivity `y_{t,kl}^{1,i}` (intended `k ≤ t`). -/
  slope : Fin T → Fin T → Fin L → Fin L → ℝ

/-- Origin-destination LDR parameter `(b⁰, b¹)` where `b⁰ t i j` is the intercept and
`b¹ t k l i j` is the sensitivity coefficient to demand `ζ k l` (with non-anticipativity
`k ≤ t`). Used for deployment `b ∈ \mathscr{L}_b` and excess `x ∈ \mathscr{L}_x`. -/
@[ext]
structure LdrTensor (L T : ℕ) where
  /-- Intercept `b_t^{0,ij}`. -/
  const : Fin T → Fin L → Fin L → ℝ
  /-- Linear sensitivity `b_{t,kl}^{1,ij}` (intended `k ≤ t`). -/
  slope : Fin T → Fin T → Fin L → Fin L → Fin L → ℝ

/-- Non-anticipative affine decision rule evaluation for `LdrScalar`:
`y_t^i(ζ_{[t]}) = y_t^{0,i} + ∑_{k ≤ t} ∑_l y_{t,kl}^{1,i} ζ_k^l`. -/
@[expose] def evalLdrScalar (p : LdrScalar L T) (ζ : DemandMatrix L T) (t : Fin T)
    (i : Fin L) : ℝ :=
  p.const t i + ∑ k : Fin T, ∑ l : Fin L, if k ≤ t then p.slope t k l i * ζ k l else 0

/-- Definitional unfolding lemma for `evalLdrScalar`. -/
lemma evalLdrScalar_def (p : LdrScalar L T) (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    evalLdrScalar p ζ t i =
      p.const t i + ∑ k : Fin T, ∑ l : Fin L, if k ≤ t then p.slope t k l i * ζ k l else 0 := rfl

/-- Non-anticipative affine decision rule evaluation for `LdrTensor`:
`b_t^{ij}(ζ_{[t]}) = b_t^{0,ij} + ∑_{k ≤ t} ∑_l b_{t,kl}^{1,ij} ζ_k^l`. -/
@[expose] def evalLdrTensor (p : LdrTensor L T) (ζ : DemandMatrix L T) (t : Fin T)
    (i j : Fin L) : ℝ :=
  p.const t i j + ∑ k : Fin T, ∑ l : Fin L, if k ≤ t then p.slope t k l i j * ζ k l else 0

/-- Definitional unfolding lemma for `evalLdrTensor`. -/
lemma evalLdrTensor_def (p : LdrTensor L T) (ζ : DemandMatrix L T) (t : Fin T) (i j : Fin L) :
    evalLdrTensor p ζ t i j =
      p.const t i j + ∑ k : Fin T, ∑ l : Fin L, if k ≤ t then p.slope t k l i j * ζ k l else 0 :=
  rfl

/-- Every `LdrTensor` policy is non-anticipative on `Fin T`. -/
theorem evalLdrTensor_isNonanticipative (p : LdrTensor L T) :
    IsNonanticipative (evalLdrTensor p) := by
  intro t ζ₁ ζ₂ hpref
  ext i j
  rw [evalLdrTensor_def p, evalLdrTensor_def p]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hkt
  · rw [congrFun (hpref k hkt) l]
  · rfl

/-- Every `LdrScalar` policy is non-anticipative on `Fin T`. -/
theorem evalLdrScalar_isNonanticipative (p : LdrScalar L T) :
    ∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ →
      evalLdrScalar p ζ₁ t = evalLdrScalar p ζ₂ t := by
  intro t ζ₁ ζ₂ hpref
  ext i
  rw [evalLdrScalar_def p, evalLdrScalar_def p]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hkt
  · rw [congrFun (hpref k hkt) l]
  · rfl

/-- **Exact Box Linear Optimization Strong Duality**: on any nonempty product interval
`B = {ζ | ∀ ι, l ι ≤ ζ ι ∧ ζ ι ≤ u ι}` (`∀ ι, l ι ≤ u ι`), a linear inequality
`∑ ι, β ι * ζ ι ≤ γ` holds for all `ζ ∈ B` if and only if there exist dual multipliers
`ν, ψ ≥ 0` such that `ν ι - ψ ι = β ι` and `∑ ι, (ν ι * u ι - ψ ι * l ι) ≤ γ`. -/
theorem forall_box_linear_le_iff_exists_dual {ι : Type*} [Fintype ι]
    (l u : ι → ℝ) (hl : ∀ i, l i ≤ u i) (β : ι → ℝ) (γ : ℝ) :
    (∀ ζ : ι → ℝ, (∀ i, l i ≤ ζ i ∧ ζ i ≤ u i) → ∑ i : ι, β i * ζ i ≤ γ) ↔
      ∃ ν ψ : ι → ℝ, (∀ i, 0 ≤ ν i) ∧ (∀ i, 0 ≤ ψ i) ∧
        (∀ i, ν i - ψ i = β i) ∧ ∑ i : ι, (ν i * u i - ψ i * l i) ≤ γ := by
  constructor
  · intro hrob
    let ν : ι → ℝ := fun i ↦ max (β i) 0
    let ψ : ι → ℝ := fun i ↦ max (-β i) 0
    let ζStar : ι → ℝ := fun i ↦ if 0 ≤ β i then u i else l i
    have hζStar : ∀ i, l i ≤ ζStar i ∧ ζStar i ≤ u i := fun i ↦ by
      dsimp [ζStar]
      split_ifs
      · exact ⟨hl i, le_rfl⟩
      · exact ⟨le_rfl, hl i⟩
    have hdual_eq : ∑ i : ι, (ν i * u i - ψ i * l i) = ∑ i : ι, β i * ζStar i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [ν, ψ, ζStar]
      rcases le_total 0 (β i) with hβ | hβ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h, max_eq_left hβ,
          max_eq_right (neg_nonpos.mpr hβ)]
        ring
      · by_cases hβ0 : β i = 0
        · simp [hβ0]
        · have hneg : ¬ 0 ≤ β i := fun h ↦ hβ0 (le_antisymm hβ h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, max_eq_right hβ,
            max_eq_left (neg_nonneg.mpr hβ)]
          ring
    refine ⟨ν, ψ, fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _, fun i ↦ ?_, ?_⟩
    · dsimp [ν, ψ]
      rcases le_total 0 (β i) with hβ | hβ
      · rw [max_eq_left hβ, max_eq_right (neg_nonpos.mpr hβ), sub_zero]
      · rw [max_eq_right hβ, max_eq_left (neg_nonneg.mpr hβ), zero_sub, neg_neg]
    · rw [hdual_eq]
      exact hrob ζStar hζStar
  · rintro ⟨ν, ψ, hν, hψ, heq, hsum⟩ ζ hζ
    have hle : ∑ i : ι, β i * ζ i ≤ ∑ i : ι, (ν i * u i - ψ i * l i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← heq i, sub_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (hζ i).2 (hν i))
        (mul_le_mul_of_nonneg_left (hζ i).1 (hψ i))
    exact hle.trans hsum

/-- Sample-independent box LP strong duality across `N` uncertainty sets
`sroUncertaintySet (ξ n) ε`: a single pair `(ν, ψ)` satisfies the dual balance and dual bound
simultaneously across all `n : Fin N` whenever `IsNonnegDemand (ξ n)` and `0 ≤ ε`. -/
theorem forall_sroUncertaintySet_linear_le_iff_exists_dual {N : ℕ}
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (β : Fin T → Fin L → ℝ) (γ : Fin N → ℝ) :
    (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε, ∑ t : Fin T, ∑ i : Fin L, β t i * ζ t i ≤ γ n) ↔
      ∃ ν ψ : Fin T → Fin L → ℝ, (∀ t i, 0 ≤ ν t i) ∧ (∀ t i, 0 ≤ ψ t i) ∧
        (∀ t i, ν t i - ψ t i = β t i) ∧
        ∀ n : Fin N, ∑ t : Fin T, ∑ i : Fin L,
          (ν t i * boxUpper (ξ n) ε t i - ψ t i * boxLower (ξ n) ε t i) ≤ γ n := by
  constructor
  · intro hrob
    refine ⟨fun t i ↦ max (β t i) 0, fun t i ↦ max (-β t i) 0,
      fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _, fun t i ↦ ?_, fun n ↦ ?_⟩
    · dsimp only
      rcases le_total 0 (β t i) with hβ | hβ
      · rw [max_eq_left hβ, max_eq_right (neg_nonpos.mpr hβ), sub_zero]
      · rw [max_eq_right hβ, max_eq_left (neg_nonneg.mpr hβ), zero_sub, neg_neg]
    · let ζStar : DemandMatrix L T := fun t i ↦
        if 0 ≤ β t i then boxUpper (ξ n) ε t i else boxLower (ξ n) ε t i
      have hζStar : ζStar ∈ sroUncertaintySet (ξ n) ε := by
        rw [mem_sroUncertaintySet_iff]
        intro t i
        dsimp [ζStar]
        have hlu := boxLower_le_boxUpper (hξ n) hε t i
        split_ifs
        · exact ⟨hlu, le_rfl⟩
        · exact ⟨le_rfl, hlu⟩
      have heval : ∑ t : Fin T, ∑ i : Fin L,
          (max (β t i) 0 * boxUpper (ξ n) ε t i - max (-β t i) 0 * boxLower (ξ n) ε t i) =
          ∑ t : Fin T, ∑ i : Fin L, β t i * ζStar t i := by
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ζStar]
        rcases le_total 0 (β t i) with hβ | hβ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ h, max_eq_left hβ,
            max_eq_right (neg_nonpos.mpr hβ)]
          ring
        · by_cases hβ0 : β t i = 0
          · simp [hβ0]
          · have hneg : ¬ 0 ≤ β t i := fun h ↦ hβ0 (le_antisymm hβ h)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg, max_eq_right hβ,
              max_eq_left (neg_nonneg.mpr hβ)]
            ring
      rw [heval]
      exact hrob n ζStar hζStar
  · rintro ⟨ν, ψ, hν, hψ, heq, hsum⟩ n ζ hζ
    rw [mem_sroUncertaintySet_iff] at hζ
    have hle : ∑ t : Fin T, ∑ i : Fin L, β t i * ζ t i ≤
        ∑ t : Fin T, ∑ i : Fin L,
          (ν t i * boxUpper (ξ n) ε t i - ψ t i * boxLower (ξ n) ε t i) := by
      refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
      rw [← heq t i, sub_mul]
      exact sub_le_sub (mul_le_mul_of_nonneg_left (hζ t i).2 (hν t i))
        (mul_le_mul_of_nonneg_left (hζ t i).1 (hψ t i))
    exact hle.trans (hsum n)

/-- Bridge to `Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff` (via `Matrix.farkas_affine`):
box strong duality over `sroUncertaintySet ξ₀ ε`. -/
theorem forall_sroUncertaintySet_linear_le_via_robustDuality
    (ξ₀ : DemandMatrix L T) (hξ₀ : IsNonnegDemand ξ₀) {ε : ℝ} (hε : 0 ≤ ε)
    (β : Fin T → Fin L → ℝ) (γ : ℝ) :
    (∀ ζ ∈ sroUncertaintySet ξ₀ ε, ∑ t : Fin T, ∑ i : Fin L, β t i * ζ t i ≤ γ) ↔
      ∃ μ : (Fin T × Fin L) ⊕ (Fin T × Fin L) → ℝ,
        0 ≤ μ ∧
        Matrix.mulVec (Matrix.transpose (boxConstraintMatrix L T)) μ = Matrix.stackVec β ∧
        μ ⬝ᵥ Sum.elim (Matrix.stackVec (boxUpper ξ₀ ε)) (-Matrix.stackVec (boxLower ξ₀ ε)) ≤ γ := by
  let G := boxConstraintMatrix L T
  let g : (Fin T × Fin L) ⊕ (Fin T × Fin L) → ℝ :=
    Sum.elim (Matrix.stackVec (boxUpper ξ₀ ε)) (-Matrix.stackVec (boxLower ξ₀ ε))
  have hne : (Matrix.matrixPolyhedron G g).Nonempty := by
    refine ⟨Matrix.stackVec ξ₀, ?_⟩
    have hmem := self_mem_sroUncertaintySet hξ₀ hε
    rw [sroUncertaintySet_eq_matrixPolyhedron] at hmem
    exact hmem
  have hrewrite :
      (∀ ζ ∈ sroUncertaintySet ξ₀ ε, ∑ t : Fin T, ∑ i : Fin L, β t i * ζ t i ≤ γ) ↔
        ∀ s ∈ Matrix.matrixPolyhedron G g, Matrix.stackVec β ⬝ᵥ s ≤ γ := by
    rw [sroUncertaintySet_eq_matrixPolyhedron]
    constructor
    · intro h s hs
      let ζ : DemandMatrix L T := fun t i ↦ s (t, i)
      have hs' := h ζ hs
      simpa [dotProduct, Matrix.stackVec_apply, Fintype.sum_prod_type] using hs'
    · intro h ζ hζ
      have hs := h (Matrix.stackVec ζ) hζ
      simpa [dotProduct, Matrix.stackVec_apply, Fintype.sum_prod_type] using hs
  rw [hrewrite, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne (Matrix.stackVec β) γ]

end LinearDecisionRules

/-! ### 2. Dual Multiplier Bundle and Deterministic LP Declarations (Proposition 2) -/

section LdrLpTypes

variable {L T : ℕ}

/-- Dual multiplier bundle for the repaired deterministic LP reformulation in Proposition 2. -/
@[ext]
structure SroLdrDualVars (L T : ℕ) where
  /-- Epigraph constraint upper dual `ν^{epi}_{kl}`. -/
  nuEpi : Fin T → Fin L → ℝ
  /-- Epigraph constraint lower dual `ψ^{epi}_{kl}`. -/
  psiEpi : Fin T → Fin L → ℝ
  /-- Capacity constraint upper dual `ν^{cap}_{klti}`. -/
  nuCap : Fin T → Fin L → Fin T → Fin L → ℝ
  /-- Capacity constraint lower dual `ψ^{cap}_{klti}`. -/
  psiCap : Fin T → Fin L → Fin T → Fin L → ℝ
  /-- Shortage constraint upper dual `ν^{sho}_{klti}`. -/
  nuSho : Fin T → Fin L → Fin T → Fin L → ℝ
  /-- Shortage constraint lower dual `ψ^{sho}_{klti}`. -/
  psiSho : Fin T → Fin L → Fin T → Fin L → ℝ
  /-- Emergency transfer constraint upper dual `ν^{eme}_{kltij}`. -/
  nuEme : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Emergency transfer constraint lower dual `ψ^{eme}_{kltij}`. -/
  psiEme : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Nonnegativity-of-`b` upper dual `ν^{nnb}_{kltij}`. -/
  nuNnb : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Nonnegativity-of-`b` lower dual `ψ^{nnb}_{kltij}`. -/
  psiNnb : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Nonnegativity-of-`x` upper dual `ν^{nnx}_{kltij}`. -/
  nuNnx : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Nonnegativity-of-`x` lower dual `ψ^{nnx}_{kltij}`. -/
  psiNnx : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ
  /-- Nonnegativity-of-`y` upper dual `ν^{nny}_{klti}`. -/
  nuNny : Fin T → Fin L → Fin T → Fin L → ℝ
  /-- Nonnegativity-of-`y` lower dual `ψ^{nny}_{klti}`. -/
  psiNny : Fin T → Fin L → Fin T → Fin L → ℝ

/-- Constant (intercept) part of the second-stage epigraph deployment cost under LDR
`(bP, xP, yP)`. -/
@[expose] def ldrEpigraphConst (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (bP xP : LdrTensor L T) (yP : LdrScalar L T) : ℝ :=
  ∑ t : Fin T, ∑ i : Fin L,
    ((∑ j : Fin L,
      (emergencyUnitCost spec t i j * xP.const t i j +
        cancelAdjUnitCost spec t i j * (xP.const t i j - bP.const t i j + a t i j))) +
      spec.shortageCost t i * yP.const t i)

/-- Definitional unfolding lemma for `ldrEpigraphConst`. -/
lemma ldrEpigraphConst_def (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (bP xP : LdrTensor L T) (yP : LdrScalar L T) :
    ldrEpigraphConst spec a bP xP yP =
      ∑ t : Fin T, ∑ i : Fin L,
        ((∑ j : Fin L,
          (emergencyUnitCost spec t i j * xP.const t i j +
            cancelAdjUnitCost spec t i j * (xP.const t i j - bP.const t i j + a t i j))) +
          spec.shortageCost t i * yP.const t i) := rfl

/-- Linear slope coefficient `β^{epi}_{kl}` of `ζ k l` in the LDR epigraph deployment cost. -/
@[expose] def ldrEpigraphSlope (spec : NetworkSpec L T) (bP xP : LdrTensor L T)
    (yP : LdrScalar L T) (k : Fin T) (l : Fin L) : ℝ :=
  ∑ m : Fin T, if k ≤ m then
    ∑ i : Fin L, ((∑ j : Fin L,
      (emergencyUnitCost spec m i j * xP.slope m k l i j +
        cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j))) +
      spec.shortageCost m i * yP.slope m k l i)
  else 0

/-- Definitional unfolding lemma for `ldrEpigraphSlope`. -/
lemma ldrEpigraphSlope_def (spec : NetworkSpec L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
    (k : Fin T) (l : Fin L) :
    ldrEpigraphSlope spec bP xP yP k l =
      ∑ m : Fin T, if k ≤ m then
        ∑ i : Fin L, ((∑ j : Fin L,
          (emergencyUnitCost spec m i j * xP.slope m k l i j +
            cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j))) +
          spec.shortageCost m i * yP.slope m k l i)
      else 0 := rfl

/-- Deterministic objective of the repaired Proposition 2 LP. -/
@[expose] noncomputable def ldrLpObj {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ) (a : TransferSchedule L T) (bP xP : LdrTensor L T)
    (yP : LdrScalar L T) (duals : SroLdrDualVars L T) : ℝ :=
  plannedCost spec a +
    (N : ℝ)⁻¹ * ∑ n : Fin N,
      (∑ k : Fin T, ∑ l : Fin L,
        (duals.nuEpi k l * boxUpper (ξ n) ε k l - duals.psiEpi k l * boxLower (ξ n) ε k l) +
       ldrEpigraphConst spec a bP xP yP)

/-- Definitional unfolding lemma for `ldrLpObj`. -/
lemma ldrLpObj_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
    (duals : SroLdrDualVars L T) :
    ldrLpObj spec ξ ε a bP xP yP duals =
      plannedCost spec a +
        (N : ℝ)⁻¹ * ∑ n : Fin N,
          (∑ k : Fin T, ∑ l : Fin L,
            (duals.nuEpi k l * boxUpper (ξ n) ε k l - duals.psiEpi k l * boxLower (ξ n) ε k l) +
           ldrEpigraphConst spec a bP xP yP) := rfl

/-- Structural zero-diagonal exclusion for LDR deployment variables (`b_t^{ii} ≡ 0`). -/
@[expose] def IsLdrDiagZero (bP : LdrTensor L T) : Prop :=
  (∀ t i, bP.const t i i = 0) ∧ ∀ t k l i, bP.slope t k l i i = 0

/-- Definitional unfolding lemma for `IsLdrDiagZero`. -/
lemma isLdrDiagZero_def (bP : LdrTensor L T) :
    IsLdrDiagZero bP = ((∀ t i, bP.const t i i = 0) ∧ ∀ t k l i, bP.slope t k l i i = 0) := rfl

@[grind =]
lemma isLdrDiagZero_iff {bP : LdrTensor L T} :
    IsLdrDiagZero bP ↔ (∀ t i, bP.const t i i = 0) ∧ ∀ t k l i, bP.slope t k l i i = 0 := Iff.rfl

/-- When `IsLdrDiagZero bP` holds, every realization `ζ` satisfies
`evalLdrTensor bP ζ t i i = 0`. -/
lemma evalLdrTensor_diag_eq_zero {bP : LdrTensor L T} (hdiag : IsLdrDiagZero bP)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    evalLdrTensor bP ζ t i i = 0 := by
  rw [evalLdrTensor_def, hdiag.1 t i, zero_add]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  simp [hdiag.2 t k l i]

/-- Deterministic LP constraint system of the repaired Proposition 2, using `ldrEpigraphSlope`
and exact dual balance
constraints (with absorbed `ζ_t^i` in `sho`, no spurious `ζ` factors, and nonnegativity multipliers
`(ν^{nnx}, ψ^{nnx}) ≥ 0`). -/
@[expose] def IsLdrLpFeasible {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
    (duals : SroLdrDualVars L T) : Prop :=
  (∀ k l, 0 ≤ duals.nuEpi k l ∧ 0 ≤ duals.psiEpi k l) ∧
  (∀ k l t i, 0 ≤ duals.nuCap k l t i ∧ 0 ≤ duals.psiCap k l t i) ∧
  (∀ k l t i, 0 ≤ duals.nuSho k l t i ∧ 0 ≤ duals.psiSho k l t i) ∧
  (∀ k l t i j, 0 ≤ duals.nuEme k l t i j ∧ 0 ≤ duals.psiEme k l t i j) ∧
  (∀ k l t i j, 0 ≤ duals.nuNnb k l t i j ∧ 0 ≤ duals.psiNnb k l t i j) ∧
  (∀ k l t i j, 0 ≤ duals.nuNnx k l t i j ∧ 0 ≤ duals.psiNnx k l t i j) ∧
  (∀ k l t i, 0 ≤ duals.nuNny k l t i ∧ 0 ≤ duals.psiNny k l t i) ∧
  IsPlannedFeasible spec a ∧
  IsLdrDiagZero bP ∧
  (∀ k l, duals.nuEpi k l - duals.psiEpi k l = ldrEpigraphSlope spec bP xP yP k l) ∧
  (∀ n t i,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuCap k l t i * boxUpper (ξ n) ε k l -
        duals.psiCap k l t i * boxLower (ξ n) ε k l) +
      ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j ≤ spec.capacity i) ∧
  (∀ k l t i, duals.nuCap k l t i - duals.psiCap k l t i =
    ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
      if k ≤ m then bP.slope m k l i j else 0) ∧
  (∀ n t i,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuSho k l t i * boxUpper (ξ n) ε k l -
        duals.psiSho k l t i * boxLower (ξ n) ε k l) -
      (spec.capacity i -
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j) +
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t, bP.const m j i)) ≤ yP.const t i) ∧
  (∀ k l t i, duals.nuSho k l t i - duals.psiSho k l t i =
    (if k = t ∧ l = i then (1 : ℝ) else 0) +
    (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
      if k ≤ m then bP.slope m k l i j else 0) -
    (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
      if k ≤ m then bP.slope m k l j i else 0) -
    (if k ≤ t then yP.slope t k l i else 0)) ∧
  (∀ n t i j,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuEme k l t i j * boxUpper (ξ n) ε k l -
        duals.psiEme k l t i j * boxLower (ξ n) ε k l) +
      bP.const t i j - a t i j ≤ xP.const t i j) ∧
  (∀ k l t i j, duals.nuEme k l t i j - duals.psiEme k l t i j =
    if k ≤ t then bP.slope t k l i j - xP.slope t k l i j else 0) ∧
  (∀ n t i j,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuNnb k l t i j * boxUpper (ξ n) ε k l -
        duals.psiNnb k l t i j * boxLower (ξ n) ε k l) ≤ bP.const t i j) ∧
  (∀ k l t i j, duals.nuNnb k l t i j - duals.psiNnb k l t i j =
    if k ≤ t then -bP.slope t k l i j else 0) ∧
  (∀ n t i j,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuNnx k l t i j * boxUpper (ξ n) ε k l -
        duals.psiNnx k l t i j * boxLower (ξ n) ε k l) ≤ xP.const t i j) ∧
  (∀ k l t i j, duals.nuNnx k l t i j - duals.psiNnx k l t i j =
    if k ≤ t then -xP.slope t k l i j else 0) ∧
  (∀ n t i,
    ∑ k : Fin T, ∑ l : Fin L,
      (duals.nuNny k l t i * boxUpper (ξ n) ε k l -
        duals.psiNny k l t i * boxLower (ξ n) ε k l) ≤ yP.const t i) ∧
  (∀ k l t i, duals.nuNny k l t i - duals.psiNny k l t i =
    if k ≤ t then -yP.slope t k l i else 0)

/-- Definitional unfolding lemma for `IsLdrLpFeasible`. -/
lemma isLdrLpFeasible_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
    (duals : SroLdrDualVars L T) :
    IsLdrLpFeasible spec ξ ε a bP xP yP duals =
      ((∀ k l, 0 ≤ duals.nuEpi k l ∧ 0 ≤ duals.psiEpi k l) ∧
      (∀ k l t i, 0 ≤ duals.nuCap k l t i ∧ 0 ≤ duals.psiCap k l t i) ∧
      (∀ k l t i, 0 ≤ duals.nuSho k l t i ∧ 0 ≤ duals.psiSho k l t i) ∧
      (∀ k l t i j, 0 ≤ duals.nuEme k l t i j ∧ 0 ≤ duals.psiEme k l t i j) ∧
      (∀ k l t i j, 0 ≤ duals.nuNnb k l t i j ∧ 0 ≤ duals.psiNnb k l t i j) ∧
      (∀ k l t i j, 0 ≤ duals.nuNnx k l t i j ∧ 0 ≤ duals.psiNnx k l t i j) ∧
      (∀ k l t i, 0 ≤ duals.nuNny k l t i ∧ 0 ≤ duals.psiNny k l t i) ∧
      IsPlannedFeasible spec a ∧
      IsLdrDiagZero bP ∧
      (∀ k l, duals.nuEpi k l - duals.psiEpi k l = ldrEpigraphSlope spec bP xP yP k l) ∧
      (∀ n t i,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuCap k l t i * boxUpper (ξ n) ε k l -
            duals.psiCap k l t i * boxLower (ξ n) ε k l) +
          ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j ≤
            spec.capacity i) ∧
      (∀ k l t i, duals.nuCap k l t i - duals.psiCap k l t i =
        ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
          if k ≤ m then bP.slope m k l i j else 0) ∧
      (∀ n t i,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuSho k l t i * boxUpper (ξ n) ε k l -
            duals.psiSho k l t i * boxLower (ξ n) ε k l) -
          (spec.capacity i -
            (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j) +
            (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t, bP.const m j i)) ≤
            yP.const t i) ∧
      (∀ k l t i, duals.nuSho k l t i - duals.psiSho k l t i =
        (if k = t ∧ l = i then (1 : ℝ) else 0) +
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
          if k ≤ m then bP.slope m k l i j else 0) -
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
          if k ≤ m then bP.slope m k l j i else 0) -
        (if k ≤ t then yP.slope t k l i else 0)) ∧
      (∀ n t i j,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuEme k l t i j * boxUpper (ξ n) ε k l -
            duals.psiEme k l t i j * boxLower (ξ n) ε k l) +
          bP.const t i j - a t i j ≤ xP.const t i j) ∧
      (∀ k l t i j, duals.nuEme k l t i j - duals.psiEme k l t i j =
        if k ≤ t then bP.slope t k l i j - xP.slope t k l i j else 0) ∧
      (∀ n t i j,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuNnb k l t i j * boxUpper (ξ n) ε k l -
            duals.psiNnb k l t i j * boxLower (ξ n) ε k l) ≤ bP.const t i j) ∧
      (∀ k l t i j, duals.nuNnb k l t i j - duals.psiNnb k l t i j =
        if k ≤ t then -bP.slope t k l i j else 0) ∧
      (∀ n t i j,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuNnx k l t i j * boxUpper (ξ n) ε k l -
            duals.psiNnx k l t i j * boxLower (ξ n) ε k l) ≤ xP.const t i j) ∧
      (∀ k l t i j, duals.nuNnx k l t i j - duals.psiNnx k l t i j =
        if k ≤ t then -xP.slope t k l i j else 0) ∧
      (∀ n t i,
        ∑ k : Fin T, ∑ l : Fin L,
          (duals.nuNny k l t i * boxUpper (ξ n) ε k l -
            duals.psiNny k l t i * boxLower (ξ n) ε k l) ≤ yP.const t i) ∧
      (∀ k l t i, duals.nuNny k l t i - duals.psiNny k l t i =
        if k ≤ t then -yP.slope t k l i else 0)) := rfl

end LdrLpTypes

end Papers.arxiv_2509_07387
