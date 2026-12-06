module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.Models
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ray Interpolation Models, Regularization Updates, and Relaxed Pre-Rejection

Formalization of the updating strategies, ray Taylor / interpolating polynomials, interpolation
optimization reformulation, and relaxed directional pre-rejection procedure for AR$p$ from
Cartis, Hauser, Liu, Welzel, and Zhu (`arXiv:2501.00404v3`):

## Main declarations

- `SimpleUpdateParams`, `SimpleUpdateState`, `simplePredictedDecrease`, `simpleDecreaseRatio`,
  `simpleUpdateStep`: simple AR$p$ update (Procedure 1.2) and invariant `σMin ≤ σNext`.
- `BgmsParams`, `BgmsState`, `bgmsAcceptCondition`, `bgmsUpdateStep`: BGMS update
  (Procedure 4.2) and invariants `σMin ≤ σIniNext`, `0 ≤ σNext`.
- `rayTaylorPoly`, `rayModel`, `rayInterpPoly`, `rayInterpPoly_unique`: ray Taylor model and
  unique degree-$(p+1)$ interpolating polynomial (Eq. (5)).
- `polyRegModel`, `raySigmaOfAlpha`, `deriv_polyRegModel_eq_zero_iff`,
  `iteratedDeriv_two_polyRegModel_nonneg_iff`, `antitoneOn_raySigmaOfAlpha`,
  `interpUpdateStep`: interpolation optimization equivalence, derivative monotonicity, and
  full safeguarded interpolation update (Procedure 3.2).
- `prerejectRelaxParam`, `prerejectRelaxParam_le_norm_grad`, `rayRelaxedSigmaOfAlpha`,
  `antitoneOn_rayRelaxedSigmaOfAlpha`, `prerejectRootSet`, `prerejectAlphaBar`,
  `prerejectStep`: relaxed directional pre-rejection (Procedure 4.1).
- `interpPlusSuccFeasible`, `interpPlusUnsuccFeasible`, `IsInterpPlusSuccOpt`,
  `IsInterpPlusUnsuccOpt`, `interpPlusUpdateStep`, `interpPlusStep`: `Interp^+` adaptation
  adding the directional-persistence constraint `α ≤ αBar` (Remark 4.11).

## Source correspondence

- `ARp.tex`: Procedure 1.2 (`Simple update`), Procedure 3.1 (`Interpolation update`, general
  structure), Eq. (5), Eq. (9), Eq. (10), Eq. (11), Eq. (12), Eq. (13), Eq. (14),
  Procedure 3.2 (`Interpolation update`), Procedure 4.1 (`Transient minimizer pre-rejection
  update`), Remark 4.11, Eq. (26), Eq. (27), Procedure 4.2 (`BGMS update`).

## Formalization notes

- In Eq. (17) (`ARp.tex:511`, display for `f < t`), the printed term `+(1/(p+1)) t'_→(α) α` has
  the wrong sign: substituting `m_{→,σ}(α) = t_→(α) - (1/(p+1)) t'_→(α) α` into Eq. (11) gives
  `-(1/(p+1)) t'_→(α) α - β (m_k(s_k) - t_k(s_k)) ≤ 0`. Formalized with the corrected minus
  sign in `interp_successful_fltt_constraint_iff`, with `interp_fltt_printed_sign_trivial` and
  `interp_fltt_sign_discrepancy_example` witnessing the printed-sign discrepancy.
-/

public section

open Filter Set Topology
open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2501_00404

section AlgorithmicUpdates

/-! ### Simple Update (Procedure 1.2) -/

/-- Parameter configuration for the simple AR$p$ regularization update (Procedure 1.2). -/
structure SimpleUpdateParams where
  /-- Acceptance threshold `η₁`, very-successful threshold `η₂`, contraction/expansion factors
  `γ₁, γ₂`, and lower safeguard `σMin`. -/
  (η₁ η₂ γ₁ γ₂ σMin : ℝ)
  /-- Parameter inequalities `0 < η₁ ≤ η₂ < 1`, `0 < γ₁ < 1 < γ₂`, `0 < σMin`. -/
  (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
  (hγ₁₀ : 0 < γ₁) (hγ₁₁ : γ₁ < 1) (hγ₂ : 1 < γ₂) (hσMin : 0 < σMin)

/-- Default parameter choice for the simple AR$p$ update. -/
def SimpleUpdateParams.default : SimpleUpdateParams :=
  { η₁ := 0.01, η₂ := 0.95, γ₁ := 0.5, γ₂ := 3, σMin := 1e-8
    hη₁ := by norm_num, hη₁₂ := by norm_num, hη₂ := by norm_num
    hγ₁₀ := by norm_num, hγ₁₁ := by norm_num, hγ₂ := by norm_num, hσMin := by norm_num }

/-- Iterate and regularization state `(x, σ)` for AR$p$ update rules. -/
structure SimpleUpdateState (E : Type*) where
  /-- Current iterate `x`. -/
  x : E
  /-- Current regularization parameter `σ`. -/
  σ : ℝ

/-- Predicted decrease `t 0 - t s` of the base Taylor model (Procedure 1.2). -/
def simplePredictedDecrease {E : Type*} [Zero E] (t : E → ℝ) (s : E) : ℝ :=
  t 0 - t s

lemma simplePredictedDecrease_def {E : Type*} [Zero E] (t : E → ℝ) (s : E) :
    simplePredictedDecrease t s = t 0 - t s := by
  rw [simplePredictedDecrease]

@[simp, grind =]
lemma simplePredictedDecrease_apply {E : Type*} [Zero E] (t : E → ℝ) (s : E) :
    simplePredictedDecrease t s = t 0 - t s := by
  rw [simplePredictedDecrease_def]

/-- Decrease ratio `(f x - f (x + s)) / simplePredictedDecrease t s`. -/
noncomputable def simpleDecreaseRatio {E : Type*} [Add E] [Zero E] (f t : E → ℝ)
    (x s : E) : ℝ :=
  (f x - f (x + s)) / simplePredictedDecrease t s

lemma simpleDecreaseRatio_def {E : Type*} [Add E] [Zero E] (f t : E → ℝ) (x s : E) :
    simpleDecreaseRatio f t x s = (f x - f (x + s)) / simplePredictedDecrease t s := by
  rw [simpleDecreaseRatio]

@[simp, grind =]
lemma simpleDecreaseRatio_apply {E : Type*} [Add E] [Zero E] (f t : E → ℝ) (x s : E) :
    simpleDecreaseRatio f t x s = (f x - f (x + s)) / (t 0 - t s) := by
  rw [simpleDecreaseRatio_def, simplePredictedDecrease_apply]

/-- One step of the simple AR$p$ regularization update (Procedure 1.2). -/
noncomputable def simpleUpdateStep {E : Type*} [Add E] [Zero E] (prm : SimpleUpdateParams)
    (f t : E → ℝ) (st : SimpleUpdateState E) (s : E) : SimpleUpdateState E := by
  classical
  let ρ := simpleDecreaseRatio f t st.x s
  exact if prm.η₂ ≤ ρ then ⟨st.x + s, max (prm.γ₁ * st.σ) prm.σMin⟩
    else if prm.η₁ ≤ ρ then ⟨st.x + s, st.σ⟩
    else ⟨st.x, prm.γ₂ * st.σ⟩

lemma simpleUpdateStep_def {E : Type*} [Add E] [Zero E] (prm : SimpleUpdateParams)
    (f t : E → ℝ) (st : SimpleUpdateState E) (s : E) :
    simpleUpdateStep prm f t st s =
      let ρ := simpleDecreaseRatio f t st.x s
      by
        classical
        exact if prm.η₂ ≤ ρ then ⟨st.x + s, max (prm.γ₁ * st.σ) prm.σMin⟩
          else if prm.η₁ ≤ ρ then ⟨st.x + s, st.σ⟩
          else ⟨st.x, prm.γ₂ * st.σ⟩ := by
  rw [simpleUpdateStep]

/-- Lower bound invariant: `σMin ≤ st.σ` is preserved by `simpleUpdateStep`. -/
theorem simpleUpdateStep_sigma_ge_min {E : Type*} [Add E] [Zero E]
    (prm : SimpleUpdateParams) (f t : E → ℝ) (st : SimpleUpdateState E) (s : E)
    (hσ : prm.σMin ≤ st.σ) :
    prm.σMin ≤ (simpleUpdateStep prm f t st s).σ := by
  classical
  rw [simpleUpdateStep_def]
  have hpos : 0 < prm.σMin := prm.hσMin
  dsimp only; split_ifs
  exacts [le_max_right _ _, hσ, by nlinarith [prm.hγ₂]]

/-- If `η₁ ≤ ρ`, then `simpleUpdateStep` accepts `x + s`. -/
theorem simpleUpdateStep_x_eq_add_of_le {E : Type*} [Add E] [Zero E]
    (prm : SimpleUpdateParams) (f t : E → ℝ) (st : SimpleUpdateState E) (s : E)
    (hρ : prm.η₁ ≤ simpleDecreaseRatio f t st.x s) :
    (simpleUpdateStep prm f t st s).x = st.x + s := by
  classical
  rw [simpleUpdateStep_def]; dsimp only; split_ifs <;> rfl

/-- If `ρ < η₁`, then `simpleUpdateStep` rejects `s` and keeps `x`. -/
theorem simpleUpdateStep_x_eq_of_lt {E : Type*} [Add E] [Zero E]
    (prm : SimpleUpdateParams) (f t : E → ℝ) (st : SimpleUpdateState E) (s : E)
    (hρ : simpleDecreaseRatio f t st.x s < prm.η₁) :
    (simpleUpdateStep prm f t st s).x = st.x := by
  classical
  rw [simpleUpdateStep_def]; dsimp only
  split_ifs <;> first | (exfalso; linarith [prm.hη₁₂]) | rfl

/-- For a nonzero step `s ≠ 0`, `simpleUpdateStep` accepts `x + s` iff `η₁ ≤ ρ`. -/
theorem simpleUpdateStep_x_eq_add_iff {E : Type*} [AddCommGroup E]
    (prm : SimpleUpdateParams) (f t : E → ℝ) (st : SimpleUpdateState E) {s : E}
    (hs : s ≠ 0) :
    (simpleUpdateStep prm f t st s).x = st.x + s ↔
      prm.η₁ ≤ simpleDecreaseRatio f t st.x s := by
  constructor
  · intro hx
    by_contra hlt
    push Not at hlt
    rw [simpleUpdateStep_x_eq_of_lt prm f t st s hlt] at hx
    exact hs (by simpa using hx.symm)
  · exact simpleUpdateStep_x_eq_add_of_le prm f t st s

/-! ### BGMS Update (Procedure 4.2) -/

/-- Parameter configuration for the BGMS step-control strategy (Procedure 4.2). -/
structure BgmsParams where
  /-- Safeguarded thresholds `η̂₁, η̂₂`. -/
  (ηHat₁ ηHat₂ : ℝ)
  /-- Rejection counter threshold `J`. -/
  (J : ℕ)
  /-- Decrease parameter `α`, factors `γ₁, γ₂`, and lower safeguard `σMin`. -/
  (α γ₁ γ₂ σMin : ℝ)
  /-- Positivity and ordering conditions on BGMS parameters. -/
  (hηHat₁ : 0 < ηHat₁) (hηHat₂ : 0 < ηHat₂) (hα : 0 < α)
  (hγ₁₀ : 0 < γ₁) (hγ₁₁ : γ₁ < 1) (hγ₂ : 1 < γ₂) (hσMin : 0 < σMin)

/-- Default parameter choice for the BGMS step-control update. -/
def BgmsParams.default : BgmsParams :=
  { ηHat₁ := 10 ^ 3, ηHat₂ := 3, J := 20, α := 1e-8, γ₁ := 0.5, γ₂ := 10, σMin := 1e-8
    hηHat₁ := by norm_num, hηHat₂ := by norm_num, hα := by norm_num
    hγ₁₀ := by norm_num, hγ₁₁ := by norm_num, hγ₂ := by norm_num, hσMin := by norm_num }

/-- State `(x, σ, j, σIni)` tracked by the BGMS step-control procedure. -/
structure BgmsState (d : ℕ) where
  /-- Current iterate `x`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Current regularization parameter `σ`. -/
  σ : ℝ
  /-- Rejection counter `j`. -/
  j : ℕ
  /-- Initial regularization safeguard `σ^ini`. -/
  σIni : ℝ

/-- Initial BGMS state with `σ = 0` and `j = 0`. -/
def BgmsState.init {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (σ₀Ini : ℝ) : BgmsState d :=
  ⟨x₀, 0, 0, σ₀Ini⟩

/-- Safeguarded pre-rejection admissibility condition in Procedure 4.2. -/
def bgmsAcceptCondition {d : ℕ} (prm : BgmsParams)
    (t : EuclideanSpace ℝ (Fin d) → ℝ) (st : BgmsState d)
    (s : EuclideanSpace ℝ (Fin d)) : Prop :=
  prm.J ≤ st.j ∨
    ((t 0 - t s) / max 1 |t 0| ≤ prm.ηHat₁ ∧
      ‖s.ofLp‖ / max 1 ‖st.x.ofLp‖ ≤ prm.ηHat₂)

lemma bgmsAcceptCondition_def {d : ℕ} (prm : BgmsParams)
    (t : EuclideanSpace ℝ (Fin d) → ℝ) (st : BgmsState d)
    (s : EuclideanSpace ℝ (Fin d)) :
    bgmsAcceptCondition prm t st s =
      (prm.J ≤ st.j ∨
        ((t 0 - t s) / max 1 |t 0| ≤ prm.ηHat₁ ∧
          ‖s.ofLp‖ / max 1 ‖st.x.ofLp‖ ≤ prm.ηHat₂)) := by
  cases st; rw [bgmsAcceptCondition]

@[simp, grind =]
lemma bgmsAcceptCondition_iff {d : ℕ} (prm : BgmsParams)
    (t : EuclideanSpace ℝ (Fin d) → ℝ) (st : BgmsState d)
    (s : EuclideanSpace ℝ (Fin d)) :
    bgmsAcceptCondition prm t st s ↔
      prm.J ≤ st.j ∨
        ((t 0 - t s) / max 1 |t 0| ≤ prm.ηHat₁ ∧
          ‖s.ofLp‖ / max 1 ‖st.x.ofLp‖ ≤ prm.ηHat₂) := by
  rw [bgmsAcceptCondition_def prm t st s]

/-- One step of the BGMS step-control update (Procedure 4.2). `s? = none`
models the case where no subproblem step `s` could be found. -/
noncomputable def bgmsUpdateStep {d : ℕ} (prm : BgmsParams)
    (f t : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (st : BgmsState d)
    (s? : Option (EuclideanSpace ℝ (Fin d))) : BgmsState d :=
  let σIniNext := max (prm.γ₁ * st.σ) (max (prm.γ₁ * st.σIni) prm.σMin)
  by
    classical
    let σReject := if st.σ = 0 then st.σIni else prm.γ₂ * st.σ
    exact if st.σ = 0 ∧ s?.isNone then ⟨st.x, st.σIni, st.j + 1, σIniNext⟩
      else s?.elim ⟨st.x, σReject, st.j + 1, σIniNext⟩ fun s ↦
        if bgmsAcceptCondition prm t st s ∧ f (st.x + s) ≤ f st.x - prm.α * ‖s‖ ^ (p + 1) then
          ⟨st.x + s, 0, 0, σIniNext⟩
        else ⟨st.x, σReject, st.j + 1, σIniNext⟩

lemma bgmsUpdateStep_def {d : ℕ} (prm : BgmsParams)
    (f t : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (st : BgmsState d)
    (s? : Option (EuclideanSpace ℝ (Fin d))) :
    bgmsUpdateStep prm f t p st s? =
      let σIniNext := max (prm.γ₁ * st.σ) (max (prm.γ₁ * st.σIni) prm.σMin)
      by
        classical
        exact let σReject := if st.σ = 0 then st.σIni else prm.γ₂ * st.σ
          if st.σ = 0 ∧ s?.isNone then ⟨st.x, st.σIni, st.j + 1, σIniNext⟩
          else s?.elim ⟨st.x, σReject, st.j + 1, σIniNext⟩ fun s ↦
            if bgmsAcceptCondition prm t st s ∧
                f (st.x + s) ≤ f st.x - prm.α * ‖s‖ ^ (p + 1) then
              ⟨st.x + s, 0, 0, σIniNext⟩
            else ⟨st.x, σReject, st.j + 1, σIniNext⟩ := by
  rw [bgmsUpdateStep]

/-- `bgmsUpdateStep` always preserves `σMin ≤ σIniNext`. -/
theorem bgmsUpdateStep_sigmaIni_ge_min {d : ℕ} (prm : BgmsParams)
    (f t : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (st : BgmsState d)
    (s? : Option (EuclideanSpace ℝ (Fin d))) :
    prm.σMin ≤ (bgmsUpdateStep prm f t p st s?).σIni := by
  classical
  rw [bgmsUpdateStep_def]
  cases s? <;> simp only [Option.elim_none, Option.elim_some] <;>
    split_ifs <;> exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Under `0 ≤ st.σ` and `0 ≤ st.σIni`, `bgmsUpdateStep` preserves `0 ≤ σNext`. -/
theorem bgmsUpdateStep_sigma_nonneg {d : ℕ} (prm : BgmsParams)
    (f t : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (st : BgmsState d)
    (s? : Option (EuclideanSpace ℝ (Fin d))) (hσ : 0 ≤ st.σ) (hIni : 0 ≤ st.σIni) :
    0 ≤ (bgmsUpdateStep prm f t p st s?).σ := by
  classical
  have hγ₂σ : 0 ≤ prm.γ₂ * st.σ := mul_nonneg (by linarith [prm.hγ₂]) hσ
  rw [bgmsUpdateStep_def]
  cases s? <;> simp only [Option.elim_none, Option.elim_some] <;>
    split_ifs <;> first | exact hIni | exact le_rfl | exact hγ₂σ

/-- Inductive state invariant for `bgmsUpdateStep`: `0 ≤ σ` and `σMin ≤ σIni`. -/
theorem bgmsUpdateStep_invariant {d : ℕ} (prm : BgmsParams)
    (f t : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℕ) (st : BgmsState d)
    (s? : Option (EuclideanSpace ℝ (Fin d))) (hσ : 0 ≤ st.σ) (hIni : prm.σMin ≤ st.σIni) :
    0 ≤ (bgmsUpdateStep prm f t p st s?).σ ∧
      prm.σMin ≤ (bgmsUpdateStep prm f t p st s?).σIni :=
  ⟨bgmsUpdateStep_sigma_nonneg prm f t p st s? hσ (le_trans prm.hσMin.le hIni),
    bgmsUpdateStep_sigmaIni_ge_min prm f t p st s?⟩

end AlgorithmicUpdates

section RayPolynomials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-dimensional Taylor polynomial along the ray `{α s / ‖s‖ | α ≥ 0}` (Eq. (5)). -/
noncomputable def rayTaylorPoly (f : E → ℝ) (p : ℕ) (x s : E) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (p + 1),
    Polynomial.C (1 / (j.factorial : ℝ) *
      Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s)) * Polynomial.X ^ j

lemma rayTaylorPoly_def (f : E → ℝ) (p : ℕ) (x s : E) :
    rayTaylorPoly f p x s =
      ∑ j ∈ Finset.range (p + 1),
        Polynomial.C (1 / (j.factorial : ℝ) *
          Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s)) * Polynomial.X ^ j := by
  rw [rayTaylorPoly]

/-- The degree of `rayTaylorPoly f p x s` is at most `p`. -/
theorem rayTaylorPoly_natDegree_le (f : E → ℝ) (p : ℕ) (x s : E) :
    (rayTaylorPoly f p x s).natDegree ≤ p := by
  rw [rayTaylorPoly_def]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- For `j ≤ p`, the `j`-th coefficient of `rayTaylorPoly f p x s` equals
`(1 / j!) * ∇^j f(x)[s / ‖s‖]^j`. -/
theorem rayTaylorPoly_coeff_of_le (f : E → ℝ) {p j : ℕ} (hj : j ≤ p) (x s : E) :
    (rayTaylorPoly f p x s).coeff j =
      1 / (j.factorial : ℝ) * Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s) := by
  rw [rayTaylorPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
  · intro k _ hkj
    simp only [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hkj.symm)]
  · intro hjmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem

/-- Evaluation of `rayTaylorPoly f p x s` at any `α : ℝ` matches `taylorExpansion` along
`(α / ‖s‖) • s`. -/
theorem rayTaylorPoly_eval (f : E → ℝ) (p : ℕ) (x s : E) (α : ℝ) :
    (rayTaylorPoly f p x s).eval α = taylorExpansion f p x ((α / ‖s‖) • s) := by
  rw [rayTaylorPoly_def, Polynomial.eval_finsetSum, taylorExpansion_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Optimization.iteratedDirectionalDeriv_smul, Optimization.iteratedDirectionalDeriv_smul,
    div_pow, inv_pow]
  ring

/-- On `0 ≤ α` for `s ≠ 0`, `(rayTaylorPoly f p x s).eval α = taylorExpansion f p x ((α / ‖s‖) • s)`
(Eq. (5)). -/
theorem rayTaylorPoly_eval_nonneg (f : E → ℝ) (p : ℕ) (x : E) {s : E} (_hs : s ≠ 0)
    {α : ℝ} (_hα : 0 ≤ α) :
    (rayTaylorPoly f p x s).eval α = taylorExpansion f p x ((α / ‖s‖) • s) :=
  rayTaylorPoly_eval f p x s α

/-- At `α = ‖s‖` (with `s ≠ 0`), `(rayTaylorPoly f p x s).eval ‖s‖ = taylorExpansion f p x s`. -/
theorem rayTaylorPoly_eval_norm (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0) :
    (rayTaylorPoly f p x s).eval ‖s‖ = taylorExpansion f p x s := by
  rw [rayTaylorPoly_eval, div_self (norm_ne_zero_iff.mpr hs), one_smul]

/-- At `α = 0`, `(rayTaylorPoly f p x s).eval 0 = f x`. -/
@[simp]
theorem rayTaylorPoly_eval_zero (f : E → ℝ) (p : ℕ) (x s : E) :
    (rayTaylorPoly f p x s).eval 0 = f x := by
  rw [rayTaylorPoly_eval, zero_div, zero_smul, taylorExpansion_zero_step]

/-- Regularized ray model `m_{→, σ}(α) = t_→(α) + (σ / (p + 1)) * |α|^(p + 1)`. -/
noncomputable def rayModel (f : E → ℝ) (p : ℕ) (x s : E) (σ α : ℝ) : ℝ :=
  (rayTaylorPoly f p x s).eval α + (σ / (p + 1 : ℝ)) * |α| ^ (p + 1)

lemma rayModel_def (f : E → ℝ) (p : ℕ) (x s : E) (σ α : ℝ) :
    rayModel f p x s σ α =
      (rayTaylorPoly f p x s).eval α + (σ / (p + 1 : ℝ)) * |α| ^ (p + 1) := by
  rw [rayModel]

/-- `rayModel` is the 1D `regModel` of `α ↦ (rayTaylorPoly f p x s).eval α`. -/
theorem rayModel_eq_regModel (f : E → ℝ) (p : ℕ) (x s : E) (σ α : ℝ) :
    rayModel f p x s σ α = regModel (fun u ↦ (rayTaylorPoly f p x s).eval u) p σ α := by
  rw [rayModel_def, regModel_def, Real.norm_eq_abs]
  norm_cast

/-- For `s ≠ 0` and `0 ≤ α`, `rayModel f p x s σ α = arpModel f p x σ ((α / ‖s‖) • s)`. -/
theorem rayModel_eq_arpModel_of_nonneg (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0)
    (σ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    rayModel f p x s σ α = arpModel f p x σ ((α / ‖s‖) • s) := by
  rw [rayModel_def, arpModel_def, regModel_def, rayTaylorPoly_eval_nonneg f p x hs hα,
    norm_smul, Real.norm_eq_abs, abs_div, abs_norm, abs_of_nonneg hα,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hs)]
  norm_cast

/-- At `α = ‖s‖` (`s ≠ 0`), `rayModel f p x s σ ‖s‖ = arpModel f p x σ s`. -/
theorem rayModel_eval_norm (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0) (σ : ℝ) :
    rayModel f p x s σ ‖s‖ = arpModel f p x σ s := by
  have h := rayModel_eq_arpModel_of_nonneg f p x hs σ (norm_nonneg s)
  rwa [div_self (norm_ne_zero_iff.mpr hs), one_smul] at h

/-- Degree-`(p + 1)` interpolating polynomial `p_f(α)` along the ray `{α s / ‖s‖ | α ≥ 0}`. -/
noncomputable def rayInterpPoly (f : E → ℝ) (p : ℕ) (x s : E) : Polynomial ℝ :=
  rayTaylorPoly f p x s +
    Polynomial.C ((f (x + s) - taylorExpansion f p x s) / ‖s‖ ^ (p + 1)) *
      Polynomial.X ^ (p + 1)

lemma rayInterpPoly_def (f : E → ℝ) (p : ℕ) (x s : E) :
    rayInterpPoly f p x s =
      rayTaylorPoly f p x s +
        Polynomial.C ((f (x + s) - taylorExpansion f p x s) / ‖s‖ ^ (p + 1)) *
          Polynomial.X ^ (p + 1) := by
  rw [rayInterpPoly]

/-- `rayInterpPoly f p x s` has degree at most `p + 1`. -/
theorem rayInterpPoly_natDegree_le (f : E → ℝ) (p : ℕ) (x s : E) :
    (rayInterpPoly f p x s).natDegree ≤ p + 1 := by
  rw [rayInterpPoly_def]
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((rayTaylorPoly_natDegree_le f p x s).trans (Nat.le_succ p))
      (Polynomial.natDegree_C_mul_X_pow_le _ _))

/-- For `j ≤ p`, the `j`-th coefficient of `rayInterpPoly` matches `rayTaylorPoly`. -/
theorem rayInterpPoly_coeff_of_le (f : E → ℝ) {p j : ℕ} (hj : j ≤ p) (x s : E) :
    (rayInterpPoly f p x s).coeff j =
      1 / (j.factorial : ℝ) * Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s) := by
  rw [rayInterpPoly_def, Polynomial.coeff_add, rayTaylorPoly_coeff_of_le f hj x s,
    Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]

/-- `(rayInterpPoly f p x s).eval 0 = f x`. -/
theorem rayInterpPoly_eval_zero (f : E → ℝ) (p : ℕ) (x s : E) :
    (rayInterpPoly f p x s).eval 0 = f x := by
  rw [rayInterpPoly_def, Polynomial.eval_add, rayTaylorPoly_eval_zero, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero p),
    mul_zero, add_zero]

private lemma iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (j : ℕ) (α : ℝ) :
    iteratedDeriv j (fun u ↦ P.eval u) α = (Polynomial.derivative^[j] P).eval α := by
  rw [iteratedDeriv_eq_iterate]
  induction j generalizing P α with
  | zero => simp
  | succ j ih =>
    have hfun : deriv (fun u ↦ P.eval u) = fun u ↦ P.derivative.eval u := funext fun u ↦ P.deriv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfun]
    exact ih P.derivative α

private lemma iteratedDeriv_polynomial_eval_zero (P : Polynomial ℝ) (j : ℕ) :
    iteratedDeriv j (fun u ↦ P.eval u) 0 = (j.factorial : ℝ) * P.coeff j := by
  rw [iteratedDeriv_polynomial_eval, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

/-- For `1 ≤ j ≤ p`, `p_f^{(j)}(0) = ∇^j f(x)[s / ‖s‖]^j`. -/
theorem iteratedDeriv_rayInterpPoly_zero (f : E → ℝ) {p j : ℕ} (_hj₁ : 1 ≤ j) (hj₂ : j ≤ p)
    (x s : E) :
    iteratedDeriv j (fun α ↦ (rayInterpPoly f p x s).eval α) 0 =
      Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s) := by
  rw [iteratedDeriv_polynomial_eval_zero, rayInterpPoly_coeff_of_le f hj₂ x s]
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-- For `s ≠ 0`, `(rayInterpPoly f p x s).eval ‖s‖ = f (x + s)`. -/
theorem rayInterpPoly_eval_norm (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0) :
    (rayInterpPoly f p x s).eval ‖s‖ = f (x + s) := by
  rw [rayInterpPoly_def, Polynomial.eval_add, rayTaylorPoly_eval_norm f p x hs,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))]
  ring

/-- Uniqueness of the degree-`(p + 1)` interpolating polynomial `rayInterpPoly` (`s ≠ 0`). -/
theorem rayInterpPoly_unique (f : E → ℝ) (p : ℕ) (x : E) {s : E} (hs : s ≠ 0)
    (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ p + 1) (h0 : Q.eval 0 = f x)
    (hderiv : ∀ j : ℕ, 1 ≤ j → j ≤ p →
      iteratedDeriv j (fun α ↦ Q.eval α) 0 =
        Optimization.iteratedDirectionalDeriv f j x (‖s‖⁻¹ • s))
    (hnorm : Q.eval ‖s‖ = f (x + s)) :
    Q = rayInterpPoly f p x s := by
  set P := rayInterpPoly f p x s
  have hcoeff_lt : ∀ j : ℕ, j < p + 1 → Q.coeff j = P.coeff j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact h0.trans (rayInterpPoly_eval_zero f p x s).symm
    · have hjle : j ≤ p := Nat.lt_succ_iff.mp hj
      have hd := (hderiv j hjpos hjle).trans
        (iteratedDeriv_rayInterpPoly_zero f hjpos hjle x s).symm
      rw [iteratedDeriv_polynomial_eval_zero, iteratedDeriv_polynomial_eval_zero] at hd
      exact mul_left_cancel₀ (by positivity : (j.factorial : ℝ) ≠ 0) hd
  have hcoeff_gt : ∀ j : ℕ, p + 1 < j → Q.coeff j = P.coeff j := fun j hj ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (rayInterpPoly_natDegree_le f p x s) hj)]
  have heval_eq : Q.eval ‖s‖ = P.eval ‖s‖ := hnorm.trans (rayInterpPoly_eval_norm f p x hs).symm
  conv_lhs at heval_eq =>
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ]
  conv_rhs at heval_eq =>
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (rayInterpPoly_natDegree_le f p x s)),
      Finset.sum_range_succ]
  have hsum_eq : ∑ j ∈ Finset.range (p + 1), Q.coeff j * ‖s‖ ^ j =
      ∑ j ∈ Finset.range (p + 1), P.coeff j * ‖s‖ ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff_lt j (Finset.mem_range.mp hj)]
  rw [hsum_eq] at heval_eq
  have hcoeff_top : Q.coeff (p + 1) = P.coeff (p + 1) :=
    mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hs)) (add_left_cancel heval_eq)
  ext j
  rcases lt_trichotomy j (p + 1) with h | rfl | h
  · exact hcoeff_lt j h
  · exact hcoeff_top
  · exact hcoeff_gt j h

end RayPolynomials

section InterpolationOptimization

/-! ### Interpolation Reformulation & Derivative Monotonicity -/

/-- Univariate regularized model `m_{t, σ}(α) = t(α) + (σ / (p + 1)) * |α|^(p + 1)`. -/
noncomputable def polyRegModel (t : Polynomial ℝ) (p : ℕ) (σ α : ℝ) : ℝ :=
  regModel (fun u ↦ t.eval u) p σ α

lemma polyRegModel_def (t : Polynomial ℝ) (p : ℕ) (σ α : ℝ) :
    polyRegModel t p σ α = regModel (fun u ↦ t.eval u) p σ α := by
  rw [polyRegModel]

@[simp, grind =]
lemma polyRegModel_apply (t : Polynomial ℝ) (p : ℕ) (σ α : ℝ) :
    polyRegModel t p σ α = t.eval α + (σ / ((p + 1 : ℕ) : ℝ)) * |α| ^ (p + 1) := by
  rw [polyRegModel_def, regModel_def, Real.norm_eq_abs]

lemma polyRegModel_zero (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) :
    polyRegModel t p σ 0 = t.eval 0 := by
  rw [polyRegModel_def, regModel_zero_step]

/-- Explicit regularization parameter `σ(α) = -t'(α) / α^p` solving `m'_σ(α) = 0` for `α > 0`
(Eq. (13)). -/
noncomputable def raySigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) (α : ℝ) : ℝ :=
  -(t.derivative.eval α) / α ^ p

lemma raySigmaOfAlpha_def (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    raySigmaOfAlpha t p α = -(t.derivative.eval α) / α ^ p := by
  rw [raySigmaOfAlpha]

@[simp, grind =]
lemma raySigmaOfAlpha_apply (t : Polynomial ℝ) (p : ℕ) (α : ℝ) :
    raySigmaOfAlpha t p α = -(t.derivative.eval α) / α ^ p := by
  rw [raySigmaOfAlpha_def]

/-- First derivative of `polyRegModel t p σ` at `α > 0`. -/
theorem hasDerivAt_polyRegModel (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (polyRegModel t p σ) (t.derivative.eval α + σ * α ^ p) α := by
  have hev : (fun u ↦ polyRegModel t p σ u) =ᶠ[𝓝 α]
      fun u ↦ t.eval u + (σ / ((p + 1 : ℕ) : ℝ)) * u ^ (p + 1) := by
    filter_upwards [Ioi_mem_nhds hα] with u hu
    rw [polyRegModel_apply, abs_of_pos hu]
  have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpoly := (t.hasDerivAt α).fun_add ((hasDerivAt_pow (p + 1) α).const_mul
    (σ / ((p + 1 : ℕ) : ℝ)))
  rw [show (σ / ((p + 1 : ℕ) : ℝ)) * (((p + 1 : ℕ) : ℝ) * α ^ (p + 1 - 1)) = σ * α ^ p from by
    rw [Nat.add_sub_cancel]; field_simp [hp1]] at hpoly
  exact hpoly.congr_of_eventuallyEq hev

/-- Value of `deriv (polyRegModel t p σ) α` for `α > 0`. -/
theorem deriv_polyRegModel (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) {α : ℝ} (hα : 0 < α) :
    deriv (polyRegModel t p σ) α = t.derivative.eval α + σ * α ^ p :=
  (hasDerivAt_polyRegModel t p σ hα).deriv

/-- Derivative of `deriv (polyRegModel t p σ)` at `α > 0`. -/
theorem hasDerivAt_deriv_polyRegModel (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    HasDerivAt (deriv (polyRegModel t p σ))
      (t.derivative.derivative.eval α + (p : ℝ) * σ * α ^ (p - 1)) α := by
  have hev : deriv (polyRegModel t p σ) =ᶠ[𝓝 α]
      fun u ↦ t.derivative.eval u + σ * u ^ p := by
    filter_upwards [Ioi_mem_nhds hα] with u hu
    exact deriv_polyRegModel t p σ hu
  have hpoly := (t.derivative.hasDerivAt α).fun_add ((hasDerivAt_pow p α).const_mul σ)
  rw [show σ * ((p : ℝ) * α ^ (p - 1)) = (p : ℝ) * σ * α ^ (p - 1) from by ring] at hpoly
  exact hpoly.congr_of_eventuallyEq hev

/-- Second derivative `iteratedDeriv 2 (polyRegModel t p σ) α` for `α > 0`. -/
theorem iteratedDeriv_two_polyRegModel (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    iteratedDeriv 2 (polyRegModel t p σ) α =
      t.derivative.derivative.eval α + (p : ℝ) * σ * α ^ (p - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_polyRegModel t p σ hα).deriv

/-- First-order stationarity `m'_σ(α) = 0` (`α > 0`) iff `σ = raySigmaOfAlpha t p α`. -/
theorem deriv_polyRegModel_eq_zero_iff (t : Polynomial ℝ) (p : ℕ) (σ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    deriv (polyRegModel t p σ) α = 0 ↔ σ = raySigmaOfAlpha t p α := by
  rw [deriv_polyRegModel t p σ hα, raySigmaOfAlpha_apply]
  have hpow : α ^ p ≠ 0 := pow_ne_zero p hα.ne'
  exact ⟨fun h ↦ (eq_div_iff hpow).mpr (by linarith),
    fun h ↦ by rw [h, div_mul_cancel₀ _ hpow]; ring⟩

/-- Second derivative of `polyRegModel` at `σ = raySigmaOfAlpha t p α` (`1 ≤ p`, `α > 0`). -/
theorem iteratedDeriv_two_polyRegModel_raySigmaOfAlpha (t : Polynomial ℝ) {p : ℕ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) :
    iteratedDeriv 2 (polyRegModel t p (raySigmaOfAlpha t p α)) α =
      (t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α) / α := by
  rw [iteratedDeriv_two_polyRegModel t p _ hα, raySigmaOfAlpha_apply,
    show α ^ p = α ^ (p - 1) * α from by rw [← pow_succ, Nat.sub_add_cancel hp]]
  field_simp [hα.ne', pow_ne_zero (p - 1) hα.ne']
  ring

/-- Second-order condition `m''_σ(α) ≥ 0` at `σ = raySigmaOfAlpha t p α` is equivalent to
`t''(α) * α - p * t'(α) ≥ 0` (`1 ≤ p`, `α > 0`). -/
theorem iteratedDeriv_two_polyRegModel_nonneg_iff (t : Polynomial ℝ) {p : ℕ} (hp : 1 ≤ p)
    {α : ℝ} (hα : 0 < α) :
    0 ≤ iteratedDeriv 2 (polyRegModel t p (raySigmaOfAlpha t p α)) α ↔
      0 ≤ t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α := by
  rw [iteratedDeriv_two_polyRegModel_raySigmaOfAlpha t hp hα]
  exact div_nonneg_iff.trans ⟨fun h ↦ h.elim And.left fun ⟨_, hn⟩ ↦ absurd hα hn.not_gt,
    fun h ↦ Or.inl ⟨h, hα.le⟩⟩

/-- `raySigmaOfAlpha t p α ≥ 0` (`α > 0`) iff `t'(α) ≤ 0`. -/
theorem raySigmaOfAlpha_nonneg_iff (t : Polynomial ℝ) (p : ℕ) {α : ℝ} (hα : 0 < α) :
    0 ≤ raySigmaOfAlpha t p α ↔ t.derivative.eval α ≤ 0 := by
  rw [raySigmaOfAlpha_apply, le_div_iff₀ (pow_pos hα p), zero_mul]
  constructor <;> intro h <;> linarith

/-- `σ_k ≤ raySigmaOfAlpha t p α` (`α > 0`) iff `t'(α) + σ_k * α^p ≤ 0`. -/
theorem raySigmaOfAlpha_ge_iff (t : Polynomial ℝ) (p : ℕ) (σ_k : ℝ) {α : ℝ} (hα : 0 < α) :
    σ_k ≤ raySigmaOfAlpha t p α ↔ t.derivative.eval α + σ_k * α ^ p ≤ 0 := by
  rw [raySigmaOfAlpha_apply, le_div_iff₀ (pow_pos hα p)]
  constructor <;> intro h <;> linarith

/-- `raySigmaOfAlpha t p α ≤ σ_k` (`α > 0`) iff `0 ≤ t'(α) + σ_k * α^p`. -/
theorem raySigmaOfAlpha_le_iff (t : Polynomial ℝ) (p : ℕ) (σ_k : ℝ) {α : ℝ} (hα : 0 < α) :
    raySigmaOfAlpha t p α ≤ σ_k ↔ 0 ≤ t.derivative.eval α + σ_k * α ^ p := by
  rw [raySigmaOfAlpha_apply, div_le_iff₀ (pow_pos hα p)]
  constructor <;> intro h <;> linarith

/-- Simplification of `polyRegModel t p (raySigmaOfAlpha t p α) α` for `α > 0`. -/
theorem polyRegModel_raySigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) {α : ℝ} (hα : 0 < α) :
    polyRegModel t p (raySigmaOfAlpha t p α) α =
      t.eval α - (1 / (p + 1 : ℝ)) * t.derivative.eval α * α := by
  rw [polyRegModel_apply, raySigmaOfAlpha_apply, abs_of_pos hα]
  have hp1 : ((p + 1 : ℕ) : ℝ) = (p + 1 : ℝ) := by norm_cast
  rw [hp1, pow_succ]
  field_simp [hα.ne', (by positivity : (p + 1 : ℝ) ≠ 0), pow_ne_zero p hα.ne']
  ring

/-- Equivalence for the interpolation constraint in the extremely unsuccessful case (Eq. (9)). -/
theorem interp_unsuccessful_constraint_iff (t pf : Polynomial ℝ) (p : ℕ) (η₁ : ℝ) {α : ℝ}
    (hα : 0 < α)
    (hpos : 0 < polyRegModel t p (raySigmaOfAlpha t p α) 0 -
      polyRegModel t p (raySigmaOfAlpha t p α) α) :
    η₁ ≤ (pf.eval 0 - pf.eval α) /
        (polyRegModel t p (raySigmaOfAlpha t p α) 0 -
          polyRegModel t p (raySigmaOfAlpha t p α) α) ↔
      η₁ * (t.eval 0 - t.eval α + (1 / (p + 1 : ℝ)) * t.derivative.eval α * α) -
        (pf.eval 0 - pf.eval α) ≤ 0 := by
  rw [le_div_iff₀ hpos, polyRegModel_zero, polyRegModel_raySigmaOfAlpha t p hα]
  constructor <;> intro h <;> linarith

/-- Equivalence for the interpolation constraint in the extremely successful `f ≥ t` case
(Eq. (10)). -/
theorem interp_successful_fgeqt_constraint_iff (t pf : Polynomial ℝ) (p : ℕ) (β Δ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    polyRegModel t p (raySigmaOfAlpha t p α) α - pf.eval α ≤ β * Δ ↔
      t.eval α - (1 / (p + 1 : ℝ)) * t.derivative.eval α * α - pf.eval α - β * Δ ≤ 0 := by
  rw [polyRegModel_raySigmaOfAlpha t p hα]
  constructor <;> intro h <;> linarith

/-- Corrected equivalence for the interpolation constraint in the extremely successful `f < t`
case (Eq. (11)). -/
theorem interp_successful_fltt_constraint_iff (t : Polynomial ℝ) (p : ℕ) (β Δ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    polyRegModel t p (raySigmaOfAlpha t p α) α - t.eval α ≤ β * Δ ↔
      -(1 / (p + 1 : ℝ)) * t.derivative.eval α * α - β * Δ ≤ 0 := by
  rw [polyRegModel_raySigmaOfAlpha t p hα]
  constructor <;> intro h <;> linarith

/-- Whenever `t'(α) ≤ 0`, `α > 0`, `β > 0`, and `Δ > 0`, the printed LHS of Eq. (17)
(`ARp.tex:511`, with `+` sign) is negative. -/
theorem interp_fltt_printed_sign_trivial (t : Polynomial ℝ) (p : ℕ) {β Δ α : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΔ : 0 < Δ) (ht' : t.derivative.eval α ≤ 0) :
    (1 / (p + 1 : ℝ)) * t.derivative.eval α * α - β * Δ < 0 := by
  have h1 : (1 / (p + 1 : ℝ)) * t.derivative.eval α * α ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht') hα.le
  nlinarith [mul_pos hβ hΔ]

/-- Concrete witness demonstrating the sign discrepancy in Eq. (17) (`ARp.tex:511`). -/
theorem interp_fltt_sign_discrepancy_example :
    let t : Polynomial ℝ := -Polynomial.X
    let p : ℕ := 2
    let α : ℝ := 1
    let β : ℝ := 1 / 100
    let Δ : ℝ := 1
    0 < α ∧ 0 < β ∧ 0 < Δ ∧ 0 < raySigmaOfAlpha t p α ∧
      (1 / (p + 1 : ℝ)) * t.derivative.eval α * α - β * Δ ≤ 0 ∧
      ¬ (polyRegModel t p (raySigmaOfAlpha t p α) α - t.eval α ≤ β * Δ) := by
  intro t p α β Δ
  have ht' : t.derivative.eval α = -1 := by simp [t]
  have hσ : raySigmaOfAlpha t p α = 1 := by simp [raySigmaOfAlpha_apply, ht', α]
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith, ?_, ?_⟩
  · rw [ht']; simp only [p, α, β, Δ]; norm_num
  · rw [interp_successful_fltt_constraint_iff t p β Δ (by norm_num), ht']
    simp only [p, α, β, Δ]; norm_num

/-- Derivative of `raySigmaOfAlpha t p` for `α ≠ 0`. -/
theorem hasDerivAt_raySigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) {α : ℝ} (hne : α ≠ 0) :
    HasDerivAt (raySigmaOfAlpha t p)
      ((-t.derivative.derivative.eval α * α + (p : ℝ) * t.derivative.eval α) / α ^ (p + 1)) α := by
  have hnum : HasDerivAt (fun u ↦ -(t.derivative.eval u)) (-t.derivative.derivative.eval α) α :=
    (t.derivative.hasDerivAt α).neg
  have hdiv := hnum.div (hasDerivAt_pow p α) (pow_ne_zero p hne)
  rw [show (raySigmaOfAlpha t p) = fun u ↦ -(t.derivative.eval u) / u ^ p from
    funext (raySigmaOfAlpha_def t p)]
  convert hdiv using 1
  rcases p with _ | p
  · simp [neg_div, mul_div_cancel_right₀ _ hne]
  · rw [Nat.add_sub_cancel]
    field_simp [hne, pow_ne_zero p hne]
    ring

/-- Monotonicity of `raySigmaOfAlpha t p` on any `OrdConnected` subset `I ⊆ (0, ∞)` where
`t''(α) * α - p * t'(α) ≥ 0`. -/
theorem antitoneOn_raySigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) {I : Set ℝ}
    (hIsub : I ⊆ Set.Ioi 0) (hIord : I.OrdConnected)
    (hcond : ∀ α ∈ I, 0 ≤ t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α) :
    AntitoneOn (raySigmaOfAlpha t p) I := by
  let f' : ℝ → ℝ := fun α ↦
    (-t.derivative.derivative.eval α * α + (p : ℝ) * t.derivative.eval α) / α ^ (p + 1)
  have hcont : ContinuousOn (raySigmaOfAlpha t p) I := fun α hα ↦
    (hasDerivAt_raySigmaOfAlpha t p (hIsub hα).ne').continuousAt.continuousWithinAt
  refine antitoneOn_of_hasDerivWithinAt_nonpos hIord.convex hcont (f' := f') ?_ ?_
  · intro α hα
    exact (hasDerivAt_raySigmaOfAlpha t p (hIsub (interior_subset hα)).ne').hasDerivWithinAt
  · intro α hα
    have hαI : α ∈ I := interior_subset hα
    have hnum : -t.derivative.derivative.eval α * α + (p : ℝ) * t.derivative.eval α ≤ 0 := by
      linarith [hcond α hαI]
    exact div_nonpos_of_nonpos_of_nonneg hnum (pow_pos (hIsub hαI) (p + 1)).le

/-! ### Full Interpolation Update (Procedure 3.2) -/

/-- Parameter configuration for the safeguarded interpolation-based update (Procedure 3.2). -/
structure InterpUpdateParams where
  /-- Thresholds `η₁, η₂`, factors `γMin, γ₁, γ₂, γMax`, `β`, `αMax`, `χMin`, `σMin`. -/
  (η₁ η₂ γMin γ₁ γ₂ γMax β αMax χMin σMin : ℝ)
  /-- Parameter inequalities from Procedure 3.2. -/
  (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
  (hγMin : 0 < γMin) (hγMin₁ : γMin < γ₁) (hγ₁ : γ₁ < 1) (hγ₂ : 1 < γ₂) (hγ₂Max : γ₂ < γMax)
  (hβ₀ : 0 < β) (hβ₁ : β < 1) (hαMax : 1 < αMax) (hχMin : 0 < χMin) (hσMin : 0 < σMin)

/-- Default parameter choice for the interpolation update. -/
def InterpUpdateParams.default : InterpUpdateParams :=
  { η₁ := 0.01, η₂ := 0.95, γMin := 0.1, γ₁ := 0.5, γ₂ := 3, γMax := 100
    β := 0.01, αMax := 2, χMin := 1e-8, σMin := 1e-8
    hη₁ := by norm_num, hη₁₂ := by norm_num, hη₂ := by norm_num
    hγMin := by norm_num, hγMin₁ := by norm_num, hγ₁ := by norm_num, hγ₂ := by norm_num
    hγ₂Max := by norm_num, hβ₀ := by norm_num, hβ₁ := by norm_num, hαMax := by norm_num
    hχMin := by norm_num, hσMin := by norm_num }

section InterpUpdateTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicted model decrease `m_k(0) - m_k(s_k)` used in the interpolation update. -/
noncomputable def interpPredictedDecrease (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : ℝ :=
  arpModel f p x σ 0 - arpModel f p x σ s

lemma interpPredictedDecrease_def (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    interpPredictedDecrease f p x σ s = arpModel f p x σ 0 - arpModel f p x σ s := by
  rw [interpPredictedDecrease]

/-- Decrease ratio `(f x - f (x + s)) / (m_k(0) - m_k(s))` used in the interpolation update. -/
noncomputable def interpDecreaseRatio (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : ℝ :=
  (f x - f (x + s)) / interpPredictedDecrease f p x σ s

lemma interpDecreaseRatio_def (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    interpDecreaseRatio f p x σ s = (f x - f (x + s)) / interpPredictedDecrease f p x σ s := by
  rw [interpDecreaseRatio]

/-- For `σ > 0` and `s ≠ 0`, `interpPredictedDecrease` is strictly smaller than `t(0) - t(s)`. -/
theorem interpPredictedDecrease_lt_taylor (f : E → ℝ) (p : ℕ) (x : E) {σ : ℝ} (hσ : 0 < σ)
    {s : E} (hs : s ≠ 0) :
    interpPredictedDecrease f p x σ s < taylorExpansion f p x 0 - taylorExpansion f p x s := by
  rw [interpPredictedDecrease_def, arpModel_zero_step, taylorExpansion_zero_step, arpModel_def,
    regModel_def]
  have hpos : 0 < (σ / ((p + 1 : ℕ) : ℝ)) * ‖s‖ ^ (p + 1) :=
    mul_pos (div_pos hσ (by positivity)) (pow_pos (norm_pos_iff.mpr hs) _)
  linarith

/-- Feasible set for the polynomial `α`-reformulation in the extremely successful case
(Eq. (14)-max). -/
noncomputable def interpSuccFeasible (f : E → ℝ) (p : ℕ) (x s : E) (σ β α : ℝ) : Prop :=
  let t := rayTaylorPoly f p x s
  let pf := rayInterpPoly f p x s
  0 < α ∧ 0 ≤ t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α ∧
    t.derivative.eval α ≤ 0 ∧ 0 ≤ t.derivative.eval α + σ * α ^ p ∧
    (if f (x + s) ≥ taylorExpansion f p x s then
      t.eval α - (1 / (p + 1 : ℝ)) * t.derivative.eval α * α - pf.eval α -
        β * (arpModel f p x σ s - f (x + s)) ≤ 0
    else
      -(1 / (p + 1 : ℝ)) * t.derivative.eval α * α -
        β * (arpModel f p x σ s - taylorExpansion f p x s) ≤ 0)

/-- Feasible set for the polynomial `α`-reformulation in the extremely unsuccessful case
(Eq. (14)-min). -/
noncomputable def interpUnsuccFeasible (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ α : ℝ) : Prop :=
  let t := rayTaylorPoly f p x s
  let pf := rayInterpPoly f p x s
  0 < α ∧ 0 ≤ t.derivative.derivative.eval α * α - (p : ℝ) * t.derivative.eval α ∧
    t.derivative.eval α ≤ 0 ∧ t.derivative.eval α + σ * α ^ p ≤ 0 ∧
    η₁ * (t.eval 0 - t.eval α + (1 / (p + 1 : ℝ)) * t.derivative.eval α * α) -
      (pf.eval 0 - pf.eval α) ≤ 0

/-- Optimality predicate for `αStar` maximizing `raySigmaOfAlpha` over `interpSuccFeasible`. -/
def IsInterpSuccOpt (f : E → ℝ) (p : ℕ) (x s : E) (σ β αStar : ℝ) : Prop :=
  interpSuccFeasible f p x s σ β αStar ∧
    ∀ α : ℝ, interpSuccFeasible f p x s σ β α →
      raySigmaOfAlpha (rayTaylorPoly f p x s) p α ≤
        raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar

/-- Optimality predicate for `αStar` minimizing `raySigmaOfAlpha` over `interpUnsuccFeasible`. -/
def IsInterpUnsuccOpt (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ αStar : ℝ) : Prop :=
  interpUnsuccFeasible f p x s σ η₁ αStar ∧
    ∀ α : ℝ, interpUnsuccFeasible f p x s σ η₁ α →
      raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar ≤
        raySigmaOfAlpha (rayTaylorPoly f p x s) p α

/-- Optimal `(α*, σ*)` for the extremely successful subproblem, if one exists. -/
noncomputable def interpOptSucc? (f : E → ℝ) (p : ℕ) (x s : E) (σ β : ℝ) :
    Option (ℝ × ℝ) := by
  classical
  exact if h : ∃ αStar : ℝ, IsInterpSuccOpt f p x s σ β αStar then
    let αStar := Classical.choose h
    some (αStar, raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar)
  else none

/-- Optimal `(α*, σ*)` for the extremely unsuccessful subproblem, if one exists. -/
noncomputable def interpOptUnsucc? (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ : ℝ) :
    Option (ℝ × ℝ) := by
  classical
  exact if h : ∃ αStar : ℝ, IsInterpUnsuccOpt f p x s σ η₁ αStar then
    let αStar := Classical.choose h
    some (αStar, raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar)
  else none

private noncomputable def interpExtrSuccSigmaWith (prm : InterpUpdateParams) (f : E → ℝ)
    (p : ℕ) (x : E) (σ : ℝ) (s : E) (optSucc? : Option (ℝ × ℝ)) : ℝ := by
  classical
  let χ := arpModel f p x σ s - max (f (x + s)) (taylorExpansion f p x s)
  exact if prm.χMin ≤ χ then
      optSucc?.elim (max (prm.γMin * σ) prm.σMin) fun pStar ↦
        if pStar.1 ≤ prm.αMax * ‖s‖ then max pStar.2 prm.σMin else max (prm.γMin * σ) prm.σMin
    else max (prm.γ₁ * σ) prm.σMin

private noncomputable def interpExtrUnsuccSigmaWith (prm : InterpUpdateParams) (σ : ℝ)
    (optUnsucc? : Option (ℝ × ℝ)) : ℝ :=
  optUnsucc?.elim (prm.γ₂ * σ) fun pStar ↦ min (max pStar.2 (prm.γ₂ * σ)) (prm.γMax * σ)

private lemma interpExtrSuccSigmaWith_ge_min (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (x : E) (σ : ℝ) (s : E) (optSucc? : Option (ℝ × ℝ)) :
    prm.σMin ≤ interpExtrSuccSigmaWith prm f p x σ s optSucc? := by
  classical
  rw [interpExtrSuccSigmaWith]
  split_ifs
  · cases optSucc? with
    | none => exact le_max_right _ _
    | some pStar => simp only [Option.elim_some]; split_ifs <;> exact le_max_right _ _
  · exact le_max_right _ _

private lemma interpExtrUnsuccSigmaWith_bounds (prm : InterpUpdateParams) {σ : ℝ} (hσ : 0 < σ)
    (optUnsucc? : Option (ℝ × ℝ)) :
    prm.γ₂ * σ ≤ interpExtrUnsuccSigmaWith prm σ optUnsucc? ∧
      interpExtrUnsuccSigmaWith prm σ optUnsucc? ≤ prm.γMax * σ := by
  rw [interpExtrUnsuccSigmaWith]
  have hband : prm.γ₂ * σ ≤ prm.γMax * σ := by nlinarith [prm.hγ₂Max]
  cases optUnsucc? with
  | none => exact ⟨le_rfl, hband⟩
  | some pStar =>
    simp only [Option.elim_some]
    exact ⟨le_min (le_max_right _ _) hband, min_le_right _ _⟩

private noncomputable def interpUpdateStepWith (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) (σSucc σUnsucc : ℝ) : SimpleUpdateState E :=
  let ρ := interpDecreaseRatio f p st.x st.σ s
  by
    classical
    exact if 1 ≤ ρ then ⟨st.x + s, σSucc⟩
      else if prm.η₂ ≤ ρ then ⟨st.x + s, max (prm.γ₁ * st.σ) prm.σMin⟩
      else if prm.η₁ ≤ ρ then ⟨st.x + s, st.σ⟩
      else if 0 ≤ ρ then ⟨st.x, prm.γ₂ * st.σ⟩
      else ⟨st.x, σUnsucc⟩

private lemma interpUpdateStepWith_sigma_ge_min (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) {σSucc σUnsucc : ℝ} (hσ : prm.σMin ≤ st.σ)
    (hSucc : prm.σMin ≤ σSucc) (hUnsucc : prm.γ₂ * st.σ ≤ σUnsucc) :
    prm.σMin ≤ (interpUpdateStepWith prm f p st s σSucc σUnsucc).σ := by
  classical
  rw [interpUpdateStepWith]
  have hγ₂σ : prm.σMin ≤ prm.γ₂ * st.σ := by nlinarith [prm.hγ₂, prm.hσMin]
  split_ifs
  exacts [hSucc, le_max_right _ _, hσ, hγ₂σ, le_trans hγ₂σ hUnsucc]

private lemma interpUpdateStepWith_extremely_unsuccessful_bounds (prm : InterpUpdateParams)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E) {σSucc σUnsucc : ℝ}
    (hρ : interpDecreaseRatio f p st.x st.σ s < 0)
    (hUnsucc : prm.γ₂ * st.σ ≤ σUnsucc ∧ σUnsucc ≤ prm.γMax * st.σ) :
    prm.γ₂ * st.σ ≤ (interpUpdateStepWith prm f p st s σSucc σUnsucc).σ ∧
      (interpUpdateStepWith prm f p st s σSucc σUnsucc).σ ≤ prm.γMax * st.σ := by
  classical
  rw [interpUpdateStepWith]
  split_ifs
  · exfalso; linarith
  · exfalso; linarith [prm.hη₁, prm.hη₁₂]
  · exfalso; linarith [prm.hη₁]
  · exfalso; linarith
  · exact hUnsucc

private lemma interpUpdateStepWith_x_eq_add_iff (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) {s : E} (hs : s ≠ 0) (σSucc σUnsucc : ℝ) :
    (interpUpdateStepWith prm f p st s σSucc σUnsucc).x = st.x + s ↔
      prm.η₁ ≤ interpDecreaseRatio f p st.x st.σ s := by
  classical
  rw [interpUpdateStepWith]
  have hη₁₁ : prm.η₁ < 1 := lt_of_le_of_lt prm.hη₁₂ prm.hη₂
  split_ifs with h1 h2 h3
  · exact ⟨fun _ ↦ le_trans hη₁₁.le h1, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ le_trans prm.hη₁₂ h2, fun _ ↦ rfl⟩
  · exact ⟨fun _ ↦ h3, fun _ ↦ rfl⟩
  · exact ⟨fun hx ↦ absurd (by simpa using hx.symm) hs, fun hle ↦ absurd hle h3⟩
  · exact ⟨fun hx ↦ absurd (by simpa using hx.symm) hs, fun hle ↦ absurd hle h3⟩

/-- Regularization parameter selected on the extremely successful branch (`ρ_k ≥ 1`). -/
noncomputable def interpExtrSuccSigma (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (x : E) (σ : ℝ) (s : E) : ℝ :=
  interpExtrSuccSigmaWith prm f p x σ s (interpOptSucc? f p x s σ prm.β)

/-- Regularization parameter selected on the extremely unsuccessful branch (`ρ_k < 0`). -/
noncomputable def interpExtrUnsuccSigma (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (x : E) (σ : ℝ) (s : E) : ℝ :=
  interpExtrUnsuccSigmaWith prm σ (interpOptUnsucc? f p x s σ prm.η₁)

/-- One step of the full safeguarded interpolation update (Procedure 3.2). -/
noncomputable def interpUpdateStep (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) : SimpleUpdateState E :=
  interpUpdateStepWith prm f p st s (interpExtrSuccSigma prm f p st.x st.σ s)
    (interpExtrUnsuccSigma prm f p st.x st.σ s)

lemma interpUpdateStep_def (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) :
    interpUpdateStep prm f p st s =
      let ρ := interpDecreaseRatio f p st.x st.σ s
      by
        classical
        exact if 1 ≤ ρ then ⟨st.x + s, interpExtrSuccSigma prm f p st.x st.σ s⟩
          else if prm.η₂ ≤ ρ then ⟨st.x + s, max (prm.γ₁ * st.σ) prm.σMin⟩
          else if prm.η₁ ≤ ρ then ⟨st.x + s, st.σ⟩
          else if 0 ≤ ρ then ⟨st.x, prm.γ₂ * st.σ⟩
          else ⟨st.x, interpExtrUnsuccSigma prm f p st.x st.σ s⟩ := by
  rw [interpUpdateStep, interpUpdateStepWith]

/-- Lower bound invariant: `σMin ≤ st.σ` is preserved across every branch of `interpUpdateStep`. -/
theorem interpUpdateStep_sigma_ge_min (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) (hσ : prm.σMin ≤ st.σ) :
    prm.σMin ≤ (interpUpdateStep prm f p st s).σ :=
  interpUpdateStepWith_sigma_ge_min prm f p st s hσ
    (interpExtrSuccSigmaWith_ge_min prm f p st.x st.σ s _)
    (interpExtrUnsuccSigmaWith_bounds prm (lt_of_lt_of_le prm.hσMin hσ) _).1

/-- On the extremely unsuccessful branch (`ρ < 0`) with `0 < st.σ`, `interpUpdateStep` satisfies
`γ₂ * σ ≤ σNext ≤ γMax * σ`. -/
theorem interpUpdateStep_extremely_unsuccessful_bounds (prm : InterpUpdateParams) (f : E → ℝ)
    (p : ℕ) (st : SimpleUpdateState E) (s : E)
    (hρ : interpDecreaseRatio f p st.x st.σ s < 0) (hσ : 0 < st.σ) :
    prm.γ₂ * st.σ ≤ (interpUpdateStep prm f p st s).σ ∧
      (interpUpdateStep prm f p st s).σ ≤ prm.γMax * st.σ :=
  interpUpdateStepWith_extremely_unsuccessful_bounds prm f p st s hρ
    (interpExtrUnsuccSigmaWith_bounds prm hσ _)

/-- For `s ≠ 0`, `interpUpdateStep` accepts `x + s` iff `η₁ ≤ interpDecreaseRatio f p x σ s`. -/
theorem interpUpdateStep_x_eq_add_iff (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) {s : E} (hs : s ≠ 0) :
    (interpUpdateStep prm f p st s).x = st.x + s ↔
      prm.η₁ ≤ interpDecreaseRatio f p st.x st.σ s :=
  interpUpdateStepWith_x_eq_add_iff prm f p st hs _ _

end InterpUpdateTheory

end InterpolationOptimization

section PreRejection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Pre-Rejection and Relaxed Persistent Conditions (Procedure 4.1) -/

/-- Relaxation parameter `ξ = max 0 (m'_{→, σ_k}(‖s‖))` (Procedure 4.1). -/
noncomputable def prerejectRelaxParam (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) : ℝ :=
  max 0 (deriv (fun α ↦ rayModel f p x s σ α) ‖s‖)

lemma prerejectRelaxParam_def (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    prerejectRelaxParam f p x σ s = max 0 (deriv (fun α ↦ rayModel f p x s σ α) ‖s‖) := by
  rw [prerejectRelaxParam]

/-- `0 ≤ prerejectRelaxParam f p x σ s`. -/
theorem prerejectRelaxParam_nonneg (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    0 ≤ prerejectRelaxParam f p x σ s := by
  rw [prerejectRelaxParam_def]
  exact le_max_left _ _

/-- The relaxed stationarity condition `m'_{→, σ_k}(‖s‖) ≤ ξ` holds at `α = ‖s‖`. -/
theorem deriv_rayModel_le_prerejectRelaxParam (f : E → ℝ) (p : ℕ) (x : E) (σ : ℝ) (s : E) :
    deriv (fun α ↦ rayModel f p x s σ α) ‖s‖ ≤ prerejectRelaxParam f p x σ s := by
  rw [prerejectRelaxParam_def]
  exact le_max_right _ _

/-- For `s ≠ 0`, `1 ≤ p`, and `ContDiffAt ℝ p f x`, `m'_{→, σ}(‖s‖) = ⟪∇ m_k(s), s / ‖s‖⟫`. -/
theorem deriv_rayModel_eq_inner_gradient [CompleteSpace E] (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    {x : E} (hf : ContDiffAt ℝ p f x) (σ : ℝ) {s : E} (hs : s ≠ 0) :
    deriv (fun α ↦ rayModel f p x s σ α) ‖s‖ = ⟪∇ (arpModel f p x σ) s, ‖s‖⁻¹ • s⟫ := by
  have hrm : (fun α ↦ rayModel f p x s σ α) = polyRegModel (rayTaylorPoly f p x s) p σ :=
    funext (rayModel_eq_regModel f p x s σ)
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hsn_ne : ‖s‖ ≠ 0 := hsn.ne'
  rw [hrm, deriv_polyRegModel _ p σ hsn]
  have hpoly_deriv : (rayTaylorPoly f p x s).derivative.eval ‖s‖ =
      ∑ k ∈ Finset.range p, (1 / (k.factorial : ℝ)) *
        Optimization.iteratedDirectionalDeriv f (k + 1) x s * ‖s‖⁻¹ := by
    rw [rayTaylorPoly_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
      Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Polynomial.derivative_C, Polynomial.eval_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel,
      Optimization.iteratedDirectionalDeriv_smul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, inv_pow, pow_succ]
    field_simp [hsn_ne, hk1]
  have hfd : fderiv ℝ (taylorExpansion f p x) s s =
      ∑ k ∈ Finset.range p, (1 / (k.factorial : ℝ)) *
        Optimization.iteratedDirectionalDeriv f (k + 1) x s := by
    rw [(hasFDerivAt_taylorExpansion hf s).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, Function.update_eq_self,
      Optimization.iteratedDirectionalDeriv_def]
  have hdiff_t : DifferentiableAt ℝ (taylorExpansion f p x) s :=
    (hasFDerivAt_taylorExpansion hf s).differentiableAt
  have ht_inner : (rayTaylorPoly f p x s).derivative.eval ‖s‖ =
      ⟪∇ (taylorExpansion f p x) s, ‖s‖⁻¹ • s⟫ := by
    rw [hpoly_deriv, ← Finset.sum_mul, ← hfd, mul_comm, ← smul_eq_mul, ← map_smul]
    exact (inner_gradient_left (f := taylorExpansion f p x) (x := s) (y := ‖s‖⁻¹ • s)).symm
  have hgrad_m : ∇ (arpModel f p x σ) s =
      ∇ (taylorExpansion f p x) s + (σ * ‖s‖ ^ (p - 1)) • s := by
    rw [show arpModel f p x σ = regModel (taylorExpansion f p x) p σ from
      funext (arpModel_def f p x σ)]
    exact gradient_regModel hp σ hdiff_t
  rw [hgrad_m, inner_add_left, ← ht_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hpow : ‖s‖ ^ (p - 1) * (‖s‖⁻¹ * ‖s‖ ^ 2) = ‖s‖ ^ p := by
    calc
      ‖s‖ ^ (p - 1) * (‖s‖⁻¹ * ‖s‖ ^ 2) = ‖s‖ ^ (p - 1) * (‖s‖⁻¹ * ‖s‖ * ‖s‖) := by ring
      _ = ‖s‖ ^ (p - 1) * ‖s‖ := by rw [inv_mul_cancel₀ hsn_ne, one_mul]
      _ = ‖s‖ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [mul_assoc σ, hpow]

private lemma hasDerivAt_abs_pow_succ_zero {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (fun α : ℝ ↦ |α| ^ (p + 1)) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [abs_zero, zero_pow (Nat.succ_ne_zero p), sub_zero, smul_zero, zero_add]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min one_pos hc)] with α hα
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hα
  have hlt1 : |α| ≤ 1 := (lt_of_lt_of_le hα (min_le_left _ _)).le
  have hltc : |α| ≤ c := (lt_of_lt_of_le hα (min_le_right _ _)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg α) _), Real.norm_eq_abs, pow_succ']
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg α) hlt1 hp)
    (abs_nonneg α)).trans (by rw [pow_one]; nlinarith [abs_nonneg α])

/-- Bound `ξ ≤ ‖∇ m_k(s)‖` via Cauchy–Schwarz (Procedure 4.1). -/
theorem prerejectRelaxParam_le_norm_grad [CompleteSpace E] (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    {x : E} (hf : ContDiffAt ℝ p f x) (σ : ℝ) (s : E) :
    prerejectRelaxParam f p x σ s ≤ ‖∇ (arpModel f p x σ) s‖ := by
  rw [prerejectRelaxParam_def]
  refine max_le (norm_nonneg _) ?_
  by_cases hs : s = 0
  · subst hs
    have h2 := (hasDerivAt_abs_pow_succ_zero hp).const_mul (σ / (p + 1 : ℝ))
    have hpoly := (rayTaylorPoly f p x 0).hasDerivAt 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
      rayTaylorPoly_coeff_of_le f hp x 0] at hpoly
    simp only [norm_zero, inv_zero, zero_smul,
      Optimization.iteratedDirectionalDeriv_zero_right f one_ne_zero x, mul_zero] at hpoly
    have hrm : HasDerivAt (fun α ↦ rayModel f p x 0 σ α) 0 0 := by
      simpa [rayModel_def, mul_zero] using hpoly.fun_add h2
    rw [norm_zero, hrm.deriv]; exact norm_nonneg _
  · rw [deriv_rayModel_eq_inner_gradient f hp hf σ hs]
    have hunit : ‖‖s‖⁻¹ • s‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
    simpa [hunit] using real_inner_le_norm (∇ (arpModel f p x σ) s) (‖s‖⁻¹ • s)

/-- Relaxed regularization upper curve `α ↦ (ξ - t'(α)) / α^p` (Eq. (26)). -/
noncomputable def rayRelaxedSigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) (ξ α : ℝ) : ℝ :=
  (ξ - t.derivative.eval α) / α ^ p

lemma rayRelaxedSigmaOfAlpha_def (t : Polynomial ℝ) (p : ℕ) (ξ α : ℝ) :
    rayRelaxedSigmaOfAlpha t p ξ α = (ξ - t.derivative.eval α) / α ^ p := by
  rw [rayRelaxedSigmaOfAlpha]

/-- `rayRelaxedSigmaOfAlpha t p ξ` coincides with `raySigmaOfAlpha (t - C ξ * X) p`. -/
theorem rayRelaxedSigmaOfAlpha_eq_raySigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) (ξ α : ℝ) :
    rayRelaxedSigmaOfAlpha t p ξ α =
      raySigmaOfAlpha (t - Polynomial.C ξ * Polynomial.X) p α := by
  rw [rayRelaxedSigmaOfAlpha_def, raySigmaOfAlpha_apply]
  simp [Polynomial.derivative_sub]

/-- Relaxed first-order inequality `m'_{→, σ}(α) ≤ ξ` (`α > 0`) iff `σ ≤ (ξ - t'(α)) / α^p`
(Eq. (26)). -/
theorem deriv_polyRegModel_le_iff (t : Polynomial ℝ) (p : ℕ) (σ ξ : ℝ) {α : ℝ}
    (hα : 0 < α) :
    deriv (polyRegModel t p σ) α ≤ ξ ↔ σ ≤ rayRelaxedSigmaOfAlpha t p ξ α := by
  rw [deriv_polyRegModel t p σ hα, rayRelaxedSigmaOfAlpha_def, le_div_iff₀ (pow_pos hα p)]
  constructor <;> intro h <;> linarith

/-- Under `0 ≤ σ` and `α > 0`, `m'_{→, σ}(α) ≤ ξ` implies `σ ≤ (ξ - t'(α)) / α^p` and
`0 ≤ ξ - t'(α)` (Eq. (27)). -/
theorem relaxed_stationary_nonneg_of_le (t : Polynomial ℝ) (p : ℕ) {σ ξ α : ℝ}
    (hα : 0 < α) (hσ : 0 ≤ σ) (hle : deriv (polyRegModel t p σ) α ≤ ξ) :
    σ ≤ rayRelaxedSigmaOfAlpha t p ξ α ∧ 0 ≤ ξ - t.derivative.eval α := by
  have h1 := (deriv_polyRegModel_le_iff t p σ ξ hα).mp hle
  have h2 : 0 ≤ rayRelaxedSigmaOfAlpha t p ξ α := le_trans hσ h1
  rw [rayRelaxedSigmaOfAlpha_def, le_div_iff₀ (pow_pos hα p), zero_mul] at h2
  exact ⟨h1, h2⟩

/-- Second-order condition `m''_{→, σ}(α) ≥ 0` at `σ = (ξ - t'(α)) / α^p` (`1 ≤ p`, `α > 0`) iff
`t''(α) * α + p * (ξ - t'(α)) ≥ 0` (Eq. (27)). -/
theorem iteratedDeriv_two_polyRegModel_rayRelaxedSigmaOfAlpha_nonneg_iff (t : Polynomial ℝ)
    {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) {α : ℝ} (hα : 0 < α) :
    0 ≤ iteratedDeriv 2 (polyRegModel t p (rayRelaxedSigmaOfAlpha t p ξ α)) α ↔
      0 ≤ t.derivative.derivative.eval α * α + (p : ℝ) * (ξ - t.derivative.eval α) := by
  rw [iteratedDeriv_two_polyRegModel t p _ hα, rayRelaxedSigmaOfAlpha_def]
  have hpow : α ^ p = α ^ (p - 1) * α := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hid : t.derivative.derivative.eval α +
      (p : ℝ) * ((ξ - t.derivative.eval α) / α ^ p) * α ^ (p - 1) =
      (t.derivative.derivative.eval α * α + (p : ℝ) * (ξ - t.derivative.eval α)) / α := by
    rw [hpow]; field_simp [hα.ne', pow_ne_zero (p - 1) hα.ne']
  rw [hid]
  exact div_nonneg_iff.trans ⟨fun h ↦ h.elim And.left fun ⟨_, hn⟩ ↦ absurd hα hn.not_gt,
    fun h ↦ Or.inl ⟨h, hα.le⟩⟩

/-- Derivative of `α ↦ (ξ - t'(α)) / α^p` for `α ≠ 0`. -/
theorem hasDerivAt_rayRelaxedSigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) (ξ : ℝ) {α : ℝ}
    (hne : α ≠ 0) :
    HasDerivAt (rayRelaxedSigmaOfAlpha t p ξ)
      ((-t.derivative.derivative.eval α * α - (p : ℝ) * (ξ - t.derivative.eval α)) /
        α ^ (p + 1)) α := by
  rw [show rayRelaxedSigmaOfAlpha t p ξ = raySigmaOfAlpha (t - Polynomial.C ξ * Polynomial.X) p
    from funext (rayRelaxedSigmaOfAlpha_eq_raySigmaOfAlpha t p ξ)]
  convert hasDerivAt_raySigmaOfAlpha (t - Polynomial.C ξ * Polynomial.X) p hne using 1
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_sub, Polynomial.eval_C]
  ring

/-- Monotonicity of `α ↦ (ξ - t'(α)) / α^p` on any `OrdConnected` subset `I ⊆ (0, ∞)` where
`t''(α) * α + p * (ξ - t'(α)) ≥ 0`. -/
theorem antitoneOn_rayRelaxedSigmaOfAlpha (t : Polynomial ℝ) (p : ℕ) (ξ : ℝ) {I : Set ℝ}
    (hIsub : I ⊆ Set.Ioi 0) (hIord : I.OrdConnected)
    (hcond : ∀ α ∈ I,
      0 ≤ t.derivative.derivative.eval α * α + (p : ℝ) * (ξ - t.derivative.eval α)) :
    AntitoneOn (rayRelaxedSigmaOfAlpha t p ξ) I := by
  rw [show rayRelaxedSigmaOfAlpha t p ξ = raySigmaOfAlpha (t - Polynomial.C ξ * Polynomial.X) p
    from funext (rayRelaxedSigmaOfAlpha_eq_raySigmaOfAlpha t p ξ)]
  refine antitoneOn_raySigmaOfAlpha (t - Polynomial.C ξ * Polynomial.X) p hIsub hIord fun α hα ↦ ?_
  have h := hcond α hα
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_C,
    sub_zero, Polynomial.eval_sub, Polynomial.eval_C]
  linarith

/-- Positive root set `R` for the relaxed persistent-minimizer test (Procedure 4.1). -/
def prerejectRootSet (t : Polynomial ℝ) (p : ℕ) (ξ : ℝ) : Set ℝ :=
  {α : ℝ | 0 < α ∧
    (ξ - t.derivative.eval α = 0 ∨
      t.derivative.derivative.eval α * α + (p : ℝ) * (ξ - t.derivative.eval α) = 0)}

/-- Smallest positive root `αBar ∈ WithTop ℝ` of `prerejectRootSet t p ξ`, or `⊤` if empty
(Procedure 4.1). -/
noncomputable def prerejectAlphaBar (t : Polynomial ℝ) (p : ℕ) (ξ : ℝ) : WithTop ℝ := by
  classical
  exact if (prerejectRootSet t p ξ).Nonempty then
    ((sInf (prerejectRootSet t p ξ) : ℝ) : WithTop ℝ)
  else ⊤

lemma prerejectAlphaBar_def (t : Polynomial ℝ) (p : ℕ) (ξ : ℝ) :
    prerejectAlphaBar t p ξ =
      by
        classical
        exact if (prerejectRootSet t p ξ).Nonempty then
          ((sInf (prerejectRootSet t p ξ) : ℝ) : WithTop ℝ)
        else ⊤ := by
  rw [prerejectAlphaBar]

/-- `(α : WithTop ℝ) ≤ prerejectAlphaBar t p ξ` iff `α` lies below every positive root in `R`. -/
theorem le_prerejectAlphaBar_iff (t : Polynomial ℝ) (p : ℕ) (ξ α : ℝ) :
    (α : WithTop ℝ) ≤ prerejectAlphaBar t p ξ ↔
      ∀ r ∈ prerejectRootSet t p ξ, α ≤ r := by
  classical
  rw [prerejectAlphaBar_def]
  split_ifs with hne
  · exact WithTop.coe_le_coe.trans (le_csInf_iff ⟨0, fun _ hr ↦ hr.1.le⟩ hne)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- When `1 ≤ p` and `t'(0) < ξ`, the root set `prerejectRootSet t p ξ` is finite. -/
theorem prerejectRootSet_finite (t : Polynomial ℝ) {p : ℕ} (hp : 1 ≤ p) {ξ : ℝ}
    (h0 : t.derivative.eval 0 < ξ) :
    (prerejectRootSet t p ξ).Finite := by
  let P₁ : Polynomial ℝ := Polynomial.C ξ - t.derivative
  let P₂ : Polynomial ℝ := t.derivative.derivative * Polynomial.X + Polynomial.C (p : ℝ) * P₁
  have hP₁ : P₁ ≠ 0 := fun h ↦ by
    have he := congrArg (fun Q : Polynomial ℝ ↦ Q.eval 0) h
    simp only [P₁, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at he
    linarith
  have hP₂ : P₂ ≠ 0 := fun h ↦ by
    have he := congrArg (fun Q : Polynomial ℝ ↦ Q.eval 0) h
    simp only [P₂, P₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
      zero_add, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_zero] at he
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    nlinarith
  refine ((P₁.roots.toFinset ∪ P₂.roots.toFinset).finite_toSet).subset fun α hα ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP₁,
    Polynomial.mem_roots hP₂, Polynomial.IsRoot.def]
  rcases hα.2 with h | h
  · left; simpa [P₁] using h
  · right; simpa [P₂, P₁] using h

/-- One step of the transient-minimizer pre-rejection procedure (Procedure 4.1). -/
noncomputable def prerejectStep [CompleteSpace E] (γ₂ : ℝ)
    (update : SimpleUpdateState E → E → SimpleUpdateState E)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E) : SimpleUpdateState E :=
  let t := rayTaylorPoly f p st.x s
  let ξ := prerejectRelaxParam f p st.x st.σ s
  by
    classical
    exact if 0 ≤ ⟪∇ f st.x, s⟫ then ⟨st.x, γ₂ * st.σ⟩
      else if (‖s‖ : WithTop ℝ) ≤ prerejectAlphaBar t p ξ then update st s
      else ⟨st.x, γ₂ * st.σ⟩

lemma prerejectStep_def [CompleteSpace E] (γ₂ : ℝ)
    (update : SimpleUpdateState E → E → SimpleUpdateState E)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E) :
    prerejectStep γ₂ update f p st s =
      let t := rayTaylorPoly f p st.x s
      let ξ := prerejectRelaxParam f p st.x st.σ s
      by
        classical
        exact if 0 ≤ ⟪∇ f st.x, s⟫ then ⟨st.x, γ₂ * st.σ⟩
          else if (‖s‖ : WithTop ℝ) ≤ prerejectAlphaBar t p ξ then update st s
          else ⟨st.x, γ₂ * st.σ⟩ := by
  rw [prerejectStep]

/-- Any non-descent step (`⟪∇ f x, s⟫ ≥ 0`) is pre-rejected without calling `update`. -/
theorem prerejectStep_nondescent [CompleteSpace E] (γ₂ : ℝ)
    (update : SimpleUpdateState E → E → SimpleUpdateState E)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E) (h : 0 ≤ ⟪∇ f st.x, s⟫) :
    prerejectStep γ₂ update f p st s = ⟨st.x, γ₂ * st.σ⟩ := by
  classical rw [prerejectStep_def]; dsimp only; split_ifs; rfl

/-- A directionally persistent descent step delegates to `update st s`. -/
theorem prerejectStep_persistent [CompleteSpace E] (γ₂ : ℝ)
    (update : SimpleUpdateState E → E → SimpleUpdateState E)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E)
    (hdesc : ⟪∇ f st.x, s⟫ < 0)
    (hpers : (‖s‖ : WithTop ℝ) ≤
      prerejectAlphaBar (rayTaylorPoly f p st.x s) p (prerejectRelaxParam f p st.x st.σ s)) :
    prerejectStep γ₂ update f p st s = update st s := by
  classical rw [prerejectStep_def]; dsimp only
  split_ifs with h0 <;> [exact absurd h0 (not_le.mpr hdesc); rfl]

/-- `prerejectStep` preserves `σMin ≤ st.σ` whenever `1 ≤ γ₂` and `update` preserves it. -/
theorem prerejectStep_sigma_ge_min [CompleteSpace E] {γ₂ σMin : ℝ} (hγ₂ : 1 ≤ γ₂)
    (hσMin : 0 < σMin) (update : SimpleUpdateState E → E → SimpleUpdateState E)
    (hup : ∀ st s, σMin ≤ st.σ → σMin ≤ (update st s).σ)
    (f : E → ℝ) (p : ℕ) (st : SimpleUpdateState E) (s : E) (hσ : σMin ≤ st.σ) :
    σMin ≤ (prerejectStep γ₂ update f p st s).σ := by
  classical rw [prerejectStep_def]; dsimp only
  split_ifs <;> first | nlinarith | exact hup st s hσ

/-- Whenever `s ≠ 0` is a descent step passing the relaxed pre-rejection test (`‖s‖ ≤ αBar`),
both relaxed optimality inequalities hold on `(0, ‖s‖]` and `rayRelaxedSigmaOfAlpha` is
antitone on `(0, ‖s‖]`. -/
theorem prereject_antitoneOn_rayRelaxedSigmaOfAlpha [CompleteSpace E]
    (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (st : SimpleUpdateState E) {s : E} (hs : s ≠ 0)
    (hdesc : ⟪∇ f st.x, s⟫ < 0)
    (hpers : (‖s‖ : WithTop ℝ) ≤
      prerejectAlphaBar (rayTaylorPoly f p st.x s) p (prerejectRelaxParam f p st.x st.σ s)) :
    let t := rayTaylorPoly f p st.x s
    let ξ := prerejectRelaxParam f p st.x st.σ s
    (∀ α ∈ Set.Ioc 0 ‖s‖, 0 ≤ ξ - t.derivative.eval α ∧
      0 ≤ t.derivative.derivative.eval α * α + (p : ℝ) * (ξ - t.derivative.eval α)) ∧
      AntitoneOn (rayRelaxedSigmaOfAlpha t p ξ) (Set.Ioc 0 ‖s‖) := by
  intro t ξ
  have hle_roots := (le_prerejectAlphaBar_iff t p ξ ‖s‖).mp hpers
  let g₁ : ℝ → ℝ := fun α ↦ ξ - t.derivative.eval α
  let g₂ : ℝ → ℝ := fun α ↦ t.derivative.derivative.eval α * α + (p : ℝ) * g₁ α
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have ht0 : t.derivative.eval 0 < 0 := by
    have hcoeff : t.derivative.eval 0 =
        Optimization.iteratedDirectionalDeriv f 1 st.x (‖s‖⁻¹ • s) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, zero_add,
        rayTaylorPoly_coeff_of_le f hp st.x s]; simp
    rw [hcoeff, Optimization.iteratedDirectionalDeriv_one, ← inner_gradient_left, inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hsn) hdesc
  have hg₁_0 : 0 < g₁ 0 := by
    have hξ : 0 ≤ ξ := prerejectRelaxParam_nonneg f p st.x st.σ s
    change 0 < ξ - t.derivative.eval 0; linarith
  have hg₂_0 : 0 < g₂ 0 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    simp only [g₂, mul_zero, zero_add]; exact mul_pos hp_pos hg₁_0
  have hg₁_cont : Continuous g₁ := continuous_const.sub t.derivative.differentiable.continuous
  have hg₂_cont : Continuous g₂ :=
    (t.derivative.derivative.differentiable.continuous.mul continuous_id).add
      (continuous_const.mul hg₁_cont)
  have hnonneg_of : ∀ (g : ℝ → ℝ), Continuous g → 0 < g 0 →
      (∀ r > 0, g r = 0 → r ∈ prerejectRootSet t p ξ) →
      ∀ α ∈ Set.Ioc 0 ‖s‖, 0 ≤ g α := fun g hg_cont hg0 hmem α hα ↦ by
    have hopen : ∀ u ∈ Set.Ioo 0 ‖s‖, 0 ≤ g u := fun u hu ↦ by
      by_contra hneg; push Not at hneg
      obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' hu.1.le hg_cont.continuousOn ⟨hneg.le, hg0.le⟩
      have hr_pos : 0 < r := (eq_or_lt_of_le hr.1).elim (fun h ↦ by subst h; linarith) id
      linarith [hle_roots r (hmem r hr_pos hgr), hr.2, hu.2]
    exact (closure_Ioo hsn.ne ▸ (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr hopen)
      ⟨hα.1.le, hα.2⟩
  have hIoc : ∀ α ∈ Set.Ioc 0 ‖s‖, 0 ≤ g₁ α ∧ 0 ≤ g₂ α := fun α hα ↦
    ⟨hnonneg_of g₁ hg₁_cont hg₁_0 (fun r hr hgr ↦ ⟨hr, Or.inl hgr⟩) α hα,
      hnonneg_of g₂ hg₂_cont hg₂_0 (fun r hr hgr ↦ ⟨hr, Or.inr hgr⟩) α hα⟩
  refine ⟨hIoc, antitoneOn_rayRelaxedSigmaOfAlpha t p ξ Set.Ioc_subset_Ioi_self
    Set.ordConnected_Ioc fun α hα ↦ (hIoc α hα).2⟩

end PreRejection

section InterpPlus
/-! ### `Interp^+` Interpolation Adaptation (Remark 4.11) -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Interp^+` extremely successful feasible set with `α ≤ αBar` (Remark 4.11). -/
noncomputable def interpPlusSuccFeasible (f : E → ℝ) (p : ℕ) (x s : E) (σ β α : ℝ) : Prop :=
  interpSuccFeasible f p x s σ β α ∧
    (α : WithTop ℝ) ≤ prerejectAlphaBar (rayTaylorPoly f p x s) p (prerejectRelaxParam f p x σ s)

/-- `Interp^+` extremely unsuccessful feasible set with `α ≤ αBar` (Remark 4.11). -/
noncomputable def interpPlusUnsuccFeasible (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ α : ℝ) : Prop :=
  interpUnsuccFeasible f p x s σ η₁ α ∧
    (α : WithTop ℝ) ≤ prerejectAlphaBar (rayTaylorPoly f p x s) p (prerejectRelaxParam f p x σ s)

/-- Optimality predicate maximizing `raySigmaOfAlpha` over `interpPlusSuccFeasible`. -/
def IsInterpPlusSuccOpt (f : E → ℝ) (p : ℕ) (x s : E) (σ β αStar : ℝ) : Prop :=
  interpPlusSuccFeasible f p x s σ β αStar ∧ ∀ α : ℝ, interpPlusSuccFeasible f p x s σ β α →
    raySigmaOfAlpha (rayTaylorPoly f p x s) p α ≤ raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar

/-- Optimality predicate minimizing `raySigmaOfAlpha` over `interpPlusUnsuccFeasible`. -/
def IsInterpPlusUnsuccOpt (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ αStar : ℝ) : Prop :=
  interpPlusUnsuccFeasible f p x s σ η₁ αStar ∧ ∀ α : ℝ, interpPlusUnsuccFeasible f p x s σ η₁ α →
    raySigmaOfAlpha (rayTaylorPoly f p x s) p αStar ≤ raySigmaOfAlpha (rayTaylorPoly f p x s) p α

/-- Restricting the extremely successful search to `α ≤ αBar` cannot increase `σ*`. -/
theorem isInterpPlusSuccOpt_sigma_le {f : E → ℝ} {p : ℕ} {x s : E} {σ β αPlus αOpt : ℝ}
    (hPlus : IsInterpPlusSuccOpt f p x s σ β αPlus) (hOpt : IsInterpSuccOpt f p x s σ β αOpt) :
    raySigmaOfAlpha (rayTaylorPoly f p x s) p αPlus ≤
      raySigmaOfAlpha (rayTaylorPoly f p x s) p αOpt := hOpt.2 αPlus hPlus.1.1

/-- Restricting the extremely unsuccessful search to `α ≤ αBar` cannot decrease `σ*`. -/
theorem isInterpPlusUnsuccOpt_sigma_ge {f : E → ℝ} {p : ℕ} {x s : E} {σ η₁ αPlus αOpt : ℝ}
    (hPlus : IsInterpPlusUnsuccOpt f p x s σ η₁ αPlus)
    (hOpt : IsInterpUnsuccOpt f p x s σ η₁ αOpt) :
    raySigmaOfAlpha (rayTaylorPoly f p x s) p αOpt ≤
      raySigmaOfAlpha (rayTaylorPoly f p x s) p αPlus := hOpt.2 αPlus hPlus.1.1

/-- Optimal `(α*, σ*)` for the `Interp^+` extremely successful subproblem, if one exists. -/
noncomputable def interpPlusOptSucc? (f : E → ℝ) (p : ℕ) (x s : E) (σ β : ℝ) : Option (ℝ × ℝ) := by
  classical
  exact if h : ∃ αStar : ℝ, IsInterpPlusSuccOpt f p x s σ β αStar then
    some (Classical.choose h, raySigmaOfAlpha (rayTaylorPoly f p x s) p (Classical.choose h))
  else none

/-- Optimal `(α*, σ*)` for the `Interp^+` extremely unsuccessful subproblem, if one exists. -/
noncomputable def interpPlusOptUnsucc? (f : E → ℝ) (p : ℕ) (x s : E) (σ η₁ : ℝ) :
    Option (ℝ × ℝ) := by
  classical
  exact if h : ∃ αStar : ℝ, IsInterpPlusUnsuccOpt f p x s σ η₁ αStar then
    some (Classical.choose h, raySigmaOfAlpha (rayTaylorPoly f p x s) p (Classical.choose h))
  else none

/-- Safeguarded interpolation update using the `α ≤ αBar`-restricted `Interp^+` subproblem
(Remark 4.11, Procedure 3.2). -/
noncomputable def interpPlusUpdateStep (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) : SimpleUpdateState E :=
  interpUpdateStepWith prm f p st s
    (interpExtrSuccSigmaWith prm f p st.x st.σ s (interpPlusOptSucc? f p st.x s st.σ prm.β))
    (interpExtrUnsuccSigmaWith prm st.σ (interpPlusOptUnsucc? f p st.x s st.σ prm.η₁))

/-- `interpPlusUpdateStep` preserves `σMin ≤ st.σ`. -/
theorem interpPlusUpdateStep_sigma_ge_min (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) (hσ : prm.σMin ≤ st.σ) :
    prm.σMin ≤ (interpPlusUpdateStep prm f p st s).σ :=
  interpUpdateStepWith_sigma_ge_min prm f p st s hσ
    (interpExtrSuccSigmaWith_ge_min prm f p st.x st.σ s _)
    (interpExtrUnsuccSigmaWith_bounds prm (lt_of_lt_of_le prm.hσMin hσ) _).1

/-- On the extremely unsuccessful branch (`ρ < 0`) with `0 < st.σ`, `interpPlusUpdateStep`
satisfies `γ₂ * σ ≤ σNext ≤ γMax * σ`. -/
theorem interpPlusUpdateStep_extremely_unsuccessful_bounds (prm : InterpUpdateParams) (f : E → ℝ)
    (p : ℕ) (st : SimpleUpdateState E) (s : E)
    (hρ : interpDecreaseRatio f p st.x st.σ s < 0) (hσ : 0 < st.σ) :
    prm.γ₂ * st.σ ≤ (interpPlusUpdateStep prm f p st s).σ ∧
      (interpPlusUpdateStep prm f p st s).σ ≤ prm.γMax * st.σ :=
  interpUpdateStepWith_extremely_unsuccessful_bounds prm f p st s hρ
    (interpExtrUnsuccSigmaWith_bounds prm hσ _)

/-- For `s ≠ 0`, `interpPlusUpdateStep` accepts `x + s` iff
`η₁ ≤ interpDecreaseRatio f p x σ s`. -/
theorem interpPlusUpdateStep_x_eq_add_iff (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) {s : E} (hs : s ≠ 0) :
    (interpPlusUpdateStep prm f p st s).x = st.x + s ↔
      prm.η₁ ≤ interpDecreaseRatio f p st.x st.σ s :=
  interpUpdateStepWith_x_eq_add_iff prm f p st hs _ _

/-- One step of `ARp-Interp^+` combining pre-rejection (Procedure 4.1) with the
`α ≤ αBar`-restricted interpolation update (Remark 4.11). -/
noncomputable def interpPlusStep [CompleteSpace E] (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) : SimpleUpdateState E :=
  prerejectStep prm.γ₂ (interpPlusUpdateStep prm f p) f p st s

lemma interpPlusStep_def [CompleteSpace E] (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) :
    interpPlusStep prm f p st s = prerejectStep prm.γ₂ (interpPlusUpdateStep prm f p) f p st s := by
  rw [interpPlusStep]

/-- `interpPlusStep` preserves `σMin ≤ st.σ`. -/
theorem interpPlusStep_sigma_ge_min [CompleteSpace E] (prm : InterpUpdateParams) (f : E → ℝ)
    (p : ℕ) (st : SimpleUpdateState E) (s : E) (hσ : prm.σMin ≤ st.σ) :
    prm.σMin ≤ (interpPlusStep prm f p st s).σ :=
  prerejectStep_sigma_ge_min prm.hγ₂.le prm.hσMin (interpPlusUpdateStep prm f p)
    (interpPlusUpdateStep_sigma_ge_min prm f p) f p st s hσ

/-- `interpPlusStep` rejects non-descent (`⟪∇ f x, s⟫ ≥ 0`) and transient (`¬ ‖s‖ ≤ αBar`)
steps, and delegates persistent descent steps to `interpPlusUpdateStep`. -/
theorem interpPlusStep_cases [CompleteSpace E] (prm : InterpUpdateParams) (f : E → ℝ) (p : ℕ)
    (st : SimpleUpdateState E) (s : E) :
    (0 ≤ ⟪∇ f st.x, s⟫ → interpPlusStep prm f p st s = ⟨st.x, prm.γ₂ * st.σ⟩) ∧
      (¬ (‖s‖ : WithTop ℝ) ≤ prerejectAlphaBar (rayTaylorPoly f p st.x s) p
          (prerejectRelaxParam f p st.x st.σ s) →
        interpPlusStep prm f p st s = ⟨st.x, prm.γ₂ * st.σ⟩) ∧
      (⟪∇ f st.x, s⟫ < 0 → (‖s‖ : WithTop ℝ) ≤ prerejectAlphaBar (rayTaylorPoly f p st.x s) p
          (prerejectRelaxParam f p st.x st.σ s) →
        interpPlusStep prm f p st s = interpPlusUpdateStep prm f p st s) := by
  refine ⟨prerejectStep_nondescent prm.γ₂ _ f p st s, fun htrans ↦ ?_,
    prerejectStep_persistent prm.γ₂ _ f p st s⟩
  classical rw [interpPlusStep, prerejectStep_def]; dsimp only; split_ifs <;> rfl

/-- For `s ≠ 0`, `interpPlusStep` accepts `x + s` iff `s` is a directionally persistent descent
step with `η₁ ≤ interpDecreaseRatio f p x σ s`. -/
theorem interpPlusStep_x_eq_add_iff [CompleteSpace E] (prm : InterpUpdateParams) (f : E → ℝ)
    (p : ℕ) (st : SimpleUpdateState E) {s : E} (hs : s ≠ 0) :
    (interpPlusStep prm f p st s).x = st.x + s ↔
      ⟪∇ f st.x, s⟫ < 0 ∧
        (‖s‖ : WithTop ℝ) ≤
          prerejectAlphaBar (rayTaylorPoly f p st.x s) p (prerejectRelaxParam f p st.x st.σ s) ∧
        prm.η₁ ≤ interpDecreaseRatio f p st.x st.σ s := by
  classical rw [interpPlusStep, prerejectStep_def]; dsimp only
  split_ifs with h0 hpers
  · exact ⟨fun hx ↦ absurd (by simpa using hx.symm) hs, fun h ↦ absurd h.1 (not_lt.mpr h0)⟩
  · rw [interpPlusUpdateStep_x_eq_add_iff prm f p st hs]
    exact ⟨fun h ↦ ⟨lt_of_not_ge h0, hpers, h⟩, fun h ↦ h.2.2⟩
  · exact ⟨fun hx ↦ absurd (by simpa using hx.symm) hs, fun h ↦ absurd h.2.1 hpers⟩

end InterpPlus

end Papers.arxiv_2501_00404

end
