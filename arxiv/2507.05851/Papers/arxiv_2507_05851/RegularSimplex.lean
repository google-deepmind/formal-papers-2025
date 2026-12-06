module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gol'dshtein, Yaroslav Kopylov,
   Roman Panenko, "Some Poincaré--Sobolev inequalities for differential forms",
   arXiv:2507.05851v1, https://arxiv.org/abs/2507.05851. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_05851.HomotopyOperator
public import Papers.arxiv_2507_05851.SimplexMap

import Papers.arxiv_2507_05851.LipschitzPullback
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic

/-!
# Poincaré–Sobolev Homotopy Operator on Regular Simplices (Section 4)

This module assembles the Section 2 radial homotopy operator on the circumscribed open ball
`B(0, R)` with the Section 3 bi-Lipschitz pullback transfer and the Section 4 radial-angular
bi-Lipschitz homeomorphism `φ : Δ_R → B(0, R)` to construct the homotopy operator
`𝒮 = φ^* ∘ S ∘ (φ⁻¹)^*` on any centered open regular `n`-simplex `Δ_R ⊂ ℝ^n` (`n ≥ 2`, `R > 0`).

## Main results

* `simplexHomotopyOp`, `simplexHomotopyOpOfTwoLe`: bounded linear homotopy operator
  `𝒮 : Ω^k_p(Δ_R) → Ω^{k-1}_p(Δ_R)` for `k ≥ 2`, `1 ≤ p < ∞`, `p > (n - 1) / (k - 1)`, with the
  contravariant pullback order `φ^* ∘ S ∘ (φ⁻¹)^*`.
* `hasDistributionalExtDerivOn_simplexHomotopyOp` and `exactFormLp_eq_closedFormLp_simplex`:
  distributional right-inverse identity `d(𝒮 ω) = ω` for all closed (in particular exact) forms.
* `norm_simplexHomotopyOp_le`, `norm_simplexHomotopyOpOfTwoLe_le` (repaired Theorem 4.1,
  `GKP2025.tex:1315`): sharp and paper-style `L^p` norm estimates with the explicit circumradius
  factor `R`.
* `norm_simplexHomotopyOp_unit_le`, `norm_simplexHomotopyOpOfTwoLe_unit_le`: verbatim Theorem 4.1
  bound at unit circumradius `R = 1`.
* `simplexHomotopyOneFormOp`, `norm_simplexHomotopyOneFormOp_le`: repaired `1`-form (`k = 1`,
  `n < p < ∞`) right inverse on `Δ_R`.
* `counterexample_main_op_missing_circumradius` and `counterexample_main_op_literal_L1322`:
  compiling counterexamples showing that no `R`-independent constant (and in particular not the
  literal L1322 constant) bounds `‖𝒮 ω‖ / ‖ω‖` across all circumradii `R > 0`.
* `theorem_main_op_nonvacuous_witness`: concrete non-degenerate instantiation of Theorem 4.1 on a
  unit regular triangle with a nonzero exact smooth `2`-form.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_05851

open FormSobolev MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Circumscribed Open Ball and Simplex Homotopy Operator -/

/-- The circumscribed open ball `B(0, R)` of a centered regular `n`-simplex `S` as an `Opens`. -/
@[expose, nolint defsWithUnderscore]
def simplexCircumBall {n : ℕ} {R : ℝ} (_S : RegularSimplex n R) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

@[simp]
theorem coe_simplexCircumBall {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    (simplexCircumBall S : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 R :=
  rfl

/-- Pullback `(φ⁻¹)^* : Ω^k_p(Δ_R) →L[ℝ] Ω^k_p(B(0, R))` along `ballToSimplexMap S`. -/
@[nolint defsWithUnderscore]
def ballToSimplexPullbackLp {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (k : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    FormLp (EuclideanSpace ℝ (Fin n)) S.openSet k p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin n)) (simplexCircumBall S) k p :=
  pullbackLp (U := simplexCircumBall S) (V := S.openSet) (ballToSimplexMap S) (simplexToBallMap S)
    (mapsTo_ballToSimplexMap S) (mapsTo_simplexToBallMap S) (rightInvOn_ballToSimplexMap S)
    (leftInvOn_ballToSimplexMap S) (lipschitzOnWith_ballToSimplexMap S)
    (lipschitzOnWith_simplexToBallMap S) k p

/-- Pullback `φ^* : Ω^k_p(B(0, R)) →L[ℝ] Ω^k_p(Δ_R)` along `simplexToBallMap S`. -/
@[nolint defsWithUnderscore]
def simplexToBallPullbackLp {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (k : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    FormLp (EuclideanSpace ℝ (Fin n)) (simplexCircumBall S) k p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin n)) S.openSet k p :=
  pullbackLp (U := S.openSet) (V := simplexCircumBall S) (simplexToBallMap S) (ballToSimplexMap S)
    (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
    (rightInvOn_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S)
    (lipschitzOnWith_ballToSimplexMap S) k p

/-- **Homotopy operator `𝒮 = φ^* ∘ S ∘ (φ⁻¹)^*`** on an open regular `n`-simplex `S.openSet`
for degree `m + 1` (`1 ≤ p < ∞`, `0 < p.toReal * m - n + 1`). Note the contravariant pullback
order `φ^* ∘ S ∘ (φ⁻¹)^*` (`φ : Δ_R → B(0, R)` pulls forms back from `B(0, R)` to `Δ_R`). -/
@[expose, nolint defsWithUnderscore]
def simplexHomotopyOp {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (m : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1) :
    FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin n)) S.openSet m p :=
  (simplexToBallPullbackLp S m p).comp
    ((radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) R S.hR m p hp_top
        (by simpa [finrank_euclideanSpace_fin] using hp)).comp
      (ballToSimplexPullbackLp S (m + 1) p))

theorem simplexHomotopyOp_apply {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (m : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p) :
    simplexHomotopyOp S m p hp_top hp ω =
      simplexToBallPullbackLp S m p
        (radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) R S.hR m p hp_top
          (by simpa [finrank_euclideanSpace_fin] using hp)
          (ballToSimplexPullbackLp S (m + 1) p ω)) :=
  rfl

/-- **Distributional right-inverse property on `Δ_R`**: for every closed `(m + 1)`-form
`ω ∈ Z^{m+1}_p(Δ_R)`, `d(𝒮 ω) = ω` distributionally on `S.openSet`. -/
theorem hasDistributionalExtDerivOn_simplexHomotopyOp {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    {ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p}
    (hω : ω ∈ ClosedFormLp (EuclideanSpace ℝ (Fin n)) o S.openSet (m + 1) p) :
    HasDistributionalExtDerivOn o S.openSet (simplexHomotopyOp S m p hp_top hp ω) ω := by
  have hω_ball : ballToSimplexPullbackLp S (m + 1) p ω ∈
      ClosedFormLp (EuclideanSpace ℝ (Fin n)) o (simplexCircumBall S) (m + 1) p :=
    pullbackLp_mem_closedFormLp finrank_euclideanSpace_fin (U := simplexCircumBall S)
      (V := S.openSet) (o := o) (ballToSimplexMap S) (simplexToBallMap S)
      (mapsTo_ballToSimplexMap S) (mapsTo_simplexToBallMap S) (rightInvOn_ballToSimplexMap S)
      (leftInvOn_ballToSimplexMap S) (lipschitzOnWith_ballToSimplexMap S)
      (lipschitzOnWith_simplexToBallMap S) hω
  have hball : HasDistributionalExtDerivOn o (simplexCircumBall S)
      (radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) R S.hR m p hp_top
        (by simpa [finrank_euclideanSpace_fin] using hp) (ballToSimplexPullbackLp S (m + 1) p ω))
      (ballToSimplexPullbackLp S (m + 1) p ω) :=
    hasDistributionalExtDerivOn_radialHomotopyBallLp finrank_euclideanSpace_fin o R S.hR m p hp_top
      (by simpa [finrank_euclideanSpace_fin] using hp) hω_ball
  have hback := hasDistributionalExtDerivOn_pullbackLp finrank_euclideanSpace_fin (U := S.openSet)
    (V := simplexCircumBall S) (o := o) (simplexToBallMap S) (ballToSimplexMap S)
    (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
    (rightInvOn_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S)
    (lipschitzOnWith_ballToSimplexMap S) hball
  rwa [ballToSimplexPullbackLp,
    pullbackLp_comp_inv (U := S.openSet) (V := simplexCircumBall S) (simplexToBallMap S)
      (ballToSimplexMap S) (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S)
      (leftInvOn_ballToSimplexMap S) (rightInvOn_ballToSimplexMap S)
      (lipschitzOnWith_simplexToBallMap S) (lipschitzOnWith_ballToSimplexMap S)
      (m + 1) p ω] at hback

/-- Distributional right-inverse property restricted to exact forms `B^{m+1}_p(Δ_R)`. -/
theorem hasDistributionalExtDerivOn_simplexHomotopyOp_of_exact {n : ℕ} {R : ℝ}
    (S : RegularSimplex n R) (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (m : ℕ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (ω : ExactFormLp (EuclideanSpace ℝ (Fin n)) o S.openSet (m + 1) p) :
    HasDistributionalExtDerivOn o S.openSet (simplexHomotopyOp S m p hp_top hp ω.1) ω.1 :=
  hasDistributionalExtDerivOn_simplexHomotopyOp S o m p hp_top hp
    (exactFormLp_le_closedFormLp o S.openSet (m + 1) p ω.2)

/-- Every closed `(m + 1)`-form on an open regular `n`-simplex is exact when
`0 < p.toReal * m - n + 1` (`B^{m+1}_p(Δ_R) = Z^{m+1}_p(Δ_R)`). -/
theorem exactFormLp_eq_closedFormLp_simplex {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1) :
    ExactFormLp (EuclideanSpace ℝ (Fin n)) o S.openSet (m + 1) p =
      ClosedFormLp (EuclideanSpace ℝ (Fin n)) o S.openSet (m + 1) p := by
  refine le_antisymm (exactFormLp_le_closedFormLp o S.openSet (m + 1) p) ?_
  intro ω hω
  exact (mem_exactFormLp_succ_iff o S.openSet m p ω).mpr
    ⟨simplexHomotopyOp S m p hp_top hp ω,
      hasDistributionalExtDerivOn_simplexHomotopyOp S o m p hp_top hp hω⟩

/-! ### 2. Theorem 4.1 (`GKP2025.tex:1315`): Norm Estimates on Regular Simplices -/

/-- Exponent-combining algebraic identity for the `C = n ^ 2` bi-Lipschitz transfer factor. -/
private lemma simplex_transfer_const_eq {n m : ℕ} (hn : 2 ≤ n) (hm : m + 1 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
          ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) / ((n - m).factorial : ℝ)) *
        ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
          ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) /
          ((n - (m + 1)).factorial : ℝ)) =
      (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
        ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hsub : n - m = n - (m + 1) + 1 := by omega
  have hfac_rel : ((n - m).factorial : ℝ) =
      ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) * ((n - (m + 1)).factorial : ℝ) := by
    rw [hsub, Nat.factorial_succ]; push_cast [Nat.cast_sub hm]; ring
  have hCpow : ∀ a : ℝ, ((((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) ^ a = (n : ℝ) ^ (2 * a) := fun a ↦ by
    push_cast; rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; norm_cast
  have hpow : ((((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) *
      ((((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) ^ ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) =
      (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) := by
    rw [hCpow, hCpow, ← Real.rpow_add hn_pos]
    congr 1; push_cast; field_simp [hp_pos.ne']; ring
  have hfac1_ne : ((n - (m + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnm_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc _ = ((n.factorial : ℝ) * (n.factorial : ℝ)) /
            (((n - m).factorial : ℝ) * ((n - (m + 1)).factorial : ℝ)) *
            (((((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) ^ ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) *
              ((((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) ^
                ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal)) := by ring
    _ = _ := by rw [hpow, ← hsub]; field_simp [hnm_ne, hfac1_ne]; rw [hfac_rel]; ring

/-- **Sharp norm bound for `simplexHomotopyOp`** (without the redundant `√(n choose (m + 1))`
factor), valid on all of `Ω^{m+1}_p(Δ_R)`. -/
theorem norm_simplexHomotopyOp_le_sharp {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {m : ℕ}
    (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p) :
    ‖simplexHomotopyOp S m p hp_top hp ω‖ ≤
      R * ((n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
          (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 * ‖ω‖ := by
  let βs := simplexToBallPullbackLp S m p
  let αs := ballToSimplexPullbackLp S (m + 1) p
  let SB := radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) R S.hR m p hp_top
    (by simpa [finrank_euclideanSpace_fin] using hp)
  have hβ_le : ‖βs‖ ≤ (n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
      ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) / ((n - m).factorial : ℝ) := by
    dsimp only [βs, simplexToBallPullbackLp]
    simpa [finrank_euclideanSpace_fin] using
      opNorm_pullbackLp_biLipschitz_le (U := S.openSet) (V := simplexCircumBall S)
        (simplexToBallMap S) (ballToSimplexMap S) (mapsTo_simplexToBallMap S)
        (mapsTo_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S) (rightInvOn_ballToSimplexMap S)
        (lipschitzOnWith_simplexToBallMap S) (lipschitzOnWith_ballToSimplexMap S) m p hp_top
  have hα_le : ‖αs‖ ≤ (n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
      ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) / ((n - (m + 1)).factorial : ℝ) := by
    dsimp only [αs, ballToSimplexPullbackLp]
    simpa [finrank_euclideanSpace_fin] using
      opNorm_pullbackLp_biLipschitz_le (U := simplexCircumBall S) (V := S.openSet)
        (ballToSimplexMap S) (simplexToBallMap S) (mapsTo_ballToSimplexMap S)
        (mapsTo_simplexToBallMap S) (rightInvOn_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
        (lipschitzOnWith_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S) (m + 1) p hp_top
  have hSB_le : ‖SB (αs ω)‖ ≤
      (R / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) * ‖αs ω‖ := by
    have h := norm_radialHomotopyBallLp_le_sharp (E := EuclideanSpace ℝ (Fin n)) R S.hR m p hp_top
      (by simpa [finrank_euclideanSpace_fin] using hp) (αs ω)
    exact h.trans_eq (by rw [finrank_euclideanSpace_fin]; rfl)
  have hM_nn : 0 ≤ R / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal) :=
    div_nonneg S.hR.le (Real.rpow_nonneg hp.le _)
  calc ‖simplexHomotopyOp S m p hp_top hp ω‖
      ≤ ‖βs‖ * ‖SB (αs ω)‖ := βs.le_opNorm _
    _ ≤ ‖βs‖ * ((R / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) * (‖αs‖ * ‖ω‖)) :=
        mul_le_mul_of_nonneg_left
          (hSB_le.trans (mul_le_mul_of_nonneg_left (αs.le_opNorm ω) hM_nn)) (norm_nonneg βs)
    _ = (R / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) * (‖βs‖ * ‖αs‖) * ‖ω‖ := by ring
    _ ≤ (R / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
          (((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * (m : ℝ) + (n : ℝ)) / p.toReal) / ((n - m).factorial : ℝ)) *
            ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) /
              ((n - (m + 1)).factorial : ℝ))) * ‖ω‖ := by gcongr
    _ = _ := by rw [simplex_transfer_const_eq S.hn hm Fact.out hp_top]; ring

/-- **Repaired Theorem 4.1 (`GKP2025.tex:1315`, general circumradius `R > 0`)**:
for any open regular `n`-simplex `Δ_R` of circumradius `R > 0`, `m + 1 ≤ n`, `1 ≤ p < ∞`, and
`0 < p.toReal * m - n + 1`, the operator `𝒮 : Ω^{m+1}_p(Δ_R) →L[ℝ] Ω^m_p(Δ_R)` satisfies
`‖𝒮 ω‖ ≤ R * (n ^ ((4(p(m+1)+n)-2p)/p) * √(n choose (m+1)) * (n - (m+1) + 1) / (p m - n + 1)^(1/p))
  * (n! / (n - (m+1) + 1)!)^2 * ‖ω‖`. -/
theorem norm_simplexHomotopyOp_le {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {m : ℕ}
    (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p) :
    ‖simplexHomotopyOp S m p hp_top hp ω‖ ≤
      R * ((n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
          (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 * ‖ω‖ := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (n.choose (m + 1)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.choose_pos hm)
  have hsub_nn : (0 : ℝ) ≤ (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hpow_nn : (0 : ℝ) ≤
      (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hden_nn : (0 : ℝ) ≤ (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal) :=
    Real.rpow_nonneg hp.le _
  refine (norm_simplexHomotopyOp_le_sharp S hm hp_top hp ω).trans ?_
  have hmul : (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
        ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) ≤
      (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
        Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) := by
    nlinarith [mul_nonneg hpow_nn hsub_nn]
  have hdiv : (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
        ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) / (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal) ≤
      (n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
        Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
        (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal) :=
    div_le_div_of_nonneg_right hmul hden_nn
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv S.hR.le) (sq_nonneg _))
    (norm_nonneg ω)

/-- Operator norm version of Repaired Theorem 4.1 (`GKP2025.tex:1315`). -/
theorem opNorm_simplexHomotopyOp_le {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {m : ℕ}
    (hm : m + 1 ≤ n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1) :
    ‖simplexHomotopyOp S m p hp_top hp‖ ≤
      R * ((n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
          (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 := by
  have hsub_nn : (0 : ℝ) ≤ (n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 := by
    have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hC_nn : 0 ≤
      R * ((n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
          (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 := by
    have hR := S.hR.le
    have h1 := Real.rpow_nonneg (Nat.cast_nonneg n)
      ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal)
    have h2 := Real.rpow_nonneg hp.le (1 / p.toReal)
    positivity
  exact ContinuousLinearMap.opNorm_le_bound _ hC_nn (norm_simplexHomotopyOp_le S hm hp_top hp)

/-- **Verbatim Theorem 4.1 (`GKP2025.tex:1315`, unit circumradius `R = 1`)**: matches the
constant of `GKP2025.tex`, L1322 verbatim when `Δ` has circumradius `1`. -/
theorem norm_simplexHomotopyOp_unit_le {n : ℕ} (S : RegularSimplex n 1) {m : ℕ} (hm : m + 1 ≤ n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (m + 1) p) :
    ‖simplexHomotopyOp S m p hp_top hp ω‖ ≤
      ((n : ℝ) ^ ((4 * (p.toReal * ((m + 1 : ℕ) : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose (m + 1)) * ((n : ℝ) - ((m + 1 : ℕ) : ℝ) + 1) /
          (p.toReal * (m : ℝ) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - (m + 1) + 1).factorial : ℝ)) ^ 2 * ‖ω‖ := by
  simpa only [one_mul] using norm_simplexHomotopyOp_le S hm hp_top hp ω

/-- Degree-`k` (`k ≥ 2`) formulation of `simplexHomotopyOp` for `p > (n - 1) / (k - 1)`. -/
@[nolint defsWithUnderscore]
def simplexHomotopyOpOfTwoLe {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {k : ℕ} (hk : 2 ≤ k)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : ((n : ℝ) - 1) / ((k : ℝ) - 1) < p.toReal) :
    FormLp (EuclideanSpace ℝ (Fin n)) S.openSet k p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin n)) S.openSet (k - 1) p :=
  match k, hk, hp with
  | m + 1, _, hp => simplexHomotopyOp S m p hp_top (by
      have hm : (0 : ℝ) < (m : ℝ) := by positivity [show 1 ≤ m by omega]
      rw [show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring, div_lt_iff₀ hm] at hp
      linarith)

/-- **Repaired Theorem 4.1 (`GKP2025.tex:1315`, degree `2 ≤ k ≤ n`, general `R > 0`)**:
for every `ω ∈ B^k_p(Δ_R)` (in fact every `ω ∈ Ω^k_p(Δ_R)`), `‖𝒮 ω‖` obeys the Theorem 4.1
estimate multiplied by the circumradius `R`. -/
theorem norm_simplexHomotopyOpOfTwoLe_le {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : ((n : ℝ) - 1) / ((k : ℝ) - 1) < p.toReal)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet k p) :
    ‖simplexHomotopyOpOfTwoLe S hk p hp_top hp ω‖ ≤
      R * ((n : ℝ) ^ ((4 * (p.toReal * (k : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose k) * ((n : ℝ) - (k : ℝ) + 1) /
          (p.toReal * ((k : ℝ) - 1) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - k + 1).factorial : ℝ)) ^ 2 * ‖ω‖ := by
  match k, hk, hkn, hp, ω with
  | m + 1, _, hkn, hp, ω =>
    simpa only [simplexHomotopyOpOfTwoLe,
      show (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) by push_cast; ring] using
      norm_simplexHomotopyOp_le S hkn hp_top _ ω

/-- **Verbatim Theorem 4.1 (`GKP2025.tex:1315`, degree `2 ≤ k ≤ n`, unit circumradius `R = 1`)**. -/
theorem norm_simplexHomotopyOpOfTwoLe_unit_le {n : ℕ} (S : RegularSimplex n 1) {k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : ((n : ℝ) - 1) / ((k : ℝ) - 1) < p.toReal)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet k p) :
    ‖simplexHomotopyOpOfTwoLe S hk p hp_top hp ω‖ ≤
      ((n : ℝ) ^ ((4 * (p.toReal * (k : ℝ) + (n : ℝ)) - 2 * p.toReal) / p.toReal) *
          Real.sqrt (n.choose k) * ((n : ℝ) - (k : ℝ) + 1) /
          (p.toReal * ((k : ℝ) - 1) - (n : ℝ) + 1) ^ (1 / p.toReal)) *
        ((n.factorial : ℝ) / ((n - k + 1).factorial : ℝ)) ^ 2 * ‖ω‖ := by
  simpa only [one_mul] using norm_simplexHomotopyOpOfTwoLe_le S hk hkn p hp_top hp ω

/-! ### 3. Repaired `1`-Form Homotopy Operator on Regular Simplices (`n < p < ∞`) -/

/-- Repaired homotopy operator `𝒮 : Ω^1_p(Δ_R) →L[ℝ] Ω^0_p(Δ_R)` on a regular `n`-simplex for
`n < p < ∞`. -/
@[nolint defsWithUnderscore]
def simplexHomotopyOneFormOp {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : (n : ℝ) < p.toReal) :
    FormLp (EuclideanSpace ℝ (Fin n)) S.openSet 1 p →L[ℝ]
      FormLp (EuclideanSpace ℝ (Fin n)) S.openSet 0 p :=
  (simplexToBallPullbackLp S 0 p).comp
    ((radialHomotopyBallOneFormLp (E := EuclideanSpace ℝ (Fin n)) R S.hR p hp_top
        (by simpa [finrank_euclideanSpace_fin] using hp)).comp
      (ballToSimplexPullbackLp S 1 p))

/-- Distributional right-inverse property for `1`-forms on `Δ_R` when `n < p < ∞`. -/
theorem hasDistributionalExtDerivOn_simplexHomotopyOneFormOp {n : ℕ} {R : ℝ}
    (S : RegularSimplex n R) (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : (n : ℝ) < p.toReal)
    {ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet 1 p}
    (hω : ω ∈ ClosedFormLp (EuclideanSpace ℝ (Fin n)) o S.openSet 1 p) :
    HasDistributionalExtDerivOn o S.openSet (simplexHomotopyOneFormOp S p hp_top hp ω) ω := by
  have hω_ball : ballToSimplexPullbackLp S 1 p ω ∈
      ClosedFormLp (EuclideanSpace ℝ (Fin n)) o (simplexCircumBall S) 1 p :=
    pullbackLp_mem_closedFormLp finrank_euclideanSpace_fin (U := simplexCircumBall S)
      (V := S.openSet) (o := o) (ballToSimplexMap S) (simplexToBallMap S)
      (mapsTo_ballToSimplexMap S) (mapsTo_simplexToBallMap S) (rightInvOn_ballToSimplexMap S)
      (leftInvOn_ballToSimplexMap S) (lipschitzOnWith_ballToSimplexMap S)
      (lipschitzOnWith_simplexToBallMap S) hω
  have hball := hasDistributionalExtDerivOn_radialHomotopyBallOneFormLp finrank_euclideanSpace_fin
    o R S.hR p hp_top (by simpa [finrank_euclideanSpace_fin] using hp) hω_ball
  have hback := hasDistributionalExtDerivOn_pullbackLp finrank_euclideanSpace_fin (U := S.openSet)
    (V := simplexCircumBall S) (o := o) (simplexToBallMap S) (ballToSimplexMap S)
    (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
    (rightInvOn_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S)
    (lipschitzOnWith_ballToSimplexMap S) hball
  rwa [ballToSimplexPullbackLp,
    pullbackLp_comp_inv (U := S.openSet) (V := simplexCircumBall S) (simplexToBallMap S)
      (ballToSimplexMap S) (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S)
      (leftInvOn_ballToSimplexMap S) (rightInvOn_ballToSimplexMap S)
      (lipschitzOnWith_simplexToBallMap S) (lipschitzOnWith_ballToSimplexMap S) 1 p ω] at hback

/-- Norm estimate for `simplexHomotopyOneFormOp` on a regular `n`-simplex (`n < p < ∞`). -/
theorem norm_simplexHomotopyOneFormOp_le {n : ℕ} {R : ℝ} (S : RegularSimplex n R) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (hp : (n : ℝ) < p.toReal)
    (ω : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet 1 p) :
    ‖simplexHomotopyOneFormOp S p hp_top hp ω‖ ≤
      (p.toReal * R / (p.toReal - (n : ℝ))) *
        (n : ℝ) ^ ((4 * (p.toReal + (n : ℝ)) - 2 * p.toReal) / p.toReal) * (n : ℝ) * ‖ω‖ := by
  have hm : 0 + 1 ≤ n := by have := S.hn; omega
  let βs := simplexToBallPullbackLp S 0 p
  let αs := ballToSimplexPullbackLp S 1 p
  let SB := radialHomotopyBallOneFormLp (E := EuclideanSpace ℝ (Fin n)) R S.hR p hp_top
    (by simpa [finrank_euclideanSpace_fin] using hp)
  have hβ_le : ‖βs‖ ≤ (n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
      ((p.toReal * (0 : ℝ) + (n : ℝ)) / p.toReal) / ((n - 0).factorial : ℝ) := by
    dsimp only [βs, simplexToBallPullbackLp]
    simpa [finrank_euclideanSpace_fin] using
      opNorm_pullbackLp_biLipschitz_le (U := S.openSet) (V := simplexCircumBall S)
        (simplexToBallMap S) (ballToSimplexMap S) (mapsTo_simplexToBallMap S)
        (mapsTo_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S) (rightInvOn_ballToSimplexMap S)
        (lipschitzOnWith_simplexToBallMap S) (lipschitzOnWith_ballToSimplexMap S) 0 p hp_top
  have hα_le : ‖αs‖ ≤ (n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
      ((p.toReal * ((1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) / ((n - 1).factorial : ℝ) := by
    dsimp only [αs, ballToSimplexPullbackLp]
    simpa [finrank_euclideanSpace_fin] using
      opNorm_pullbackLp_biLipschitz_le (U := simplexCircumBall S) (V := S.openSet)
        (ballToSimplexMap S) (simplexToBallMap S) (mapsTo_ballToSimplexMap S)
        (mapsTo_simplexToBallMap S) (rightInvOn_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
        (lipschitzOnWith_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S) 1 p hp_top
  have hSB_le : ‖SB (αs ω)‖ ≤ (p.toReal * R / (p.toReal - (n : ℝ))) * ‖αs ω‖ := by
    have h := norm_radialHomotopyBallOneFormLp_le (E := EuclideanSpace ℝ (Fin n)) R S.hR p hp_top
      (by simpa [finrank_euclideanSpace_fin] using hp) (αs ω)
    exact h.trans_eq (by rw [finrank_euclideanSpace_fin]; rfl)
  have hM_nn : 0 ≤ p.toReal * R / (p.toReal - (n : ℝ)) :=
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg S.hR.le) (by linarith)
  have hcomb := simplex_transfer_const_eq (n := n) (m := 0) S.hn hm Fact.out hp_top
  have hfac1 : ((n.factorial : ℝ) / ((n - 1 + 1).factorial : ℝ)) ^ 2 = 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n),
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_pow]
  calc ‖simplexHomotopyOneFormOp S p hp_top hp ω‖
      ≤ ‖βs‖ * ‖SB (αs ω)‖ := βs.le_opNorm _
    _ ≤ ‖βs‖ * ((p.toReal * R / (p.toReal - (n : ℝ))) * (‖αs‖ * ‖ω‖)) :=
        mul_le_mul_of_nonneg_left
          (hSB_le.trans (mul_le_mul_of_nonneg_left (αs.le_opNorm ω) hM_nn)) (norm_nonneg βs)
    _ = (p.toReal * R / (p.toReal - (n : ℝ))) * (‖βs‖ * ‖αs‖) * ‖ω‖ := by ring
    _ ≤ (p.toReal * R / (p.toReal - (n : ℝ))) *
          (((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * (0 : ℝ) + (n : ℝ)) / p.toReal) / ((n - 0).factorial : ℝ)) *
            ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * ((1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) / ((n - 1).factorial : ℝ))) *
          ‖ω‖ := by gcongr
    _ = _ := by
        have hcomb' : ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * (0 : ℝ) + (n : ℝ)) / p.toReal) / ((n - 0).factorial : ℝ)) *
            ((n.factorial : ℝ) * (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) ^
              ((p.toReal * ((1 : ℕ) : ℝ) + (n : ℝ)) / p.toReal) / ((n - 1).factorial : ℝ)) =
            (n : ℝ) ^ ((4 * (p.toReal + (n : ℝ)) - 2 * p.toReal) / p.toReal) * (n : ℝ) := by
          simpa [hfac1] using hcomb
        rw [hcomb']; ring

/-! ### 4. Radial Scaling of Regular Simplices and Counterexample to `R`-Independent Theorem 4.1 -/

/-- Rescaling a unit-circumradius regular `n`-simplex `S` by `R > 0`. -/
@[nolint defsWithUnderscore]
def RegularSimplex.scale {n : ℕ} (S : RegularSimplex n 1) (R : ℝ) (hR : 0 < R) :
    RegularSimplex n R where
  v := fun i ↦ R • S.v i
  hn := S.hn
  hR := hR
  norm_vertex := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, S.norm_vertex i, mul_one]
  inner_vertex_ne := fun i j hij ↦ by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, S.inner_vertex_ne i j hij]
    ring

private lemma RegularSimplex.facetNormal_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (i : Fin (n + 1)) : (S.scale R hR).facetNormal i = S.facetNormal i := by
  simp only [RegularSimplex.facetNormal_def, RegularSimplex.scale, smul_smul,
    inv_mul_cancel₀ hR.ne', inv_one]

private lemma RegularSimplex.inradius_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R) :
    (S.scale R hR).inradius = R * S.inradius := by
  simp only [RegularSimplex.inradius_def]; ring

private lemma RegularSimplex.maxFacetDot_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    (S.scale R hR).maxFacetDot (R • x) = R * S.maxFacetDot x := by
  have heq : (S.scale R hR).maxFacetDot (R • x) = S.maxFacetDot (R • x) := by
    simp only [RegularSimplex.maxFacetDot_def, RegularSimplex.facetNormal_scale]
  rw [heq, S.maxFacetDot_smul hR.le]

private lemma RegularSimplex.angularCos_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    (S.scale R hR).angularCos (R • x) = S.angularCos x := by
  rw [RegularSimplex.angularCos_def, RegularSimplex.angularCos_def,
    RegularSimplex.maxFacetDot_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    mul_div_mul_left _ _ hR.ne']

private lemma RegularSimplex.radialSlope_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (μ : ℝ) : (S.scale R hR).radialSlope μ = R⁻¹ * S.radialSlope μ := by
  rw [RegularSimplex.radialSlope_def, RegularSimplex.radialSlope_def, RegularSimplex.inradius_scale]
  field_simp [hR.ne']

private lemma RegularSimplex.simplexLambda_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    (S.scale R hR).simplexLambda (R • x) = S.simplexLambda x := by
  rw [RegularSimplex.simplexLambda_def, RegularSimplex.simplexLambda_def,
    RegularSimplex.inradius_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hiff : R * ‖x‖ ≤ R * S.inradius / 3 ↔ ‖x‖ ≤ S.inradius / 3 := by
    rw [mul_div_assoc]; exact mul_le_mul_iff_right₀ hR
  refine if_congr hiff rfl ?_
  rw [RegularSimplex.angularCos_scale, RegularSimplex.radialSlope_scale]
  field_simp [hR.ne']

private lemma RegularSimplex.ballToSimplexFactor_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (y : EuclideanSpace ℝ (Fin n)) :
    (S.scale R hR).ballToSimplexFactor (R • y) = S.ballToSimplexFactor y := by
  rw [RegularSimplex.ballToSimplexFactor_def, RegularSimplex.ballToSimplexFactor_def,
    RegularSimplex.inradius_scale, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hiff : R * ‖y‖ ≤ R * S.inradius / 3 ↔ ‖y‖ ≤ S.inradius / 3 := by
    rw [mul_div_assoc]; exact mul_le_mul_iff_right₀ hR
  refine if_congr hiff rfl ?_
  dsimp only
  rw [RegularSimplex.angularCos_scale, RegularSimplex.radialSlope_scale]
  have hmul1 : R * S.inradius / 3 * (R⁻¹ * S.radialSlope (S.angularCos y)) =
      S.inradius / 3 * S.radialSlope (S.angularCos y) := by field_simp [hR.ne']
  have hmul2 : 4 * (R⁻¹ * S.radialSlope (S.angularCos y)) * (R * ‖y‖) =
      4 * S.radialSlope (S.angularCos y) * ‖y‖ := by field_simp [hR.ne']
  rw [hmul1, hmul2]

private lemma simplexToBallMap_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    simplexToBallMap (S.scale R hR) (R • x) = R • simplexToBallMap S x := by
  rw [simplexToBallMap_apply, simplexToBallMap_apply, RegularSimplex.simplexLambda_scale, smul_comm]

private lemma ballToSimplexMap_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R)
    (y : EuclideanSpace ℝ (Fin n)) :
    ballToSimplexMap (S.scale R hR) (R • y) = R • ballToSimplexMap S y := by
  rw [ballToSimplexMap_apply, ballToSimplexMap_apply, RegularSimplex.ballToSimplexFactor_scale,
    smul_comm]

private lemma openSet_scale_eq {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R) :
    ((S.scale R hR).openSet : Set (EuclideanSpace ℝ (Fin n))) =
      R • (S.openSet : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  constructor
  · intro hz
    refine ⟨R⁻¹ • z, ?_, smul_inv_smul₀ hR.ne' z⟩
    rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt] at hz ⊢
    have h1 := RegularSimplex.maxFacetDot_scale S hR (R⁻¹ • z)
    rw [smul_inv_smul₀ hR.ne'] at h1
    rw [h1, RegularSimplex.inradius_scale] at hz
    exact lt_of_mul_lt_mul_left hz hR.le
  · rintro ⟨x, hx, rfl⟩
    rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt] at hx ⊢
    rw [RegularSimplex.maxFacetDot_scale, RegularSimplex.inradius_scale]
    exact mul_lt_mul_of_pos_left hx hR

private lemma fderiv_comp_scale_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {R : ℝ} (hR : 0 < R) (hscale : ∀ x, f (R • x) = R • g x) (x : E) :
    fderiv ℝ f (R • x) = fderiv ℝ g x := by
  have hcomp : (fun u ↦ R⁻¹ • f (R • u)) = g := funext fun u ↦ by
    rw [hscale u, inv_smul_smul₀ hR.ne']
  by_cases hg : DifferentiableAt ℝ g x
  · have hfinv : HasFDerivAt (fun u : E ↦ R⁻¹ • u) (R⁻¹ • ContinuousLinearMap.id ℝ E) (R • x) :=
      (hasFDerivAt_id (R • x)).const_smul R⁻¹
    have hfg : f = fun y ↦ R • g (R⁻¹ • y) := funext fun y ↦ by
      rw [← hscale (R⁻¹ • y), smul_inv_smul₀ hR.ne']
    have h1 : HasFDerivAt (fun y : E ↦ g (R⁻¹ • y))
        ((fderiv ℝ g x).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) (R • x) := by
      have hgx : HasFDerivAt g (fderiv ℝ g x) (R⁻¹ • (R • x)) := by
        rw [inv_smul_smul₀ hR.ne']; exact hg.hasFDerivAt
      exact hgx.comp (R • x) hfinv
    have hf : HasFDerivAt f (R • ((fderiv ℝ g x).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)))
        (R • x) := by
      rw [hfg]; exact h1.const_smul R
    rw [hf.fderiv]
    ext v; simp [smul_smul, mul_inv_cancel₀ hR.ne']
  · have hnf : ¬ DifferentiableAt ℝ f (R • x) := fun hf ↦ hg <| by
      rw [← hcomp]
      exact (hf.comp x ((differentiableAt_id).const_smul R)).const_smul R⁻¹
    rw [fderiv_zero_of_not_differentiableAt hnf, fderiv_zero_of_not_differentiableAt hg]

/-- Constant `L^p` form on a finite-volume open set `Ω ⊂ E`. -/
@[nolint defsWithUnderscore]
def constFormLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (hΩ_vol : volume (Ω : Set E) ≠ ∞) {k : ℕ} {p : ℝ≥0∞} (v₀ : ⋀[ℝ]^k E) : FormLp E Ω k p := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simp [hΩ_vol.lt_top]⟩
  exact (memLp_const v₀).toLp (fun _ ↦ v₀)

private lemma coeFn_constFormLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}
    (hΩ_vol : volume (Ω : Set E) ≠ ∞) {k : ℕ} {p : ℝ≥0∞} (v₀ : ⋀[ℝ]^k E) :
    (constFormLp hΩ_vol (p := p) v₀ : E → ⋀[ℝ]^k E) =ᵐ[volume.restrict (Ω : Set E)]
      fun _ ↦ v₀ := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simp [hΩ_vol.lt_top]⟩
  exact (memLp_const v₀).coeFn_toLp

/-- Finite volume of the open regular simplex `S.openSet`. -/
theorem volume_openSet_ne_top {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    volume (S.openSet : Set (EuclideanSpace ℝ (Fin n))) ≠ ∞ :=
  ((measure_mono S.openSet_subset_ball_circumradius).trans_lt measure_ball_lt_top).ne

private lemma measure_map_smul_restrict {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) {R : ℝ}
    (hR : 0 < R) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) (volume.restrict s) =
      ENNReal.ofReal (R⁻¹ ^ n) • volume.restrict (R • s) := by
  have hm : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  ext t ht
  rw [Measure.map_apply hm.measurable ht, FunLike.coe_smul, Pi.smul_apply,
    Measure.restrict_apply ht, Measure.restrict_apply (hm.measurable ht),
    show (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) ⁻¹' t ∩ s = R⁻¹ • (t ∩ R • s) by
      ext x; constructor
      · rintro ⟨hxt, hxs⟩
        exact ⟨R • x, ⟨hxt, ⟨x, hxs, rfl⟩⟩, inv_smul_smul₀ hR.ne' x⟩
      · rintro ⟨y, ⟨hyt, ⟨u, hus, rfl⟩⟩, rfl⟩
        change R⁻¹ • (R • u) ∈ (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) ⁻¹' t ∩ s
        rw [inv_smul_smul₀ hR.ne']; exact ⟨hyt, hus⟩,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hR.le), finrank_euclideanSpace_fin,
    smul_eq_mul]

private lemma eLpNorm_comp_smul_set {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {s : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEStronglyMeasurable f (volume.restrict (R • s))) :
    eLpNorm f p (volume.restrict (R • s)) =
      ENNReal.ofReal (R ^ ((n : ℝ) / p.toReal)) *
        eLpNorm (fun x ↦ f (R • x)) p (volume.restrict s) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) :=
    (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding
  have hsm := measure_map_smul_restrict s hR
  have hac : Measure.map (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) (volume.restrict s) ≪
      volume.restrict (R • s) := by
    rw [hsm]; exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hcomp_m : AEStronglyMeasurable (fun x ↦ f (R • x)) (volume.restrict s) :=
    (hf.mono_ac hac).comp_measurable hm.measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcomp_m]
  have h2 : ∫⁻ x in s, ‖f (R • x)‖ₑ ^ p.toReal =
      ENNReal.ofReal (R⁻¹ ^ n) * ∫⁻ y in R • s, ‖f y‖ₑ ^ p.toReal := by
    have hmap := lintegral_map' (μ := volume.restrict s)
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖f y‖ₑ ^ p.toReal)
      (g := fun x : EuclideanSpace ℝ (Fin n) ↦ R • x)
      ((hf.mono_ac hac).eNorm.pow_const p.toReal) hm.measurable.aemeasurable
    rw [hsm, lintegral_smul_measure, smul_eq_mul] at hmap
    exact hmap.symm
  have hlint : ∫⁻ y in R • s, ‖f y‖ₑ ^ p.toReal =
      ENNReal.ofReal (R ^ n) * ∫⁻ x in s, ‖f (R • x)‖ₑ ^ p.toReal := by
    rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hR.le n), ← mul_pow,
      mul_inv_cancel₀ hR.ne', one_pow, ENNReal.ofReal_one, one_mul]
  rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (pow_pos hR n), ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le,
    mul_one_div]

private lemma ae_scale_of_ae {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R)
    {P : EuclideanSpace ℝ (Fin n) → Prop} (hP : ∀ᵐ y ∂volume.restrict (R • A), P y) :
    ∀ᵐ x ∂volume.restrict A, P (R • x) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x) :=
    (Homeomorph.smulOfNeZero R hR.ne').continuous.measurable
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ R • x)
      (volume.restrict A) (volume.restrict (R • A)) :=
    ⟨hm.aemeasurable, by
      rw [measure_map_smul_restrict A hR]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  exact hqmp.ae hP

private lemma ball_scale_eq {n : ℕ} {R : ℝ} (hR : 0 < R) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =
      R • Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext z; constructor
  · intro hz
    refine ⟨R⁻¹ • z, ?_, smul_inv_smul₀ hR.ne' z⟩
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_lt_iff₀ hR, mul_one]
    exact hz
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    nlinarith

private lemma ae_ray_of_ae_ball {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1), P y) :
    ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (t • y) := by
  set E := EuclideanSpace ℝ (Fin n)
  obtain ⟨A, hA_sub, hA_meas, hA_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hswap : ∫⁻ y in Metric.ball (0 : E) 1,
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, A.indicator (1 : E → ℝ≥0∞) (t • y) = 0 := by
    have hm_ind : Measurable fun p : E × ℝ ↦ A.indicator (1 : E → ℝ≥0∞) (p.2 • p.1) :=
      (measurable_const.indicator hA_meas).comp (continuous_snd.smul continuous_fst).measurable
    rw [lintegral_lintegral_swap hm_ind.aemeasurable]
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmt : MeasurableEmbedding (fun y : E ↦ t • y) :=
      (Homeomorph.smulOfNeZero t ht.1.ne').measurableEmbedding
    have hsub_t : (fun y : E ↦ t • y) ⁻¹' A ∩ Metric.ball (0 : E) 1 ⊆
        t⁻¹ • (A ∩ Metric.ball (0 : E) 1) := by
      intro y ⟨hyA, hyb⟩
      refine ⟨t • y, ⟨hyA, ?_⟩, inv_smul_smul₀ ht.1.ne' y⟩
      rw [Metric.mem_ball, dist_zero_right] at hyb ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [norm_nonneg y, ht.2]
    change ∫⁻ y in Metric.ball (0 : E) 1, A.indicator (1 : E → ℝ≥0∞) (t • y) = 0
    have hind : (fun y : E ↦ A.indicator (1 : E → ℝ≥0∞) (t • y)) =
        ((fun y : E ↦ t • y) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := funext fun y ↦ by
      by_cases h : t • y ∈ A <;> simp [h]
    rw [hind, lintegral_indicator (hmt.measurable hA_meas), setLIntegral_one,
      Measure.restrict_apply (hmt.measurable hA_meas)]
    refine le_antisymm ?_ bot_le
    calc volume ((fun y : E ↦ t • y) ⁻¹' A ∩ Metric.ball (0 : E) 1)
        ≤ volume (t⁻¹ • (A ∩ Metric.ball (0 : E) 1)) := measure_mono hsub_t
      _ = ENNReal.ofReal (t⁻¹ ^ n) * volume (A ∩ Metric.ball (0 : E) 1) := by
          rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht.1.le),
            finrank_euclideanSpace_fin]
      _ = 0 := by
          have hA0 : volume (A ∩ Metric.ball (0 : E) 1) = 0 := by
            rwa [Measure.restrict_apply hA_meas] at hA_null
          rw [hA0, mul_zero]
  have hzero_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) 1),
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, A.indicator (1 : E → ℝ≥0∞) (t • y) = 0 := by
    have hmeas_int : Measurable fun y : E ↦
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, A.indicator (1 : E → ℝ≥0∞) (t • y) :=
      ((measurable_const.indicator hA_meas).comp
        (continuous_snd.smul continuous_fst).measurable).lintegral_prod_right'
    exact (lintegral_eq_zero_iff hmeas_int).mp hswap
  filter_upwards [hzero_ae] with y hy
  have hmeas_y : Measurable fun t : ℝ ↦ A.indicator (1 : E → ℝ≥0∞) (t • y) :=
    (measurable_const.indicator hA_meas).comp (continuous_id.smul continuous_const).measurable
  filter_upwards [(lintegral_eq_zero_iff hmeas_y).mp hy] with t ht
  by_contra hne
  have hmem : t • y ∈ A := hA_sub hne
  simp [Set.indicator_of_mem hmem] at ht

private lemma qmp_ballToSimplexMap {n : ℕ} {r : ℝ} (T : RegularSimplex n r) :
    QuasiMeasurePreserving (ballToSimplexMap T)
      (volume.restrict (simplexCircumBall T : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (T.openSet : Set (EuclideanSpace ℝ (Fin n)))) :=
  ⟨(continuous_ballToSimplexMap T).measurable.aemeasurable,
    (Measure.absolutelyContinuous_of_le (map_restrict_le_pow_smul_of_biLipschitz
      (U := simplexCircumBall T) (V := T.openSet) (β := ballToSimplexMap T)
      (α := simplexToBallMap T) (mapsTo_ballToSimplexMap T) (mapsTo_simplexToBallMap T)
      (rightInvOn_ballToSimplexMap T) (leftInvOn_ballToSimplexMap T)
      (continuousOn_ballToSimplexMap T) (lipschitzOnWith_simplexToBallMap T))).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)⟩

private lemma qmp_simplexToBallMap {n : ℕ} {r : ℝ} (T : RegularSimplex n r) :
    QuasiMeasurePreserving (simplexToBallMap T)
      (volume.restrict (T.openSet : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (simplexCircumBall T : Set (EuclideanSpace ℝ (Fin n)))) :=
  ⟨(continuous_simplexToBallMap T).measurable.aemeasurable,
    (Measure.absolutelyContinuous_of_le (map_restrict_le_pow_smul_of_biLipschitz
      (U := T.openSet) (V := simplexCircumBall T) (β := simplexToBallMap T)
      (α := ballToSimplexMap T) (mapsTo_simplexToBallMap T) (mapsTo_ballToSimplexMap T)
      (leftInvOn_ballToSimplexMap T) (rightInvOn_ballToSimplexMap T)
      (continuousOn_simplexToBallMap T) (lipschitzOnWith_ballToSimplexMap T))).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _)⟩

private lemma interiorContract_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (u : E) (k : ℕ) (x : ⋀[ℝ]^(k + 1) E) :
    interiorContract (c • u) k x = c • interiorContract u k x := by
  apply (alternatingFormEquiv E k).injective
  ext v
  simp only [alternatingFormEquiv_interiorContract, map_smul, ContinuousAlternatingMap.smul_apply]

private lemma ae_ballToSimplexPullback_const_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ}
    (hR : 0 < R) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v₀ : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) :
    ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (ballToSimplexPullbackLp (S.scale R hR) k p
        (constFormLp (volume_openSet_ne_top (S.scale R hR)) v₀) :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) (R • y) =
      (ballToSimplexPullbackLp S k p (constFormLp (volume_openSet_ne_top S) v₀) :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) y := by
  have h1 := coeFn_pullbackLp (U := simplexCircumBall S) (V := S.openSet) (ballToSimplexMap S)
    (simplexToBallMap S) (mapsTo_ballToSimplexMap S) (mapsTo_simplexToBallMap S)
    (rightInvOn_ballToSimplexMap S) (leftInvOn_ballToSimplexMap S)
    (lipschitzOnWith_ballToSimplexMap S) (lipschitzOnWith_simplexToBallMap S) k p
    (constFormLp (volume_openSet_ne_top S) v₀)
  have h2 := ae_scale_of_ae (A := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hR (by
    rw [← ball_scale_eq hR]
    exact coeFn_pullbackLp (U := simplexCircumBall (S.scale R hR)) (V := (S.scale R hR).openSet)
      (ballToSimplexMap (S.scale R hR)) (simplexToBallMap (S.scale R hR))
      (mapsTo_ballToSimplexMap (S.scale R hR)) (mapsTo_simplexToBallMap (S.scale R hR))
      (rightInvOn_ballToSimplexMap (S.scale R hR)) (leftInvOn_ballToSimplexMap (S.scale R hR))
      (lipschitzOnWith_ballToSimplexMap (S.scale R hR))
      (lipschitzOnWith_simplexToBallMap (S.scale R hR)) k p
      (constFormLp (volume_openSet_ne_top (S.scale R hR)) v₀))
  have hω1_b : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (constFormLp (volume_openSet_ne_top S) (p := p) v₀ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)))
        (ballToSimplexMap S y) = v₀ :=
    (qmp_ballToSimplexMap S).ae (coeFn_constFormLp (volume_openSet_ne_top S) (p := p) v₀)
  have hωR_b : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (constFormLp (volume_openSet_ne_top (S.scale R hR)) (p := p) v₀ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)))
        (ballToSimplexMap (S.scale R hR) (R • y)) = v₀ :=
    ae_scale_of_ae (A := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hR
      (P := fun y ↦ (constFormLp (volume_openSet_ne_top (S.scale R hR)) (p := p) v₀ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)))
        (ballToSimplexMap (S.scale R hR) y) = v₀)
      (by
        rw [← ball_scale_eq hR]
        exact (qmp_ballToSimplexMap (S.scale R hR)).ae
          (coeFn_constFormLp (volume_openSet_ne_top (S.scale R hR)) (p := p) v₀))
  filter_upwards [h1, h2, hω1_b, hωR_b] with y hy1 hy2 hyω1 hyωR
  dsimp only [ballToSimplexPullbackLp]
  rw [hy2, hy1, pullbackForm_apply_eq_linearPullback, pullbackForm_apply_eq_linearPullback,
    hyωR, hyω1, fderiv_comp_scale_eq hR (ballToSimplexMap_scale S hR) y]

private lemma ae_radialHomotopy_scale {n : ℕ} {R : ℝ} (hR : 0 < R) (m : ℕ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1)
    (α₁ : FormLp (EuclideanSpace ℝ (Fin n)) (Metric.ball 0 1) (m + 1) p)
    (αR : FormLp (EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R) (m + 1) p)
    (hα : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (αR : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^(m + 1) (EuclideanSpace ℝ (Fin n))) (R • y) =
      (α₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^(m + 1) (EuclideanSpace ℝ (Fin n))) y) :
    ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (radialHomotopyBallLp R hR m p hp_top hp αR :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) (R • y) =
      R • (radialHomotopyBallLp 1 zero_lt_one m p hp_top hp α₁ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) y := by
  have hb1 := coeFn_radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) 1 zero_lt_one m p hp_top
    hp α₁
  have hbR := ae_scale_of_ae (A := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) hR (by
    rw [← ball_scale_eq hR]
    exact coeFn_radialHomotopyBallLp (E := EuclideanSpace ℝ (Fin n)) R hR m p hp_top hp αR)
  filter_upwards [hb1, hbR, ae_ray_of_ae_ball hα] with y hy1 hyR hray
  rw [hyR, hy1, radialHomotopyRaw_eq_setIntegral_Ioo, radialHomotopyRaw_eq_setIntegral_Ioo,
    ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hray] with t ht
  rw [smul_comm t R y, ht, interiorContract_smul_left, smul_comm (t ^ m) R]

private lemma ae_simplexToBallPullback_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R)
    (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b₁ : FormLp (EuclideanSpace ℝ (Fin n)) (simplexCircumBall S) k p)
    (bR : FormLp (EuclideanSpace ℝ (Fin n)) (simplexCircumBall (S.scale R hR)) k p)
    (hb : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      (bR : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) (R • y) =
      R • (b₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) y) :
    ∀ᵐ x ∂volume.restrict (S.openSet : Set (EuclideanSpace ℝ (Fin n))),
      (simplexToBallPullbackLp (S.scale R hR) k p bR :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) (R • x) =
      R • (simplexToBallPullbackLp S k p b₁ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) x := by
  have hs1 := coeFn_pullbackLp (U := S.openSet) (V := simplexCircumBall S) (simplexToBallMap S)
    (ballToSimplexMap S) (mapsTo_simplexToBallMap S) (mapsTo_ballToSimplexMap S)
    (leftInvOn_ballToSimplexMap S) (rightInvOn_ballToSimplexMap S)
    (lipschitzOnWith_simplexToBallMap S) (lipschitzOnWith_ballToSimplexMap S) k p b₁
  have hsR := ae_scale_of_ae (A := (S.openSet : Set (EuclideanSpace ℝ (Fin n)))) hR (by
    rw [← openSet_scale_eq S hR]
    exact coeFn_pullbackLp (U := (S.scale R hR).openSet) (V := simplexCircumBall (S.scale R hR))
      (simplexToBallMap (S.scale R hR)) (ballToSimplexMap (S.scale R hR))
      (mapsTo_simplexToBallMap (S.scale R hR)) (mapsTo_ballToSimplexMap (S.scale R hR))
      (leftInvOn_ballToSimplexMap (S.scale R hR)) (rightInvOn_ballToSimplexMap (S.scale R hR))
      (lipschitzOnWith_simplexToBallMap (S.scale R hR))
      (lipschitzOnWith_ballToSimplexMap (S.scale R hR)) k p bR)
  have hb_comp := (qmp_simplexToBallMap S).ae hb
  filter_upwards [hs1, hsR, hb_comp] with x hx1 hxR hbx
  dsimp only [simplexToBallPullbackLp]
  rw [hxR, hx1, pullbackForm_apply_eq_linearPullback, pullbackForm_apply_eq_linearPullback,
    simplexToBallMap_scale S hR x, hbx, fderiv_comp_scale_eq hR (simplexToBallMap_scale S hR) x,
    linearPullback_smul]

private lemma norm_lp_scale_of_ae {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hR : 0 < R) {k : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (g₁ : Lp ↥(⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) p (volume.restrict s))
    (gR : Lp ↥(⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) p (volume.restrict (R • s)))
    (hscale : ∀ᵐ x ∂volume.restrict s,
      (gR : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) (R • x) =
      R • (g₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) x) :
    ‖gR‖ = R * R ^ ((n : ℝ) / p.toReal) * ‖g₁‖ := by
  have hsm : eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
        (gR : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) (R • x)) p
        (volume.restrict s) =
      ENNReal.ofReal R * eLpNorm (g₁ : EuclideanSpace ℝ (Fin n) →
        ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) p (volume.restrict s) := by
    rw [eLpNorm_congr_ae hscale,
      show (fun x ↦ R • (g₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) x) =
        R • (g₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) from rfl,
      eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hR.le]
  have hcomp := eLpNorm_comp_smul_set hR hp0 hp_top (Lp.aestronglyMeasurable gR)
  rw [Lp.norm_def, Lp.norm_def, hcomp, hsm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _), ENNReal.toReal_ofReal hR.le]
  ring

/-- Exact linear scaling in `R` of `simplexHomotopyOp` on constant `(m + 1)`-forms. -/
theorem norm_simplexHomotopyOp_const_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R)
    (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 0 < p.toReal * (m : ℝ) - (n : ℝ) + 1)
    (v₀ : ⋀[ℝ]^(m + 1) (EuclideanSpace ℝ (Fin n))) :
    ‖simplexHomotopyOp (S.scale R hR) m p hp_top hp
        (constFormLp (volume_openSet_ne_top (S.scale R hR)) v₀)‖ =
      R * R ^ ((n : ℝ) / p.toReal) *
        ‖simplexHomotopyOp S m p hp_top hp (constFormLp (volume_openSet_ne_top S) v₀)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp' : 0 < p.toReal * (m : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + 1 := by
    simpa [finrank_euclideanSpace_fin] using hp
  let g₁ : FormLp (EuclideanSpace ℝ (Fin n)) S.openSet m p :=
    simplexHomotopyOp S m p hp_top hp (constFormLp (volume_openSet_ne_top S) v₀)
  let gR : FormLp (EuclideanSpace ℝ (Fin n)) (S.scale R hR).openSet m p :=
    simplexHomotopyOp (S.scale R hR) m p hp_top hp
      (constFormLp (volume_openSet_ne_top (S.scale R hR)) v₀)
  have hα := ae_ballToSimplexPullback_const_scale S hR (m + 1) p v₀
  have hb := ae_radialHomotopy_scale hR m p hp_top hp' _ _ hα
  have hs : ∀ᵐ x ∂volume.restrict (S.openSet : Set (EuclideanSpace ℝ (Fin n))),
      (gR : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) (R • x) =
      R • (g₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) x :=
    ae_simplexToBallPullback_scale S hR m p _ _ hb
  have hopen := openSet_scale_eq S hR
  change ‖gR‖ = R * R ^ ((n : ℝ) / p.toReal) * ‖g₁‖
  have hcast : ∀ (t : Set (EuclideanSpace ℝ (Fin n))) (ht : t = R • (S.openSet : Set _))
      (g : Lp ↥(⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) p (volume.restrict t)),
      (∀ᵐ x ∂volume.restrict (S.openSet : Set _),
        (g : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) (R • x) =
        R • (g₁ : EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^m (EuclideanSpace ℝ (Fin n))) x) →
      ‖g‖ = R * R ^ ((n : ℝ) / p.toReal) * ‖g₁‖ := by
    rintro _ rfl g hg
    exact norm_lp_scale_of_ae hR hp0 hp_top g₁ g hg
  exact hcast _ hopen gR hs

/-- Scaling of the `L^p` norm of a constant form on `S.scale R hR`. -/
private lemma norm_constFormLp_scale {n : ℕ} (S : RegularSimplex n 1) {R : ℝ} (hR : 0 < R)
    {k : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (v₀ : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) :
    ‖constFormLp (volume_openSet_ne_top (S.scale R hR)) (p := p) v₀‖ =
      R ^ ((n : ℝ) / p.toReal) * ‖constFormLp (volume_openSet_ne_top S) (p := p) v₀‖ := by
  have h1 : eLpNorm (constFormLp (volume_openSet_ne_top (S.scale R hR)) (p := p) v₀ :
        EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) p
        (volume.restrict ((S.scale R hR).openSet : Set (EuclideanSpace ℝ (Fin n)))) =
      ENNReal.ofReal (R ^ ((n : ℝ) / p.toReal)) *
        eLpNorm (constFormLp (volume_openSet_ne_top S) (p := p) v₀ :
          EuclideanSpace ℝ (Fin n) → ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n))) p
          (volume.restrict (S.openSet : Set (EuclideanSpace ℝ (Fin n)))) := by
    rw [eLpNorm_congr_ae (coeFn_constFormLp (volume_openSet_ne_top (S.scale R hR)) v₀),
      eLpNorm_congr_ae (coeFn_constFormLp (volume_openSet_ne_top S) v₀), openSet_scale_eq S hR,
      eLpNorm_comp_smul_set hR hp0 hp_top aestronglyMeasurable_const]
  rw [Lp.norm_def, Lp.norm_def, h1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]

/-- Parameter check `p * 1 - 2 + 1 > 0` for `n = 2`, `m = 1`, `p = 2`. -/
theorem two_two_exponent_pos :
    (0 : ℝ) < (2 : ℝ≥0∞).toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1 := by
  norm_num [ENNReal.toReal_ofNat]

/-- Parameter check `(2 - 1) / (2 - 1) < 2` for `n = 2`, `k = 2`, `p = 2`. -/
theorem two_two_div_lt :
    (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1) < (2 : ℝ≥0∞).toReal := by
  norm_num [ENNReal.toReal_ofNat]

/-- A unit-norm `2`-vector in `⋀^(1 + 1) ℝ^2`. -/
private def unitTopTwoVec : ⋀[ℝ]^(1 + 1) (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).exteriorPower (1 + 1) ⟨Finset.univ, by simp⟩

private lemma norm_unitTopTwoVec : ‖unitTopTwoVec‖ = 1 :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).exteriorPower (1 + 1)).orthonormal.1 ⟨Finset.univ, by simp⟩

/-- A constant top-degree `2`-form in `ℝ^2` is nonzero in `L^p(S.openSet)` and exact. -/
private lemma const_topForm_two_exact_and_nonzero {R : ℝ} (S : RegularSimplex 2 R)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) :
    let ω₀ : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 p :=
      constFormLp (volume_openSet_ne_top S) unitTopTwoVec
    ω₀ ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 p ∧
      0 < ‖ω₀‖ ∧
      0 < ‖simplexHomotopyOp S 1 p hp_top hp ω₀‖ := by
  intro ω₀
  set E := EuclideanSpace ℝ (Fin 2)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hclosed : ω₀ ∈ ClosedFormLp E o S.openSet 2 p := by
    rw [mem_closedFormLp_iff]
    have hsm : HasDistributionalExtDerivOn o S.openSet (fun _ : E ↦ unitTopTwoVec)
        (fun _ : E ↦ (0 : ⋀[ℝ]^3 E)) := by
      have hcd := hasDistributionalExtDerivOn_of_contDiffOn finrank_euclideanSpace_fin o S.openSet
        (ω := fun _ : E ↦ unitTopTwoVec) (contDiff_const.contDiffOn)
      refine hcd.congr_ae (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun x ↦ ?_)
      exact exteriorPower_eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; norm_num) _
    exact hsm.congr_ae (coeFn_constFormLp (volume_openSet_ne_top S) unitTopTwoVec).symm
      (ae_of_all _ fun _ ↦ rfl)
  have hexact : ω₀ ∈ ExactFormLp E o S.openSet 2 p := by
    rw [exactFormLp_eq_closedFormLp_simplex S o 1 p hp_top hp]
    exact hclosed
  have hvol_pos : 0 < volume (S.openSet : Set E) :=
    S.isOpen_openSet.measure_pos volume ⟨0, S.zero_mem_openSet⟩
  have hμ_ne : volume.restrict (S.openSet : Set E) ≠ 0 := by
    intro h0
    have h1 : (volume.restrict (S.openSet : Set E)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at h1
    exact hvol_pos.ne' h1
  have hω_pos : 0 < ‖ω₀‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_constFormLp (volume_openSet_ne_top S) unitTopTwoVec),
      eLpNorm_const unitTopTwoVec hp0 hμ_ne, Measure.restrict_apply_univ, ← ofReal_norm,
      norm_unitTopTwoVec, ENNReal.ofReal_one, one_mul]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    exact ENNReal.toReal_pos (ENNReal.rpow_pos hvol_pos (volume_openSet_ne_top S)).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (volume_openSet_ne_top S)).ne
  have hS_pos : 0 < ‖simplexHomotopyOp S 1 p hp_top hp ω₀‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hd := hasDistributionalExtDerivOn_simplexHomotopyOp S o 1 p hp_top hp hclosed
    rw [hzero] at hd
    have h0 : HasDistributionalExtDerivOn o S.openSet
        (0 : FormLp E S.openSet 1 p) (0 : FormLp E S.openSet 2 p) :=
      (HasDistributionalExtDerivOn.zero o S.openSet 1).congr_ae
        (formLp_coeFn_zero S.openSet 1 p).symm (formLp_coeFn_zero S.openSet 2 p).symm
    have hae := hd.ae_eq finrank_euclideanSpace_fin h0
    have hω_zero : ω₀ = 0 := Lp.ext hae
    rw [hω_zero, norm_zero] at hω_pos
    exact lt_irrefl 0 hω_pos
  exact ⟨hexact, hω_pos, hS_pos⟩

private lemma ratio_mul_gt_of_scale {a₁ b₁ aR bR R s K : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hbR : 0 < bR) (hR : R = (max K 0 + 1) / (a₁ / b₁))
    (hS : aR = R * s * a₁) (hω : bR = s * b₁) : K * bR < aR := by
  have hc₀ : 0 < a₁ / b₁ := div_pos ha₁ hb₁
  have hRc : R * (a₁ / b₁) = max K 0 + 1 := by rw [hR, div_mul_cancel₀ _ hc₀.ne']
  have hratio : aR = R * (a₁ / b₁) * bR := by
    rw [hS, hω]
    field_simp [hb₁.ne']
  rw [hratio, hRc]
  exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left K 0) (lt_add_one _)) hbR

private lemma counterexample_main_op_of_simplex (S₁ : RegularSimplex 2 1)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) (K : ℝ) :
    ∃ (R : ℝ) (_ : 0 < R) (S : RegularSimplex 2 R)
      (ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 p),
      ω ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 p ∧
      K * ‖ω‖ < ‖simplexHomotopyOp S 1 p hp_top hp ω‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨_, hω₁_pos, hS₁_pos⟩ := const_topForm_two_exact_and_nonzero S₁ o p hp_top hp
  let ω₁ : FormLp (EuclideanSpace ℝ (Fin 2)) S₁.openSet 2 p :=
    constFormLp (volume_openSet_ne_top S₁) unitTopTwoVec
  let R : ℝ := (max K 0 + 1) / (‖simplexHomotopyOp S₁ 1 p hp_top hp ω₁‖ / ‖ω₁‖)
  have hR : 0 < R := div_pos (by positivity) (div_pos hS₁_pos hω₁_pos)
  let SR : RegularSimplex 2 R := S₁.scale R hR
  obtain ⟨hωR_ex, hωR_pos, _⟩ := const_topForm_two_exact_and_nonzero SR o p hp_top hp
  let ωR : FormLp (EuclideanSpace ℝ (Fin 2)) SR.openSet 2 p :=
    constFormLp (volume_openSet_ne_top SR) unitTopTwoVec
  have hscale_S := norm_simplexHomotopyOp_const_scale S₁ hR 1 p hp_top hp unitTopTwoVec
  have hscale_ω := norm_constFormLp_scale S₁ hR (p := p) hp0 hp_top unitTopTwoVec
  exact ⟨R, hR, SR, ωR, hωR_ex,
    ratio_mul_gt_of_scale hS₁_pos hω₁_pos hωR_pos rfl hscale_S hscale_ω⟩

/-- **Counterexample to any `R`-independent bound in Theorem 4.1 (`GKP2025.tex:1315`)**:
for every `K : ℝ` and any orientation `o` on `ℝ^2`, there exist a circumradius `R > 0`, a
centered regular `2`-simplex `S : RegularSimplex 2 R`, and a nonzero exact smooth `2`-form
`ω ∈ B^2_2(S.openSet)` (`k = 2 ≥ 2`, `p = 2 > (2 - 1) / (2 - 1) = 1`) such that
`K * ‖ω‖ < ‖𝒮 ω‖`. -/
theorem counterexample_main_op_missing_circumradius
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (K : ℝ) :
    ∃ (R : ℝ) (_ : 0 < R) (S : RegularSimplex 2 R)
      (ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 2),
      ω ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 2 ∧
      K * ‖ω‖ < ‖simplexHomotopyOp S 1 2 (by simp) two_two_exponent_pos ω‖ := by
  obtain ⟨R, hR, S, ω, hω_ex, hlt⟩ :=
    counterexample_main_op_of_simplex (standardRegularSimplex 2 le_rfl 1 zero_lt_one) o 2
      (by simp) two_two_exponent_pos K
  exact ⟨R, hR, S, ω, hω_ex, hlt⟩

/-- **Direct counterexample to the literal `R`-independent constant of `GKP2025.tex`, L1322**:
at `n = 2`, `k = 2`, `p = 2`, there exist `R > 0`, a regular `2`-simplex `S : RegularSimplex 2 R`,
and `ω ∈ B^2_2(S.openSet)` violating the literal inequality of Theorem 4.1 (`GKP2025.tex:1315`). -/
theorem counterexample_main_op_literal_L1322
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    ∃ (R : ℝ) (_ : 0 < R) (S : RegularSimplex 2 R)
      (ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 2),
      ω ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 2 ∧
      ((2 : ℝ) ^ ((4 * ((2 : ℝ) * (2 : ℝ) + (2 : ℝ)) - 2 * (2 : ℝ)) / (2 : ℝ)) *
          Real.sqrt ((2 : ℕ).choose 2) * ((2 : ℝ) - (2 : ℝ) + 1) /
          ((2 : ℝ) * ((2 : ℝ) - 1) - (2 : ℝ) + 1) ^ (1 / (2 : ℝ))) *
        (((2 : ℕ).factorial : ℝ) / (((2 - 2 + 1 : ℕ).factorial : ℝ))) ^ 2 * ‖ω‖ <
        ‖simplexHomotopyOpOfTwoLe S le_rfl 2 (by simp) two_two_div_lt ω‖ := by
  let K : ℝ := ((2 : ℝ) ^ ((4 * ((2 : ℝ) * (2 : ℝ) + (2 : ℝ)) - 2 * (2 : ℝ)) / (2 : ℝ)) *
      Real.sqrt ((2 : ℕ).choose 2) * ((2 : ℝ) - (2 : ℝ) + 1) /
      ((2 : ℝ) * ((2 : ℝ) - 1) - (2 : ℝ) + 1) ^ (1 / (2 : ℝ))) *
    (((2 : ℕ).factorial : ℝ) / (((2 - 2 + 1 : ℕ).factorial : ℝ))) ^ 2
  obtain ⟨R, hR, S, ω, hω_ex, hlt⟩ := counterexample_main_op_missing_circumradius o K
  exact ⟨R, hR, S, ω, hω_ex, hlt⟩

/-! ### 5. Joint Non-Vacuity Witness for Theorem 4.1 -/

private lemma witness_const_eq :
    (((2 : ℕ) : ℝ) ^
          ((4 * ((2 : ℝ≥0∞).toReal * ((1 + 1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) -
              2 * (2 : ℝ≥0∞).toReal) / (2 : ℝ≥0∞).toReal) *
        Real.sqrt ((2 : ℕ).choose (1 + 1)) * (((2 : ℕ) : ℝ) - ((1 + 1 : ℕ) : ℝ) + 1) /
        ((2 : ℝ≥0∞).toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) ^ (1 / (2 : ℝ≥0∞).toReal)) *
      (((2 : ℕ).factorial : ℝ) / (((2 - (1 + 1) + 1 : ℕ).factorial : ℝ))) ^ 2 =
    ((2 : ℝ) ^ ((4 * ((2 : ℝ) * (2 : ℝ) + (2 : ℝ)) - 2 * (2 : ℝ)) / (2 : ℝ)) *
        Real.sqrt ((2 : ℕ).choose 2) * ((2 : ℝ) - (2 : ℝ) + 1) /
        ((2 : ℝ) * (1 : ℝ) - (2 : ℝ) + 1) ^ (1 / (2 : ℝ))) *
      (((2 : ℕ).factorial : ℝ) / (((2 - 2 + 1 : ℕ).factorial : ℝ))) ^ 2 := by
  rw [ENNReal.toReal_ofNat]
  norm_num

private lemma theorem_main_op_witness_of_simplex (S : RegularSimplex 2 1)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hp : 0 < p.toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) :
    ∃ ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 p,
      ω ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 p ∧
      ω ≠ 0 ∧
      simplexHomotopyOp S 1 p hp_top hp ω ≠ 0 ∧
      HasDistributionalExtDerivOn o S.openSet
        (simplexHomotopyOp S 1 p hp_top hp ω) ω ∧
      ‖simplexHomotopyOp S 1 p hp_top hp ω‖ ≤
        (((2 : ℕ) : ℝ) ^
              ((4 * (p.toReal * ((1 + 1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) - 2 * p.toReal) / p.toReal) *
            Real.sqrt ((2 : ℕ).choose (1 + 1)) * (((2 : ℕ) : ℝ) - ((1 + 1 : ℕ) : ℝ) + 1) /
            (p.toReal * ((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) ^ (1 / p.toReal)) *
          (((2 : ℕ).factorial : ℝ) / (((2 - (1 + 1) + 1 : ℕ).factorial : ℝ))) ^ 2 * ‖ω‖ := by
  obtain ⟨hex, hω_pos, hS_pos⟩ := const_topForm_two_exact_and_nonzero S o p hp_top hp
  let ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 p :=
    constFormLp (volume_openSet_ne_top S) unitTopTwoVec
  exact ⟨ω, hex, norm_pos_iff.mp hω_pos, norm_pos_iff.mp hS_pos,
    hasDistributionalExtDerivOn_simplexHomotopyOp_of_exact S o 1 p hp_top hp ⟨ω, hex⟩,
    norm_simplexHomotopyOp_unit_le S le_rfl hp_top hp ω⟩

/-- Explicit intended-domain witness verifying that Theorem 4.1 (`GKP2025.tex:1315`) is jointly
non-vacuous: on the unit regular triangle `standardRegularSimplex 2 _ 1 _` (`n = 2`, `k = 2`,
`p = 2`), there is a nonzero exact smooth `2`-form `ω ∈ B^2_2(Δ)` with `𝒮 ω ≠ 0`,
`d(𝒮 ω) = ω` distributionally, and `𝒮 ω` satisfying the verbatim Theorem 4.1 norm estimate. -/
theorem theorem_main_op_nonvacuous_witness
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) :
    let S := standardRegularSimplex 2 le_rfl 1 zero_lt_one
    ∃ ω : FormLp (EuclideanSpace ℝ (Fin 2)) S.openSet 2 2,
      ω ∈ ExactFormLp (EuclideanSpace ℝ (Fin 2)) o S.openSet 2 2 ∧
      ω ≠ 0 ∧
      simplexHomotopyOp S 1 2 (by simp) two_two_exponent_pos ω ≠ 0 ∧
      HasDistributionalExtDerivOn o S.openSet
        (simplexHomotopyOp S 1 2 (by simp) two_two_exponent_pos ω) ω ∧
      ‖simplexHomotopyOp S 1 2 (by simp) two_two_exponent_pos ω‖ ≤
        ((2 : ℝ) ^ ((4 * ((2 : ℝ) * (2 : ℝ) + (2 : ℝ)) - 2 * (2 : ℝ)) / (2 : ℝ)) *
            Real.sqrt ((2 : ℕ).choose 2) * ((2 : ℝ) - (2 : ℝ) + 1) /
            ((2 : ℝ) * (1 : ℝ) - (2 : ℝ) + 1) ^ (1 / (2 : ℝ))) *
          (((2 : ℕ).factorial : ℝ) / (((2 - 2 + 1 : ℕ).factorial : ℝ))) ^ 2 * ‖ω‖ := by
  intro S
  obtain ⟨ω, hex, h1, h2, h3, h4⟩ :=
    theorem_main_op_witness_of_simplex S o 2 (by simp) two_two_exponent_pos
  exact ⟨ω, hex, h1, h2, h3, h4.trans_eq (congrArg (· * ‖ω‖) witness_const_eq)⟩

end Papers.arxiv_2507_05851

