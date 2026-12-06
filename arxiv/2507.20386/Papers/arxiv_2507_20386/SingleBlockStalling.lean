module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.StallingCounterexample

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single 2×2 Block Stalling Counterexample

Formalization of the single $2\times 2$ block reformulation of the stalling counterexample
from Section 4.5 (`sec:fail`, `main.tex:586-588`) of Brosch, Schwiddessen, and Wiegele
(`arXiv:2507.20386`, DOI `10.1080/10556788.2026.2683647`) under standard Lean axioms, adding
the explicit off-diagonal equality constraint $2 X_{01} = 0$ (`counterExampleSingleBlock3Eq`).

## Main declarations

- `Papers.arxiv_2507_20386.counterExampleSingleBlock3Eq`: `MixedSdp 2 3 0` formulation with
  explicit off-diagonal constraint $2 X_{01} = 0$.
- `Papers.arxiv_2507_20386.counterExampleSingleBlock3Eq_slater_and_unique_opt`: linear
  independence, primal/dual Slater strict feasibility, Barvinok–Pataki rank `2`, and unique
  primal-dual optimality.
- `Papers.arxiv_2507_20386.augLag_counterExampleSingleBlock3Eq`: closed-form Augmented
  Lagrangian evaluation.
- `Papers.arxiv_2507_20386.counterExampleSingleBlock3Eq_stalling_analysis`: stationary, drift,
  and local-extremum analysis at $(0, u_2)$.

## Source correspondence

- Section 4.5 (`sec:fail`, `main.tex:586-588`).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### Private utilities -/

private lemma fin2_sq_pos {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 + x 1 ^ 2 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
  rcases hne with h0 | h1 <;>
    [nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)];
     nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]]

private lemma toMatrix_dualSlack_mb0 {n mₐ : ℕ} (P : MixedSdp n mₐ 0)
    (yₐ : EuclideanSpace ℝ (Fin mₐ)) (y_b : EuclideanSpace ℝ (Fin 0)) :
    (P.dualSlack yₐ y_b).toMatrix =
      P.C.toMatrix - ∑ i : Fin mₐ, yₐ.ofLp i • (P.A i).toMatrix := by
  rw [MixedSdp.dualSlack_apply, Subsingleton.elim y_b 0, MixedSdp.ineqAdjoint_zero, sub_zero,
    map_sub, MixedSdp.toMatrix_eqAdjoint]

/-! ### Single 2×2 block model with explicit off-diagonal constraint X₀₁ = 0 -/

section SingleBlockThreeEq

/-- Single $2\times 2$ block formulation of `counterExampleMultiSdp` with the explicit
off-diagonal equality constraint $2 X_{01} = 0$ (`MixedSdp 2 3 0`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def counterExampleSingleBlock3Eq : MixedSdp 2 3 0 where
  C := counterExampleMixedSdp.C
  A i := match i with
    | 0 => counterExampleMixedSdp.A 0
    | 1 => counterExampleMixedSdp.A 1
    | 2 => Matrix.SymmFrobenius.symmSingle 0 1
  B := Fin.elim0
  a := ![2, 1, 0]
  b := Fin.elim0

/-- Cost matrix of `counterExampleSingleBlock3Eq`. -/
lemma counterExampleSingleBlock3Eq_C :
    counterExampleSingleBlock3Eq.C = counterExampleMixedSdp.C := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_A_zero :
    counterExampleSingleBlock3Eq.A 0 = counterExampleMixedSdp.A 0 := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_A_one :
    counterExampleSingleBlock3Eq.A 1 = counterExampleMixedSdp.A 1 := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_A_two :
    counterExampleSingleBlock3Eq.A 2 = Matrix.SymmFrobenius.symmSingle 0 1 := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_a_zero :
    counterExampleSingleBlock3Eq.a 0 = 2 := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_a_one :
    counterExampleSingleBlock3Eq.a 1 = 1 := rfl
@[simp, grind =] lemma counterExampleSingleBlock3Eq_a_two :
    counterExampleSingleBlock3Eq.a 2 = 0 := rfl

private lemma counterExampleSingleBlock3Eq_A2_entries :
    (counterExampleSingleBlock3Eq.A 2).toMatrix (0 : Fin 2) 0 = 0 ∧
      (counterExampleSingleBlock3Eq.A 2).toMatrix (0 : Fin 2) 1 = 1 ∧
      (counterExampleSingleBlock3Eq.A 2).toMatrix (1 : Fin 2) 0 = 1 ∧
      (counterExampleSingleBlock3Eq.A 2).toMatrix (1 : Fin 2) 1 = 0 := by
  rw [counterExampleSingleBlock3Eq_A_two]; simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma eqOp_singleBlock3Eq_twoColFactor {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    (counterExampleSingleBlock3Eq.eqOp (bmFactor (twoColFactor u₁ u₂))).ofLp 0 =
        ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ∧
      (counterExampleSingleBlock3Eq.eqOp (bmFactor (twoColFactor u₁ u₂))).ofLp 1 = ‖u₂‖ ^ 2 ∧
      (counterExampleSingleBlock3Eq.eqOp (bmFactor (twoColFactor u₁ u₂))).ofLp 2 =
        2 * inner ℝ u₁ u₂ := by
  obtain ⟨h00, h11, h01, _⟩ := toMatrix_bmFactor_twoColFactor u₁ u₂
  exact ⟨by rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_zero,
      inner_counterExampleMixed_A0, h00, h11],
    by rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_one,
      inner_counterExampleMixed_A1, h11],
    by rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_two,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1), h01]⟩

/-- Linear independence, primal and dual Slater strict feasibility, Barvinok–Pataki rank `2`,
and unique primal-dual optimal solution `(I₂, (1, -1, 0)ᵀ)` for `counterExampleSingleBlock3Eq`. -/
theorem counterExampleSingleBlock3Eq_slater_and_unique_opt :
    let Xstar := Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one
    let ystar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    LinearIndependent ℝ counterExampleSingleBlock3Eq.A ∧
      counterExampleSingleBlock3Eq.IsPrimalSlater ∧ counterExampleSingleBlock3Eq.IsDualSlater ∧
      barvinokPatakiRank 2 3 0 = 2 ∧
      counterExampleSingleBlock3Eq.IsKktTriple Xstar ystar 0 ∧
      (∀ X, counterExampleSingleBlock3Eq.IsPrimalFeasible X → X = Xstar) ∧
      (∀ yₐ y_b, counterExampleSingleBlock3Eq.IsDualFeasible yₐ y_b →
        counterExampleSingleBlock3Eq.dualObj yₐ y_b = 1 → yₐ = ystar) := by
  intro Xstar ystar
  obtain ⟨⟨hc00, hc01, hc10, hc11⟩, ⟨ha00, ha01, ha10, ha11⟩, ⟨hb00, hb01, hb10, hb11⟩⟩ :=
    counterExampleMixedSdp_entries
  obtain ⟨hd00, hd01, hd10, hd11⟩ := counterExampleSingleBlock3Eq_A2_entries
  have hli : LinearIndependent ℝ counterExampleSingleBlock3Eq.A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_three] at hc
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hc
    have h11 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) hc
    have h01 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) hc
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, counterExampleSingleBlock3Eq_A_zero,
      counterExampleSingleBlock3Eq_A_one, ha00, hb00, hd00] at h00
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, counterExampleSingleBlock3Eq_A_zero,
      counterExampleSingleBlock3Eq_A_one, ha11, hb11, hd11] at h11
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, Matrix.add_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, counterExampleSingleBlock3Eq_A_zero,
      counterExampleSingleBlock3Eq_A_one, ha01, hb01, hd01] at h01
    fin_cases i <;> dsimp <;> linarith
  have hXstar_eq : counterExampleSingleBlock3Eq.eqOp Xstar =
      WithLp.toLp 2 counterExampleSingleBlock3Eq.a := by
    ext i; rw [MixedSdp.eqOp_apply]; fin_cases i
    · change inner ℝ (counterExampleSingleBlock3Eq.A 0) Xstar =
        counterExampleSingleBlock3Eq.a 0
      rw [counterExampleSingleBlock3Eq_A_zero, inner_counterExampleMixed_A0]
      simp [Xstar]; norm_num
    · change inner ℝ (counterExampleSingleBlock3Eq.A 1) Xstar =
        counterExampleSingleBlock3Eq.a 1
      rw [counterExampleSingleBlock3Eq_A_one, inner_counterExampleMixed_A1]; simp [Xstar]
    · change inner ℝ (counterExampleSingleBlock3Eq.A 2) Xstar =
        counterExampleSingleBlock3Eq.a 2
      rw [counterExampleSingleBlock3Eq_A_two,
        Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide)]; simp [Xstar]
  have hP_slater : counterExampleSingleBlock3Eq.IsPrimalSlater :=
    (counterExampleSingleBlock3Eq.isPrimalSlater_iff).mpr
      ⟨Xstar, ProperCone.mem_interior_psdCone_iff.mpr Matrix.PosDef.one, hXstar_eq,
        fun j ↦ Fin.elim0 j⟩
  have hD_slater : counterExampleSingleBlock3Eq.IsDualSlater := by
    rw [MixedSdp.isDualSlater_iff]
    refine ⟨WithLp.toLp 2 ![0, -1, 0], 0, fun j ↦ Fin.elim0 j,
      ProperCone.mem_interior_psdCone_iff.mpr ?_⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (counterExampleSingleBlock3Eq.dualSlack _ 0).isHermitian_toMatrix fun x hx ↦ ?_
    have hZ : (counterExampleSingleBlock3Eq.dualSlack (WithLp.toLp 2 ![0, -1, 0]) 0).toMatrix =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [toMatrix_dualSlack_mb0, Fin.sum_univ_three, counterExampleSingleBlock3Eq_C,
        counterExampleSingleBlock3Eq_A_zero, counterExampleSingleBlock3Eq_A_one]
      have hvec : (WithLp.toLp 2 ![0, -1, 0] : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 0 ∧
          (WithLp.toLp 2 ![0, -1, 0] : EuclideanSpace ℝ (Fin 3)).ofLp 1 = -1 ∧
          (WithLp.toLp 2 ![0, -1, 0] : EuclideanSpace ℝ (Fin 3)).ofLp 2 = 0 :=
        ⟨rfl, rfl, rfl⟩
      ext a b
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hvec.1, hvec.2.1, hvec.2.2]
      fin_cases a <;> fin_cases b
      · change counterExampleMixedSdp.C.toMatrix 0 0 -
            (0 * (counterExampleMixedSdp.A 0).toMatrix 0 0 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 0 0 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 0 0) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        rw [hc00, ha00, hb00, hd00, Matrix.one_apply_eq]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 0 1 -
            (0 * (counterExampleMixedSdp.A 0).toMatrix 0 1 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 0 1 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 0 1) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
        rw [hc01, ha01, hb01, hd01, Matrix.one_apply_ne (by decide)]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 1 0 -
            (0 * (counterExampleMixedSdp.A 0).toMatrix 1 0 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 1 0 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 0) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        rw [hc10, ha10, hb10, hd10, Matrix.one_apply_ne (by decide)]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 1 1 -
            (0 * (counterExampleMixedSdp.A 0).toMatrix 1 1 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 1 1 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 1) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
        rw [hc11, ha11, hb11, hd11, Matrix.one_apply_eq]; norm_num
    rw [hZ]; have hpos := fin2_sq_pos hx; simp [dotProduct, mulVec, Fin.sum_univ_two]; nlinarith
  have hsq5 : Nat.sqrt (2 * (3 + 0) - 1) = 2 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hP_feas : counterExampleSingleBlock3Eq.IsPrimalFeasible Xstar :=
    (counterExampleSingleBlock3Eq.isPrimalFeasible_iff Xstar).mpr
      ⟨ProperCone.mem_psdCone_iff.mpr Matrix.PosSemidef.one, hXstar_eq, fun j ↦ Fin.elim0 j⟩
  have hD_feas : counterExampleSingleBlock3Eq.IsDualFeasible ystar 0 := by
    rw [MixedSdp.isDualFeasible_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ProperCone.mem_psdCone_iff.mpr ?_⟩
    have hZ : (counterExampleSingleBlock3Eq.dualSlack ystar 0).toMatrix = 0 := by
      rw [toMatrix_dualSlack_mb0, Fin.sum_univ_three, counterExampleSingleBlock3Eq_C,
        counterExampleSingleBlock3Eq_A_zero, counterExampleSingleBlock3Eq_A_one]
      have hvec : ystar.ofLp 0 = 1 ∧ ystar.ofLp 1 = -1 ∧ ystar.ofLp 2 = 0 := ⟨rfl, rfl, rfl⟩
      ext a b
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Matrix.zero_apply, hvec.1, hvec.2.1, hvec.2.2]
      fin_cases a <;> fin_cases b
      · change counterExampleMixedSdp.C.toMatrix 0 0 -
            (1 * (counterExampleMixedSdp.A 0).toMatrix 0 0 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 0 0 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 0 0) = 0
        rw [hc00, ha00, hb00, hd00]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 0 1 -
            (1 * (counterExampleMixedSdp.A 0).toMatrix 0 1 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 0 1 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 0 1) = 0
        rw [hc01, ha01, hb01, hd01]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 1 0 -
            (1 * (counterExampleMixedSdp.A 0).toMatrix 1 0 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 1 0 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 0) = 0
        rw [hc10, ha10, hb10, hd10]; norm_num
      · change counterExampleMixedSdp.C.toMatrix 1 1 -
            (1 * (counterExampleMixedSdp.A 0).toMatrix 1 1 +
              -1 * (counterExampleMixedSdp.A 1).toMatrix 1 1 +
              0 * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 1) = 0
        rw [hc11, ha11, hb11, hd11]; norm_num
    rw [hZ]; exact Matrix.PosSemidef.zero
  have hp_val : counterExampleSingleBlock3Eq.primalObj Xstar = 1 := by
    rw [MixedSdp.primalObj_apply, counterExampleSingleBlock3Eq_C, inner_counterExampleMixed_C]
    simp [Xstar]
  have hd_val : counterExampleSingleBlock3Eq.dualObj ystar 0 = 1 := by
    rw [MixedSdp.dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp [ystar]; norm_num
  obtain ⟨hkkt, _, _⟩ :=
    counterExampleSingleBlock3Eq.optimal_of_zero_gap hP_feas hD_feas (hp_val.trans hd_val.symm)
  have huniq_P : ∀ X, counterExampleSingleBlock3Eq.IsPrimalFeasible X → X = Xstar := fun X hX ↦ by
    have heq := (counterExampleSingleBlock3Eq.isPrimalFeasible_iff X).mp hX |>.2.1
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    have h2 := congrFun (congrArg WithLp.ofLp heq) 2
    rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_zero,
      inner_counterExampleMixed_A0] at h0
    rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_one, inner_counterExampleMixed_A1] at h1
    rw [MixedSdp.eqOp_apply, counterExampleSingleBlock3Eq_A_two,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h2
    simp only [counterExampleSingleBlock3Eq_a_zero, counterExampleSingleBlock3Eq_a_one,
      counterExampleSingleBlock3Eq_a_two] at h0 h1 h2
    ext a b; fin_cases a <;> fin_cases b
    · change X.toMatrix 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq]; linarith
    · change X.toMatrix 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [Matrix.one_apply_ne (by decide)]; linarith
    · change X.toMatrix 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [Matrix.one_apply_ne (by decide), X.toMatrix_apply_comm]; linarith
    · change X.toMatrix 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq]; exact h1
  have huniq_D : ∀ yₐ y_b, counterExampleSingleBlock3Eq.IsDualFeasible yₐ y_b →
      counterExampleSingleBlock3Eq.dualObj yₐ y_b = 1 → yₐ = ystar := fun yₐ y_b hY hval ↦ by
    have hZ := ProperCone.mem_psdCone_iff.mp
      ((counterExampleSingleBlock3Eq.isDualFeasible_iff yₐ y_b).mp hY |>.2)
    have h00 := hZ.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    have h11 := hZ.dotProduct_mulVec_nonneg (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0)
    rw [toMatrix_dualSlack_mb0, Fin.sum_univ_three, counterExampleSingleBlock3Eq_C] at h00 h11
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, counterExampleSingleBlock3Eq_A_zero,
      counterExampleSingleBlock3Eq_A_one, hc00, hc11, ha00, ha11, hb00, hb11, hd00, hd11]
      at h00 h11
    norm_num at h00 h11
    rw [MixedSdp.dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hval
    simp only [RCLike.inner_apply, conj_trivial, counterExampleSingleBlock3Eq_a_zero,
      counterExampleSingleBlock3Eq_a_one, counterExampleSingleBlock3Eq_a_two] at hval
    have hy0 : yₐ.ofLp 0 = 1 := by linarith
    have hy1 : yₐ.ofLp 1 = -1 := by linarith
    have hZ0_00 : (counterExampleSingleBlock3Eq.dualSlack yₐ y_b).toMatrix 0 0 = 0 := by
      rw [toMatrix_dualSlack_mb0, Fin.sum_univ_three, counterExampleSingleBlock3Eq_C,
        counterExampleSingleBlock3Eq_A_zero, counterExampleSingleBlock3Eq_A_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hc00, ha00, hb00, hd00, hy0]
      norm_num
    have hcol0 := (hZ.dotProduct_mulVec_zero_iff (x := ![1, 0])).mp (by
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using hZ0_00)
    have h01 := congrFun hcol0 1
    rw [toMatrix_dualSlack_mb0, Fin.sum_univ_three, counterExampleSingleBlock3Eq_C] at h01
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, Pi.zero_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, counterExampleSingleBlock3Eq_A_zero,
      counterExampleSingleBlock3Eq_A_one, hc10, ha10, hb10, hd10] at h01
    norm_num at h01
    ext i; fin_cases i
    · simpa [ystar] using hy0
    · simpa [ystar] using hy1
    · change yₐ.ofLp 2 = (![1, -1, 0] : Fin 3 → ℝ) 2
      rw [show (![1, -1, 0] : Fin 3 → ℝ) 2 = 0 from rfl]; linarith
  exact ⟨hli, hP_slater, hD_slater, by rw [barvinokPatakiRank_def]; norm_num [hsq5],
    hkkt, huniq_P, huniq_D⟩

/-- Closed-form `augLag` formula on `counterExampleSingleBlock3Eq` for any `u₁, u₂` and dual
`(y₁, y₂, y₃)ᵀ`. -/
theorem augLag_counterExampleSingleBlock3Eq {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k))
    (y₁ y₂ y₃ μ : ℝ) :
    augLag counterExampleSingleBlock3Eq (twoColFactor u₁ u₂) (WithLp.toLp 2 ![y₁, y₂, y₃]) 0 μ =
      ‖u₁‖ ^ 2 + y₁ * (2 - ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) + y₂ * (1 - ‖u₂‖ ^ 2) -
        2 * y₃ * inner ℝ u₁ u₂ +
        (μ / 2) * ((2 - ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 + (1 - ‖u₂‖ ^ 2) ^ 2 +
          4 * (inner ℝ u₁ u₂) ^ 2) := by
  obtain ⟨h00, _, _, _⟩ := toMatrix_bmFactor_twoColFactor u₁ u₂
  obtain ⟨heq0, heq1, heq2⟩ := eqOp_singleBlock3Eq_twoColFactor u₁ u₂
  have hbm : counterExampleSingleBlock3Eq.bmObj (twoColFactor u₁ u₂) = ‖u₁‖ ^ 2 := by
    rw [MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, counterExampleSingleBlock3Eq_C,
      inner_counterExampleMixed_C, h00]
  rw [augLag_def, hbm]
  simp only [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_zero,
    WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    heq0, heq1, heq2, counterExampleSingleBlock3Eq_a_zero, counterExampleSingleBlock3Eq_a_one,
    counterExampleSingleBlock3Eq_a_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, sub_zero]
  rw [show (![y₁, y₂, y₃] : Fin 3 → ℝ) 2 = y₃ from rfl]
  ring

/-- Complete stationary, drift, and local-extremum analysis on the $2\times 2$ single-block model
`counterExampleSingleBlock3Eq` with explicit $X_{01} = 0$ constraint. -/
theorem counterExampleSingleBlock3Eq_stalling_analysis {k : ℕ}
    {u₂ : EuclideanSpace ℝ (Fin k)} (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) (t p μ : ℝ) :
    let V := twoColFactor 0 u₂
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 + t, -2 - t, 0]
    augLagGrad counterExampleSingleBlock3Eq V y 0 μ = 0 ∧
      ¬ counterExampleSingleBlock3Eq.IsBmPrimalFeasible V ∧
      dualEqUpdate counterExampleSingleBlock3Eq y p μ V =
        WithLp.toLp 2 ![2 + (t + p * μ / 2), -2 - (t + p * μ / 2), 0] ∧
      (0 < μ → IsMinOn (fun w : EuclideanSpace ℝ (Fin k) ↦
        augLag counterExampleSingleBlock3Eq (twoColFactor 0 w) y 0 μ) Set.univ u₂) ∧
      (0 < μ → 0 ≤ t → ∀ u₁ : EuclideanSpace ℝ (Fin k),
        inner ℝ u₁ u₂ = 0 → u₁ ≠ 0 → ‖u₁‖ ≤ 1 →
        augLag counterExampleSingleBlock3Eq (twoColFactor u₁ u₂) y 0 μ <
          augLag counterExampleSingleBlock3Eq V y 0 μ) ∧
      (0 < μ → 0 ≤ t → μ < 2 * (1 + t) / 5 →
        IsLocalMax (fun u₁ : EuclideanSpace ℝ (Fin k) ↦
          augLag counterExampleSingleBlock3Eq (twoColFactor u₁ u₂) y 0 μ) 0) ∧
      (0 < μ → 2 * (1 + t) / 5 < μ → ∀ s : ℝ, s ≠ 0 →
        augLag counterExampleSingleBlock3Eq V y 0 μ <
          augLag counterExampleSingleBlock3Eq (twoColFactor (s • u₂) u₂) y 0 μ) := by
  intro V y
  obtain ⟨heq0, heq1, heq2⟩ := eqOp_singleBlock3Eq_twoColFactor (0 : EuclideanSpace ℝ (Fin k)) u₂
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by simp
  rw [hn0, hu₂, zero_add] at heq0; rw [hu₂] at heq1; rw [inner_zero_left, mul_zero] at heq2
  obtain ⟨⟨hc00, hc01, hc10, hc11⟩, ⟨ha00, ha01, ha10, ha11⟩, ⟨hb00, hb01, hb10, hb11⟩⟩ :=
    counterExampleMixedSdp_entries
  obtain ⟨hd00, hd01, hd10, hd11⟩ := counterExampleSingleBlock3Eq_A2_entries
  have hgrad : augLagGrad counterExampleSingleBlock3Eq V y 0 μ = 0 := by
    rw [augLagGrad_def]
    have hact_empty : activeIneqFinset counterExampleSingleBlock3Eq V 0 μ = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hact_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_three, heq0, heq1, heq2]
    ext q j; rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases j
    · dsimp; simp only [V, twoColFactor_apply_zero, twoColFactor_apply_one, WithLp.ofLp_zero,
        Pi.zero_apply, zero_mul, zero_add]
      change 2 * (u₂.ofLp q * (counterExampleSingleBlock3Eq.C.toMatrix 1 0 -
        ((2 + t + μ * (2 - 3 / 2)) * (counterExampleSingleBlock3Eq.A 0).toMatrix 1 0 +
          (-2 - t + μ * (1 - 3 / 2)) * (counterExampleSingleBlock3Eq.A 1).toMatrix 1 0 +
          (0 + μ * (0 - 0)) * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 0))) = 0
      rw [counterExampleSingleBlock3Eq_C, counterExampleSingleBlock3Eq_A_zero,
        counterExampleSingleBlock3Eq_A_one, hc10, ha10, hb10, hd10]; ring
    · dsimp; simp only [V, twoColFactor_apply_zero, twoColFactor_apply_one, WithLp.ofLp_zero,
        Pi.zero_apply, zero_mul, zero_add]
      change 2 * (u₂.ofLp q * (counterExampleSingleBlock3Eq.C.toMatrix 1 1 -
        ((2 + t + μ * (2 - 3 / 2)) * (counterExampleSingleBlock3Eq.A 0).toMatrix 1 1 +
          (-2 - t + μ * (1 - 3 / 2)) * (counterExampleSingleBlock3Eq.A 1).toMatrix 1 1 +
          (0 + μ * (0 - 0)) * (counterExampleSingleBlock3Eq.A 2).toMatrix 1 1))) = 0
      rw [counterExampleSingleBlock3Eq_C, counterExampleSingleBlock3Eq_A_zero,
        counterExampleSingleBlock3Eq_A_one, hc11, ha11, hb11, hd11]; ring
  have hnotFeas : ¬ counterExampleSingleBlock3Eq.IsBmPrimalFeasible V := fun hf ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp
      ((counterExampleSingleBlock3Eq.isBmPrimalFeasible_iff _).mp hf).1) 1
    rw [heq1, WithLp.ofLp_toLp, counterExampleSingleBlock3Eq_a_one] at h1; norm_num at h1
  have hdrift : dualEqUpdate counterExampleSingleBlock3Eq y p μ V =
      WithLp.toLp 2 ![2 + (t + p * μ / 2), -2 - (t + p * μ / 2), 0] := by
    ext i; fin_cases i
    · change (dualEqUpdate _ y p μ V).ofLp 0 = _; rw [dualEqUpdate_apply, heq0]; simp [y]; ring
    · change (dualEqUpdate _ y p μ V).ofLp 1 = _; rw [dualEqUpdate_apply, heq1]; simp [y]; ring
    · change (dualEqUpdate _ y p μ V).ofLp 2 = _; rw [dualEqUpdate_apply, heq2]; simp [y]
  have hmin : 0 < μ → IsMinOn (fun w : EuclideanSpace ℝ (Fin k) ↦
      augLag counterExampleSingleBlock3Eq (twoColFactor 0 w) y 0 μ) Set.univ u₂ := fun _ w _ ↦ by
    change augLag counterExampleSingleBlock3Eq (twoColFactor 0 u₂) y 0 μ ≤
      augLag counterExampleSingleBlock3Eq (twoColFactor 0 w) y 0 μ
    rw [augLag_counterExampleSingleBlock3Eq, augLag_counterExampleSingleBlock3Eq, hu₂]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inner_zero_left]
    nlinarith only [‹0 < μ›, sq_nonneg (‖w‖ ^ 2 - 3 / 2)]
  have hdiff : ∀ u₁ : EuclideanSpace ℝ (Fin k),
      augLag counterExampleSingleBlock3Eq (twoColFactor u₁ u₂) y 0 μ -
        augLag counterExampleSingleBlock3Eq V y 0 μ =
      ‖u₁‖ ^ 2 * ((μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2)) + 2 * μ * (inner ℝ u₁ u₂) ^ 2 := by
    intro u₁; rw [augLag_counterExampleSingleBlock3Eq, augLag_counterExampleSingleBlock3Eq, hu₂]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inner_zero_left]; ring
  refine ⟨hgrad, hnotFeas, hdrift, hmin, ?_, ?_, ?_⟩
  · intro hμ ht u₁ horth hne hle
    have hd := hdiff u₁; rw [horth] at hd
    have hn_pos : 0 < ‖u₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    have hsq_le : ‖u₁‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg u₁, hle]
    have hneg : (μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2) < 0 := by nlinarith only [hμ, ht, hsq_le]
    linarith only [hd, mul_neg_of_pos_of_neg hn_pos hneg]
  · intro hμ ht hμ_lt
    have hnum : 0 < (1 + t) - 5 / 2 * μ := by linarith only [hμ_lt]
    let r : ℝ := Real.sqrt (2 * ((1 + t) - 5 / 2 * μ) / μ)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k)) hr_pos)
      fun u₁ hu₁ ↦ ?_
    rw [dist_zero_right] at hu₁
    have hcs : (inner ℝ u₁ u₂) ^ 2 ≤ ‖u₁‖ ^ 2 * (3 / 2) := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₁ u₂) 2
      rwa [sq_abs, mul_pow, hu₂] at h2
    have hr_sq : ‖u₁‖ ^ 2 < 2 * ((1 + t) - 5 / 2 * μ) / μ :=
      (pow_lt_pow_left₀ hu₁ (norm_nonneg u₁) two_ne_zero).trans_eq (Real.sq_sqrt (by positivity))
    have hc : (μ / 2) * (2 * ((1 + t) - 5 / 2 * μ) / μ) = (1 + t) - 5 / 2 * μ := by
      field_simp [hμ.ne']
    have hcoeff : (μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2) + 3 * μ ≤ 0 := by
      linarith only [mul_lt_mul_of_pos_left hr_sq (half_pos hμ), hc]
    have hpoly : ‖u₁‖ ^ 2 * ((μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2)) + 3 * μ * ‖u₁‖ ^ 2 ≤ 0 := by
      nlinarith only [hcoeff, sq_nonneg ‖u₁‖]
    have hbound : 2 * μ * (inner ℝ u₁ u₂) ^ 2 ≤ 3 * μ * ‖u₁‖ ^ 2 := by
      calc 2 * μ * (inner ℝ u₁ u₂) ^ 2
          ≤ 2 * μ * (‖u₁‖ ^ 2 * (3 / 2)) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 3 * μ * ‖u₁‖ ^ 2 := by ring
    linarith only [hdiff u₁, hpoly, hbound]
  · intro hμ_pos hμ_gt s hs_ne
    have hd := hdiff (s • u₂)
    have hns : ‖s • u₂‖ ^ 2 = 3 / 2 * s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₂]; ring
    have hins : inner ℝ (s • u₂) u₂ = 3 / 2 * s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₂]; ring
    rw [hns, hins] at hd
    have hpos_rhs : 0 < s ^ 2 * ((9 / 8) * μ * s ^ 2 + (3 / 2) * (5 / 2 * μ - (1 + t))) :=
      mul_pos (sq_pos_of_ne_zero hs_ne) (by nlinarith only [hμ_pos, hμ_gt, sq_nonneg s])
    linarith only [hd, hpos_rhs]

end SingleBlockThreeEq

end Papers.arxiv_2507_20386
