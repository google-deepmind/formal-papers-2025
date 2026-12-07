module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Varonka, Kazuki Watanabe, "On
   Piecewise Affine Reachability with Bellman Operators", arXiv:2502.19923 (v3),
   https://arxiv.org/abs/2502.19923v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2502_19923.Contraction
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Exact Rational Fixed-Point Solver and Discrete Denominator Separation

Formalization of the invertibility of `I - P_π` over `ℚ` for positional schedulers in finite
MDPs without end components, the exact rational fixed-point solver via Cramer's rule, and the
discrete denominator grid bound separating tight and leaking actions near a rational fixed point.

## Main declarations

- `Papers.arxiv_2502_19923.isUnit_one_sub_policyMat`: nonsingularity of `I - P_π` over `ℚ` for
  every positional scheduler `π` in an MDP without end components.
- `Papers.arxiv_2502_19923.computeUniqueFixedPoint`,
  `Papers.arxiv_2502_19923.computeUniqueFixedPoint_spec`,
  `Papers.arxiv_2502_19923.bellmanOpRat_computeUniqueFixedPoint`: rational fixed-point solver for
  `bellmanOpRat M kind` and proof that it casts to `uniqueFixedPoint M kind`.
- `Papers.arxiv_2502_19923.fixedPointGridDenom`,
  `Papers.arxiv_2502_19923.tightActionThresholdRat`,
  `Papers.arxiv_2502_19923.leaking_actionVal_gap_ge`: discrete rational denominator bound
  `D` and quantitative gap `2 * δ ≤ |L_α(t) - t_s|` for every leaking action `α` (`δ = 1 / (2D)`).

## Source correspondence

Corresponds to `main.tex`:
- `main.tex:551-557`: rationality of `t = μΦ`, common denominator `D` of `{t_s} ∪ {L_α(t)}`, and
  `computeUniqueFixedPoint`, `fixedPointGridDenom`.
- `main.tex:561-590` (`Lemma \ref{nbhd-tight}`): `tightActionThresholdRat`,
  `leaking_actionVal_gap_ge`, `abs_actionVal_sub_le_linfDist`, and
  `isTightAction_of_actionVal_eq_bellmanOp_of_linfDist_lt`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_19923

section RationalFixedPoint

variable {S : Type*} {Act : S → Type*} [Fintype S] [DecidableEq S] [∀ s, Fintype (Act s)]

/-! ### Nonsingularity of `I - P_π` and Rational Fixed-Point Solver -/

/-- Nonsingularity of `I - P_π` over `ℚ` for every positional scheduler `π` in an MDP without
end components. -/
theorem isUnit_one_sub_policyMat (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (π : PositionalScheduler M) :
    ((1 : Matrix M.NonSink M.NonSink ℚ) - policyMat M π).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hv_step : policyMat M π *ᵥ v = v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv_ker
    exact (sub_eq_zero.mp hv_ker).symm
  have hv_pow : ∀ k : ℕ, ((policyMat M π) ^ k) *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv_step, ih]
  set d := Fintype.card M.NonSink
  set m : ℚ := linfDistRat v 0
  have hm_nonneg : 0 ≤ m := linfDistRat_nonneg v 0
  have hm_le : m ≤ (1 - (minPosProb M) ^ d) * m := by
    refine linfDistRat_le_of_forall (mul_nonneg ?_ hm_nonneg) fun s ↦ ?_
    · have hB_pos := minPosProb_pos M
      have hB_le1 := minPosProb_le_one M
      linarith [pow_le_one₀ hB_pos.le hB_le1 (n := d)]
    · simp only [Pi.zero_apply, sub_zero]
      rw [← congrFun (hv_pow d) s, Matrix.mulVec, dotProduct]
      calc
        |∑ s' : M.NonSink, ((policyMat M π) ^ d) s s' * v s'|
          ≤ ∑ s' : M.NonSink, |((policyMat M π) ^ d) s s' * v s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : M.NonSink, ((policyMat M π) ^ d) s s' * |v s'| := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg]
            have hnn := policyProdMat_nonneg M (Q := fun _ ↦ policyMat M π)
              (fun _ ↦ ⟨π, rfl⟩) d s s'
            rwa [policyProdMat_const] at hnn
        _ ≤ (∑ s' : M.NonSink, ((policyMat M π) ^ d) s s') * m := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
            · simpa only [Pi.zero_apply, sub_zero] using abs_sub_le_linfDistRat v 0 s'
            · have hnn := policyProdMat_nonneg M (Q := fun _ ↦ policyMat M π)
                (fun _ ↦ ⟨π, rfl⟩) d s s'
              rwa [policyProdMat_const] at hnn
        _ ≤ (1 - (minPosProb M) ^ d) * m :=
            mul_le_mul_of_nonneg_right (noEndComponents_pow_rowSum_le M hnec π s) hm_nonneg
  have hBd_pos : 0 < (minPosProb M) ^ d := pow_pos (minPosProb_pos M) d
  have hm_zero : m = 0 := by
    have hmul_le : (minPosProb M) ^ d * m ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul_le hBd_pos) hm_nonneg
  exact hv_ne ((linfDistRat_eq_zero_iff v 0).mp hm_zero)

private def policyLinearSolRat (M : ReachMDP S Act) (π : PositionalScheduler M) :
    M.NonSink → ℚ :=
  let A := (1 : Matrix M.NonSink M.NonSink ℚ) - policyMat M π
  fun s ↦ A.det⁻¹ * (A.cramer (policyTargetVec M π)) s

private lemma one_sub_policyMat_mulVec_policyLinearSolRat (M : ReachMDP S Act)
    (hnec : HasNoEndComponents M) (π : PositionalScheduler M) :
    ((1 : Matrix M.NonSink M.NonSink ℚ) - policyMat M π) *ᵥ policyLinearSolRat M π =
      policyTargetVec M π := by
  set A := (1 : Matrix M.NonSink M.NonSink ℚ) - policyMat M π
  have hdet : A.det ≠ 0 := isUnit_one_sub_policyMat M hnec π
  have hsol : policyLinearSolRat M π = A.det⁻¹ • A.cramer (policyTargetVec M π) := rfl
  rw [hsol, Matrix.mulVec_smul, Matrix.mulVec_cramer A (policyTargetVec M π), smul_smul,
    inv_mul_cancel₀ hdet, one_smul]

/-- Rational fixed-point solver for `bellmanOpRat M kind`: searches positional schedulers `π` and
solves `(I - P_π) x = b_π` via Cramer's rule, returning the unique rational vector satisfying
`bellmanOpRat M kind x = x`. -/
def computeUniqueFixedPoint (M : ReachMDP S Act) (kind : BellmanKind) :
    M.NonSink → ℚ :=
  let : DecidableEq (M.NonSink → ℚ) :=
    fun x y ↦ decidable_of_iff (∀ s, x s = y s) funext_iff.symm
  let valid : Finset (PositionalScheduler M) :=
    Finset.univ.filter fun π ↦
      bellmanOpRat M kind (policyLinearSolRat M π) = policyLinearSolRat M π
  if h : valid.Nonempty then
    fun s ↦ valid.sup' h fun π ↦ policyLinearSolRat M π s
  else
    0

/-- For every MDP without end components, `computeUniqueFixedPoint M kind` casts to
`uniqueFixedPoint M kind`. -/
theorem computeUniqueFixedPoint_spec (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    toRealVec (computeUniqueFixedPoint M kind) = uniqueFixedPoint M kind := by
  choose π₀ hπ₀ using fun s : M.NonSink ↦
    exists_actionVal_eq_bellmanOp M kind (uniqueFixedPoint M kind) s
  have hπ₀_fp : ∀ s : M.NonSink,
      actionVal M s (π₀ s) (uniqueFixedPoint M kind) = uniqueFixedPoint M kind s := fun s ↦
    (hπ₀ s).trans (congrFun (bellmanOp_uniqueFixedPoint M hnec kind) s)
  set A₀ := (1 : Matrix M.NonSink M.NonSink ℚ) - policyMat M π₀
  have hdet₀ : A₀.det ≠ 0 := isUnit_one_sub_policyMat M hnec π₀
  have hsol₀_real : toRealVec (policyLinearSolRat M π₀) = uniqueFixedPoint M kind := by
    have hmul_q := one_sub_policyMat_mulVec_policyLinearSolRat M hnec π₀
    have hA₀_sol : A₀.map (Rat.castHom ℝ) *ᵥ toRealVec (policyLinearSolRat M π₀) =
        toRealVec (policyTargetVec M π₀) := by
      ext s
      have hq_s := congrArg (fun x : M.NonSink → ℚ ↦ (x s : ℝ)) hmul_q
      dsimp only [A₀]
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom,
        toRealVec_apply, Rat.cast_sum, Rat.cast_mul] using hq_s
    have hA₀_fp : A₀.map (Rat.castHom ℝ) *ᵥ uniqueFixedPoint M kind =
        toRealVec (policyTargetVec M π₀) := by
      have hmap : A₀.map (Rat.castHom ℝ) = 1 - (policyMat M π₀).map (Rat.castHom ℝ) := by
        ext i j
        simp [A₀, Matrix.one_apply, apply_ite]
      rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec]
      ext s
      have hr_s := hπ₀_fp s
      rw [actionVal_def] at hr_s
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, policyMat_apply,
        policyTargetVec_apply, Matrix.map_apply, Rat.coe_castHom, toRealVec_apply]
      linarith
    have hdiff_zero : A₀.map (Rat.castHom ℝ) *ᵥ
        (toRealVec (policyLinearSolRat M π₀) - uniqueFixedPoint M kind) = 0 := by
      rw [Matrix.mulVec_sub, hA₀_sol, hA₀_fp, sub_self]
    have hdet_real : (A₀.map (Rat.castHom ℝ)).det ≠ 0 := by
      have hmap_eq : A₀.map (Rat.castHom ℝ) = (Rat.castHom ℝ).mapMatrix A₀ := rfl
      rw [hmap_eq, ← RingHom.map_det]
      exact Rat.cast_ne_zero.mpr hdet₀
    have hzero : toRealVec (policyLinearSolRat M π₀) - uniqueFixedPoint M kind = 0 := by
      by_contra hne
      exact hdet_real ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨_, hne, hdiff_zero⟩)
    exact sub_eq_zero.mp hzero
  let : DecidableEq (M.NonSink → ℚ) :=
    fun x y ↦ decidable_of_iff (∀ s, x s = y s) funext_iff.symm
  let valid : Finset (PositionalScheduler M) :=
    Finset.univ.filter fun π ↦
      bellmanOpRat M kind (policyLinearSolRat M π) = policyLinearSolRat M π
  have hπ₀_mem : π₀ ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ π₀, ?_⟩
    have hreal : toRealVec (bellmanOpRat M kind (policyLinearSolRat M π₀)) =
        toRealVec (policyLinearSolRat M π₀) := by
      rw [← bellmanOp_toRealVec, hsol₀_real, bellmanOp_uniqueFixedPoint M hnec kind]
    funext s
    have hs := congrFun hreal s
    simp only [toRealVec_apply, Rat.cast_inj] at hs
    exact hs
  have hvalid_ne : valid.Nonempty := ⟨π₀, hπ₀_mem⟩
  have hall_valid : ∀ π ∈ valid, policyLinearSolRat M π = policyLinearSolRat M π₀ := by
    intro π hπ
    have hfp_q : bellmanOpRat M kind (policyLinearSolRat M π) = policyLinearSolRat M π :=
      (Finset.mem_filter.mp hπ).2
    have hfp_r : bellmanOp M kind (toRealVec (policyLinearSolRat M π)) =
        toRealVec (policyLinearSolRat M π) := by
      rw [bellmanOp_toRealVec, hfp_q]
    have heq_r : toRealVec (policyLinearSolRat M π) = toRealVec (policyLinearSolRat M π₀) :=
      (eq_uniqueFixedPoint_of_bellmanOp_eq M hnec kind hfp_r).trans hsol₀_real.symm
    funext s
    have hs := congrFun heq_r s
    simp only [toRealVec_apply, Rat.cast_inj] at hs
    exact hs
  have hcomp_eq : computeUniqueFixedPoint M kind = policyLinearSolRat M π₀ := by
    unfold computeUniqueFixedPoint
    dsimp only
    split_ifs with hne
    · funext s
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun π hπ ↦ ?_
        rw [hall_valid π hπ]
      · exact Finset.le_sup' (fun π ↦ policyLinearSolRat M π s) hπ₀_mem
    · exact absurd hvalid_ne hne
  rw [hcomp_eq, hsol₀_real]

/-- `computeUniqueFixedPoint M kind` is an exact rational fixed point of `bellmanOpRat M kind`. -/
theorem bellmanOpRat_computeUniqueFixedPoint (M : ReachMDP S Act) (hnec : HasNoEndComponents M)
    (kind : BellmanKind) :
    bellmanOpRat M kind (computeUniqueFixedPoint M kind) = computeUniqueFixedPoint M kind := by
  have hreal : toRealVec (bellmanOpRat M kind (computeUniqueFixedPoint M kind)) =
      toRealVec (computeUniqueFixedPoint M kind) := by
    rw [← bellmanOp_toRealVec, computeUniqueFixedPoint_spec M hnec kind,
      bellmanOp_uniqueFixedPoint M hnec kind]
  funext s
  have hs := congrFun hreal s
  simp only [toRealVec_apply, Rat.cast_inj] at hs
  exact hs

/-! ### Discrete Rational Grid Denominator and Leaking-Action Gap -/

/-- Common denominator multiple `D` of `{tRat s | s ∈ S_d} ∪ {actionValRat M s a tRat | (s, a)}`. -/
def fixedPointGridDenom (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) : ℕ :=
  (∏ s : M.NonSink, (tRat s).den) *
    ∏ sa : Σ s : M.NonSink, Act s.1, (actionValRat M sa.1 sa.2 tRat).den

/-- Definitional unfolding of `fixedPointGridDenom`. -/
lemma fixedPointGridDenom_def (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) :
    fixedPointGridDenom M tRat =
      (∏ s : M.NonSink, (tRat s).den) *
        ∏ sa : Σ s : M.NonSink, Act s.1, (actionValRat M sa.1 sa.2 tRat).den := (rfl)

/-- `fixedPointGridDenom M tRat` is strictly positive. -/
lemma fixedPointGridDenom_pos (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) :
    0 < fixedPointGridDenom M tRat := by
  rw [fixedPointGridDenom_def]
  exact Nat.mul_pos (Finset.prod_pos fun s _ ↦ (tRat s).pos)
    (Finset.prod_pos fun sa _ ↦ (actionValRat M sa.1 sa.2 tRat).pos)

/-- Half-grid separation radius `δ = 1 / (2 * D)` around `tRat` guaranteeing that only tight
actions are chosen in `U_δ(t)` (`Lemma \ref{nbhd-tight}`). -/
def tightActionThresholdRat (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) : ℚ :=
  1 / (2 * (fixedPointGridDenom M tRat : ℚ))

/-- Definitional unfolding of `tightActionThresholdRat`. -/
lemma tightActionThresholdRat_def (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) :
    tightActionThresholdRat M tRat = 1 / (2 * (fixedPointGridDenom M tRat : ℚ)) := (rfl)

/-- `tightActionThresholdRat M tRat` is strictly positive. -/
lemma tightActionThresholdRat_pos (M : ReachMDP S Act) (tRat : M.NonSink → ℚ) :
    0 < tightActionThresholdRat M tRat := by
  rw [tightActionThresholdRat_def]
  have hD : (0 : ℚ) < (fixedPointGridDenom M tRat : ℚ) :=
    Nat.cast_pos.mpr (fixedPointGridDenom_pos M tRat)
  positivity

/-- Discrete rational separation bound (`main.tex:587`): if action `a` is leaking at
`toRealVec tRat`, then `|L_a(t) - t_s| ≥ 1 / D = 2 * tightActionThresholdRat M tRat`. -/
theorem leaking_actionVal_gap_ge (M : ReachMDP S Act) (tRat : M.NonSink → ℚ)
    (s : M.NonSink) (a : Act s.1) (hleak : IsLeakingAction M (toRealVec tRat) s a) :
    2 * (tightActionThresholdRat M tRat : ℝ) ≤
      |actionVal M s a (toRealVec tRat) - toRealVec tRat s| := by
  set D : ℕ := fixedPointGridDenom M tRat
  set q : ℚ := actionValRat M s a tRat - tRat s
  have hD_pos_nat : 0 < D := fixedPointGridDenom_pos M tRat
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos_nat
  have hq_ne : q ≠ 0 := by
    rw [isLeakingAction_iff, isTightAction_toRealVec_iff, isTightActionRat_iff] at hleak
    exact sub_ne_zero.mpr hleak
  have hnum_ge : (1 : ℚ) ≤ (|q.num| : ℚ) := by
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
    exact_mod_cast Int.one_le_abs hnum_ne
  have hden_dvd : q.den ∣ D := by
    have hsub_dvd : q.den ∣ (actionValRat M s a tRat).den * (tRat s).den :=
      Rat.sub_den_dvd (actionValRat M s a tRat) (tRat s)
    have hact_dvd : (actionValRat M s a tRat).den ∣
        ∏ sa : Σ u : M.NonSink, Act u.1, (actionValRat M sa.1 sa.2 tRat).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨s, a⟩ : Σ u : M.NonSink, Act u.1))
    have ht_dvd : (tRat s).den ∣ ∏ u : M.NonSink, (tRat u).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
    have hprod_dvd : (actionValRat M s a tRat).den * (tRat s).den ∣ D := by
      rw [mul_comm]
      exact mul_dvd_mul ht_dvd hact_dvd
    exact dvd_trans hsub_dvd hprod_dvd
  have hden_le : (q.den : ℚ) ≤ (D : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hD_pos_nat hden_dvd)
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hq_gap : 1 / (D : ℚ) ≤ |q| := by
    have hq_abs : |q| = (|q.num| : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [abs_div, Nat.abs_cast]
    calc
      1 / (D : ℚ) ≤ 1 / (q.den : ℚ) := one_div_le_one_div_of_le hden_pos hden_le
      _ ≤ (|q.num| : ℚ) / (q.den : ℚ) := div_le_div_of_nonneg_right hnum_ge hden_pos.le
      _ = |q| := hq_abs.symm
  have hlhs : 2 * (tightActionThresholdRat M tRat : ℝ) = ((1 / (D : ℚ) : ℚ) : ℝ) := by
    have hq_eq : 2 * tightActionThresholdRat M tRat = 1 / (D : ℚ) := by
      rw [tightActionThresholdRat_def]
      dsimp only [D]
      field_simp [hD_pos.ne']
    exact_mod_cast hq_eq
  calc
    2 * (tightActionThresholdRat M tRat : ℝ)
      = ((1 / (D : ℚ) : ℚ) : ℝ) := hlhs
    _ ≤ ((|q| : ℚ) : ℝ) := Rat.cast_mono (K := ℝ) hq_gap
    _ = |actionVal M s a (toRealVec tRat) - toRealVec tRat s| := by
        simp only [q, actionVal_toRealVec, toRealVec_apply, Rat.cast_sub, Rat.cast_abs]

/-- Each action evaluation `actionVal M s a` is `1`-Lipschitz in `linfDist` (`main.tex:571-576`). -/
lemma abs_actionVal_sub_le_linfDist (M : ReachMDP S Act) (s : M.NonSink) (a : Act s.1)
    (x y : M.NonSink → ℝ) :
    |actionVal M s a x - actionVal M s a y| ≤ linfDist x y := by
  have hdiff : actionVal M s a x - actionVal M s a y =
      ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s') := by
    simp only [actionVal_def, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  calc
    |∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * (x s' - y s')|
      ≤ ∑ s' : M.NonSink, |(M.prob s.1 a s'.1 : ℝ) * (x s' - y s')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * |x s' - y s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1))]
    _ ≤ ∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ) * linfDist x y := by
        refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
        · exact abs_sub_le_linfDist x y s'
        · exact Rat.cast_nonneg.mpr (M.prob_nonneg s.1 a s'.1)
    _ = (∑ s' : M.NonSink, (M.prob s.1 a s'.1 : ℝ)) * linfDist x y := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * linfDist x y := by
        refine mul_le_mul_of_nonneg_right ?_ (linfDist_nonneg x y)
        have hq := Rat.cast_mono (K := ℝ) (M.sum_nonSink_prob_le_one s.1 a)
        simpa only [Rat.cast_sum, Rat.cast_one] using hq
    _ = linfDist x y := one_mul _

/-- Inside the `tightActionThresholdRat` ball around a rational fixed point `tRat`, any optimal
action at `x` is tight at `toRealVec tRat` (`main.tex:577-590`). -/
lemma isTightAction_of_actionVal_eq_bellmanOp_of_linfDist_lt (M : ReachMDP S Act)
    (kind : BellmanKind) (tRat : M.NonSink → ℚ)
    (hfp : bellmanOp M kind (toRealVec tRat) = toRealVec tRat)
    {x : M.NonSink → ℝ} (hx : linfDist x (toRealVec tRat) < (tightActionThresholdRat M tRat : ℝ))
    {s : M.NonSink} {a : Act s.1} (ha : actionVal M s a x = bellmanOp M kind x s) :
    IsTightAction M (toRealVec tRat) s a := by
  by_contra hnot
  have hleak : IsLeakingAction M (toRealVec tRat) s a :=
    (isLeakingAction_iff M (toRealVec tRat) s a).mpr hnot
  have hgap := leaking_actionVal_gap_ge M tRat s a hleak
  have hact_le : |actionVal M s a (toRealVec tRat) - actionVal M s a x| ≤
      linfDist x (toRealVec tRat) := by
    rw [linfDist_comm]
    exact abs_actionVal_sub_le_linfDist M s a (toRealVec tRat) x
  have hbell_le : |bellmanOp M kind x s - toRealVec tRat s| ≤
      linfDist x (toRealVec tRat) := by
    conv_lhs => rw [← congrFun hfp s]
    exact (abs_sub_le_linfDist (bellmanOp M kind x) (bellmanOp M kind (toRealVec tRat)) s).trans
      (linfDist_bellmanOp_le M kind x (toRealVec tRat))
  have htri : |actionVal M s a (toRealVec tRat) - toRealVec tRat s| ≤
      |actionVal M s a (toRealVec tRat) - actionVal M s a x| +
        |bellmanOp M kind x s - toRealVec tRat s| := by
    rw [← ha]
    exact abs_sub_le _ _ _
  linarith

end RationalFixedPoint

end Papers.arxiv_2502_19923
