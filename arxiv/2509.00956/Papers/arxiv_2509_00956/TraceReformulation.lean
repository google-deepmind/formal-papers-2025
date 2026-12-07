module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Cescon, Andrea Martin, Giancarlo
   Ferrari-Trecate, "On the Global Optimality of Linear Policies for Sinkhorn Distributionally
   Robust Linear Quadratic Control", arXiv:2509.00956 (v2), https://arxiv.org/abs/2509.00956.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2509_00956.ExogenousTrace
public import Papers.arxiv_2509_00956.GelbrichAmbiguity
public import Papers.arxiv_2509_00956.GelbrichGeometry
public import Papers.arxiv_2509_00956.PurifiedLQG

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Trace Reformulation and Inner-LQG Projection for Sinkhorn DR LQG

This module establishes the finite-dimensional trace reformulations of the infinite-dimensional
Gelbrich upper bound and Gaussian Sinkhorn lower bound (Propositions 2 and 4 of
arXiv:2509.00956), together with the global inner-LQG optimality of causal affine purified-output
policies and their KKT characterization, under standard Lean axioms. The exogenous product
ambiguity sets, game values, and trace expectation identities are imported from
`Papers.«arxiv-2509.00956».ExogenousTrace`.

## Main statements

* `Papers.«arxiv-2509.00956».upperBoundValueENNReal_eq_traceUpperValue`: equivalence between
  the infinite-dimensional Gelbrich upper bound and its finite-dimensional trace program
  (Proposition 4).
* `Papers.«arxiv-2509.00956».exists_kkt_multiplier_of_posDef`: KKT multiplier existence and
  value formula for the inner LQG problem at positive-definite noise covariances.
* `Papers.«arxiv-2509.00956».exists_optimal_purifiedAffinePolicy_of_gaussian`: global optimality of
  causal affine purified-output policies over all causal measurable policies under Gaussian
  disturbances.
* `Papers.«arxiv-2509.00956».lowerBoundValueENNReal_eq_traceLowerValue`: equivalence between
  the infinite-dimensional Gaussian Sinkhorn lower bound and its finite-dimensional trace program
  (Proposition 2).

## Source correspondence

* Section 4.1 (Proposition 2):
  `exists_optimal_purifiedAffinePolicy_of_gaussian`, `lowerBoundValueENNReal_eq_traceLowerValue`.
* Section 4.2 (Eq. (14), Eq. (15)):
  `upperBoundValueENNReal_eq_traceUpperValue`.
* Appendix (Proposition 5 KKT characterization):
  `exists_kkt_multiplier_of_posDef`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_00956

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section UpperBoundEquivalence

variable {T d m p : ℕ}

private lemma trace_cfcSqrt_le_of_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (CFC.sqrt A).trace ≤ Real.sqrt ((n : ℝ) * A.trace) := by
  set Y := CFC.sqrt A
  have hY : Y.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hYsq : Y * Y = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) Y.diag
  have h1 : (∑ i : Fin n, (1 : ℝ) * Y.diag i) = Y.trace := by simp [Matrix.trace]
  have h2 : (∑ _ : Fin n, (1 : ℝ) ^ 2) = (n : ℝ) := by simp
  have h3 : (∑ i : Fin n, Y.diag i ^ 2) ≤ A.trace := by
    have htr : A.trace = ∑ i : Fin n, ∑ j : Fin n, Y i j * Y j i := by
      rw [← hYsq]; simp [Matrix.trace, Matrix.mul_apply]
    have hsym : ∀ i j : Fin n, Y j i = Y i j := fun i j ↦
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hY.isHermitian.eq
    rw [htr]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag : Y.diag i ^ 2 = Y i i * Y i i := by simp [sq]
    rw [hdiag]
    exact Finset.single_le_sum (f := fun j ↦ Y i j * Y j i)
      (fun j _ ↦ (hsym i j).symm ▸ mul_self_nonneg (Y i j)) (Finset.mem_univ i)
  rw [h1, h2] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)))

private lemma exists_trace_upperBound_gelbrichMatrixSet_of_nonneg {n : ℕ}
    {S S₁ : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hS₁ : S₁.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (ρ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ M ∈ gelbrichMatrixSet S S₁ ε ρ, M.trace ≤ R := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · refine ⟨max 1 (2 * (ρ - S₁.trace + 2 * (n : ℝ) * S₁.trace)), by positivity, fun M hM ↦ ?_⟩
    rcases mem_gelbrichMatrixSet.mp hM with ⟨hMpos, hle⟩
    rw [entropyRegGelbrich_zero] at hle
    have hR₁ : (CFC.sqrt S₁).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg S₁, hS₁.isStrictlyPositive.isUnit_cfcSqrt S₁⟩
    have hXpsd : (CFC.sqrt S₁ * M * CFC.sqrt S₁).PosSemidef := by
      have h := hMpos.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt S₁)
      rwa [hR₁.isHermitian.eq] at h
    have htrX : (CFC.sqrt S₁ * M * CFC.sqrt S₁).trace ≤ S₁.trace * M.trace := by
      rw [Matrix.trace_mul_comm (CFC.sqrt S₁ * M) (CFC.sqrt S₁), ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
      exact trace_mul_le_trace_mul_trace hS₁.posSemidef hMpos.posSemidef
    have hD1 : (CFC.sqrt (CFC.sqrt S₁ * M * CFC.sqrt S₁)).trace ≤
        Real.sqrt ((n : ℝ) * (S₁.trace * M.trace)) :=
      (trace_cfcSqrt_le_of_posSemidef hXpsd).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htrX (Nat.cast_nonneg n)))
    have hMnn : 0 ≤ M.trace := hMpos.posSemidef.trace_nonneg
    have hS₁nn : 0 ≤ S₁.trace := hS₁.posSemidef.trace_nonneg
    have hsq : 0 ≤ (Real.sqrt M.trace - 2 * Real.sqrt ((n : ℝ) * S₁.trace)) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt ((n : ℝ) * (S₁.trace * M.trace)) =
        Real.sqrt ((n : ℝ) * S₁.trace) * Real.sqrt M.trace := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity)]
    have h1 : 4 * (Real.sqrt ((n : ℝ) * S₁.trace) * Real.sqrt M.trace) ≤
        M.trace + 4 * (n : ℝ) * S₁.trace := by
      nlinarith [hsq, Real.sq_sqrt hMnn, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * S₁.trace)]
    have ham : 2 * (CFC.sqrt (CFC.sqrt S₁ * M * CFC.sqrt S₁)).trace ≤
        M.trace / 2 + 2 * (n : ℝ) * S₁.trace := by
      linarith [hD1, hprod]
    exact le_trans (by linarith) (le_max_right _ _)
  · exact exists_trace_upperBound_gelbrichMatrixSet hS hS₁ hε_pos ρ

private lemma bddAbove_covMatrixSet_trace {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ}
    {What : Fin T → Matrix (Fin d) (Fin d) ℝ} {Sv : Matrix (Fin p) (Fin p) ℝ}
    {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    {ε ρ₀ : ℝ} {ρw ρv : Fin T → ℝ} (hε : 0 ≤ ε) :
    (∃ RW : ℝ, 0 < RW ∧ ∀ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw, Wmat.trace ≤ RW) ∧
    (∃ RV : ℝ, 0 < RV ∧ ∀ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, Vmat.trace ≤ RV) := by
  obtain ⟨R₀, hR₀, hM₀⟩ := exists_trace_upperBound_gelbrichMatrixSet_of_nonneg hSx hXhat₀ hε ρ₀
  have hMw : ∀ t : Fin T, ∃ Rw : ℝ, 0 < Rw ∧
      ∀ M ∈ gelbrichMatrixSet Sw (What t) ε (ρw t), M.trace ≤ Rw :=
    fun t ↦ exists_trace_upperBound_gelbrichMatrixSet_of_nonneg hSw (hWhat t) hε (ρw t)
  have hMv : ∀ t : Fin T, ∃ Rv : ℝ, 0 < Rv ∧
      ∀ M ∈ gelbrichMatrixSet Sv (Vhat t) ε (ρv t), M.trace ≤ Rv :=
    fun t ↦ exists_trace_upperBound_gelbrichMatrixSet_of_nonneg hSv (hVhat t) hε (ρv t)
  refine ⟨⟨R₀ + ∑ t : Fin T, (hMw t).choose,
    add_pos_of_pos_of_nonneg hR₀ (Finset.sum_nonneg fun t _ ↦ (hMw t).choose_spec.1.le),
    fun Wmat hWmat ↦ ?_⟩,
    ⟨1 + ∑ t : Fin T, (hMv t).choose,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun t _ ↦ (hMv t).choose_spec.1.le),
    fun Vmat hVmat ↦ ?_⟩⟩
  · rcases mem_covMatrixSetW.mp hWmat with ⟨X₀, W, hX₀, hW, rfl⟩
    have htr : (stackedCovW X₀ W).trace = X₀.trace + ∑ t : Fin T, (W t).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, stackedCovW_apply,
        ↓reduceIte, Fin.sum_univ_succ]
      rfl
    rw [htr]
    exact add_le_add (hM₀ X₀ hX₀)
      (Finset.sum_le_sum fun t _ ↦ (hMw t).choose_spec.2 (W t) (hW t))
  · rcases mem_covMatrixSetV.mp hVmat with ⟨V, hV, rfl⟩
    have htr : (stackedCovV V).trace = ∑ t : Fin T, (V t).trace := by
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, stackedCovV_apply]
    rw [htr]
    exact le_add_of_nonneg_of_le zero_le_one
      (Finset.sum_le_sum fun t _ ↦ (hMv t).choose_spec.2 (V t) (hV t))

private lemma bddAbove_traceObjective_covSets (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ} {What : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {Sv : Matrix (Fin p) (Fin p) ℝ} {Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ}
    {ε ρ₀ RW RV : ℝ} {ρw ρv : Fin T → ℝ}
    (hRW : ∀ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw, Wmat.trace ≤ RW)
    (hRV : ∀ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, Vmat.trace ≤ RV)
    (U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ) (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    BddAbove { c : ℝ |
      ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv,
        c = traceObjective plant Q R U q Wmat Vmat } := by
  refine ⟨(traceMatrixF1 plant Q R U).trace * RW + (traceMatrixF2 plant Q R U).trace * RV +
    ⟪q, (traceMatrixM plant Q R).toEuclideanLin q⟫, ?_⟩
  rintro c ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩
  rw [traceObjective_def]
  have h1 := (trace_mul_le_trace_mul_trace (posSemidef_traceMatrixF1 plant Q R hQ hR U)
    (posDef_of_mem_covMatrixSetW hWmat).posSemidef).trans
    (mul_le_mul_of_nonneg_left (hRW Wmat hWmat)
      (posSemidef_traceMatrixF1 plant Q R hQ hR U).trace_nonneg)
  have h2 := (trace_mul_le_trace_mul_trace (posSemidef_traceMatrixF2 plant Q R hQ hR U)
    (posDef_of_mem_covMatrixSetV hVmat).posSemidef).trans
    (mul_le_mul_of_nonneg_left (hRV Vmat hVmat)
      (posSemidef_traceMatrixF2 plant Q R hQ hR U).trace_nonneg)
  linarith

private lemma sSup_ofReal_image {S : Set ℝ} (hB : BddAbove S) :
    sSup (ENNReal.ofReal '' S) = ENNReal.ofReal (sSup S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_antisymm (sSup_le fun y ⟨x, hx, hy⟩ ↦ hy ▸ ENNReal.ofReal_le_ofReal (le_csSup hB hx))
      (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) (NNReal.coe_pos.mpr hε))
    have h1 : ENNReal.ofReal (sSup S) ≤ ENNReal.ofReal (x + (ε : ℝ)) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ENNReal.ofReal (x + (ε : ℝ)) ≤ ENNReal.ofReal x + (ε : ℝ≥0∞) := by
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_add_le (p := x) (q := ε)
    have hmem : ENNReal.ofReal x ∈ ENNReal.ofReal '' S := ⟨x, hx, rfl⟩
    exact h1.trans (h2.trans (add_le_add_left (le_sSup hmem) (ε : ℝ≥0∞)))

private lemma sInf_ofReal_image {S : Set ℝ} (hne : S.Nonempty) (hnn : ∀ x ∈ S, 0 ≤ x) :
    sInf (ENNReal.ofReal '' S) = ENNReal.ofReal (sInf S) := by
  refine le_antisymm ?_
    (le_sInf fun y ⟨x, hx, hy⟩ ↦ hy ▸ ENNReal.ofReal_le_ofReal (csInf_le ⟨0, hnn⟩ hx))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S)
    (NNReal.coe_pos.mpr hε))
  have h1 : sInf (ENNReal.ofReal '' S) ≤ ENNReal.ofReal x := sInf_le ⟨x, hx, rfl⟩
  have h2 : ENNReal.ofReal x ≤ ENNReal.ofReal (sInf S + (ε : ℝ)) :=
    ENNReal.ofReal_le_ofReal hlt.le
  have h3 : ENNReal.ofReal (sInf S + (ε : ℝ)) ≤ ENNReal.ofReal (sInf S) + (ε : ℝ≥0∞) := by
    simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_add_le (p := sInf S) (q := ε)
  exact h1.trans (h2.trans h3)

/-- Proposition 4 (Eqs. (14) and (15)): the
infinite-dimensional Gelbrich upper bound equals `ENNReal.ofReal` of the finite-dimensional trace
upper bound. -/
theorem upperBoundValueENNReal_eq_traceUpperValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hε : 0 ≤ ε) :
    upperBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      ENNReal.ofReal (traceUpperValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv) := by
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  obtain ⟨⟨RW, _, hRW⟩, ⟨RV, _, hRV⟩⟩ :=
    bddAbove_covMatrixSet_trace hSx hSw hSv hXhat₀ hWhat hVhat hε
  let innerReal : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ →
      EuclideanSpace ℝ (Fin T × Fin m) → ℝ := fun U q ↦
    sSup { c : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, c = traceObjective plant Q R U q Wmat Vmat }
  have hInnerEq : ∀ U ∈ causalLinSubmodule T m p,
      ∀ q : EuclideanSpace ℝ (Fin T × Fin m),
        sSup { c : ℝ≥0∞ | ∃ P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P (purifiedAffinePolicy plant U q) } =
        ENNReal.ofReal (innerReal U q) := by
    intro U hU q
    let Smat : Set ℝ := { c : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, c = traceObjective plant Q R U q Wmat Vmat }
    have hSetEq : { c : ℝ≥0∞ |
        ∃ P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
          c = expectedCostENNReal plant Q R P (purifiedAffinePolicy plant U q) } =
        ENNReal.ofReal '' Smat := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_image, Smat]
      constructor
      · rintro ⟨P, hP, rfl⟩
        rcases mem_productGelbrichSet.mp hP with ⟨P₀, Pw, Pv, hP₀, hPw, hPv, rfl⟩
        rcases mem_gelbrichAmbiguitySet.mp hP₀ with ⟨_, hP₀2, hP₀0, hP₀cov, hP₀g⟩
        have hPw' := fun t ↦ mem_gelbrichAmbiguitySet.mp (hPw t)
        have hPv' := fun t ↦ mem_gelbrichAmbiguitySet.mp (hPv t)
        have : IsProbabilityMeasure P₀ := (mem_gelbrichAmbiguitySet.mp hP₀).1
        have : ∀ t, IsProbabilityMeasure (Pw t) := fun t ↦ (hPw' t).1
        have : ∀ t, IsProbabilityMeasure (Pv t) := fun t ↦ (hPv' t).1
        refine ⟨traceObjective plant Q R U q
          (stackedCovW (TauCeti.covMatrix P₀) (fun t ↦ TauCeti.covMatrix (Pw t)))
          (stackedCovV (fun t ↦ TauCeti.covMatrix (Pv t))),
          ⟨_, ⟨TauCeti.covMatrix P₀, fun t ↦ TauCeti.covMatrix (Pw t),
            ⟨hP₀cov, hP₀g⟩, fun t ↦ ⟨(hPw' t).2.2.2.1, (hPw' t).2.2.2.2⟩, rfl⟩,
           _, ⟨fun t ↦ TauCeti.covMatrix (Pv t),
            fun t ↦ ⟨(hPv' t).2.2.2.1, (hPv' t).2.2.2.2⟩, rfl⟩, rfl⟩, ?_⟩
        exact (expectedCostENNReal_purifiedAffinePolicy plant Q R hQ hRpsd hU q
          hP₀2 (fun t ↦ (hPw' t).2.1) (fun t ↦ (hPv' t).2.1)
          hP₀0 (fun t ↦ (hPw' t).2.2.1) (fun t ↦ (hPv' t).2.2.1)).symm
      · rintro ⟨r, ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩, rfl⟩
        rcases mem_covMatrixSetW.mp hWmat with ⟨X₀, W, hX₀, hWt, rfl⟩
        rcases mem_covMatrixSetV.mp hVmat with ⟨V, hVt, rfl⟩
        have hX₀pos : X₀.PosDef := (mem_gelbrichMatrixSet.mp hX₀).1
        have hWpos : ∀ t, (W t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hWt t)).1
        have hVpos : ∀ t, (V t).PosDef := fun t ↦ (mem_gelbrichMatrixSet.mp (hVt t)).1
        refine ⟨exogProductMeasure (multivariateGaussian 0 X₀)
          (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t)),
          ⟨_, _, _,
            (multivariateGaussian_mem_gelbrichAmbiguitySet_iff hX₀pos ε ρ₀).mpr hX₀,
            fun t ↦ (multivariateGaussian_mem_gelbrichAmbiguitySet_iff (hWpos t) ε (ρw t)).mpr
              (hWt t),
            fun t ↦ (multivariateGaussian_mem_gelbrichAmbiguitySet_iff (hVpos t) ε (ρv t)).mpr
              (hVt t),
            rfl⟩, ?_⟩
        have hm₀ : ∫ x, x ∂(multivariateGaussian 0 X₀) = 0 := integral_id_multivariateGaussian
        have hmw : ∀ t, ∫ x, x ∂(multivariateGaussian 0 (W t)) = 0 :=
          fun _ ↦ integral_id_multivariateGaussian
        have hmv : ∀ t, ∫ x, x ∂(multivariateGaussian 0 (V t)) = 0 :=
          fun _ ↦ integral_id_multivariateGaussian
        have hg₀ : MemLp id 2 (multivariateGaussian 0 X₀) := IsGaussian.memLp_two_id
        have hgw : ∀ t, MemLp id 2 (multivariateGaussian 0 (W t)) :=
          fun _ ↦ IsGaussian.memLp_two_id
        have hgv : ∀ t, MemLp id 2 (multivariateGaussian 0 (V t)) :=
          fun _ ↦ IsGaussian.memLp_two_id
        rw [expectedCostENNReal_purifiedAffinePolicy plant Q R hQ hRpsd hU q
          hg₀ hgw hgv hm₀ hmw hmv]
        simp [TauCeti.Probability.covMatrix_multivariateGaussian 0 hX₀pos.posSemidef,
          TauCeti.Probability.covMatrix_multivariateGaussian 0 (hWpos _).posSemidef,
          TauCeti.Probability.covMatrix_multivariateGaussian 0 (hVpos _).posSemidef]
    rw [hSetEq]
    exact sSup_ofReal_image (bddAbove_traceObjective_covSets plant Q R hQ hRpsd hRW hRV U q)
  have hInnerNN : ∀ U ∈ causalLinSubmodule T m p,
      ∀ q : EuclideanSpace ℝ (Fin T × Fin m), 0 ≤ innerReal U q := by
    intro U _ q
    let Smat : Set ℝ := { c : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
      ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, c = traceObjective plant Q R U q Wmat Vmat }
    change 0 ≤ sSup Smat
    rcases Smat.eq_empty_or_nonempty with hemp | ⟨c₀, hc₀⟩
    · rw [hemp, Real.sSup_empty]
    · obtain ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩ := hc₀
      exact (traceObjective_nonneg plant Q R hQ hRpsd U q
        (posDef_of_mem_covMatrixSetW hWmat).posSemidef
        (posDef_of_mem_covMatrixSetV hVmat).posSemidef).trans
        (le_csSup (bddAbove_traceObjective_covSets plant Q R hQ hRpsd hRW hRV U q)
          ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩)
  let outerSet : Set ℝ := { val : ℝ | ∃ U ∈ causalLinSubmodule T m p,
    ∃ q : EuclideanSpace ℝ (Fin T × Fin m), val = innerReal U q }
  have hOuterEq : { val : ℝ≥0∞ | ∃ U ∈ causalLinSubmodule T m p,
      ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
        val = sSup { c : ℝ≥0∞ |
          ∃ P ∈ productGelbrichSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
            c = expectedCostENNReal plant Q R P (purifiedAffinePolicy plant U q) } } =
      ENNReal.ofReal '' outerSet := by
    ext val; simp only [Set.mem_ofPred_eq, Set.mem_image, outerSet]
    constructor
    · rintro ⟨U, hU, q, rfl⟩
      exact ⟨innerReal U q, ⟨U, hU, q, rfl⟩, (hInnerEq U hU q).symm⟩
    · rintro ⟨r, ⟨U, hU, q, rfl⟩, rfl⟩
      exact ⟨U, hU, q, (hInnerEq U hU q).symm⟩
  rw [upperBoundValueENNReal_def, traceUpperValue_def, hOuterEq]
  exact sInf_ofReal_image ⟨innerReal 0 0, ⟨0, (causalLinSubmodule T m p).zero_mem, 0, rfl⟩⟩
    fun _ ⟨U, hU, q, hc⟩ ↦ hc ▸ hInnerNN U hU q

end UpperBoundEquivalence

section InnerLQGProjectionAndLowerBound

variable {T d m p : ℕ}

private def weightedMatrixEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₁ ℝ) (S : Matrix ι₂ ι₂ ℝ) (hM : M.PosDef) (hS : S.PosDef) :
    Matrix ι₁ ι₂ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι₁ × ι₂) where
  toFun U := WithLp.toLp 2 fun x : ι₁ × ι₂ ↦ (CFC.sqrt M * U * CFC.sqrt S) x.1 x.2
  invFun z := (CFC.sqrt M)⁻¹ * (Matrix.of fun i j ↦ z (i, j)) * (CFC.sqrt S)⁻¹
  left_inv U := by
    have hRM : (CFC.sqrt M).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg M, hM.isStrictlyPositive.isUnit_cfcSqrt M⟩
    have hRS : (CFC.sqrt S).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg S, hS.isStrictlyPositive.isUnit_cfcSqrt S⟩
    have hMinv : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRM.det_pos.ne')
    have hSinv : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRS.det_pos.ne')
    have hof : (Matrix.of fun i j ↦ (CFC.sqrt M * U * CFC.sqrt S) i j) =
        CFC.sqrt M * U * CFC.sqrt S := by ext i j; rfl
    change (CFC.sqrt M)⁻¹ * (Matrix.of fun i j ↦ (CFC.sqrt M * U * CFC.sqrt S) i j) *
      (CFC.sqrt S)⁻¹ = U
    rw [hof]
    calc (CFC.sqrt M)⁻¹ * (CFC.sqrt M * U * CFC.sqrt S) * (CFC.sqrt S)⁻¹
        = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * U * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = U := by rw [hMinv, hSinv, Matrix.one_mul, Matrix.mul_one]
  right_inv z := by
    have hRM : (CFC.sqrt M).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg M, hM.isStrictlyPositive.isUnit_cfcSqrt M⟩
    have hRS : (CFC.sqrt S).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg S, hS.isStrictlyPositive.isUnit_cfcSqrt S⟩
    have hMinv : CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRM.det_pos.ne')
    have hSinv : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRS.det_pos.ne')
    ext ⟨i, j⟩
    have hmul : CFC.sqrt M * ((CFC.sqrt M)⁻¹ * (Matrix.of fun a b ↦ z (a, b)) *
        (CFC.sqrt S)⁻¹) * CFC.sqrt S = Matrix.of fun a b ↦ z (a, b) := by
      calc CFC.sqrt M * ((CFC.sqrt M)⁻¹ * (Matrix.of fun a b ↦ z (a, b)) *
            (CFC.sqrt S)⁻¹) * CFC.sqrt S
          = (CFC.sqrt M * (CFC.sqrt M)⁻¹) * (Matrix.of fun a b ↦ z (a, b)) *
              ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by simp only [Matrix.mul_assoc]
        _ = Matrix.of fun a b ↦ z (a, b) := by rw [hMinv, hSinv, Matrix.one_mul, Matrix.mul_one]
    change (CFC.sqrt M * ((CFC.sqrt M)⁻¹ * (Matrix.of fun a b ↦ z (a, b)) * (CFC.sqrt S)⁻¹) *
      CFC.sqrt S) i j = z (i, j)
    rw [hmul, Matrix.of_apply]
  map_add' U V := by ext ⟨i, j⟩; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c U := by ext ⟨i, j⟩; simp [Matrix.mul_smul, Matrix.smul_mul]

private lemma inner_weightedMatrixEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (M : Matrix ι₁ ι₁ ℝ) (S : Matrix ι₂ ι₂ ℝ)
    (hM : M.PosDef) (hS : S.PosDef) (U V : Matrix ι₁ ι₂ ℝ) :
    ⟪weightedMatrixEquiv M S hM hS U, weightedMatrixEquiv M S hM hS V⟫ =
      (M * U * S * Vᵀ).trace := by
  have hRM : (CFC.sqrt M)ᵀ = CFC.sqrt M :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hRS : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hMsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hSsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have h1 : ⟪weightedMatrixEquiv M S hM hS U, weightedMatrixEquiv M S hM hS V⟫ =
      ((CFC.sqrt M * U * CFC.sqrt S) * (CFC.sqrt M * V * CFC.sqrt S)ᵀ).trace := by
    change ∑ x : ι₁ × ι₂, (CFC.sqrt M * V * CFC.sqrt S) x.1 x.2 *
      (CFC.sqrt M * U * CFC.sqrt S) x.1 x.2 =
      ∑ i : ι₁, ∑ j : ι₂, (CFC.sqrt M * U * CFC.sqrt S) i j *
        (CFC.sqrt M * V * CFC.sqrt S) i j
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, hRM, hRS]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (CFC.sqrt M) _]
  simp only [Matrix.mul_assoc, hMsq]
  rw [← Matrix.mul_assoc (CFC.sqrt S), hSsq, Matrix.trace_mul_comm M _]
  simp only [Matrix.mul_assoc]

private lemma exists_kkt_solution_of_posDef
    (M : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
    (S : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)
    (B : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (hM : M.PosDef) (hS : S.PosDef) :
    ∃ Uopt ∈ causalLinSubmodule T m p, M * Uopt * S + B ∈ strictUpperSubmodule T m p := by
  let Φ := weightedMatrixEquiv M S hM hS
  let K : Submodule ℝ (EuclideanSpace ℝ ((Fin T × Fin m) × (Fin T × Fin p))) :=
    (causalLinSubmodule T m p).map Φ.toLinearMap
  let y₀ := Φ (-M⁻¹ * B * S⁻¹)
  let p₀ := K.starProjection y₀
  obtain ⟨Uopt, hUopt, hp₀⟩ := Submodule.mem_map.mp (K.starProjection_apply_mem y₀)
  refine ⟨Uopt, hUopt, (strictUpperSubmodule_eq_orthogonal (T := T) (m := m) (p := p)
    (M * Uopt * S + B)).mpr fun U hU ↦ ?_⟩
  have horth := (Submodule.mem_orthogonal K (y₀ - p₀)).mp
    (K.sub_starProjection_mem_orthogonal y₀) (Φ U) (Submodule.mem_map_of_mem hU)
  have hsub : y₀ - p₀ = Φ (-M⁻¹ * B * S⁻¹ - Uopt) := by
    have hp₀' : Φ Uopt = p₀ := hp₀
    rw [← hp₀', ← map_sub]
  rw [hsub, inner_weightedMatrixEquiv] at horth
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hMtr : Mᵀ = M := hM.isHermitian.eq
  have hStr : Sᵀ = S := hS.isHermitian.eq
  have hcalc : (M * U * S * (-M⁻¹ * B * S⁻¹ - Uopt)ᵀ).trace =
      - (U * (M * Uopt * S + B)ᵀ).trace := by
    have h1 : S * (-M⁻¹ * B * S⁻¹ - Uopt)ᵀ * M = -Bᵀ - S * Uoptᵀ * M := by
      have hMinv_tr : (M⁻¹)ᵀ = M⁻¹ := hM.inv.isHermitian.eq
      have hSinv_tr : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.eq
      calc S * (-M⁻¹ * B * S⁻¹ - Uopt)ᵀ * M
          = S * (-(S⁻¹)ᵀ * Bᵀ * (M⁻¹)ᵀ - Uoptᵀ) * M := by
              simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
                Matrix.neg_mul, Matrix.mul_assoc]
        _ = S * (-S⁻¹ * Bᵀ * M⁻¹ - Uoptᵀ) * M := by rw [hMinv_tr, hSinv_tr]
        _ = -(S * S⁻¹) * Bᵀ * (M⁻¹ * M) - S * Uoptᵀ * M := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_assoc]
        _ = -Bᵀ - S * Uoptᵀ * M := by
              rw [hSinv, hMinv, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one]
    have h2 : (M * U * S * (-M⁻¹ * B * S⁻¹ - Uopt)ᵀ).trace =
        (U * (S * (-M⁻¹ * B * S⁻¹ - Uopt)ᵀ * M)).trace := by
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm M _]
      simp only [Matrix.mul_assoc]
    rw [h2, h1]
    have h3 : (M * Uopt * S + B)ᵀ = S * Uoptᵀ * M + Bᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hMtr, hStr,
        Matrix.mul_assoc]
    rw [h3, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg,
      Matrix.trace_add]
    ring
  linarith [horth, hcalc]

private lemma trace_quad_expansion (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ} (hW : Wmat.IsHermitian)
    (V : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ)
    (Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    let B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
    (traceMatrixF1 plant Q R V * Wmat).trace + (traceMatrixF2 plant Q R V * Vmat).trace =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
        (Vᵀ * M * V * S).trace + 2 * (Vᵀ * B).trace := by
  intro M S B
  have hQtr : (stackedQ Q)ᵀ = stackedQ Q := (posSemidef_stackedQ hQ).isHermitian.eq
  have hWtr : Wmatᵀ = Wmat := hW.eq
  have h1 : ((stackedD plant)ᵀ * Vᵀ * stackedR R * V * stackedD plant * Wmat).trace =
      (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
    calc ((stackedD plant)ᵀ * Vᵀ * stackedR R * V * stackedD plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Vᵀ * stackedR R * V * stackedD plant * Wmat)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Vᵀ * stackedR R * V * stackedD plant * Wmat * (stackedD plant)ᵀ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
  have h2a : ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
      stackedG plant * Wmat).trace = (Vᵀ * B).trace := by
    calc ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedG plant * Wmat).trace
        = ((stackedD plant)ᵀ * (Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat)).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat *
            (stackedD plant)ᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Vᵀ * B).trace := by dsimp only [B]; simp only [Matrix.mul_assoc]
  have h2b : ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * V *
      stackedD plant * Wmat).trace = (Vᵀ * B).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQtr, hWtr, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Wmat _]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
    dsimp only [B]; simp only [Matrix.mul_assoc]
  have hF1 : (traceMatrixF1 plant Q R V * Wmat).trace =
      (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      2 * (Vᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
    have h2 : ((stackedH plant * V * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
        (stackedH plant * V * stackedD plant + stackedG plant) * Wmat).trace =
        (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        2 * (Vᵀ * B).trace + ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
      have hquadH : ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
          stackedH plant * V * stackedD plant * Wmat).trace =
          (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
            (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm (stackedD plant)ᵀ _]
        simp only [Matrix.mul_assoc]
      have hexp : ((stackedH plant * V * stackedD plant + stackedG plant)ᵀ * stackedQ Q *
          (stackedH plant * V * stackedD plant + stackedG plant) * Wmat).trace =
          ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedH plant * V * stackedD plant * Wmat).trace +
          ((stackedD plant)ᵀ * Vᵀ * (stackedH plant)ᵀ * stackedQ Q *
            stackedG plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedH plant * V *
            stackedD plant * Wmat).trace +
          ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
          Matrix.trace_add, Matrix.mul_assoc]
        ring
      rw [hexp, hquadH, h2a, h2b]; ring
    have hMsum : (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace =
        (Vᵀ * stackedR R * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
        (Vᵀ * ((stackedH plant)ᵀ * stackedQ Q * stackedH plant) * V *
          (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace := by
      simp only [M, traceMatrixM_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
        Matrix.mul_assoc]
    rw [traceMatrixF1_def, Matrix.add_mul, Matrix.trace_add, h1, h2, hMsum]
    ring
  have hF2 : (traceMatrixF2 plant Q R V * Vmat).trace = (Vᵀ * M * V * Vmat).trace := by
    rw [traceMatrixF2_def]
    simp only [M, traceMatrixM_def, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
      Matrix.mul_assoc]
  have hSsum : (Vᵀ * M * V * (stackedD plant * Wmat * (stackedD plant)ᵀ)).trace +
      (Vᵀ * M * V * Vmat).trace = (Vᵀ * M * V * S).trace := by
    simp only [S, Matrix.mul_add, Matrix.trace_add]
  linarith

private lemma traceObjective_sub_eq_of_mem_strictUpper (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.IsHermitian) (hV : Vmat.IsHermitian)
    {Uopt : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hUopt : Uopt ∈ causalLinSubmodule T m p)
    (hKKT : traceMatrixM plant Q R * Uopt *
        (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat) +
      (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ ∈
        strictUpperSubmodule T m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    traceObjective plant Q R U q Wmat Vmat =
      traceObjective plant Q R Uopt 0 Wmat Vmat +
        ((U - Uopt)ᵀ * M * (U - Uopt) * S).trace + ⟪q, M.toEuclideanLin q⟫ := by
  intro M S
  set B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
  have hMtr : Mᵀ = M := ((posSemidef_stackedR hR).add
    (posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedH plant))).isHermitian.eq
  have hWtr : Wmatᵀ = Wmat := hW.eq
  have hVtr : Vmatᵀ = Vmat := hV.eq
  have hStr : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hWtr, hVtr, Matrix.mul_assoc]
  have horth : ((U - Uopt) * (M * Uopt * S + B)ᵀ).trace = 0 :=
    trace_mul_transpose_eq_zero_of_mem_causalLin_of_mem_strictUpper
      ((causalLinSubmodule T m p).sub_mem hU hUopt) hKKT
  have horth' : ((U - Uopt)ᵀ * M * Uopt * S).trace + ((U - Uopt)ᵀ * B).trace = 0 := by
    have htr : ((U - Uopt) * (M * Uopt * S + B)ᵀ).trace =
        ((U - Uopt) * S * Uoptᵀ * M).trace + ((U - Uopt) * Bᵀ).trace := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hMtr, hStr,
        Matrix.mul_add, Matrix.trace_add]
      simp only [Matrix.mul_assoc]
    have ha : ((U - Uopt) * S * Uoptᵀ * M).trace = ((U - Uopt)ᵀ * M * Uopt * S).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hMtr, hStr]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (U - Uopt)ᵀ _]
      simp only [Matrix.mul_assoc]
    have hb : ((U - Uopt) * Bᵀ).trace = ((U - Uopt)ᵀ * B).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.trace_mul_comm B (U - Uopt)ᵀ]
    linarith
  set D := U - Uopt
  have hUeq : U = Uopt + D := (add_sub_cancel Uopt U).symm
  rw [traceObjective_def, traceObjective_def,
    trace_quad_expansion plant Q R hQ hW U Vmat,
    trace_quad_expansion plant Q R hQ hW Uopt Vmat, inner_zero_left, add_zero]
  have hsplit1 : ((Uopt + D)ᵀ * M * (Uopt + D) * S).trace =
      (Uoptᵀ * (M * (Uopt * S))).trace + 2 * (Dᵀ * (M * (Uopt * S))).trace +
        (Dᵀ * (M * (D * S))).trace := by
    have hcross : (Uoptᵀ * (M * (D * S))).trace = (Dᵀ * (M * (Uopt * S))).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hMtr, hStr]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm S _]
      simp only [Matrix.mul_assoc]
    rw [Matrix.transpose_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    linarith [hcross]
  have hsplit2 : ((Uopt + D)ᵀ * B).trace =
      (Uoptᵀ * B).trace + (Dᵀ * B).trace := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  have horth2 : 2 * (Dᵀ * (M * (Uopt * S))).trace + 2 * (Dᵀ * B).trace = 0 := by
    simp only [Matrix.mul_assoc] at horth' ⊢
    linarith
  rw [hUeq]
  change ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
      ((Uopt + D)ᵀ * M * (Uopt + D) * S).trace + 2 * ((Uopt + D)ᵀ * B).trace +
      ⟪q, M.toEuclideanLin q⟫ =
    ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace +
      (Uoptᵀ * M * Uopt * S).trace + 2 * (Uoptᵀ * B).trace +
      (Dᵀ * M * D * S).trace + ⟪q, M.toEuclideanLin q⟫
  rw [hsplit1, hsplit2]
  simp only [Matrix.mul_assoc]
  linarith

private lemma traceObjective_le_of_mem_strictUpper (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosSemidef) (hV : Vmat.PosSemidef)
    {Uopt : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hUopt : Uopt ∈ causalLinSubmodule T m p)
    (hKKT : traceMatrixM plant Q R * Uopt *
        (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat) +
      (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ ∈
        strictUpperSubmodule T m p)
    {U : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ} (hU : U ∈ causalLinSubmodule T m p)
    (q : EuclideanSpace ℝ (Fin T × Fin m)) :
    traceObjective plant Q R Uopt 0 Wmat Vmat ≤ traceObjective plant Q R U q Wmat Vmat := by
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  rw [traceObjective_sub_eq_of_mem_strictUpper plant Q R hQ hRpsd
    hW.isHermitian hV.isHermitian hUopt hKKT hU q]
  have hM : (traceMatrixM plant Q R).PosSemidef := (posDef_traceMatrixM plant Q R hQ hR).posSemidef
  have hDWD : (stackedD plant * Wmat * (stackedD plant)ᵀ).PosSemidef := by
    simpa [Matrix.transpose_transpose] using
      posSemidef_conj_transpose hW (stackedD (T := T) plant)ᵀ
  have hS : (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat).PosSemidef := hDWD.add hV
  have h1 := trace_mul_nonneg_of_posSemidef (posSemidef_conj_transpose hM (U - Uopt)) hS
  have h2 := inner_toEuclideanLin_nonneg_of_posSemidef hM q
  linarith

private lemma traceObjective_eq_sub_of_mem_strictUpper (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.IsHermitian) (hV : Vmat.IsHermitian)
    {Uopt : Matrix (Fin T × Fin m) (Fin T × Fin p) ℝ}
    (hUopt : Uopt ∈ causalLinSubmodule T m p)
    (hKKT : traceMatrixM plant Q R * Uopt *
        (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat) +
      (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ ∈
        strictUpperSubmodule T m p) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    traceObjective plant Q R Uopt 0 Wmat Vmat =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
        (Uoptᵀ * M * Uopt * S).trace := by
  intro M S
  have h0 := traceObjective_sub_eq_of_mem_strictUpper plant Q R hQ hR hW hV hUopt hKKT
    (causalLinSubmodule T m p).zero_mem 0
  have h0val : traceObjective plant Q R 0 0 Wmat Vmat =
      ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
    simp [traceObjective_def, traceMatrixF1_def, traceMatrixF2_def]
  rw [h0val] at h0
  simp only [zero_sub, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    inner_zero_left, add_zero] at h0
  linarith

/-- KKT optimality condition for the inner LQG problem at positive-definite `(Wmat, Vmat)`. -/
theorem exists_kkt_multiplier_of_posDef (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {Wmat : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ}
    {Vmat : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ}
    (hW : Wmat.PosDef) (hV : Vmat.PosDef) :
    let M := traceMatrixM plant Q R
    let S := stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat
    let B := (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ
    ∃ Uopt ∈ causalLinSubmodule T m p,
      M * Uopt * S + B ∈ strictUpperSubmodule T m p ∧
      (∀ U ∈ causalLinSubmodule T m p, ∀ q : EuclideanSpace ℝ (Fin T × Fin m),
        traceObjective plant Q R Uopt 0 Wmat Vmat ≤ traceObjective plant Q R U q Wmat Vmat) ∧
      (∃ Γ ∈ strictUpperSubmodule T m p,
        M * Uopt * S + B + (1 / 2 : ℝ) • Γ = 0 ∧
        traceObjective plant Q R Uopt 0 Wmat Vmat =
          ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace -
            (M⁻¹ * (B + (1 / 2 : ℝ) • Γ) * S⁻¹ * (B + (1 / 2 : ℝ) • Γ)ᵀ).trace) := by
  intro M S B
  have hM : M.PosDef := posDef_traceMatrixM plant Q R hQ hR
  have hDWD : (stackedD plant * Wmat * (stackedD plant)ᵀ).PosSemidef := by
    simpa [Matrix.transpose_transpose] using
      posSemidef_conj_transpose hW.posSemidef (stackedD (T := T) plant)ᵀ
  have hS : S.PosDef := by
    have h := hV.add_posSemidef hDWD
    rwa [add_comm Vmat _] at h
  obtain ⟨Uopt, hUopt, hKKT⟩ := exists_kkt_solution_of_posDef M S B hM hS
  refine ⟨Uopt, hUopt, hKKT, fun U hU q ↦
    traceObjective_le_of_mem_strictUpper plant Q R hQ hR hW.posSemidef hV.posSemidef
      hUopt hKKT hU q, ?_⟩
  refine ⟨(-2 : ℝ) • (M * Uopt * S + B), (strictUpperSubmodule T m p).smul_mem (-2) hKKT, ?_, ?_⟩
  · rw [smul_smul, show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, neg_one_smul]; abel
  · have hBΓ : B + (1 / 2 : ℝ) • ((-2 : ℝ) • (M * Uopt * S + B)) = -(M * Uopt * S) := by
      rw [smul_smul, show (1 / 2 : ℝ) * (-2 : ℝ) = -1 by norm_num, neg_one_smul]; abel
    rw [hBΓ, traceObjective_eq_sub_of_mem_strictUpper plant Q R hQ (fun t ↦ (hR t).posSemidef)
      hW.isHermitian hV.isHermitian hUopt hKKT]
    congr 1
    have hMinv : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
    have hSinv : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hMtr : Mᵀ = M := hM.isHermitian.eq
    have hStr : Sᵀ = S := hS.isHermitian.eq
    have hcalc : M⁻¹ * (-(M * Uopt * S)) * S⁻¹ * (-(M * Uopt * S))ᵀ = Uopt * S * Uoptᵀ * M := by
      rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, hMtr, hStr]
      calc M⁻¹ * (-(M * Uopt * S)) * S⁻¹ * (-(S * (Uoptᵀ * M)))
          = (M⁻¹ * M) * Uopt * (S * S⁻¹) * (S * (Uoptᵀ * M)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = Uopt * S * Uoptᵀ * M := by
              rw [hMinv, hSinv, Matrix.one_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    dsimp only [M, S] at hcalc ⊢
    rw [hcalc]
    have hcomm := Matrix.trace_mul_comm (Uoptᵀ * traceMatrixM plant Q R)
      (Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat))
    simpa only [Matrix.mul_assoc] using hcomm

private lemma posDef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have : Fintype ι₁ := Fintype.ofFinite ι₁
  have : Fintype ι₂ := Fintype.ofFinite ι₂
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hB.isHermitian, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ B *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [hquad]
  rcases ne_or_eq (x ∘ Sum.inl) 0 with h1 | h1 <;>
    rcases ne_or_eq (x ∘ Sum.inr) 0 with h2 | h2
  · exact add_pos (hA.dotProduct_mulVec_pos h1) (hB.dotProduct_mulVec_pos h2)
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hB.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hB.dotProduct_mulVec_pos h2)
  · exfalso; apply hx; ext α; rcases α with i | j
    · exact congrFun h1 i
    · exact congrFun h2 j

private lemma hasLaw_exogStackCLM_gaussian
    {X₀ : Matrix (Fin d) (Fin d) ℝ} (hX₀ : X₀.PosDef)
    {W : Fin T → Matrix (Fin d) (Fin d) ℝ} (hW : ∀ t, (W t).PosDef)
    {V : Fin T → Matrix (Fin p) (Fin p) ℝ} (hV : ∀ t, (V t).PosDef) :
    HasLaw (exogStackCLM T d p)
      (multivariateGaussian 0 (Matrix.fromBlocks (stackedCovW X₀ W) 0 0 (stackedCovV V)))
      (exogProductMeasure (multivariateGaussian 0 X₀)
        (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t))) := by
  let P₀ := multivariateGaussian 0 X₀
  let Pw := fun t ↦ multivariateGaussian 0 (W t)
  let Pv := fun t ↦ multivariateGaussian 0 (V t)
  let Γ := Matrix.fromBlocks (stackedCovW X₀ W) 0 0 (stackedCovV V)
  have hΓ : Γ.PosDef := posDef_fromBlocks_zero (posDef_stackedCovW hX₀ hW) (posDef_stackedCovV hV)
  refine ⟨(exogStackCLM T d p).continuous.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun; ext z
  rw [charFun_apply, integral_map (exogStackCLM T d p).continuous.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop)), charFun_multivariateGaussian hΓ.posSemidef z]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ z (Sum.inl (0, i))
  let zw : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl (t.succ, i))
  let zv : Fin T → EuclideanSpace ℝ (Fin p) := fun t ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr (t, i))
  have hinner : ∀ ω : ExogSpace T d p,
      ⟪exogStackCLM T d p ω, z⟫ =
        ⟪ω.1, z₀⟫ + (∑ t : Fin T, ⟪ω.2.1 t, zw t⟫) + ∑ t : Fin T, ⟪ω.2.2 t, zv t⟫ := fun ω ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_succ, exogStackCLM_inl_zero, exogStackCLM_inl_succ,
      exogStackCLM_inr, z₀, zw, zv]
  have hexp : ∀ ω : ExogSpace T d p,
      Complex.exp (↑⟪exogStackCLM T d p ω, z⟫ * Complex.I) =
        Complex.exp (↑⟪ω.1, z₀⟫ * Complex.I) *
          ((∏ t : Fin T, Complex.exp (↑⟪ω.2.1 t, zw t⟫ * Complex.I)) *
            (∏ t : Fin T, Complex.exp (↑⟪ω.2.2 t, zv t⟫ * Complex.I))) := fun ω ↦ by
    rw [hinner ω]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul,
      Complex.exp_add, Complex.exp_sum, mul_assoc]
  simp_rw [hexp]
  change ∫ ω : ExogSpace T d p, Complex.exp (↑⟪ω.1, z₀⟫ * Complex.I) *
      ((∏ t : Fin T, Complex.exp (↑⟪ω.2.1 t, zw t⟫ * Complex.I)) *
        (∏ t : Fin T, Complex.exp (↑⟪ω.2.2 t, zv t⟫ * Complex.I)))
      ∂(P₀.prod ((Measure.pi Pw).prod (Measure.pi Pv))) = _
  rw [integral_prod_mul (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪x, z₀⟫ * Complex.I))
      (fun y : (Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → EuclideanSpace ℝ (Fin p)) ↦
        (∏ t : Fin T, Complex.exp (↑⟪y.1 t, zw t⟫ * Complex.I)) *
          (∏ t : Fin T, Complex.exp (↑⟪y.2 t, zv t⟫ * Complex.I))),
    integral_prod_mul
      (fun f : Fin T → EuclideanSpace ℝ (Fin d) ↦
        ∏ t : Fin T, Complex.exp (↑⟪f t, zw t⟫ * Complex.I))
      (fun g : Fin T → EuclideanSpace ℝ (Fin p) ↦
        ∏ t : Fin T, Complex.exp (↑⟪g t, zv t⟫ * Complex.I)),
    integral_fintype_prod_eq_prod (μ := Pw) (f := fun t x ↦ Complex.exp (↑⟪x, zw t⟫ * Complex.I)),
    integral_fintype_prod_eq_prod (μ := Pv) (f := fun t y ↦ Complex.exp (↑⟪y, zv t⟫ * Complex.I))]
  have hcf₀ : (∫ x, Complex.exp (↑⟪x, z₀⟫ * Complex.I) ∂P₀) =
      Complex.exp (-↑(z₀.ofLp ⬝ᵥ X₀ *ᵥ z₀.ofLp) / 2) := by
    simpa [P₀, charFun_apply, neg_div] using
      charFun_multivariateGaussian (μ := 0) hX₀.posSemidef z₀
  have hcfw : ∀ t : Fin T, (∫ x, Complex.exp (↑⟪x, zw t⟫ * Complex.I) ∂(Pw t)) =
      Complex.exp (-↑((zw t).ofLp ⬝ᵥ W t *ᵥ (zw t).ofLp) / 2) := fun t ↦ by
    simpa [Pw, charFun_apply, neg_div] using
      charFun_multivariateGaussian (μ := 0) (hW t).posSemidef (zw t)
  have hcfv : ∀ t : Fin T, (∫ y, Complex.exp (↑⟪y, zv t⟫ * Complex.I) ∂(Pv t)) =
      Complex.exp (-↑((zv t).ofLp ⬝ᵥ V t *ᵥ (zv t).ofLp) / 2) := fun t ↦ by
    simpa [Pv, charFun_apply, neg_div] using
      charFun_multivariateGaussian (μ := 0) (hV t).posSemidef (zv t)
  rw [hcf₀]
  simp_rw [hcfw, hcfv, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hWquad : (∑ a : Fin (T + 1) × Fin d, z.ofLp (Sum.inl a) *
      ∑ b : Fin (T + 1) × Fin d, stackedCovW X₀ W a b * z.ofLp (Sum.inl b)) =
      z₀.ofLp ⬝ᵥ X₀ *ᵥ z₀.ofLp + ∑ t : Fin T, (zw t).ofLp ⬝ᵥ W t *ᵥ (zw t).ofLp := by
    have hdiag : ∀ t : Fin (T + 1), ∀ i : Fin d,
        (∑ s : Fin (T + 1), ∑ j : Fin d,
          stackedCovW X₀ W (t, i) (s, j) * z.ofLp (Sum.inl (s, j))) =
        ∑ j : Fin d, stackedCovW X₀ W (t, i) (t, j) * z.ofLp (Sum.inl (t, j)) := fun t i ↦ by
      rw [Finset.sum_eq_single t]
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : stackedCovW X₀ W (t, i) (s, j) = 0 := by simp [stackedCovW_apply, hst.symm]
        rw [h0, zero_mul]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    simp only [Fintype.sum_prod_type]
    simp_rw [hdiag]
    rw [Fin.sum_univ_succ]
    simp only [stackedCovW_apply, ↓reduceIte]
    rfl
  have hVquad : (∑ a : Fin T × Fin p, z.ofLp (Sum.inr a) *
      ∑ b : Fin T × Fin p, stackedCovV V a b * z.ofLp (Sum.inr b)) =
      ∑ t : Fin T, (zv t).ofLp ⬝ᵥ V t *ᵥ (zv t).ofLp := by
    have hcollapse : ∀ t : Fin T, ∀ i : Fin p,
        (∑ s : Fin T, ∑ j : Fin p, if t = s then V t i j * z.ofLp (Sum.inr (s, j)) else 0) =
        ∑ j : Fin p, V t i j * z.ofLp (Sum.inr (t, j)) := fun t i ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    simp only [Fintype.sum_prod_type, stackedCovV_apply, ite_mul, zero_mul]
    simp_rw [hcollapse]
    rfl
  have hquad : z.ofLp ⬝ᵥ Γ *ᵥ z.ofLp =
      z₀.ofLp ⬝ᵥ X₀ *ᵥ z₀.ofLp + (∑ t : Fin T, (zw t).ofLp ⬝ᵥ W t *ᵥ (zw t).ofLp) +
        ∑ t : Fin T, (zv t).ofLp ⬝ᵥ V t *ᵥ (zv t).ofLp := by
    change (∑ α, z.ofLp α * ∑ β, Γ α β * z.ofLp β) = _
    simp_rw [Fintype.sum_sum_type, Γ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [hWquad, hVquad]
  rw [hquad]
  simp only [Complex.ofReal_add, Complex.ofReal_sum, div_eq_mul_inv]
  simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  ring

private lemma posDef_eigenvalue_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : EuclideanSpace ℝ ι, δ * ‖u‖ ^ 2 ≤ ⟪u, A.toEuclideanLin u⟫ := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let b := Matrix.IsHermitian.eigenvectorBasis hA.isHermitian
    let ev := Matrix.IsHermitian.eigenvalues hA.isHermitian
    refine ⟨Finset.inf' Finset.univ hne (fun i ↦ ev i), ?_, fun u ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hA.eigenvalues_pos i
    · have hu : u = ∑ j, ⟪b j, u⟫ • b j := by
        simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr u).symm
      have hquad : ⟪u, A.toEuclideanLin u⟫ = ∑ j, ev j * ‖⟪b j, u⟫‖ ^ 2 := by
        conv_lhs => rw [hu]
        exact Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hA.isHermitian _
      have hnorm : ∑ j, ‖⟪b j, u⟫‖ ^ 2 = ‖u‖ ^ 2 := by
        simpa [real_inner_comm] using b.sum_sq_norm_inner_right u
      rw [hquad, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hne
    exact ⟨1, one_pos, fun u ↦ by simp [Subsingleton.elim u 0]⟩

private lemma inner_toEuclideanLin_eq_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) (y : EuclideanSpace ℝ ι₂) (x : EuclideanSpace ℝ ι₁) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪y, Aᵀ.toEuclideanLin x⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  exact real_inner_comm _ _

private def fromCols' {ι κ₁ κ₂ : Type*} (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ) :
    Matrix ι (κ₁ ⊕ κ₂) ℝ := Matrix.of fun i ↦ Sum.elim (A i) (B i)

@[simp] private lemma fromCols'_inl {ι κ₁ κ₂ : Type*} (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    (i : ι) (j : κ₁) : fromCols' A B i (Sum.inl j) = A i j := rfl

@[simp] private lemma fromCols'_inr {ι κ₁ κ₂ : Type*} (A : Matrix ι κ₁ ℝ) (B : Matrix ι κ₂ ℝ)
    (i : ι) (j : κ₂) : fromCols' A B i (Sum.inr j) = B i j := rfl

/-- Global inner-LQG optimality of `purifiedAffinePolicy plant Uopt 0` over ALL causal measurable
policies `pol` when the exogenous noise is Gaussian with positive-definite covariances
`(X₀, W, V)`. -/
theorem exists_optimal_purifiedAffinePolicy_of_gaussian (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    {X₀ : Matrix (Fin d) (Fin d) ℝ} (hX₀ : X₀.PosDef)
    {W : Fin T → Matrix (Fin d) (Fin d) ℝ} (hW : ∀ t, (W t).PosDef)
    {V : Fin T → Matrix (Fin p) (Fin p) ℝ} (hV : ∀ t, (V t).PosDef) :
    ∃ Uopt ∈ causalLinSubmodule T m p,
      (∀ U ∈ causalLinSubmodule T m p, ∀ q : EuclideanSpace ℝ (Fin T × Fin m),
        traceObjective plant Q R Uopt 0 (stackedCovW X₀ W) (stackedCovV V) ≤
          traceObjective plant Q R U q (stackedCovW X₀ W) (stackedCovV V)) ∧
      (∀ pol : CausalPolicyFn T p m, IsCausalPolicy pol →
        ENNReal.ofReal (traceObjective plant Q R Uopt 0 (stackedCovW X₀ W) (stackedCovV V)) ≤
          expectedCostENNReal plant Q R
            (exogProductMeasure (multivariateGaussian 0 X₀)
              (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t)))
            pol) := by
  let P := exogProductMeasure (multivariateGaussian 0 X₀)
    (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t))
  let Wmat := stackedCovW X₀ W
  let Vmat := stackedCovV V
  change ∃ Uopt ∈ causalLinSubmodule T m p,
    (∀ U ∈ causalLinSubmodule T m p, ∀ q : EuclideanSpace ℝ (Fin T × Fin m),
      traceObjective plant Q R Uopt 0 Wmat Vmat ≤ traceObjective plant Q R U q Wmat Vmat) ∧
    (∀ pol : CausalPolicyFn T p m, IsCausalPolicy pol →
      ENNReal.ofReal (traceObjective plant Q R Uopt 0 Wmat Vmat) ≤
        expectedCostENNReal plant Q R P pol)
  have hWmat : Wmat.PosDef := posDef_stackedCovW hX₀ hW
  have hVmat : Vmat.PosDef := posDef_stackedCovV hV
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  obtain ⟨Uopt, hUopt, hKKT, hAlg, _⟩ := exists_kkt_multiplier_of_posDef plant Q R hQ hR hWmat hVmat
  refine ⟨Uopt, hUopt, hAlg, fun pol hpol ↦ ?_⟩
  by_cases htop : expectedCostENNReal plant Q R P pol = ⊤
  · rw [htop]; exact le_top
  have hmeas_tc : AEStronglyMeasurable (trajCost plant Q R pol) P :=
    (trajCost_measurable plant Q R pol hpol).aestronglyMeasurable
  have hnn_tc : ∀ᵐ ω ∂P, 0 ≤ trajCost plant Q R pol ω :=
    .of_forall fun ω ↦ trajCost_nonneg plant Q R hQ hRpsd pol ω
  have hint : Integrable (trajCost plant Q R pol) P :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_tc hnn_tc).1 htop
  rw [expectedCostENNReal_eq_ofReal_integral plant Q R hQ hRpsd P pol hint]
  refine ENNReal.ofReal_le_ofReal ?_
  set M := traceMatrixM plant Q R
  have hM : M.PosDef := posDef_traceMatrixM plant Q R hQ hR
  obtain ⟨δ, hδpos, hδ⟩ := posDef_eigenvalue_lower_bound (posDef_stackedR hR)
  let uCl : ExogSpace T d p → EuclideanSpace ℝ (Fin T × Fin m) :=
    fun ω ↦ stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2)
  have huCl_meas : Measurable uCl :=
    (stackInput (T := T) (m := m)).toLinearMap.continuous_of_finiteDimensional.measurable.comp
      (clInput_measurable_prod plant pol hpol)
  have huCl_memLp : MemLp uCl 2 P := by
    rw [memLp_two_iff_integrable_sq_norm huCl_meas.aestronglyMeasurable]
    refine Integrable.mono' (hint.const_mul δ⁻¹) (huCl_meas.norm.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hqQ := inner_toEuclideanLin_nonneg_of_posSemidef (posSemidef_stackedQ hQ)
      (stackState (clState plant pol ω.1 ω.2.1 ω.2.2))
    have h1 := hδ (uCl ω)
    have h2 := trajCost_eq_stacked_cl plant Q R pol ω
    calc ‖uCl ω‖ ^ 2 = δ⁻¹ * (δ * ‖uCl ω‖ ^ 2) := by rw [inv_mul_cancel_left₀ hδpos.ne']
      _ ≤ δ⁻¹ * trajCost plant Q R pol ω :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδpos.le)
  have hStack_memLp : MemLp (exogStackCLM T d p) 2 P :=
    memLp_exogStackCLM (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 X₀))
      (fun t ↦ IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (W t)))
      (fun t ↦ IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (V t)))
  let ηMap : EuclideanSpace ℝ (ExogStackIdx T d p) →L[ℝ] EuclideanSpace ℝ (Fin T × Fin p) :=
    ((fromCols' (stackedD plant)
      (1 : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ)).toEuclideanLin).toContinuousLinearMap
  have hη_eq : ∀ ω : ExogSpace T d p,
      stackOutput (purifiedOutput plant ω.1 ω.2.1 ω.2.2) = ηMap (exogStackCLM T d p ω) := fun ω ↦ by
    rw [stackOutput_purified_eq]
    ext ⟨t, i⟩
    rw [PiLp.add_apply]
    change (∑ x, stackedD plant (t, i) x * (stackNoiseW ω.1 ω.2.1).ofLp x) +
        (stackNoiseV ω.2.2).ofLp (t, i) =
      ∑ x, fromCols' (stackedD plant) (1 : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) (t, i) x *
        (exogStackCLM T d p ω).ofLp x
    rw [Fintype.sum_sum_type]
    congr 1
    simp only [fromCols'_inr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hη_memLp : MemLp (fun ω ↦ stackOutput (purifiedOutput plant ω.1 ω.2.1 ω.2.2)) 2 P := by
    rw [show (fun ω : ExogSpace T d p ↦ stackOutput (purifiedOutput plant ω.1 ω.2.1 ω.2.2)) =
        ⇑ηMap ∘ ⇑(exogStackCLM T d p) from funext hη_eq]
    exact ηMap.comp_memLp' hStack_memLp
  let uStar : ExogSpace T d p → EuclideanSpace ℝ (Fin T × Fin m) :=
    fun ω ↦ Uopt.toEuclideanLin (stackOutput (purifiedOutput plant ω.1 ω.2.1 ω.2.2))
  let Δu : ExogSpace T d p → EuclideanSpace ℝ (Fin T × Fin m) := fun ω ↦ uCl ω - uStar ω
  have hΔu_memLp : MemLp Δu 2 P :=
    huCl_memLp.sub (Uopt.toEuclideanLin.toContinuousLinearMap.comp_memLp' hη_memLp)
  let ξMat : Matrix (Fin T × Fin m) (ExogStackIdx T d p) ℝ :=
    fromCols'
      (M * Uopt * stackedD plant + (stackedH plant)ᵀ * stackedQ Q * stackedG plant) (M * Uopt)
  let ξMap : EuclideanSpace ℝ (ExogStackIdx T d p) →L[ℝ] EuclideanSpace ℝ (Fin T × Fin m) :=
    (ξMat.toEuclideanLin).toContinuousLinearMap
  let ξ : ExogSpace T d p → EuclideanSpace ℝ (Fin T × Fin m) :=
    fun ω ↦ ξMap (exogStackCLM T d p ω)
  have hξ_memLp : MemLp ξ 2 P := ξMap.comp_memLp' hStack_memLp
  have hξ_eq : ∀ ω : ExogSpace T d p,
      ξ ω = M.toEuclideanLin (uStar ω) +
        ((stackedH plant)ᵀ * stackedQ Q * stackedG plant).toEuclideanLin
          (stackNoiseW ω.1 ω.2.1) := fun ω ↦ by
    have h1 : ξ ω = (M * Uopt).toEuclideanLin (ηMap (exogStackCLM T d p ω)) +
        ((stackedH plant)ᵀ * stackedQ Q * stackedG plant).toEuclideanLin
          (stackNoiseW ω.1 ω.2.1) := by
      ext ⟨t, i⟩
      rw [PiLp.add_apply]
      change (∑ x, ξMat (t, i) x * (exogStackCLM T d p ω).ofLp x) =
        (∑ x, (M * Uopt) (t, i) x *
          ∑ y, fromCols' (stackedD plant) (1 : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ) x y *
            (exogStackCLM T d p ω).ofLp y) +
        ∑ x, ((stackedH plant)ᵀ * stackedQ Q * stackedG plant) (t, i) x *
          (stackNoiseW ω.1 ω.2.1).ofLp x
      rw [Fintype.sum_sum_type]
      simp only [ξMat, fromCols'_inl, fromCols'_inr, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib, Fintype.sum_sum_type, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add]
      have hswap : (∑ x : Fin T × Fin p, (M * Uopt) (t, i) x *
          ∑ y : Fin (T + 1) × Fin d, stackedD plant x y * (exogStackCLM T d p ω).ofLp (Sum.inl y)) =
          ∑ y : Fin (T + 1) × Fin d, (M * Uopt * stackedD plant) (t, i) y *
            (exogStackCLM T d p ω).ofLp (Sum.inl y) := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hswap]
      have hL1 : (∑ x : Fin (T + 1) × Fin d, (M * Uopt * stackedD plant) (t, i) x *
          (exogStackCLM T d p ω).ofLp (Sum.inl x)) =
          ∑ x : Fin (T + 1) × Fin d, (M * Uopt * stackedD plant) (t, i) x *
            (stackNoiseW ω.1 ω.2.1).ofLp x := rfl
      have hL2 : (∑ x : Fin (T + 1) × Fin d,
          ((stackedH plant)ᵀ * stackedQ Q * stackedG plant) (t, i) x *
            (exogStackCLM T d p ω).ofLp (Sum.inl x)) =
          ∑ x : Fin (T + 1) × Fin d,
            ((stackedH plant)ᵀ * stackedQ Q * stackedG plant) (t, i) x *
              (stackNoiseW ω.1 ω.2.1).ofLp x := rfl
      have hR1 : (∑ x : Fin T × Fin p, (M * Uopt) (t, i) x *
          (exogStackCLM T d p ω).ofLp (Sum.inr x)) =
          ∑ x : Fin T × Fin p, (M * Uopt) (t, i) x * (stackNoiseV ω.2.2).ofLp x := rfl
      rw [hL1, hL2, hR1]
      ring
    rw [h1, ← hη_eq ω]
    simp only [uStar, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hsymR : (stackedR R).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (posSemidef_stackedR hRpsd).isHermitian
  have hsymQ : (stackedQ Q).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (posSemidef_stackedQ hQ).isHermitian
  have hpointwise : ∀ ω : ExogSpace T d p,
      trajCost plant Q R pol ω =
        trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω +
          (2 : ℝ) * ⟪Δu ω, ξ ω⟫ + ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫ := fun ω ↦ by
    have hu_eq : stackInput (clInput plant pol ω.1 ω.2.1 ω.2.2) = uStar ω + Δu ω :=
      (add_sub_cancel (uStar ω) (uCl ω)).symm
    have hx_cl : stackState (clState plant pol ω.1 ω.2.1 ω.2.2) =
        (stackedH plant).toEuclideanLin (uCl ω) +
          (stackedG plant).toEuclideanLin (stackNoiseW ω.1 ω.2.1) := by
      rw [clState_eq_olState, stackState_olState_eq]
    have hx_star : stackState (clState plant (purifiedAffinePolicy plant Uopt 0) ω.1 ω.2.1 ω.2.2) =
        (stackedH plant).toEuclideanLin (uStar ω) +
          (stackedG plant).toEuclideanLin (stackNoiseW ω.1 ω.2.1) := by
      rw [clState_eq_olState, stackState_olState_eq,
        stackInput_clInput_purifiedAffinePolicy plant hUopt 0 ω.1 ω.2.1 ω.2.2, add_zero]
    have hx_split : stackState (clState plant pol ω.1 ω.2.1 ω.2.2) =
        stackState (clState plant (purifiedAffinePolicy plant Uopt 0) ω.1 ω.2.1 ω.2.2) +
          (stackedH plant).toEuclideanLin (Δu ω) := by
      rw [hx_cl, hx_star, show uCl ω = uStar ω + Δu ω from (add_sub_cancel (uStar ω) (uCl ω)).symm,
        map_add]
      abel
    have hu_star_eq :
        stackInput (clInput plant (purifiedAffinePolicy plant Uopt 0) ω.1 ω.2.1 ω.2.2) =
        uStar ω := by
      rw [stackInput_clInput_purifiedAffinePolicy plant hUopt 0 ω.1 ω.2.1 ω.2.2, add_zero]
    rw [trajCost_eq_stacked_cl, trajCost_eq_stacked_cl, hu_star_eq, hu_eq, hx_split]
    simp only [map_add, inner_add_left, inner_add_right]
    have hRcross : ⟪Δu ω, (stackedR R).toEuclideanLin (uStar ω)⟫ =
        ⟪uStar ω, (stackedR R).toEuclideanLin (Δu ω)⟫ :=
      (real_inner_comm _ _).trans (hsymR (uStar ω) (Δu ω))
    have hQcross : ⟪(stackedH plant).toEuclideanLin (Δu ω),
        (stackedQ Q).toEuclideanLin
          (stackState (clState plant (purifiedAffinePolicy plant Uopt 0) ω.1 ω.2.1 ω.2.2))⟫ =
        ⟪stackState (clState plant (purifiedAffinePolicy plant Uopt 0) ω.1 ω.2.1 ω.2.2),
          (stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin (Δu ω))⟫ :=
      (real_inner_comm _ _).trans (hsymQ _ _)
    have hMΔ : ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫ =
        ⟪Δu ω, (stackedR R).toEuclideanLin (Δu ω)⟫ +
          ⟪(stackedH plant).toEuclideanLin (Δu ω),
            (stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin (Δu ω))⟫ := by
      dsimp only [M]
      rw [traceMatrixM_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
        Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        ← inner_toEuclideanLin_eq_transpose (stackedH plant) (Δu ω)]
      congr 1; exact real_inner_comm _ _
    have hξΔ : ⟪Δu ω, ξ ω⟫ =
        ⟪Δu ω, (stackedR R).toEuclideanLin (uStar ω)⟫ +
          ⟪(stackedH plant).toEuclideanLin (Δu ω),
            (stackedQ Q).toEuclideanLin
              (stackState (clState plant (purifiedAffinePolicy plant Uopt 0)
                ω.1 ω.2.1 ω.2.2))⟫ := by
      rw [hξ_eq ω, hx_star, map_add, inner_add_right, inner_add_right]
      have ha : ⟪Δu ω, M.toEuclideanLin (uStar ω)⟫ =
          ⟪Δu ω, (stackedR R).toEuclideanLin (uStar ω)⟫ +
            ⟪(stackedH plant).toEuclideanLin (Δu ω),
              (stackedQ Q).toEuclideanLin ((stackedH plant).toEuclideanLin (uStar ω))⟫ := by
        dsimp only [M]
        rw [traceMatrixM_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
          Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          ← inner_toEuclideanLin_eq_transpose (stackedH plant) (Δu ω)]
        congr 1; exact real_inner_comm _ _
      have hb : ⟪Δu ω, ((stackedH plant)ᵀ * stackedQ Q * stackedG plant).toEuclideanLin
          (stackNoiseW ω.1 ω.2.1)⟫ =
          ⟪(stackedH plant).toEuclideanLin (Δu ω),
            (stackedQ Q).toEuclideanLin
              ((stackedG plant).toEuclideanLin (stackNoiseW ω.1 ω.2.1))⟫ := by
        rw [Matrix.mul_assoc, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          ← inner_toEuclideanLin_eq_transpose (stackedH plant) (Δu ω)]
        exact real_inner_comm _ _
      linarith
    linarith
  have hZ := hasLaw_exogStackCLM_gaussian hX₀ hW hV
  let Γ := Matrix.fromBlocks Wmat 0 0 Vmat
  have hΓpsd : Γ.PosSemidef := (posDef_fromBlocks_zero hWmat hVmat).posSemidef
  let projBlock : Fin T → EuclideanSpace ℝ (Fin T × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    fun t ↦
      { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (t, i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.continuous_of_finiteDimensional.comp
          (continuous_pi fun i ↦ (EuclideanSpace.proj (t, i)).continuous) }
  have horth_stage : ∀ t : Fin T, ∫ ω, ⟪projBlock t (Δu ω), projBlock t (ξ ω)⟫ ∂P = 0 := by
    intro t
    let At : Matrix (Fin m) (ExogStackIdx T d p) ℝ := Matrix.of fun i α ↦ ξMat (t, i) α
    let Bt : Matrix (Fin (t.1 + 1) × Fin p) (ExogStackIdx T d p) ℝ :=
      Matrix.of fun (s, j) α ↦
        (fromCols' (stackedD plant)
          (1 : Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ))
          (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩, j) α
    let ηPref : ExogSpace T d p → EuclideanSpace ℝ (Fin (t.1 + 1) × Fin p) :=
      fun ω ↦ Bt.toEuclideanLin (exogStackCLM T d p ω)
    have hξt_eq : (fun ω ↦ projBlock t (ξ ω)) =
        fun ω ↦ At.toEuclideanLin (exogStackCLM T d p ω) := by
      ext ω i
      change (ξ ω) (t, i) = (At.toEuclideanLin (exogStackCLM T d p ω)) i
      simp only [At, ξ, ξMap, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
    have hηPref_val : ∀ ω (s : Fin (t.1 + 1)) (j : Fin p),
        ηPref ω (s, j) = purifiedOutput plant ω.1 ω.2.1 ω.2.2
          ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩ j := fun ω s j ↦ by
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin T × Fin p) ↦
        z (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩, j)) (hη_eq ω)
      simpa [ηPref, Bt, ηMap, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] using h1.symm
    have hcross : At * Γ * Btᵀ = 0 := by
      ext i ⟨s, j⟩
      let s' : Fin T := ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩
      have hKKT_entry : (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat) +
          (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ)
          (t, i) (s', j) = 0 :=
        mem_strictUpperSubmodule.mp hKKT t s' (Nat.lt_succ_iff.mp s.isLt) i j
      rw [Matrix.zero_apply, ← hKKT_entry]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [At, Matrix.of_apply, Fintype.sum_sum_type]
      have hΓBt_inl : ∀ l : Fin (T + 1) × Fin d, (Γ * Btᵀ) (Sum.inl l) (s, j) =
          ∑ k : Fin (T + 1) × Fin d, Wmat l k * stackedD plant (s', j) k := fun l ↦ by
        rw [Matrix.mul_apply]
        simp [Bt, Γ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, s']
      have hΓBt_inr : ∀ l : Fin T × Fin p, (Γ * Btᵀ) (Sum.inr l) (s, j) =
          Vmat l (s', j) := fun l ↦ by
        rw [Matrix.mul_apply]
        simp [Bt, Γ, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, s']
      simp_rw [hΓBt_inl, hΓBt_inr]
      simp only [ξMat, fromCols'_inl, fromCols'_inr]
      have hWpart : (∑ l : Fin (T + 1) × Fin d,
          (M * Uopt * stackedD plant + (stackedH plant)ᵀ * stackedQ Q * stackedG plant) (t, i) l *
          ∑ k : Fin (T + 1) × Fin d, Wmat l k * stackedD plant (s', j) k) =
          (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ) +
            (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ)
            (t, i) (s', j) := by
        have hinner_sum : ∀ l : Fin (T + 1) × Fin d,
            (∑ k : Fin (T + 1) × Fin d, Wmat l k * stackedD plant (s', j) k) =
            (Wmat * (stackedD plant)ᵀ) l (s', j) := fun l ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [hinner_sum, ← Matrix.mul_apply]
        have hmat : (M * Uopt * stackedD plant + (stackedH plant)ᵀ * stackedQ Q * stackedG plant) *
            (Wmat * (stackedD plant)ᵀ) =
            M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ) +
              (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
        rw [hmat]
      have hVpart : (∑ l : Fin T × Fin p, (M * Uopt) (t, i) l * Vmat l (s', j)) =
          (M * Uopt * Vmat) (t, i) (s', j) := by simp only [Matrix.mul_apply]
      have hMsplit : (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat))
          (t, i) (s', j) =
          (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ)) (t, i) (s', j) +
            (M * Uopt * Vmat) (t, i) (s', j) := by rw [Matrix.mul_add, Matrix.add_apply]
      have htot : (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ) +
            (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ)
            (t, i) (s', j) + (M * Uopt * Vmat) (t, i) (s', j) =
          (M * Uopt * (stackedD plant * Wmat * (stackedD plant)ᵀ + Vmat) +
            (stackedH plant)ᵀ * stackedQ Q * stackedG plant * Wmat * (stackedD plant)ᵀ)
            (t, i) (s', j) := by simp only [Matrix.add_apply, hMsplit]; ring
      rw [hWpart, hVpart, htot]
    have hind_base : IndepFun (fun ω ↦ projBlock t (ξ ω)) ηPref P := by
      rw [hξt_eq]
      exact (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
        hΓpsd hZ At Bt).2 hcross
    let gt : EuclideanSpace ℝ (Fin (t.1 + 1) × Fin p) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ (toPurifiedPolicy plant pol) t ((stackBlock (t.1 + 1) p).symm z) -
        WithLp.toLp 2 fun i ↦ ∑ s : Fin (t.1 + 1), ∑ j : Fin p,
          Uopt (t, i) (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩, j) * z (s, j)
    have hgt_meas : Measurable gt := by
      refine Measurable.sub ?_ ((WithLp.linearEquiv 2 ℝ
        (Fin m → ℝ)).symm.continuous_of_finiteDimensional.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun s _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦
            ((EuclideanSpace.proj (s, j)).continuous.measurable.const_mul _)))
      exact (isCausalPolicy_toPurifiedPolicy plant hpol t).comp
        (stackBlock (t.1 + 1) p).symm.toLinearMap.continuous_of_finiteDimensional.measurable
    have hΔut_eq : (fun ω ↦ projBlock t (Δu ω)) = gt ∘ ηPref := by
      ext ω i
      simp only [projBlock, Δu, Function.comp_apply, gt]
      change (uCl ω - uStar ω).ofLp (t, i) =
        (toPurifiedPolicy plant pol t ((stackBlock (t.1 + 1) p).symm (ηPref ω))).ofLp i -
          ∑ s : Fin (t.1 + 1), ∑ j : Fin p,
            Uopt (t, i) (⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩, j) *
              (ηPref ω).ofLp (s, j)
      rw [PiLp.sub_apply]
      congr 1
      · have hpref_eq : (stackBlock (t.1 + 1) p).symm (ηPref ω) = fun (s : Fin (t.1 + 1)) ↦
            purifiedOutput plant ω.1 ω.2.1 ω.2.2
              ⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩ := by
          ext s j; exact hηPref_val ω s j
        rw [hpref_eq, clInput_eq_purifiedInput]; rfl
      · simp only [uStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          stackBlock_apply]
        have hsplit : (∑ s : Fin T, ∑ j : Fin p,
            Uopt (t, i) (s, j) * purifiedOutput plant ω.1 ω.2.1 ω.2.2 s j) =
            ∑ s : Fin T, if s.1 < t.1 + 1 then
              ∑ j : Fin p, Uopt (t, i) (s, j) * purifiedOutput plant ω.1 ω.2.1 ω.2.2 s j
            else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs with hst
          · rfl
          · exact Finset.sum_eq_zero fun j _ ↦ by
              rw [mem_causalLinSubmodule.mp hUopt t s (Fin.lt_def.mpr (by omega)) i j, zero_mul]
        rw [hsplit, ← Finset.sum_filter]
        refine Finset.sum_bij
          (fun (s : Fin T) (hs : s ∈ Finset.filter (fun s : Fin T ↦ s.1 < t.1 + 1) Finset.univ) ↦
            (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin (t.1 + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun s₁ _ s₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun (s : Fin (t.1 + 1)) _ ↦
            ⟨⟨s.1, lt_of_le_of_lt (Nat.lt_succ_iff.mp s.isLt) t.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.isLt⟩, rfl⟩)
          (fun s hs ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [hηPref_val ω ⟨s.1, (Finset.mem_filter.mp hs).2⟩ j])
    have hind : IndepFun (fun ω ↦ projBlock t (Δu ω)) (fun ω ↦ projBlock t (ξ ω)) P := by
      rw [hΔut_eq]
      exact (hind_base.comp measurable_id hgt_meas).symm
    have hbilin := hind.integral_bilin
      (((projBlock t).comp_memLp' hΔu_memLp).integrable one_le_two)
      (((projBlock t).comp_memLp' hξ_memLp).integrable one_le_two) (innerSL ℝ)
    have hξt_mean : ∫ ω, projBlock t (ξ ω) ∂P = 0 := by
      have h1 : (fun ω ↦ projBlock t (ξ ω)) =
          fun ω ↦ At.toEuclideanLin.toContinuousLinearMap (exogStackCLM T d p ω) := by
        ext ω i
        exact congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) (congrFun hξt_eq ω)
      rw [h1, ContinuousLinearMap.integral_comp_comm _ (hStack_memLp.integrable one_le_two),
        TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hZ, map_zero]
    rw [hξt_mean, map_zero] at hbilin
    exact hbilin
  have horth_total : ∫ ω, ⟪Δu ω, ξ ω⟫ ∂P = 0 := by
    have hsum : ∀ ω : ExogSpace T d p, ⟪Δu ω, ξ ω⟫ =
        ∑ t : Fin T, ⟪projBlock t (Δu ω), projBlock t (ξ ω)⟫ := fun ω ↦ by
      simp only [projBlock, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fintype.sum_prod_type]
      rfl
    have hint_t : ∀ t : Fin T, Integrable
        (fun ω ↦ ⟪projBlock t (Δu ω), projBlock t (ξ ω)⟫) P := fun t ↦
      ((projBlock t).comp_memLp' hΔu_memLp).integrable_inner ((projBlock t).comp_memLp' hξ_memLp)
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun t _ ↦ hint_t t]
    exact Finset.sum_eq_zero fun t _ ↦ horth_stage t
  have hg₀ : MemLp id 2 (multivariateGaussian 0 X₀) := IsGaussian.memLp_two_id
  have hgw : ∀ t, MemLp id 2 (multivariateGaussian 0 (W t)) := fun _ ↦ IsGaussian.memLp_two_id
  have hgv : ∀ t, MemLp id 2 (multivariateGaussian 0 (V t)) := fun _ ↦ IsGaussian.memLp_two_id
  have hi_star := integrable_trajCost_purifiedAffinePolicy plant Q R hQ hRpsd hUopt 0 hg₀ hgw hgv
  have hi_cross : Integrable (fun ω ↦ (2 : ℝ) * ⟪Δu ω, ξ ω⟫) P :=
    (hΔu_memLp.integrable_inner hξ_memLp).const_mul 2
  have hi_quad : Integrable (fun ω ↦ ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫) P := by
    have hcomm : (fun ω ↦ ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫) =
        fun ω ↦ ⟪M.toEuclideanLin (Δu ω), Δu ω⟫ := funext fun ω ↦ real_inner_comm _ _
    rw [hcomm]
    exact hΔu_memLp.integrable_inner_toEuclideanLin M
  have hstar_val : ∫ ω, trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω ∂P =
      traceObjective plant Q R Uopt 0 Wmat Vmat := by
    rw [integral_trajCost_purifiedAffinePolicy plant Q R hQ hRpsd hUopt 0 hg₀ hgw hgv
      integral_id_multivariateGaussian (fun _ ↦ integral_id_multivariateGaussian)
      (fun _ ↦ integral_id_multivariateGaussian)]
    have hWmat_eq : stackedCovW (TauCeti.covMatrix (multivariateGaussian 0 X₀))
        (fun t ↦ TauCeti.covMatrix (multivariateGaussian 0 (W t))) = Wmat := by
      rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hX₀.posSemidef]
      simp_rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hW _).posSemidef]
      rfl
    have hVmat_eq : stackedCovV (fun t ↦ TauCeti.covMatrix (multivariateGaussian 0 (V t))) =
        Vmat := by
      simp_rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hV _).posSemidef]
      rfl
    exact congrArg₂ (traceObjective plant Q R Uopt 0) hWmat_eq hVmat_eq
  have hquad_nn : 0 ≤ ∫ ω, ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫ ∂P :=
    integral_nonneg fun ω ↦ inner_toEuclideanLin_nonneg_of_posSemidef hM.posSemidef (Δu ω)
  have hfn : trajCost plant Q R pol = fun ω ↦
      trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω +
        (2 : ℝ) * ⟪Δu ω, ξ ω⟫ + ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫ := funext hpointwise
  have hi_12 : Integrable (fun ω ↦
      trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω + (2 : ℝ) * ⟪Δu ω, ξ ω⟫) P :=
    hi_star.add hi_cross
  calc traceObjective plant Q R Uopt 0 Wmat Vmat
      = (∫ ω, trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω ∂P) +
          (2 : ℝ) * (∫ ω, ⟪Δu ω, ξ ω⟫ ∂P) + 0 := by rw [hstar_val, horth_total]; ring
    _ ≤ (∫ ω, trajCost plant Q R (purifiedAffinePolicy plant Uopt 0) ω ∂P) +
          (2 : ℝ) * (∫ ω, ⟪Δu ω, ξ ω⟫ ∂P) + ∫ ω, ⟪Δu ω, M.toEuclideanLin (Δu ω)⟫ ∂P := by
        linarith
    _ = ∫ ω, trajCost plant Q R pol ω ∂P := by
        rw [hfn, integral_add hi_12 hi_quad, integral_add hi_star hi_cross, integral_const_mul]

/-- Proposition 2 (Eq. (10)): the
infinite-dimensional Gaussian lower bound equals `ENNReal.ofReal` of the finite-dimensional trace
lower bound. -/
theorem lowerBoundValueENNReal_eq_traceLowerValue (plant : LtvPlant T d m p)
    (Q : Fin (T + 1) → Matrix (Fin d) (Fin d) ℝ) (R : Fin T → Matrix (Fin m) (Fin m) ℝ)
    (Sx Sw Xhat₀ : Matrix (Fin d) (Fin d) ℝ) (What : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (Sv : Matrix (Fin p) (Fin p) ℝ) (Vhat : Fin T → Matrix (Fin p) (Fin p) ℝ)
    (ε ρ₀ : ℝ) (ρw ρv : Fin T → ℝ)
    (hSx : Sx.PosDef) (hSw : Sw.PosDef) (hSv : Sv.PosDef)
    (hXhat₀ : Xhat₀.PosDef) (hWhat : ∀ t, (What t).PosDef) (hVhat : ∀ t, (Vhat t).PosDef)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hε : 0 ≤ ε) :
    lowerBoundValueENNReal plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv =
      ENNReal.ofReal (traceLowerValue plant Q R Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv) := by
  have hRpsd : ∀ t, (R t).PosSemidef := fun t ↦ (hR t).posSemidef
  obtain ⟨⟨RW, _, hRW⟩, _⟩ :=
    bddAbove_covMatrixSet_trace hSx hSw hSv hXhat₀ hWhat hVhat (ρ₀ := ρ₀) (ρw := ρw) (ρv := ρv) hε
  let innerReal : Matrix (Fin (T + 1) × Fin d) (Fin (T + 1) × Fin d) ℝ →
      Matrix (Fin T × Fin p) (Fin T × Fin p) ℝ → ℝ := fun Wmat Vmat ↦
    sInf { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
      ∃ q : EuclideanSpace ℝ (Fin T × Fin m), c = traceObjective plant Q R U q Wmat Vmat }
  let Sval : Set ℝ := { val : ℝ | ∃ Wmat ∈ covMatrixSetW Sx Sw Xhat₀ What ε ρ₀ ρw,
    ∃ Vmat ∈ covMatrixSetV Sv Vhat ε ρv, val = innerReal Wmat Vmat }
  have hSetEq : { val : ℝ≥0∞ |
      ∃ P ∈ gaussianSinkhornSet Sx Sw Xhat₀ What Sv Vhat ε ρ₀ ρw ρv,
        val = sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } } =
      ENNReal.ofReal '' Sval := by
    have hPoint : ∀ (X₀ : Matrix (Fin d) (Fin d) ℝ) (W : Fin T → Matrix (Fin d) (Fin d) ℝ)
        (V : Fin T → Matrix (Fin p) (Fin p) ℝ),
        X₀.PosDef → (∀ t, (W t).PosDef) → (∀ t, (V t).PosDef) →
        let P := exogProductMeasure (multivariateGaussian 0 X₀)
          (fun t ↦ multivariateGaussian 0 (W t)) (fun t ↦ multivariateGaussian 0 (V t))
        sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } =
          ENNReal.ofReal (innerReal (stackedCovW X₀ W) (stackedCovV V)) := by
      intro X₀ W V hX₀pos hWpos hVpos P
      obtain ⟨Uopt, hUopt, hAlg, hFunc⟩ :=
        exists_optimal_purifiedAffinePolicy_of_gaussian plant Q R hQ hR hX₀pos hWpos hVpos
      have hne : { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
          ∃ q : EuclideanSpace ℝ (Fin T × Fin m),
            c = traceObjective plant Q R U q (stackedCovW X₀ W) (stackedCovV V) }.Nonempty :=
        ⟨traceObjective plant Q R Uopt 0 (stackedCovW X₀ W) (stackedCovV V),
          Uopt, hUopt, 0, rfl⟩
      have hInfReal : innerReal (stackedCovW X₀ W) (stackedCovV V) =
          traceObjective plant Q R Uopt 0 (stackedCovW X₀ W) (stackedCovV V) := by
        refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨Uopt, hUopt, 0, rfl⟩) (le_csInf hne ?_)
        · rintro c ⟨U, _, q, rfl⟩
          exact traceObjective_nonneg plant Q R hQ hRpsd U q
            (posDef_stackedCovW hX₀pos hWpos).posSemidef (posDef_stackedCovV hVpos).posSemidef
        · rintro c ⟨U, hU, q, rfl⟩
          exact hAlg U hU q
      have hInfENN : sInf { c : ℝ≥0∞ | ∃ pol : CausalPolicyFn T p m, IsCausalPolicy pol ∧
          c = expectedCostENNReal plant Q R P pol } =
          ENNReal.ofReal (traceObjective plant Q R Uopt 0 (stackedCovW X₀ W) (stackedCovV V)) := by
        refine le_antisymm ?_ (le_sInf ?_)
        · refine le_trans (sInf_le ⟨purifiedAffinePolicy plant Uopt 0,
            isCausalPolicy_purifiedAffinePolicy plant Uopt 0, rfl⟩) ?_
          rw [expectedCostENNReal_purifiedAffinePolicy plant Q R hQ hRpsd hUopt 0
            IsGaussian.memLp_two_id (fun _ ↦ IsGaussian.memLp_two_id)
            (fun _ ↦ IsGaussian.memLp_two_id) integral_id_multivariateGaussian
            (fun _ ↦ integral_id_multivariateGaussian) (fun _ ↦ integral_id_multivariateGaussian)]
          have hWmat_eq : stackedCovW (TauCeti.covMatrix (multivariateGaussian 0 X₀))
              (fun t ↦ TauCeti.covMatrix (multivariateGaussian 0 (W t))) = stackedCovW X₀ W := by
            rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hX₀pos.posSemidef]
            simp_rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hWpos _).posSemidef]
          have hVmat_eq : stackedCovV (fun t ↦ TauCeti.covMatrix (multivariateGaussian 0 (V t))) =
              stackedCovV V := by
            simp_rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (hVpos _).posSemidef]
          exact (congrArg ENNReal.ofReal
            (congrArg₂ (traceObjective plant Q R Uopt 0) hWmat_eq hVmat_eq)).le
        · rintro c ⟨pol, hpol, rfl⟩
          exact hFunc pol hpol
      rw [hInfReal, hInfENN]
    ext val; simp only [Set.mem_ofPred_eq, Set.mem_image, Sval]
    constructor
    · rintro ⟨P, hP, rfl⟩
      rcases mem_gaussianSinkhornSet.mp hP with ⟨X₀, W, V, hX₀, hWt, hVt, rfl⟩
      exact ⟨innerReal (stackedCovW X₀ W) (stackedCovV V),
        ⟨stackedCovW X₀ W, ⟨X₀, W, hX₀, hWt, rfl⟩, stackedCovV V, ⟨V, hVt, rfl⟩, rfl⟩,
        (hPoint X₀ W V (mem_gelbrichMatrixSet.mp hX₀).1
          (fun t ↦ (mem_gelbrichMatrixSet.mp (hWt t)).1)
          (fun t ↦ (mem_gelbrichMatrixSet.mp (hVt t)).1)).symm⟩
    · rintro ⟨r, ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩, rfl⟩
      rcases mem_covMatrixSetW.mp hWmat with ⟨X₀, W, hX₀, hWt, rfl⟩
      rcases mem_covMatrixSetV.mp hVmat with ⟨V, hVt, rfl⟩
      exact ⟨_, ⟨X₀, W, V, hX₀, hWt, hVt, rfl⟩,
        (hPoint X₀ W V (mem_gelbrichMatrixSet.mp hX₀).1
          (fun t ↦ (mem_gelbrichMatrixSet.mp (hWt t)).1)
          (fun t ↦ (mem_gelbrichMatrixSet.mp (hVt t)).1)).symm⟩
  have hBdd : BddAbove Sval := by
    refine ⟨((stackedG plant)ᵀ * stackedQ Q * stackedG plant).trace * RW, ?_⟩
    rintro val ⟨Wmat, hWmat, Vmat, hVmat, rfl⟩
    have hWpos := posDef_of_mem_covMatrixSetW hWmat
    have hVpos := posDef_of_mem_covMatrixSetV hVmat
    have hBddInner : BddBelow { c : ℝ | ∃ U ∈ causalLinSubmodule T m p,
        ∃ q : EuclideanSpace ℝ (Fin T × Fin m), c = traceObjective plant Q R U q Wmat Vmat } :=
      ⟨0, fun c ⟨U, _, q, hc⟩ ↦ hc ▸
        traceObjective_nonneg plant Q R hQ hRpsd U q hWpos.posSemidef hVpos.posSemidef⟩
    have hle0 : innerReal Wmat Vmat ≤ traceObjective plant Q R 0 0 Wmat Vmat :=
      csInf_le hBddInner ⟨0, (causalLinSubmodule T m p).zero_mem, 0, rfl⟩
    have h0eq : traceObjective plant Q R 0 0 Wmat Vmat =
        ((stackedG plant)ᵀ * stackedQ Q * stackedG plant * Wmat).trace := by
      simp [traceObjective_def, traceMatrixF1_def, traceMatrixF2_def]
    have hGpsd := posSemidef_conj_transpose (posSemidef_stackedQ hQ) (stackedG plant)
    have htrle := (trace_mul_le_trace_mul_trace hGpsd hWpos.posSemidef).trans
      (mul_le_mul_of_nonneg_left (hRW Wmat hWmat) hGpsd.trace_nonneg)
    linarith
  rw [lowerBoundValueENNReal_def, traceLowerValue_def, hSetEq]
  exact sSup_ofReal_image hBdd

end InnerLQGProjectionAndLowerBound

end

end Papers.arxiv_2509_00956
