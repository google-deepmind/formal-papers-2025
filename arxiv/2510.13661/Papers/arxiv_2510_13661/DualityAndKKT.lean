module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Strong SDP Duality, Rank-1 Attainment, Source Invariance, and KKT Conditions

Formalization of weak and strong semidefinite duality, rank-1 primal attainment, invariance of
optimal utility to the source distribution $P_U$, KKT optimality conditions, and the approximate
local secrecy capacity formula for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad
Manjunath, *Local Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.eitObjective_le_sdpDual`,
  `Papers.arxiv_2510_13661.eitOptValueFixedPU_le_sdpDualOpt`,
  `Papers.arxiv_2510_13661.eitOptValue_le_sdpDualOpt`:
  weak duality between the quadratic EIT-SIC program and the exact 2-variable dual SDP.
- `Papers.arxiv_2510_13661.eitRankOneOpt`, `Papers.arxiv_2510_13661.eitMixOpt`,
  `Papers.arxiv_2510_13661.exists_sdpDual_attained_eq_mixOpt`:
  strong SDP duality and dual attainment via closed convex cone separation.
- `Papers.arxiv_2510_13661.exists_rankOne_attained_eq_sdpDualOpt`,
  `Papers.arxiv_2510_13661.eitRankOneOpt_eq_sdpDualOpt`:
  rank-1 attainment via the intermediate value theorem on the nullspace of $K(\rho^*, \nu^*)$.
- `Papers.arxiv_2510_13661.eitOptValueFixedPU_eq_sdpDualOpt`,
  `Papers.arxiv_2510_13661.eitOptValueFixedPU_eq_of_two_support`,
  `Papers.arxiv_2510_13661.eitOptValue_eq_sdpDualOpt`,
  `Papers.arxiv_2510_13661.lagrangian_dual_value_eq_of_kkt`:
  invariance of optimal utility across source distributions $P_U$ with $|\mathrm{supp}(P_U)| \ge 2$.
- `Papers.arxiv_2510_13661.kkt_stationarity_implies_K_mulVec_eq_zero`,
  `Papers.arxiv_2510_13661.exists_kkt_multipliers_of_optimal`:
  KKT stationarity and multiplier existence at every primal optimum.
- `Papers.arxiv_2510_13661.c_lic_formula_of_kkt`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_sdpDualOpt`:
  exact capacity formula $C_{\mathrm{SIC}} = \rho^* R + \nu^* \Theta = \mathrm{sdpDualOpt}$.

## Source correspondence

- Section V-A Theorem 5 (`thm:kkt_conditions_Lu_final`, `ath_SIC_EIT_v12.tex:789-803`) and
  Appendix B (`ath_SIC_EIT_v12.tex:1316-1391`):
  `kkt_stationarity_implies_K_mulVec_eq_zero`, `exists_kkt_multipliers_of_optimal`.
- Section V-A Proposition 6 (`prop:pu_invariance`, `ath_SIC_EIT_v12.tex:807-812`) and Appendix C
  (`ath_SIC_EIT_v12.tex:1394-1429`):
  `eitOptValueFixedPU_eq_sdpDualOpt`, `eitOptValueFixedPU_eq_of_two_support`,
  `eitOptValue_eq_sdpDualOpt`, `lagrangian_dual_value_eq_of_kkt`.
- Section V-B Theorem 7 (`thm:c_lic_final`, `ath_SIC_EIT_v12.tex:821-830`) and Appendix D
  (`ath_SIC_EIT_v12.tex:1435-1478`):
  `c_lic_formula_of_kkt`, `approxLocalSecrecyCapacity_eq_sdpDualOpt`.
- Section V-C Theorem 8 (`thm:general_lp_for_multipliers`, `ath_SIC_EIT_v12.tex:837-850`) and
  Appendix E (`ath_SIC_EIT_v12.tex:1480-1521`):
  `exists_sdpDual_attained_eq_mixOpt`, `approxLocalSecrecyCapacity_eq_sdpDualOpt`.

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
regarding the dual minimization sense and the general 2-variable SDP dual formulation for
Theorem 8 (`thm:general_lp_for_multipliers`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace
open Filter Matrix Set Topology

namespace Papers.arxiv_2510_13661

section Helpers

variable {X : Type*} [Fintype X]

private lemma dotProduct_self_nonneg (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff (v : X → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx : v x * v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hx
  · rintro rfl
    simp

private lemma smul_dotProduct_mulVec (A : Matrix X X ℝ) (c : ℝ) (v : X → ℝ) :
    (c • v) ⬝ᵥ (A *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq]
  ring

private lemma smul_dotProduct_self (c : ℝ) (v : X → ℝ) :
    (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq]
  ring

private lemma dotProduct_mulVec_comm_of_isHermitian {A : Matrix X X ℝ} (hA : A.IsHermitian)
    (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

private lemma ofLp_dotProduct_self (u : EuclideanSpace ℝ X) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma toLp_norm_sq (v : X → ℝ) : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v :=
  (ofLp_dotProduct_self (WithLp.toLp 2 v)).symm

omit [Fintype X] in
private lemma quad_isHermitian_K [DecidableEq X] {V Λ : Matrix X X ℝ} (hV : V.IsHermitian)
    (hΛ : Λ.IsHermitian) (ρ ν : ℝ) : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_trivial, star_trivial, hV.eq, hΛ.eq]

private lemma dotProduct_K_mulVec [DecidableEq X] (V Λ : Matrix X X ℝ) (ρ ν : ℝ) (v : X → ℝ) :
    v ⬝ᵥ ((-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ v) =
      -(v ⬝ᵥ (V *ᵥ v)) + ρ * (v ⬝ᵥ v) + ν * (v ⬝ᵥ (Λ *ᵥ v)) := by
  simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]

private lemma exists_sdpDualFeasible_trivial (pX : PMF X) (V Λ : Matrix X X ℝ) :
    ∃ ρ : ℝ, IsSDPDualFeasible pX V Λ ρ 0 := by
  refine ⟨∑ i : X, ∑ j : X, |V i j|, ?_, le_rfl, fun L _ ↦ ?_⟩
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · simp only [zero_mul, add_zero]
    have hsum : L ⬝ᵥ (V *ᵥ L) = ∑ i : X, ∑ j : X, L i * (V i j * L j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hi : L i * L i ≤ L ⬝ᵥ L :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (L k)) (Finset.mem_univ i)
    have hj : L j * L j ≤ L ⬝ᵥ L :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (L k)) (Finset.mem_univ j)
    have hab : |L i| * |L j| ≤ L ⬝ᵥ L := by
      have hsq : 0 ≤ (|L i| - |L j|) ^ 2 := sq_nonneg _
      have h1 : |L i| ^ 2 = L i * L i := by rw [sq_abs, sq]
      have h2 : |L j| ^ 2 = L j * L j := by rw [sq_abs, sq]
      nlinarith
    calc L i * (V i j * L j)
        ≤ |L i * (V i j * L j)| := le_abs_self _
      _ = |V i j| * (|L i| * |L j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |V i j| * (L ⬝ᵥ L) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)

/-- For a symmetric matrix `K` that is PSD on the perturbation subspace `S^⊥`, any vector in `S^⊥`
with zero quadratic form is `K`-orthogonal to every vector in `S^⊥`. -/
private lemma dotProduct_K_mulVec_eq_zero_of_quad_eq_zero {pX : PMF X} {K : Matrix X X ℝ}
    (hK : K.IsHermitian) (hpsd : ∀ u : X → ℝ, u ⬝ᵥ sqrtVec pX = 0 → 0 ≤ u ⬝ᵥ (K *ᵥ u))
    {v w : X → ℝ} (hv : v ⬝ᵥ sqrtVec pX = 0) (hw : w ⬝ᵥ sqrtVec pX = 0)
    (hv0 : v ⬝ᵥ (K *ᵥ v) = 0) : w ⬝ᵥ (K *ᵥ v) = 0 := by
  set b := w ⬝ᵥ (K *ᵥ v)
  set a := w ⬝ᵥ (K *ᵥ w)
  have ha : 0 ≤ a := hpsd w hw
  by_contra hb
  set t := -b / (a + 1)
  have hvw : (v + t • w) ⬝ᵥ sqrtVec pX = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv, hw, mul_zero, add_zero]
  have hnn := hpsd (v + t • w) hvw
  have hexp : (v + t • w) ⬝ᵥ (K *ᵥ (v + t • w)) = 2 * t * b + t ^ 2 * a := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hv0,
      dotProduct_mulVec_comm_of_isHermitian hK v w]
    change 0 + t * b + (t * b + t * (t * a)) = 2 * t * b + t ^ 2 * a
    ring
  rw [hexp] at hnn
  have hden : 0 < a + 1 := by linarith
  have hval : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    simp only [t]
    field_simp [hden.ne']
    ring
  rw [hval] at hnn
  have hnum : 0 < b ^ 2 * (a + 2) := mul_pos (sq_pos_of_ne_zero hb) (by linarith)
  have hneg : -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hden)
  linarith

end Helpers

/-! ### 1. Weak Duality -/

section WeakDuality

variable {U X : Type*}

/-- Weak duality: for any primal feasible `(pU, L)` and SDP-dual feasible `(ρ, ν)`, the primal
EIT objective is bounded above by `ρ * R' + ν * Θ'`. -/
theorem eitObjective_le_sdpDual [Fintype U] [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {R' Θ' ρ ν : ℝ} {pU : PMF U} {L : U → X → ℝ}
    (hfeas : IsEITSICFeasible pX Λ R' Θ' pU L)
    (hdual : IsSDPDualFeasible pX V Λ ρ ν) :
    eitObjective V pU L ≤ ρ * R' + ν * Θ' := by
  obtain ⟨hR, hΘ, hortho, _⟩ := hfeas
  obtain ⟨hρ, hν, hpsd⟩ := hdual
  calc eitObjective V pU L
      = ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u)) := rfl
    _ ≤ ∑ u : U, (pU u).toReal * (ρ * (L u ⬝ᵥ L u) + ν * (L u ⬝ᵥ (Λ *ᵥ L u))) := by
        refine Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hpsd (L u) (hortho u)) ENNReal.toReal_nonneg
    _ = ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u)) +
          ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ ρ * R' + ν * Θ' :=
        add_le_add (mul_le_mul_of_nonneg_left hR hρ) (mul_le_mul_of_nonneg_left hΘ hν)

/-- Weak duality for a fixed source distribution `pU`: `eitOptValueFixedPU` is at most the dual
SDP optimal value `sdpDualOpt`. -/
theorem eitOptValueFixedPU_le_sdpDualOpt [Fintype U] [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R' Θ' : ℝ} (hR' : 0 ≤ R') (hΘ' : 0 ≤ Θ') (pU : PMF U) :
    eitOptValueFixedPU pX V Λ R' Θ' pU ≤ sdpDualOpt pX V Λ R' Θ' := by
  rw [eitOptValueFixedPU_def, sdpDualOpt_def]
  have hPne : {v : ℝ | ∃ L : U → X → ℝ,
      IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L}.Nonempty := by
    refine ⟨0, fun _ _ ↦ 0, ?_, ?_⟩
    · rw [isEITSICFeasible_iff]
      simp [hR', hΘ']
    · rw [eitObjective_def]
      simp
  obtain ⟨ρ₀, hρ₀⟩ := exists_sdpDualFeasible_trivial pX V Λ
  have hDne : {v : ℝ | ∃ ρ ν : ℝ,
      IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R' + ν * Θ'}.Nonempty :=
    ⟨ρ₀ * R' + 0 * Θ', ρ₀, 0, hρ₀, rfl⟩
  refine csSup_le hPne ?_
  rintro _ ⟨L, hfeas, rfl⟩
  refine le_csInf hDne ?_
  rintro _ ⟨ρ, ν, hdual, rfl⟩
  exact eitObjective_le_sdpDual hfeas hdual

/-- Joint weak duality: the optimal value `eitOptValue` over `(pU, L)` is at most `sdpDualOpt`. -/
theorem eitOptValue_le_sdpDualOpt (U : Type*) [Fintype U] [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R' Θ' : ℝ} (hR' : 0 ≤ R') (hΘ' : 0 ≤ Θ') :
    eitOptValue U pX V Λ R' Θ' ≤ sdpDualOpt pX V Λ R' Θ' := by
  rw [eitOptValue_def, sdpDualOpt_def]
  obtain ⟨ρ₀, hρ₀⟩ := exists_sdpDualFeasible_trivial pX V Λ
  have hDne : {v : ℝ | ∃ ρ ν : ℝ,
      IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R' + ν * Θ'}.Nonempty :=
    ⟨ρ₀ * R' + 0 * Θ', ρ₀, 0, hρ₀, rfl⟩
  by_cases hU : Nonempty U
  · obtain ⟨u₀⟩ := hU
    have hPne : {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
        IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L}.Nonempty := by
      refine ⟨0, PMF.pure u₀, fun _ _ ↦ 0, ?_, ?_⟩
      · rw [isEITSICFeasible_iff]
        simp [hR', hΘ']
      · rw [eitObjective_def]
        simp
    refine csSup_le hPne ?_
    rintro _ ⟨pU, L, hfeas, rfl⟩
    refine le_csInf hDne ?_
    rintro _ ⟨ρ, ν, hdual, rfl⟩
    exact eitObjective_le_sdpDual hfeas hdual
  · have hemp : {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
        IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro pU
      exact absurd (Nonempty.intro (pU.support_nonempty.some)) hU
    rw [hemp, Real.sSup_empty]
    refine le_csInf hDne ?_
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR') (mul_nonneg hν hΘ')

end WeakDuality

/-! ### 2. Strong SDP Duality and Dual Attainment -/

section StrongDuality

variable {X : Type*}

/-- Optimal value of the single-vector (rank-1) quadratic program on $\mathcal{S}^{\perp}$. -/
def eitRankOneOpt [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R' Θ' : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ⬝ᵥ L ≤ R' ∧
    L ⬝ᵥ (Λ *ᵥ L) ≤ Θ' ∧ v = L ⬝ᵥ (V *ᵥ L)}

/-- Definitional unfolding of `eitRankOneOpt`. -/
lemma eitRankOneOpt_def [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R' Θ' : ℝ) :
    eitRankOneOpt pX V Λ R' Θ' =
      sSup {v : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ⬝ᵥ L ≤ R' ∧
        L ⬝ᵥ (Λ *ᵥ L) ≤ Θ' ∧ v = L ⬝ᵥ (V *ᵥ L)} := rfl

/-- Optimal value of the finite-mixture SDP relaxation over arbitrary finite nonnegative weights
on $\mathcal{S}^{\perp}$. -/
def eitMixOpt [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R' Θ' : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, L i ⬝ᵥ sqrtVec pX = 0) ∧
    (∑ i, w i * (L i ⬝ᵥ L i) ≤ R') ∧ (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ') ∧
    v = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))}

/-- Definitional unfolding of `eitMixOpt`. -/
lemma eitMixOpt_def [Fintype X] (pX : PMF X) (V Λ : Matrix X X ℝ) (R' Θ' : ℝ) :
    eitMixOpt pX V Λ R' Θ' =
      sSup {v : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, L i ⬝ᵥ sqrtVec pX = 0) ∧
        (∑ i, w i * (L i ⬝ᵥ L i) ≤ R') ∧ (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ') ∧
        v = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))} := rfl

private lemma mix_le_sdpDual [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' ρ ν : ℝ}
    {n : ℕ} {w : Fin n → ℝ} {L : Fin n → X → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hortho : ∀ i, L i ⬝ᵥ sqrtVec pX = 0)
    (hR : ∑ i, w i * (L i ⬝ᵥ L i) ≤ R') (hΘ : ∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ')
    (hdual : IsSDPDualFeasible pX V Λ ρ ν) :
    ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i)) ≤ ρ * R' + ν * Θ' := by
  obtain ⟨hρ, hν, hpsd⟩ := hdual
  calc ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))
      ≤ ∑ i, w i * (ρ * (L i ⬝ᵥ L i) + ν * (L i ⬝ᵥ (Λ *ᵥ L i))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpsd (L i) (hortho i)) (hw i)
    _ = ρ * (∑ i, w i * (L i ⬝ᵥ L i)) + ν * (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ρ * R' + ν * Θ' :=
        add_le_add (mul_le_mul_of_nonneg_left hR hρ) (mul_le_mul_of_nonneg_left hΘ hν)

private lemma eitMixOpt_le_sdpDualOpt [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' : ℝ}
    (hR' : 0 ≤ R') (hΘ' : 0 ≤ Θ') :
    eitMixOpt pX V Λ R' Θ' ≤ sdpDualOpt pX V Λ R' Θ' := by
  rw [eitMixOpt_def, sdpDualOpt_def]
  have hPne : {v : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, L i ⬝ᵥ sqrtVec pX = 0) ∧
      (∑ i, w i * (L i ⬝ᵥ L i) ≤ R') ∧ (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ') ∧
      v = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))}.Nonempty :=
    ⟨0, 0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [hR'], by simp [hΘ'], by simp⟩
  obtain ⟨ρ₀, hρ₀⟩ := exists_sdpDualFeasible_trivial pX V Λ
  have hDne : {v : ℝ | ∃ ρ ν : ℝ,
      IsSDPDualFeasible pX V Λ ρ ν ∧ v = ρ * R' + ν * Θ'}.Nonempty :=
    ⟨ρ₀ * R' + 0 * Θ', ρ₀, 0, hρ₀, rfl⟩
  refine csSup_le hPne ?_
  rintro _ ⟨n, w, L, hw, ho, hR, hΘ, rfl⟩
  refine le_csInf hDne ?_
  rintro _ ⟨ρ, ν, hdual, rfl⟩
  exact mix_le_sdpDual hw ho hR hΘ hdual

private lemma eq_zero_of_sphere_empty [Fintype X] {pX : PMF X}
    (hemp : ¬({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty)
    {v : X → ℝ} (hv : v ⬝ᵥ sqrtVec pX = 0) : v = 0 := by
  by_contra hne
  let e : EuclideanSpace ℝ X := WithLp.toLp 2 v
  have he0 : ‖e‖ ≠ 0 := by
    intro h
    have hsq : v ⬝ᵥ v = 0 := by rw [← toLp_norm_sq v, h, zero_pow two_ne_zero]
    exact hne ((dotProduct_self_eq_zero_iff v).mp hsq)
  have hpos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm he0)
  let u : EuclideanSpace ℝ X := ‖e‖⁻¹ • e
  have huS : u ∈ perturbationSubspace pX ∧ ‖u‖ = 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_perturbationSubspace_iff]
      change (‖e‖⁻¹ • v) ⬝ᵥ sqrtVec pX = 0
      rw [smul_dotProduct, smul_eq_mul, hv, mul_zero]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  exact hemp ⟨u, huS⟩

/-- Core closed-convex-cone Hahn–Banach strong duality theorem when the unit sphere `S₁` of
`perturbationSubspace pX` is nonempty: returns both an attaining mixture point `(lam, q)` in
`[0, R'] × D₁` and an attaining SDP-dual pair `(ρ, ν)`. -/
private theorem exists_cone_max_and_sdpDual_attained [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R' Θ' : ℝ} (hR' : 0 < R') (hΘ' : 0 < Θ')
    (hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty) :
    ∃ (lam : ℝ) (q : ℝ × ℝ × ℝ) (ρ ν : ℝ),
      0 ≤ lam ∧ lam ≤ R' ∧
      q ∈ convexHull ℝ ((fun u : EuclideanSpace ℝ X ↦
        ((1 : ℝ), u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp), u.ofLp ⬝ᵥ (V *ᵥ u.ofLp))) ''
          {u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}) ∧
      lam * q.2.1 ≤ Θ' ∧
      IsSDPDualFeasible pX V Λ ρ ν ∧
      lam * q.2.2 = eitMixOpt pX V Λ R' Θ' ∧
      ρ * R' + ν * Θ' = eitMixOpt pX V Λ R' Θ' ∧
      eitMixOpt pX V Λ R' Θ' = sdpDualOpt pX V Λ R' Θ' := by
  classical
  set S₁ : Set (EuclideanSpace ℝ X) := {u | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}
  set Φ : EuclideanSpace ℝ X → ℝ × ℝ × ℝ :=
    fun u ↦ ((1 : ℝ), u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp), u.ofLp ⬝ᵥ (V *ᵥ u.ofLp))
  set E₁ : Set (ℝ × ℝ × ℝ) := Φ '' S₁
  set D₁ : Set (ℝ × ℝ × ℝ) := convexHull ℝ E₁
  have hS₁_comp : IsCompact S₁ := by
    have hEq : S₁ = (perturbationSubspace pX : Set (EuclideanSpace ℝ X)) ∩ Metric.sphere 0 1 := by
      ext u; simp [S₁]
    rw [hEq]
    exact (isCompact_sphere (0 : EuclideanSpace ℝ X) 1).inter_left
      (Submodule.isClosed_of_finiteDimensional _)
  have hΦ_cont : Continuous Φ := by
    have hofLp : Continuous (fun u : EuclideanSpace ℝ X ↦ u.ofLp) :=
      PiLp.continuous_ofLp 2 (fun _ : X ↦ ℝ)
    have hquad : ∀ A : Matrix X X ℝ, Continuous (fun u : EuclideanSpace ℝ X ↦
        u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) := fun A ↦ by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact continuous_const.prodMk ((hquad Λ).prodMk (hquad V))
  have hD₁_comp : IsCompact D₁ := (hS₁_comp.image hΦ_cont).convexHull
  have hD₁_conv : Convex ℝ D₁ := convex_convexHull ℝ E₁
  obtain ⟨u₀, hu₀⟩ := hne
  have hq₀ : Φ u₀ ∈ D₁ := subset_convexHull ℝ E₁ ⟨u₀, hu₀, rfl⟩
  have hD₁_fst : ∀ q ∈ D₁, q.1 = 1 := by
    intro q hq
    have hconv : Convex ℝ {p : ℝ × ℝ × ℝ | p.1 = 1} := by
      intro x hx y hy a b _ _ hab
      change a * x.1 + b * y.1 = 1
      rw [hx, hy, mul_one, mul_one, hab]
    have hsub : E₁ ⊆ {p : ℝ × ℝ × ℝ | p.1 = 1} := by
      rintro _ ⟨u, _, rfl⟩; rfl
    exact convexHull_min hsub hconv hq
  -- Equivalence between `eitMixOpt` feasible values and `[0, R'] × D₁` feasible values
  set mixSet : Set ℝ := {v : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, L i ⬝ᵥ sqrtVec pX = 0) ∧
    (∑ i, w i * (L i ⬝ᵥ L i) ≤ R') ∧ (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ') ∧
    v = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))}
  set F : Set (ℝ × (ℝ × ℝ × ℝ)) :=
    (Icc 0 R' ×ˢ D₁) ∩ {p | p.1 * p.2.2.1 ≤ Θ'}
  have hval_eq : mixSet = (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ p.1 * p.2.2.2) '' F := by
    ext y
    constructor
    · rintro ⟨n, w, L, hw, ho, hR, hΘ, rfl⟩
      let a : Fin n → ℝ := fun i ↦ w i * (L i ⬝ᵥ L i)
      have ha : ∀ i, 0 ≤ a i := fun i ↦ mul_nonneg (hw i) (dotProduct_self_nonneg (L i))
      set lam := ∑ i, a i
      have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun i _ ↦ ha i
      by_cases hlam0 : lam = 0
      · have hzero : ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hai : a i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha j).mp hlam0 i (Finset.mem_univ i)
          rcases mul_eq_zero.mp hai with hwi | hLi
          · simp [hwi]
          · rw [(dotProduct_self_eq_zero_iff (L i)).mp hLi]
            simp
        refine ⟨(0, Φ u₀), ⟨⟨⟨le_rfl, hR'.le⟩, hq₀⟩, by simp [hΘ'.le]⟩, ?_⟩
        simp [hzero]
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
        let u : Fin n → EuclideanSpace ℝ X := fun i ↦
          if L i = 0 then u₀ else ‖WithLp.toLp 2 (L i)‖⁻¹ • WithLp.toLp 2 (L i)
        have huS : ∀ i, u i ∈ S₁ := fun i ↦ by
          by_cases hLi : L i = 0
          · simpa [u, hLi] using hu₀
          · have hpos : 0 < ‖WithLp.toLp 2 (L i)‖ := by
              have hne0 : ‖WithLp.toLp 2 (L i)‖ ≠ 0 := by
                intro h
                exact hLi ((dotProduct_self_eq_zero_iff (L i)).mp
                  (by rw [← toLp_norm_sq, h, zero_pow two_ne_zero]))
              exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
            refine ⟨?_, ?_⟩
            · simp only [u, hLi, ↓reduceIte, mem_perturbationSubspace_iff]
              change (‖WithLp.toLp 2 (L i)‖⁻¹ • L i) ⬝ᵥ sqrtVec pX = 0
              rw [smul_dotProduct, smul_eq_mul, ho i, mul_zero]
            · simp only [u, hLi, ↓reduceIte, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hquad_eq : ∀ (A : Matrix X X ℝ) (i : Fin n),
            a i * ((u i).ofLp ⬝ᵥ (A *ᵥ (u i).ofLp)) = w i * (L i ⬝ᵥ (A *ᵥ L i)) := fun A i ↦ by
          by_cases hLi : L i = 0
          · simp [a, hLi]
          · have hpos : 0 < ‖WithLp.toLp 2 (L i)‖ := by
              have hne0 : ‖WithLp.toLp 2 (L i)‖ ≠ 0 := by
                intro h
                exact hLi ((dotProduct_self_eq_zero_iff (L i)).mp
                  (by rw [← toLp_norm_sq, h, zero_pow two_ne_zero]))
              exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
            have hof : (u i).ofLp = ‖WithLp.toLp 2 (L i)‖⁻¹ • L i := by
              simp only [u, hLi, ↓reduceIte]; rfl
            rw [hof, smul_dotProduct_mulVec, inv_pow, toLp_norm_sq]
            have hdd : L i ⬝ᵥ L i ≠ 0 := by
              intro h; exact hLi ((dotProduct_self_eq_zero_iff (L i)).mp h)
            simp only [a]
            field_simp [hdd]
        let c : Fin n → ℝ := fun i ↦ a i / lam
        have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ div_nonneg (ha i) hlam_pos.le
        have hc_sum : ∑ i, c i = 1 := by
          simp only [c, ← Finset.sum_div]
          exact div_self hlam_pos.ne'
        let q : ℝ × ℝ × ℝ := ∑ i, c i • Φ (u i)
        have hqD : q ∈ D₁ :=
          hD₁_conv.sum_mem (fun i _ ↦ hc_nn i) hc_sum fun i _ ↦
            subset_convexHull ℝ E₁ ⟨u i, huS i, rfl⟩
        have hq21 : lam * q.2.1 = ∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) := by
          have hfst : q.2.1 = ∑ i, c i * ((u i).ofLp ⬝ᵥ (Λ *ᵥ (u i).ofLp)) := by
            simp [q, Φ, Prod.snd_sum, Prod.fst_sum]
          rw [hfst, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hquad_eq Λ i]
          simp only [c]; field_simp [hlam_pos.ne']
        have hq22 : lam * q.2.2 = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i)) := by
          have hsnd : q.2.2 = ∑ i, c i * ((u i).ofLp ⬝ᵥ (V *ᵥ (u i).ofLp)) := by
            simp [q, Φ, Prod.snd_sum]
          rw [hsnd, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hquad_eq V i]
          simp only [c]; field_simp [hlam_pos.ne']
        refine ⟨(lam, q), ⟨⟨⟨hlam_nn, hR⟩, hqD⟩, ?_⟩, hq22⟩
        change lam * q.2.1 ≤ Θ'
        rw [hq21]
        exact hΘ
    · rintro ⟨⟨lam, q⟩, ⟨⟨⟨hlam_nn, hlam_le⟩, hqD⟩, hqΘ⟩, rfl⟩
      dsimp only at hlam_nn hlam_le hqD
      change lam * q.2.1 ≤ Θ' at hqΘ
      obtain ⟨ι, hι, z, c, hzs, _, hc_pos, hc_sum, hq_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hqD
      have hu_ex : ∀ i : ι, ∃ u : EuclideanSpace ℝ X, u ∈ S₁ ∧ Φ u = z i := fun i ↦
        hzs ⟨i, rfl⟩
      choose u huS huΦ using hu_ex
      let e := Fintype.equivFin ι
      refine ⟨Fintype.card ι, fun k ↦ lam * c (e.symm k), fun k ↦ (u (e.symm k)).ofLp,
        fun k ↦ mul_nonneg hlam_nn (hc_pos _).le,
        fun k ↦ (mem_perturbationSubspace_iff pX _).mp (huS _).1, ?_, ?_, ?_⟩
      · have hnorm : ∀ k, (u (e.symm k)).ofLp ⬝ᵥ (u (e.symm k)).ofLp = 1 := fun k ↦ by
          rw [ofLp_dotProduct_self, (huS _).2, one_pow]
        simp_rw [hnorm, mul_one, ← Finset.mul_sum]
        rw [Equiv.sum_comp e.symm c, hc_sum, mul_one]
        exact hlam_le
      · have hq21 : q.2.1 = ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (Λ *ᵥ (u i).ofLp)) := by
          rw [← hq_eq]
          simp [Prod.snd_sum, Prod.fst_sum, ← huΦ, Φ]
        have hsum : ∑ k : Fin (Fintype.card ι),
            lam * c (e.symm k) * ((u (e.symm k)).ofLp ⬝ᵥ (Λ *ᵥ (u (e.symm k)).ofLp)) =
            lam * q.2.1 := by
          rw [hq21, Finset.mul_sum]
          exact Fintype.sum_equiv e.symm _ _ fun k ↦ by ring
        rw [hsum]
        exact hqΘ
      · have hq22 : q.2.2 = ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (V *ᵥ (u i).ofLp)) := by
          rw [← hq_eq]
          simp [Prod.snd_sum, ← huΦ, Φ]
        change lam * q.2.2 = _
        rw [hq22, Finset.mul_sum]
        exact (Fintype.sum_equiv e.symm _ _ fun k ↦ by ring).symm
  -- Attainment of `p* := eitMixOpt` on compact `F`
  have hF_comp : IsCompact F :=
    (isCompact_Icc.prod hD₁_comp).inter_right
      (isClosed_le (continuous_fst.mul (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        continuous_const)
  have hF_ne : F.Nonempty := ⟨(0, Φ u₀), ⟨⟨le_rfl, hR'.le⟩, hq₀⟩, by simp [hΘ'.le]⟩
  have hg_cont : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ p.1 * p.2.2.2) :=
    continuous_fst.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))
  obtain ⟨⟨lamS, qS⟩, hFS, hmax⟩ := hF_comp.exists_isMaxOn hF_ne hg_cont.continuousOn
  set pStar := lamS * qS.2.2
  have hpStar_eq : pStar = eitMixOpt pX V Λ R' Θ' := by
    rw [eitMixOpt_def]
    change pStar = sSup mixSet
    rw [hval_eq]
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨pStar, ?_⟩ ⟨(lamS, qS), hFS, rfl⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hmax hp
    · refine csSup_le (hF_ne.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hmax hp
  have hpStar_nn : 0 ≤ pStar := by
    have h0 := hmax (show (0, Φ u₀) ∈ F from ⟨⟨⟨le_rfl, hR'.le⟩, hq₀⟩, by simp [hΘ'.le]⟩)
    simpa [pStar] using h0
  -- Closed convex cone `K_cone`
  set K_cone : Set (ℝ × ℝ × ℝ) :=
    {p | ∃ (lam : ℝ) (q : ℝ × ℝ × ℝ),
      q ∈ D₁ ∧ 0 ≤ lam ∧ lam * q.1 ≤ p.1 ∧ lam * q.2.1 ≤ p.2.1 ∧ p.2.2 ≤ lam * q.2.2}
  have hK_zero : (0 : ℝ × ℝ × ℝ) ∈ K_cone :=
    ⟨0, Φ u₀, hq₀, le_rfl, by simp, by simp, by simp⟩
  have hK_smul : ∀ {c : ℝ} {p : ℝ × ℝ × ℝ}, 0 ≤ c → p ∈ K_cone → c • p ∈ K_cone := by
    rintro c p hc ⟨lam, q, hq, hlam, h1, h2, h3⟩
    refine ⟨c * lam, q, hq, mul_nonneg hc hlam, ?_, ?_, ?_⟩
    · change c * lam * q.1 ≤ c * p.1; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hc
    · change c * lam * q.2.1 ≤ c * p.2.1; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hc
    · change c * p.2.2 ≤ c * lam * q.2.2; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hc
  have hK_conv : Convex ℝ K_cone := by
    rintro p₁ ⟨lam₁, q₁, hq₁, hlam₁, h11, h12, h13⟩ p₂ ⟨lam₂, q₂, hq₂, hlam₂, h21, h22, h23⟩
      a b ha hb _
    set lam := a * lam₁ + b * lam₂
    have hlam : 0 ≤ lam := add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)
    by_cases hlam0 : lam = 0
    · have ha1 : a * lam₁ = 0 := by nlinarith [mul_nonneg ha hlam₁, mul_nonneg hb hlam₂]
      have hb2 : b * lam₂ = 0 := by nlinarith [mul_nonneg ha hlam₁, mul_nonneg hb hlam₂]
      refine ⟨0, Φ u₀, hq₀, le_rfl, ?_, ?_, ?_⟩
      · change 0 * (Φ u₀).1 ≤ a * p₁.1 + b * p₂.1
        have h1' : 0 ≤ a * p₁.1 := by
          have := mul_le_mul_of_nonneg_left h11 ha
          rwa [← mul_assoc, ha1, zero_mul] at this
        have h2' : 0 ≤ b * p₂.1 := by
          have := mul_le_mul_of_nonneg_left h21 hb
          rwa [← mul_assoc, hb2, zero_mul] at this
        linarith
      · change 0 * (Φ u₀).2.1 ≤ a * p₁.2.1 + b * p₂.2.1
        have h1' : 0 ≤ a * p₁.2.1 := by
          have := mul_le_mul_of_nonneg_left h12 ha
          rwa [← mul_assoc, ha1, zero_mul] at this
        have h2' : 0 ≤ b * p₂.2.1 := by
          have := mul_le_mul_of_nonneg_left h22 hb
          rwa [← mul_assoc, hb2, zero_mul] at this
        linarith
      · change a * p₁.2.2 + b * p₂.2.2 ≤ 0 * (Φ u₀).2.2
        have h1' : a * p₁.2.2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h13 ha
          rwa [← mul_assoc, ha1, zero_mul] at this
        have h2' : b * p₂.2.2 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left h23 hb
          rwa [← mul_assoc, hb2, zero_mul] at this
        linarith
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      let q := (a * lam₁ / lam) • q₁ + (b * lam₂ / lam) • q₂
      have hq : q ∈ D₁ :=
        hD₁_conv hq₁ hq₂ (div_nonneg (mul_nonneg ha hlam₁) hlam_pos.le)
          (div_nonneg (mul_nonneg hb hlam₂) hlam_pos.le)
          (by rw [← add_div, div_self hlam_pos.ne'])
      refine ⟨lam, q, hq, hlam, ?_, ?_, ?_⟩
      · have hq1 : lam * q.1 = a * (lam₁ * q₁.1) + b * (lam₂ * q₂.1) := by
          change lam * (a * lam₁ / lam * q₁.1 + b * lam₂ / lam * q₂.1) = _
          field_simp [hlam_pos.ne']
        change lam * q.1 ≤ a * p₁.1 + b * p₂.1
        rw [hq1]
        exact add_le_add (mul_le_mul_of_nonneg_left h11 ha) (mul_le_mul_of_nonneg_left h21 hb)
      · have hq2 : lam * q.2.1 = a * (lam₁ * q₁.2.1) + b * (lam₂ * q₂.2.1) := by
          change lam * (a * lam₁ / lam * q₁.2.1 + b * lam₂ / lam * q₂.2.1) = _
          field_simp [hlam_pos.ne']
        change lam * q.2.1 ≤ a * p₁.2.1 + b * p₂.2.1
        rw [hq2]
        exact add_le_add (mul_le_mul_of_nonneg_left h12 ha) (mul_le_mul_of_nonneg_left h22 hb)
      · have hq3 : lam * q.2.2 = a * (lam₁ * q₁.2.2) + b * (lam₂ * q₂.2.2) := by
          change lam * (a * lam₁ / lam * q₁.2.2 + b * lam₂ / lam * q₂.2.2) = _
          field_simp [hlam_pos.ne']
        change a * p₁.2.2 + b * p₂.2.2 ≤ lam * q.2.2
        rw [hq3]
        exact add_le_add (mul_le_mul_of_nonneg_left h13 ha) (mul_le_mul_of_nonneg_left h23 hb)
  have hK_closed : IsClosed K_cone := by
    rw [← isSeqClosed_iff_isClosed]
    intro ps p hps htend
    choose lam q hqD hlam h1 h2 h3 using hps
    have htend1 : Tendsto (fun n ↦ (ps n).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp htend
    obtain ⟨B, hB⟩ := htend1.bddAbove_range
    have hmem : ∀ n, (lam n, q n) ∈ Icc 0 B ×ˢ D₁ := fun n ↦ by
      refine ⟨⟨hlam n, ?_⟩, hqD n⟩
      have hq1 : (q n).1 = 1 := hD₁_fst _ (hqD n)
      have hle : lam n ≤ (ps n).1 := by simpa [hq1] using h1 n
      exact hle.trans (hB ⟨n, rfl⟩)
    obtain ⟨⟨lam₀, q₀⟩, ⟨⟨hlam₀_nn, _⟩, hq₀D⟩, φ, hφ_mono, hsub⟩ :=
      (isCompact_Icc.prod hD₁_comp).tendsto_subseq hmem
    have hlam_t : Tendsto (fun n ↦ lam (φ n)) atTop (𝓝 lam₀) :=
      (continuous_fst.tendsto _).comp hsub
    have hq_t : Tendsto (fun n ↦ q (φ n)) atTop (𝓝 q₀) :=
      (continuous_snd.tendsto _).comp hsub
    have hp_t : Tendsto (fun n ↦ ps (φ n)) atTop (𝓝 p) := htend.comp hφ_mono.tendsto_atTop
    refine ⟨lam₀, q₀, hq₀D, hlam₀_nn, ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto (hlam_t.mul ((continuous_fst.tendsto _).comp hq_t))
        ((continuous_fst.tendsto _).comp hp_t) (Eventually.of_forall fun n ↦ h1 (φ n))
    · exact le_of_tendsto_of_tendsto
        (hlam_t.mul ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hq_t))
        ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hp_t)
        (Eventually.of_forall fun n ↦ h2 (φ n))
    · exact le_of_tendsto_of_tendsto
        ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hp_t)
        (hlam_t.mul ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hq_t))
        (Eventually.of_forall fun n ↦ h3 (φ n))
  -- Separation for every δ > 0
  have hsep : ∀ δ : ℝ, 0 < δ →
      ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧ ρ * R' + ν * Θ' < pStar + δ := by
    intro δ hδ
    have hnot : (R', Θ', pStar + δ) ∉ K_cone := by
      rintro ⟨lam, q, hqD, hlam, h1, h2, h3⟩
      have hlam_le : lam ≤ R' := by simpa [hD₁_fst q hqD] using h1
      have hmemF : (lam, q) ∈ F := ⟨⟨⟨hlam, hlam_le⟩, hqD⟩, h2⟩
      have hle : lam * q.2.2 ≤ pStar := hmax hmemF
      linarith
    obtain ⟨f, α, hltK, hgt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hnot
    have hfK : ∀ p ∈ K_cone, f p ≤ 0 := by
      intro p hp
      by_contra hpos
      push Not at hpos
      set M := (max α 0 + 1) / f p
      have hM : 0 < M := div_pos (by positivity) hpos
      have hMp := hltK (M • p) (hK_smul hM.le hp)
      rw [map_smul, smul_eq_mul] at hMp
      have hval : M * f p = max α 0 + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [le_max_left α 0]
    have hα_pos : 0 < α := by simpa using hltK 0 hK_zero
    set a := f (1, 0, 0)
    set b := f (0, 1, 0)
    set c := f (0, 0, 1)
    have hf_eval : ∀ t x y : ℝ, f (t, x, y) = a * t + b * x + c * y := fun t x y ↦ by
      have hdec : (t, x, y) =
          t • (1, 0, 0) + x • (0, 1, 0) + y • (0, 0, 1) := by ext <;> simp
      rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      ring
    have ha : a ≤ 0 := hfK (1, 0, 0) ⟨0, Φ u₀, hq₀, le_rfl, by simp, by simp, by simp⟩
    have hb : b ≤ 0 := hfK (0, 1, 0) ⟨0, Φ u₀, hq₀, le_rfl, by simp, by simp, by simp⟩
    have hc_nn : 0 ≤ c := by
      have hneg : f (0, 0, -1) ≤ 0 :=
        hfK (0, 0, -1) ⟨0, Φ u₀, hq₀, le_rfl, by simp, by simp, by simp⟩
      have : f (0, 0, -1) = -c := by rw [hf_eval]; ring
      linarith
    have hgt' : 0 < a * R' + b * Θ' + c * (pStar + δ) := by
      rw [← hf_eval]; linarith
    have hc_pos : 0 < c := by
      by_contra hle
      have hc0 : c = 0 := le_antisymm (not_lt.mp hle) hc_nn
      have haR : a * R' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hR'.le
      have hbΘ : b * Θ' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hΘ'.le
      rw [hc0, zero_mul, add_zero] at hgt'
      linarith
    refine ⟨-a / c, -b / c, ⟨div_nonneg (neg_nonneg.mpr ha) hc_pos.le,
      div_nonneg (neg_nonneg.mpr hb) hc_pos.le, fun L hL ↦ ?_⟩, ?_⟩
    · by_cases hL0 : L = 0
      · simp [hL0]
      · let e : EuclideanSpace ℝ X := WithLp.toLp 2 L
        have he_pos : 0 < ‖e‖ := by
          have hne0 : ‖e‖ ≠ 0 := by
            intro h
            exact hL0 ((dotProduct_self_eq_zero_iff L).mp
              (by rw [← toLp_norm_sq, h, zero_pow two_ne_zero]))
          exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
        let u : EuclideanSpace ℝ X := ‖e‖⁻¹ • e
        have huS : u ∈ S₁ := by
          refine ⟨?_, ?_⟩
          · rw [mem_perturbationSubspace_iff]
            change (‖e‖⁻¹ • L) ⬝ᵥ sqrtVec pX = 0
            rw [smul_dotProduct, smul_eq_mul, hL, mul_zero]
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he_pos),
              inv_mul_cancel₀ he_pos.ne']
        have hqK : Φ u ∈ K_cone :=
          ⟨1, Φ u, subset_convexHull ℝ E₁ ⟨u, huS, rfl⟩, zero_le_one,
            by simp, by simp, by simp⟩
        have hfu : a * 1 + b * (u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp)) + c * (u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) ≤ 0 := by
          simpa [Φ, hf_eval] using hfK (Φ u) hqK
        have hdiv : u.ofLp ⬝ᵥ (V *ᵥ u.ofLp) ≤
            (-a / c) * 1 + (-b / c) * (u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp)) := by
          rw [← mul_le_mul_iff_right₀ hc_pos]
          have : ((-a / c) * 1 + (-b / c) * (u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp))) * c =
              -a - b * (u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp)) := by field_simp [hc_pos.ne']; ring
          linarith
        have hof : L = ‖e‖ • u.ofLp := by
          change L = ‖e‖ • (‖e‖⁻¹ • L)
          rw [smul_smul, mul_inv_cancel₀ he_pos.ne', one_smul]
        rw [hof, smul_dotProduct_mulVec, smul_dotProduct_self, smul_dotProduct_mulVec,
          ofLp_dotProduct_self, huS.2, one_pow]
        have hsq : 0 ≤ ‖e‖ ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hdiv hsq
        linarith
    · rw [← mul_lt_mul_iff_right₀ hc_pos]
      have : ((-a / c) * R' + (-b / c) * Θ') * c = -a * R' - b * Θ' := by
        field_simp [hc_pos.ne']; ring
      linarith
  -- Extract convergent subsequence `(ρ_n, ν_n) → (ρ*, ν*)`
  have hseq : ∀ n : ℕ, ∃ p : ℝ × ℝ,
      IsSDPDualFeasible pX V Λ p.1 p.2 ∧
      p.1 * R' + p.2 * Θ' < pStar + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨ρ, ν, hdual, hlt⟩ := hsep (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(ρ, ν), hdual, hlt⟩
  choose seq hseq_dual hseq_lt using hseq
  have hbox : ∀ n : ℕ, seq n ∈ Icc 0 ((pStar + 1) / R') ×ˢ Icc 0 ((pStar + 1) / Θ') := fun n ↦ by
    have hρ : 0 ≤ (seq n).1 := (hseq_dual n).1
    have hν : 0 ≤ (seq n).2 := (hseq_dual n).2.1
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hbd : (seq n).1 * R' + (seq n).2 * Θ' ≤ pStar + 1 := by linarith [hseq_lt n]
    refine ⟨⟨hρ, (le_div_iff₀ hR').2 (by nlinarith)⟩, ⟨hν, (le_div_iff₀ hΘ').2 (by nlinarith)⟩⟩
  obtain ⟨⟨ρS, νS⟩, ⟨⟨hρS, _⟩, ⟨hνS, _⟩⟩, φ, hφ_mono, hsub⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hbox
  have hρ_t : Tendsto (fun n ↦ (seq (φ n)).1) atTop (𝓝 ρS) :=
    (continuous_fst.tendsto _).comp hsub
  have hν_t : Tendsto (fun n ↦ (seq (φ n)).2) atTop (𝓝 νS) :=
    (continuous_snd.tendsto _).comp hsub
  have hdualS : IsSDPDualFeasible pX V Λ ρS νS := by
    refine ⟨hρS, hνS, fun L hL ↦ ?_⟩
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hρ_t.mul tendsto_const_nhds).add (hν_t.mul tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ (hseq_dual (φ n)).2.2 L hL)
  have hval_le : ρS * R' + νS * Θ' ≤ pStar := by
    have hzero : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hrhs : Tendsto (fun n : ℕ ↦ pStar + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 pStar) := by
      simpa using tendsto_const_nhds.add hzero
    exact le_of_tendsto_of_tendsto
      ((hρ_t.mul tendsto_const_nhds).add (hν_t.mul tendsto_const_nhds)) hrhs
      (Eventually.of_forall fun n ↦ (hseq_lt (φ n)).le)
  have hmix_le : eitMixOpt pX V Λ R' Θ' ≤ sdpDualOpt pX V Λ R' Θ' :=
    eitMixOpt_le_sdpDualOpt hR'.le hΘ'.le
  have hdual_le : sdpDualOpt pX V Λ R' Θ' ≤ ρS * R' + νS * Θ' := by
    rw [sdpDualOpt_def]
    refine csInf_le ⟨0, ?_⟩ ⟨ρS, νS, hdualS, rfl⟩
    rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
    exact add_nonneg (mul_nonneg hρ hR'.le) (mul_nonneg hν hΘ'.le)
  have heq1 : ρS * R' + νS * Θ' = eitMixOpt pX V Λ R' Θ' := by linarith
  have heq2 : eitMixOpt pX V Λ R' Θ' = sdpDualOpt pX V Λ R' Θ' := by linarith
  exact ⟨lamS, qS, ρS, νS, hFS.1.1.1, hFS.1.1.2, hFS.1.2, hFS.2, hdualS, hpStar_eq, heq1, heq2⟩

/-- Strong SDP duality and dual attainment: for any `0 < R'` and `0 < Θ'`, there exists an
SDP-dual feasible pair `(ρ, ν)` whose objective attains `eitMixOpt` and `sdpDualOpt`. -/
theorem exists_sdpDual_attained_eq_mixOpt [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {R' Θ' : ℝ} (hR' : 0 < R') (hΘ' : 0 < Θ') :
    ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧
      ρ * R' + ν * Θ' = eitMixOpt pX V Λ R' Θ' ∧
      eitMixOpt pX V Λ R' Θ' = sdpDualOpt pX V Λ R' Θ' := by
  by_cases hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty
  · obtain ⟨_, _, ρ, ν, _, _, _, _, hdual, _, heq1, heq2⟩ :=
      exists_cone_max_and_sdpDual_attained hR' hΘ' hne
    exact ⟨ρ, ν, hdual, heq1, heq2⟩
  · have hdual0 : IsSDPDualFeasible pX V Λ 0 0 := by
      refine ⟨le_rfl, le_rfl, fun L hL ↦ ?_⟩
      rw [eq_zero_of_sphere_empty hne hL]
      simp
    have hmix0 : eitMixOpt pX V Λ R' Θ' = 0 := by
      rw [eitMixOpt_def]
      have hset : {v : ℝ | ∃ (n : ℕ) (w : Fin n → ℝ) (L : Fin n → X → ℝ),
          (∀ i, 0 ≤ w i) ∧ (∀ i, L i ⬝ᵥ sqrtVec pX = 0) ∧
          (∑ i, w i * (L i ⬝ᵥ L i) ≤ R') ∧ (∑ i, w i * (L i ⬝ᵥ (Λ *ᵥ L i)) ≤ Θ') ∧
          v = ∑ i, w i * (L i ⬝ᵥ (V *ᵥ L i))} = {0} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, w, L, _, ho, _, _, rfl⟩
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [eq_zero_of_sphere_empty hne (ho i)]
          simp
        · rintro rfl
          exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
            by simp [hR'.le], by simp [hΘ'.le], by simp⟩
      rw [hset, csSup_singleton]
    have hsdp0 : sdpDualOpt pX V Λ R' Θ' = 0 := by
      have h1 : 0 ≤ sdpDualOpt pX V Λ R' Θ' := by
        rw [← hmix0]; exact eitMixOpt_le_sdpDualOpt hR'.le hΘ'.le
      have h2 : sdpDualOpt pX V Λ R' Θ' ≤ 0 := by
        rw [sdpDualOpt_def]
        refine csInf_le ⟨0, ?_⟩ ⟨0, 0, hdual0, by simp⟩
        rintro _ ⟨ρ, ν, ⟨hρ, hν, _⟩, rfl⟩
        exact add_nonneg (mul_nonneg hρ hR'.le) (mul_nonneg hν hΘ'.le)
      linarith
    exact ⟨0, 0, hdual0, by simp [hmix0], by rw [hmix0, hsdp0]⟩

end StrongDuality

/-! ### 3. Rank-1 Attainment via 1D IVT on $\ker K(\rho^*, \nu^*)$ -/

section RankOneAttainment

variable {X : Type*}

/-- Rank-1 attainment for symmetric `V, Λ` and `0 < R'`, `0 < Θ'`: there exists a single valid
perturbation vector `L : X → ℝ` satisfying both quadratic constraints and achieving `sdpDualOpt`.
Proved by applying the 1D intermediate value theorem on a great-circle arc inside the nullspace of
$K(\rho^*, \nu^*)$ restricted to $\mathcal{S}^{\perp}$. -/
theorem exists_rankOne_attained_eq_sdpDualOpt [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {R' Θ' : ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hR' : 0 < R') (hΘ' : 0 < Θ') :
    ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ⬝ᵥ L ≤ R' ∧ L ⬝ᵥ (Λ *ᵥ L) ≤ Θ' ∧
      L ⬝ᵥ (V *ᵥ L) = sdpDualOpt pX V Λ R' Θ' := by
  classical
  by_cases hne : ({u : EuclideanSpace ℝ X | u ∈ perturbationSubspace pX ∧ ‖u‖ = 1}).Nonempty
  · obtain ⟨lam, q, ρ, ν, hlam_nn, hlam_le, hqD, hqΘ, hdual, hlam_val, hdual_val, hmix_eq⟩ :=
      exists_cone_max_and_sdpDual_attained hR' hΘ' hne
    by_cases hlam0 : lam = 0
    · refine ⟨0, by simp, by simpa using hR'.le, by simpa using hΘ'.le, ?_⟩
      rw [← hmix_eq, ← hlam_val, hlam0, zero_mul]
      simp
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      obtain ⟨ι, hι, z, c, hzs, _, hc_pos, hc_sum, hq_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hqD
      have hu_ex : ∀ i : ι, ∃ u : EuclideanSpace ℝ X,
          (u ∈ perturbationSubspace pX ∧ ‖u‖ = 1) ∧
          ((1 : ℝ), u.ofLp ⬝ᵥ (Λ *ᵥ u.ofLp), u.ofLp ⬝ᵥ (V *ᵥ u.ofLp)) = z i := fun i ↦
        hzs ⟨i, rfl⟩
      choose u huS huΦ using hu_ex
      have hι_ne : Nonempty ι := by
        by_contra hemp
        have : IsEmpty ι := not_nonempty_iff.mp hemp
        simp at hc_sum
      set K : Matrix X X ℝ := -V + ρ • (1 : Matrix X X ℝ) + ν • Λ
      have hK_herm : K.IsHermitian := quad_isHermitian_K hV hΛ ρ ν
      have hK_psd : ∀ v : X → ℝ, v ⬝ᵥ sqrtVec pX = 0 → 0 ≤ v ⬝ᵥ (K *ᵥ v) := fun v hv ↦ by
        rw [dotProduct_K_mulVec]
        linarith [hdual.2.2 v hv]
      have hq1 : q.1 = 1 := by
        rw [← hq_eq]
        simp [Prod.fst_sum, ← huΦ, hc_sum]
      have hq21 : q.2.1 = ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (Λ *ᵥ (u i).ofLp)) := by
        rw [← hq_eq]
        simp [Prod.snd_sum, Prod.fst_sum, ← huΦ]
      have hq22 : q.2.2 = ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (V *ᵥ (u i).ofLp)) := by
        rw [← hq_eq]
        simp [Prod.snd_sum, ← huΦ]
      have hK_sum : lam * (∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp))) +
          ρ * (R' - lam) + ν * (Θ' - lam * q.2.1) = 0 := by
        have hinner : ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp)) =
            -q.2.2 + ρ + ν * q.2.1 := by
          have hterm : ∀ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp)) =
              -(c i * ((u i).ofLp ⬝ᵥ (V *ᵥ (u i).ofLp))) +
                ρ * c i + ν * (c i * ((u i).ofLp ⬝ᵥ (Λ *ᵥ (u i).ofLp))) := fun i ↦ by
            rw [dotProduct_K_mulVec, ofLp_dotProduct_self, (huS i).2, one_pow]
            ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
            hc_sum, mul_one, hq21, hq22]
        rw [hinner]
        linarith
      have hterm_nn : 0 ≤ lam * (∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp))) :=
        mul_nonneg hlam_nn (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hc_pos i).le (hK_psd _ ((mem_perturbationSubspace_iff pX _).mp (huS i).1)))
      have hρ_nn : 0 ≤ ρ * (R' - lam) := mul_nonneg hdual.1 (sub_nonneg.mpr hlam_le)
      have hν_nn : 0 ≤ ν * (Θ' - lam * q.2.1) := mul_nonneg hdual.2.1 (sub_nonneg.mpr hqΘ)
      have hcsR : ρ * (R' - lam) = 0 := by linarith
      have hcsΘ : ν * (Θ' - lam * q.2.1) = 0 := by linarith
      have hK_zero_sum : ∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp)) = 0 := by
        have : lam * (∑ i : ι, c i * ((u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp))) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hlam_pos.ne'
      have huK : ∀ i : ι, (u i).ofLp ⬝ᵥ (K *ᵥ (u i).ofLp) = 0 := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hc_pos j).le
          (hK_psd _ ((mem_perturbationSubspace_iff pX _).mp (huS j).1))).mp
            hK_zero_sum i (Finset.mem_univ i)
        exact (mul_eq_zero.mp hi).resolve_left (hc_pos i).ne'
      -- Choose `i_min, i_max` bracketing `target := q.2.1`
      let fΛ : ι → ℝ := fun i ↦ (u i).ofLp ⬝ᵥ (Λ *ᵥ (u i).ofLp)
      obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ fΛ Finset.univ_nonempty
      obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ fΛ Finset.univ_nonempty
      have hmin_le : fΛ i_min ≤ q.2.1 := by
        rw [hq21]
        calc fΛ i_min = (∑ i : ι, c i) * fΛ i_min := by rw [hc_sum, one_mul]
          _ = ∑ i : ι, c i * fΛ i_min := Finset.sum_mul _ _ _
          _ ≤ ∑ i : ι, c i * fΛ i :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ i)) (hc_pos i).le
      have hle_max : q.2.1 ≤ fΛ i_max := by
        rw [hq21]
        calc ∑ i : ι, c i * fΛ i
            ≤ ∑ i : ι, c i * fΛ i_max :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) (hc_pos i).le
          _ = (∑ i : ι, c i) * fΛ i_max := (Finset.sum_mul _ _ _).symm
          _ = fΛ i_max := by rw [hc_sum, one_mul]
      -- Construct unit vector `uStar ∈ S₁ ∩ ker(K)` with `uStar ⬝ᵥ Λ uStar = q.2.1`
      let e₁ := u i_min
      let e₂ := u i_max
      have huStar : ∃ uS : EuclideanSpace ℝ X,
          uS ∈ perturbationSubspace pX ∧ ‖uS‖ = 1 ∧
          uS.ofLp ⬝ᵥ (K *ᵥ uS.ofLp) = 0 ∧ uS.ofLp ⬝ᵥ (Λ *ᵥ uS.ofLp) = q.2.1 := by
        by_cases hdep : e₂ - (inner ℝ e₁ e₂) • e₁ = 0
        · have he2 : e₂ = (inner ℝ e₁ e₂) • e₁ := sub_eq_zero.mp hdep
          have hc2 : (inner ℝ e₁ e₂) ^ 2 = 1 := by
            have h1 : ‖e₂‖ ^ 2 = 1 := by rw [(huS i_max).2, one_pow]
            rw [he2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, (huS i_min).2, one_pow,
              mul_one] at h1
            exact h1
          have hfeq : fΛ i_max = fΛ i_min := by
            simp only [fΛ]
            have hof : e₂.ofLp = (inner ℝ e₁ e₂) • e₁.ofLp := by
              rw [← WithLp.ofLp_smul, ← he2]
            rw [hof, smul_dotProduct_mulVec, hc2, one_mul]
          refine ⟨e₁, (huS i_min).1, (huS i_min).2, huK i_min, ?_⟩
          change fΛ i_min = q.2.1
          linarith
        · let seg : ℝ → EuclideanSpace ℝ X := fun t ↦ (1 - t) • e₁ + t • e₂
          have hseg_ne : ∀ t : ℝ, seg t ≠ 0 := fun t h0 ↦ by
            by_cases ht : t = 0
            · have he1 : e₁ = 0 := by simpa [seg, ht] using h0
              have h1 : ‖e₁‖ = 1 := (huS i_min).2
              rw [he1, norm_zero] at h1
              norm_num at h1
            · have he2 : e₂ = (-(1 - t) / t) • e₁ := by
                have h1 : t • e₂ = -(1 - t) • e₁ := by
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
                calc e₂ = t⁻¹ • (t • e₂) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
                  _ = t⁻¹ • (-(1 - t) • e₁) := by rw [h1]
                  _ = (-(1 - t) / t) • e₁ := by rw [smul_smul]; congr 1; ring
              have hinn : inner ℝ e₁ e₂ = -(1 - t) / t := by
                rw [he2, inner_smul_right, real_inner_self_eq_norm_sq, (huS i_min).2, one_pow,
                  mul_one]
              exact hdep (by rw [hinn, ← he2, sub_self])
          let γ : ℝ → EuclideanSpace ℝ X := fun t ↦ ‖seg t‖⁻¹ • seg t
          have hγ_cont : Continuous γ :=
            (Continuous.inv₀ ((continuous_const.sub continuous_id).smul continuous_const |>.add
              (continuous_id.smul continuous_const) |>.norm)
              fun t ↦ norm_ne_zero_iff.mpr (hseg_ne t)).smul
              ((continuous_const.sub continuous_id).smul continuous_const |>.add
                (continuous_id.smul continuous_const))
          have hφ_cont : Continuous (fun t : ℝ ↦ (γ t).ofLp ⬝ᵥ (Λ *ᵥ (γ t).ofLp)) := by
            have hofLp : Continuous (fun t ↦ (γ t).ofLp) :=
              (PiLp.continuous_ofLp 2 (fun _ : X ↦ ℝ)).comp hγ_cont
            simp only [dotProduct, Matrix.mulVec]
            fun_prop
          have hγ0 : γ 0 = e₁ := by
            have h1 : ‖e₁‖ = 1 := (huS i_min).2
            simp [γ, seg, h1]
          have hγ1 : γ 1 = e₂ := by
            have h2 : ‖e₂‖ = 1 := (huS i_max).2
            simp [γ, seg, h2]
          have hmem : q.2.1 ∈ Icc ((γ 0).ofLp ⬝ᵥ (Λ *ᵥ (γ 0).ofLp))
              ((γ 1).ofLp ⬝ᵥ (Λ *ᵥ (γ 1).ofLp)) := by
            rw [hγ0, hγ1]; exact ⟨hmin_le, hle_max⟩
          obtain ⟨tS, _, htS⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmem
          have hcross12 : e₂.ofLp ⬝ᵥ (K *ᵥ e₁.ofLp) = 0 :=
            dotProduct_K_mulVec_eq_zero_of_quad_eq_zero hK_herm hK_psd
              ((mem_perturbationSubspace_iff pX _).mp (huS i_min).1)
              ((mem_perturbationSubspace_iff pX _).mp (huS i_max).1) (huK i_min)
          have hcross21 : e₁.ofLp ⬝ᵥ (K *ᵥ e₂.ofLp) = 0 := by
            rw [dotProduct_mulVec_comm_of_isHermitian hK_herm, hcross12]
          have hγ_orth : γ tS ∈ perturbationSubspace pX :=
            Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (huS i_min).1)
              (Submodule.smul_mem _ _ (huS i_max).1))
          have hγ_norm : ‖γ tS‖ = 1 := by
            have hpos : 0 < ‖seg tS‖ := norm_pos_iff.mpr (hseg_ne tS)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
              inv_mul_cancel₀ hpos.ne']
          have hγ_K : (γ tS).ofLp ⬝ᵥ (K *ᵥ (γ tS).ofLp) = 0 := by
            have hof : (γ tS).ofLp = ‖seg tS‖⁻¹ • ((1 - tS) • e₁.ofLp + tS • e₂.ofLp) := rfl
            rw [hof, smul_dotProduct_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
              Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
              smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
              dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              huK i_min, huK i_max, hcross12, hcross21]
            ring
          exact ⟨γ tS, hγ_orth, hγ_norm, hγ_K, htS⟩
      obtain ⟨uS, huS_orth, huS_norm, huS_K, huS_Λ⟩ := huStar
      let L : X → ℝ := Real.sqrt lam • uS.ofLp
      have hsqrt_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_nn
      refine ⟨L, ?_, ?_, ?_, ?_⟩
      · rw [smul_dotProduct, smul_eq_mul, (mem_perturbationSubspace_iff pX uS).mp huS_orth,
          mul_zero]
      · rw [smul_dotProduct_self, hsqrt_sq, ofLp_dotProduct_self, huS_norm, one_pow, mul_one]
        exact hlam_le
      · rw [smul_dotProduct_mulVec, hsqrt_sq, huS_Λ]
        exact hqΘ
      · have hV_u : uS.ofLp ⬝ᵥ (V *ᵥ uS.ofLp) = ρ + ν * q.2.1 := by
          rw [dotProduct_K_mulVec, ofLp_dotProduct_self, huS_norm, one_pow, mul_one, huS_Λ] at huS_K
          linarith
        rw [smul_dotProduct_mulVec, hsqrt_sq, hV_u, ← hmix_eq, ← hdual_val]
        linarith
  · obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ := exists_sdpDual_attained_eq_mixOpt
      (pX := pX) (V := V) (Λ := Λ) hR' hΘ'
    have hsdp0 : sdpDualOpt pX V Λ R' Θ' = 0 := by
      have h0 : IsSDPDualFeasible pX V Λ 0 0 := ⟨le_rfl, le_rfl, fun L hL ↦ by
        rw [eq_zero_of_sphere_empty hne hL]; simp⟩
      have hle : sdpDualOpt pX V Λ R' Θ' ≤ 0 := by
        rw [sdpDualOpt_def]
        refine csInf_le ⟨0, ?_⟩ ⟨0, 0, h0, by simp⟩
        rintro _ ⟨a, b, ⟨ha, hb, _⟩, rfl⟩
        exact add_nonneg (mul_nonneg ha hR'.le) (mul_nonneg hb hΘ'.le)
      have hge : 0 ≤ sdpDualOpt pX V Λ R' Θ' := by
        rw [← hmix_eq, ← hdual_val]
        exact add_nonneg (mul_nonneg hdual.1 hR'.le) (mul_nonneg hdual.2.1 hΘ'.le)
      linarith
    exact ⟨0, by simp, by simpa using hR'.le, by simpa using hΘ'.le, by simp [hsdp0]⟩

/-- The single-vector (rank-1) optimal value equals the dual SDP optimal value for symmetric
matrices `V, Λ` and `0 < R'`, `0 < Θ'`. -/
theorem eitRankOneOpt_eq_sdpDualOpt [Fintype X] {pX : PMF X} {V Λ : Matrix X X ℝ}
    {R' Θ' : ℝ} (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hR' : 0 < R') (hΘ' : 0 < Θ') :
    eitRankOneOpt pX V Λ R' Θ' = sdpDualOpt pX V Λ R' Θ' := by
  obtain ⟨L, hLo, hLR, hLΘ, hLV⟩ := exists_rankOne_attained_eq_sdpDualOpt hV hΛ hR' hΘ'
  obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ :=
    exists_sdpDual_attained_eq_mixOpt (pX := pX) (V := V) (Λ := Λ) hR' hΘ'
  rw [eitRankOneOpt_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨L ⬝ᵥ (V *ᵥ L), L, hLo, hLR, hLΘ, rfl⟩ ?_
    rintro _ ⟨M, hMo, hMR, hMΘ, rfl⟩
    have h1 := hdual.2.2 M hMo
    have h2 : ρ * (M ⬝ᵥ M) + ν * (M ⬝ᵥ (Λ *ᵥ M)) ≤ ρ * R' + ν * Θ' :=
      add_le_add (mul_le_mul_of_nonneg_left hMR hdual.1) (mul_le_mul_of_nonneg_left hMΘ hdual.2.1)
    linarith
  · refine le_csSup ⟨sdpDualOpt pX V Λ R' Θ', ?_⟩ ⟨L, hLo, hLR, hLΘ, hLV.symm⟩
    rintro _ ⟨M, hMo, hMR, hMΘ, rfl⟩
    have h1 := hdual.2.2 M hMo
    have h2 : ρ * (M ⬝ᵥ M) + ν * (M ⬝ᵥ (Λ *ᵥ M)) ≤ ρ * R' + ν * Θ' :=
      add_le_add (mul_le_mul_of_nonneg_left hMR hdual.1) (mul_le_mul_of_nonneg_left hMΘ hdual.2.1)
    linarith

end RankOneAttainment

/-! ### 4. Invariance of Optimal Utility to Source Distribution $P_U$ -/

section SourceInvariance

variable {U U₁ U₂ X : Type*}

/-- Construct an optimal perturbation family `L` for any source distribution `pU` with support of
size at least `2`, attaining `sdpDualOpt`. -/
private theorem exists_eitFeasible_attained_of_two_support [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' : ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hR' : 0 < R') (hΘ' : 0 < Θ')
    (pU : PMF U) (hsupp : ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ 0 < (pU u₁).toReal ∧ 0 < (pU u₂).toReal) :
    ∃ L : U → X → ℝ, IsEITSICFeasible pX Λ R' Θ' pU L ∧
      eitObjective V pU L = sdpDualOpt pX V Λ R' Θ' := by
  classical
  obtain ⟨L0, hL0o, hL0R, hL0Θ, hL0V⟩ :=
    exists_rankOne_attained_eq_sdpDualOpt (pX := pX) hV hΛ hR' hΘ'
  obtain ⟨u₁, u₂, hne, hp₁, hp₂⟩ := hsupp
  set p₁ := (pU u₁).toReal
  set p₂ := (pU u₂).toReal
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  set a₁ := Real.sqrt (p₂ / (p₁ * (p₁ + p₂)))
  set a₂ := Real.sqrt (p₁ / (p₂ * (p₁ + p₂)))
  have ha₁_sq : a₁ ^ 2 = p₂ / (p₁ * (p₁ + p₂)) :=
    Real.sq_sqrt (div_nonneg hp₂.le (mul_nonneg hp₁.le hp12.le))
  have ha₂_sq : a₂ ^ 2 = p₁ / (p₂ * (p₁ + p₂)) :=
    Real.sq_sqrt (div_nonneg hp₁.le (mul_nonneg hp₂.le hp12.le))
  have hwt_sq : p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2 = 1 := by
    rw [ha₁_sq, ha₂_sq]
    field_simp [hp₁.ne', hp₂.ne', hp12.ne']
    ring
  have hwt_lin : p₁ * a₁ - p₂ * a₂ = 0 := by
    have hsq : (p₁ * a₁) ^ 2 = (p₂ * a₂) ^ 2 := by
      rw [mul_pow, mul_pow, ha₁_sq, ha₂_sq]
      field_simp [hp₁.ne', hp₂.ne', hp12.ne']
    have h1 : 0 ≤ p₁ * a₁ := mul_nonneg hp₁.le (Real.sqrt_nonneg _)
    have h2 : 0 ≤ p₂ * a₂ := mul_nonneg hp₂.le (Real.sqrt_nonneg _)
    have heq : p₁ * a₁ = p₂ * a₂ := by nlinarith
    linarith
  let L : U → X → ℝ := fun u ↦ if u = u₁ then a₁ • L0 else if u = u₂ then (-a₂) • L0 else 0
  have hsum_quad : ∀ (A : Matrix X X ℝ),
      ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (A *ᵥ L u)) = L0 ⬝ᵥ (A *ᵥ L0) := fun A ↦ by
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) →
        (pU u).toReal * (L u ⬝ᵥ (A *ᵥ L u)) = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [L, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U)) (fun u _ hu ↦ hsupp2 u hu),
      Finset.sum_pair hne]
    simp only [L, ↓reduceIte, hne.symm, smul_dotProduct_mulVec, neg_sq]
    calc p₁ * (a₁ ^ 2 * (L0 ⬝ᵥ (A *ᵥ L0))) + p₂ * (a₂ ^ 2 * (L0 ⬝ᵥ (A *ᵥ L0)))
        = (p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2) * (L0 ⬝ᵥ (A *ᵥ L0)) := by ring
      _ = L0 ⬝ᵥ (A *ᵥ L0) := by rw [hwt_sq, one_mul]
  refine ⟨L, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h1 := hsum_quad 1
    simp only [Matrix.one_mulVec] at h1
    rw [h1]
    exact hL0R
  · rw [hsum_quad Λ]
    exact hL0Θ
  · intro u
    by_cases h1 : u = u₁
    · simp [L, h1, smul_dotProduct, hL0o]
    · by_cases h2 : u = u₂
      · simp [L, h2, hne.symm, smul_dotProduct, hL0o]
      · simp [L, h1, h2]
  · intro x
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) → (pU u).toReal * L u x = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [L, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U)) (fun u _ hu ↦ hsupp2 u hu),
      Finset.sum_pair hne]
    simp only [L, ↓reduceIte, hne.symm, Pi.smul_apply, smul_eq_mul]
    calc p₁ * (a₁ * L0 x) + p₂ * (-a₂ * L0 x)
        = (p₁ * a₁ - p₂ * a₂) * L0 x := by ring
      _ = 0 := by rw [hwt_lin, zero_mul]
  · rw [eitObjective_def, hsum_quad V, hL0V]

/-- For any source distribution `pU` whose support has size at least `2`, `eitOptValueFixedPU`
equals `sdpDualOpt` (and is therefore independent of `pU`). -/
theorem eitOptValueFixedPU_eq_sdpDualOpt [Fintype U] [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R' Θ' : ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hR' : 0 < R') (hΘ' : 0 < Θ')
    (pU : PMF U) (hsupp : ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ 0 < (pU u₁).toReal ∧ 0 < (pU u₂).toReal) :
    eitOptValueFixedPU pX V Λ R' Θ' pU = sdpDualOpt pX V Λ R' Θ' := by
  obtain ⟨L, hfeas, hobj⟩ := exists_eitFeasible_attained_of_two_support hV hΛ hR' hΘ' pU hsupp
  obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ :=
    exists_sdpDual_attained_eq_mixOpt (pX := pX) (V := V) (Λ := Λ) hR' hΘ'
  refine le_antisymm (eitOptValueFixedPU_le_sdpDualOpt hR'.le hΘ'.le pU) ?_
  rw [eitOptValueFixedPU_def]
  refine le_csSup ⟨sdpDualOpt pX V Λ R' Θ', ?_⟩ ⟨L, hfeas, hobj.symm⟩
  rintro _ ⟨M, hM, rfl⟩
  exact (eitObjective_le_sdpDual hM hdual).trans (by linarith)

/-- Cross-distribution invariance of optimal utility: any two source distributions `pU₁ : PMF U₁`
and `pU₂ : PMF U₂` with support of size at least `2` yield the exact same optimal value
`eitOptValueFixedPU`. -/
theorem eitOptValueFixedPU_eq_of_two_support [Fintype U₁] [Fintype U₂] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' : ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hR' : 0 < R') (hΘ' : 0 < Θ')
    (pU₁ : PMF U₁) (pU₂ : PMF U₂)
    (hsupp₁ : ∃ u₁ u₂ : U₁, u₁ ≠ u₂ ∧ 0 < (pU₁ u₁).toReal ∧ 0 < (pU₁ u₂).toReal)
    (hsupp₂ : ∃ u₁ u₂ : U₂, u₁ ≠ u₂ ∧ 0 < (pU₂ u₁).toReal ∧ 0 < (pU₂ u₂).toReal) :
    eitOptValueFixedPU pX V Λ R' Θ' pU₁ = eitOptValueFixedPU pX V Λ R' Θ' pU₂ := by
  rw [eitOptValueFixedPU_eq_sdpDualOpt hV hΛ hR' hΘ' pU₁ hsupp₁,
    eitOptValueFixedPU_eq_sdpDualOpt hV hΛ hR' hΘ' pU₂ hsupp₂]

/-- Joint strong duality: whenever `2 ≤ Fintype.card U`, the joint optimal value
`eitOptValue U pX V Λ R' Θ'` equals `sdpDualOpt pX V Λ R' Θ'`. -/
theorem eitOptValue_eq_sdpDualOpt (U : Type*) [Fintype U] [Fintype X] {pX : PMF X}
    {V Λ : Matrix X X ℝ} {R' Θ' : ℝ}
    (hU : 2 ≤ Fintype.card U) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hR' : 0 < R') (hΘ' : 0 < Θ') :
    eitOptValue U pX V Λ R' Θ' = sdpDualOpt pX V Λ R' Θ' := by
  classical
  obtain ⟨u₁, u₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  let f : U → ℝ≥0∞ := fun u ↦ if u = u₁ then (2 : ℝ≥0∞)⁻¹ else if u = u₂ then (2 : ℝ≥0∞)⁻¹ else 0
  have hf : ∑ u : U, f u = 1 := by
    have hsupp2 : ∀ u : U, u ∉ ({u₁, u₂} : Finset U) → f u = 0 := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [f, hu.1, hu.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset U)) (fun u _ hu ↦ hsupp2 u hu),
      Finset.sum_pair hne]
    simp [f, hne.symm, ENNReal.inv_two_add_inv_two]
  let pU : PMF U := PMF.ofFintype f hf
  have hsupp : ∃ a b : U, a ≠ b ∧ 0 < (pU a).toReal ∧ 0 < (pU b).toReal := by
    refine ⟨u₁, u₂, hne, ?_, ?_⟩
    · simp [pU, f]
    · simp [pU, f, hne.symm]
  obtain ⟨L, hfeas, hobj⟩ := exists_eitFeasible_attained_of_two_support hV hΛ hR' hΘ' pU hsupp
  obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ :=
    exists_sdpDual_attained_eq_mixOpt (pX := pX) (V := V) (Λ := Λ) hR' hΘ'
  refine le_antisymm (eitOptValue_le_sdpDualOpt U hR'.le hΘ'.le) ?_
  rw [eitOptValue_def]
  refine le_csSup ⟨sdpDualOpt pX V Λ R' Θ', ?_⟩ ⟨pU, L, hfeas, hobj.symm⟩
  rintro _ ⟨qU, M, hM, rfl⟩
  exact (eitObjective_le_sdpDual hM hdual).trans (by linarith)

/-- Lagrangian objective evaluation under KKT conditions: at any KKT-stationary primal/dual pair
satisfying complementary slackness for the rate and leakage constraints, `eitObjective V pU L`
equals `ρ * R' + ν * Θ'`. -/
theorem lagrangian_dual_value_eq_of_kkt [Fintype U] [Fintype X] [DecidableEq X]
    {V Λ : Matrix X X ℝ} {R' Θ' ρ ν : ℝ} {pU : PMF U} {L : U → X → ℝ}
    (hstat : ∀ u : U, 0 < (pU u).toReal →
      (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L u = 0)
    (hcsR : ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) - R') = 0)
    (hcsΘ : ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) - Θ') = 0) :
    eitObjective V pU L = ρ * R' + ν * Θ' := by
  have hterm : ∀ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u)) =
      (pU u).toReal * (ρ * (L u ⬝ᵥ L u) + ν * (L u ⬝ᵥ (Λ *ᵥ L u))) := fun u ↦ by
    by_cases hp : (pU u).toReal = 0
    · simp [hp]
    · have hpos : 0 < (pU u).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      have hK0 : L u ⬝ᵥ ((-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L u) = 0 := by
        rw [hstat u hpos, dotProduct_zero]
      rw [dotProduct_K_mulVec] at hK0
      have hquad : L u ⬝ᵥ (V *ᵥ L u) = ρ * (L u ⬝ᵥ L u) + ν * (L u ⬝ᵥ (Λ *ᵥ L u)) := by linarith
      rw [hquad]
  calc eitObjective V pU L
      = ∑ u : U, (pU u).toReal * (ρ * (L u ⬝ᵥ L u) + ν * (L u ⬝ᵥ (Λ *ᵥ L u))) :=
        Finset.sum_congr rfl fun u _ ↦ hterm u
    _ = ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u)) +
          ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ρ * R' + ν * Θ' := by linarith

end SourceInvariance

/-! ### 5. KKT Stationarity and Multiplier Existence -/

section KKTConditions

variable {U X : Type*}

/-- Elimination of orthogonality and zero-mean consistency multipliers under Lagrangian
stationarity: when `V` and `Λ` are symmetric and fix `sqrtVec pX`, stationarity with respect to
every `L u` forces `μ = -(∑ u, ξ u) • sqrtVec pX` and `(-V + ρ • 1 + ν • Λ) *ᵥ L u = 0` for every
`u` with `(pU u).toReal > 0`. -/
theorem kkt_stationarity_implies_K_mulVec_eq_zero [Fintype U] [Fintype X] [DecidableEq X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' ρ ν : ℝ}
    {pU : PMF U} {L : U → X → ℝ} {ξ : U → ℝ} {μ : X → ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX)
    (hfeas : IsEITSICFeasible pX Λ R' Θ' pU L)
    (hstat : ∀ u : U, (2 * (pU u).toReal) • (V *ᵥ L u - ρ • L u - ν • (Λ *ᵥ L u)) -
      ξ u • sqrtVec pX - (pU u).toReal • μ = 0) :
    μ = -(∑ u : U, ξ u) • sqrtVec pX ∧
      ∀ u : U, 0 < (pU u).toReal →
        (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L u = 0 := by
  classical
  obtain ⟨_, _, hortho, hcons⟩ := hfeas
  have hsumL : ∑ u : U, (pU u).toReal • L u = 0 := by
    funext x
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcons x
  have hsum_mul : ∀ A : Matrix X X ℝ, ∑ u : U, (pU u).toReal • (A *ᵥ L u) = 0 := fun A ↦ by
    have : ∑ u : U, (pU u).toReal • (A *ᵥ L u) = A *ᵥ (∑ u : U, (pU u).toReal • L u) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun u _ ↦ (Matrix.mulVec_smul _ _ _).symm
    rw [this, hsumL, Matrix.mulVec_zero]
  have hsum_stat : ∑ u : U, ((2 * (pU u).toReal) • (V *ᵥ L u - ρ • L u - ν • (Λ *ᵥ L u)) -
      ξ u • sqrtVec pX - (pU u).toReal • μ) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ hstat u
  have hfirst_zero :
      ∑ u : U, (2 * (pU u).toReal) • (V *ᵥ L u - ρ • L u - ν • (Λ *ᵥ L u)) = 0 := by
    have hsplit : ∀ u : U, (2 * (pU u).toReal) • (V *ᵥ L u - ρ • L u - ν • (Λ *ᵥ L u)) =
        (2 : ℝ) • ((pU u).toReal • (V *ᵥ L u)) - (2 * ρ) • ((pU u).toReal • L u) -
          (2 * ν) • ((pU u).toReal • (Λ *ᵥ L u)) := fun u ↦ by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_mul V, hsumL, hsum_mul Λ,
      smul_zero, sub_self]
  have hμ : μ = -(∑ u : U, ξ u) • sqrtVec pX := by
    simp only [Finset.sum_sub_distrib, hfirst_zero, zero_sub, ← Finset.sum_smul,
      pU.sum_toReal_eq_one, one_smul] at hsum_stat
    have hneg : -((∑ u : U, ξ u) • sqrtVec pX) = μ := sub_eq_zero.mp hsum_stat
    rw [← hneg, neg_smul]
  refine ⟨hμ, fun u hu ↦ ?_⟩
  set K : Matrix X X ℝ := -V + ρ • (1 : Matrix X X ℝ) + ν • Λ
  have hK_herm : K.IsHermitian := quad_isHermitian_K hV hΛ ρ ν
  have hK_eig : K *ᵥ sqrtVec pX = (-1 + ρ + ν) • sqrtVec pX := by
    simp only [K, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hV_eig, hΛ_eig]
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  set γ := ((pU u).toReal * (∑ k : U, ξ k) - ξ u) / (2 * (pU u).toReal)
  have h2p : 2 * (pU u).toReal ≠ 0 := by positivity
  have hKL : K *ᵥ L u = γ • sqrtVec pX := by
    have hst := hstat u
    rw [hμ] at hst
    have hlin : (2 * (pU u).toReal) • (K *ᵥ L u) =
        ((pU u).toReal * (∑ k : U, ξ k) - ξ u) • sqrtVec pX := by
      funext x
      have hx := congr_fun hst x
      have hKx : (K *ᵥ L u) x = -((V *ᵥ L u) x - ρ * L u x - ν * (Λ *ᵥ L u) x) := by
        simp only [K, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
      rw [hKx]
      linarith
    calc K *ᵥ L u = (2 * (pU u).toReal)⁻¹ • ((2 * (pU u).toReal) • (K *ᵥ L u)) := by
          rw [smul_smul, inv_mul_cancel₀ h2p, one_smul]
      _ = (2 * (pU u).toReal)⁻¹ • (((pU u).toReal * (∑ k : U, ξ k) - ξ u) • sqrtVec pX) := by
          rw [hlin]
      _ = γ • sqrtVec pX := by rw [smul_smul]; congr 1; simp only [γ, div_eq_inv_mul]
  have hγ : γ = 0 := by
    have hdot := congr_arg (fun v : X → ℝ ↦ v ⬝ᵥ sqrtVec pX) hKL
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sqrtVec_self, mul_one, dotProduct_comm,
      dotProduct_mulVec_comm_of_isHermitian hK_herm, hK_eig, dotProduct_smul, smul_eq_mul,
      hortho u, mul_zero] at hdot
    exact hdot.symm
  rw [hKL, hγ, zero_smul]

/-- Existence of KKT multipliers at every primal optimum `(pU, L)` of `IsEITSICFeasible` (with
`2 ≤ Fintype.card U`, `0 < R'`, `0 < Θ'`, and symmetric `V, Λ` fixing `sqrtVec pX`): there exist
SDP-dual feasible multipliers `(ρ, ν)` satisfying full-space stationarity
`(-V + ρ • 1 + ν • Λ) *ᵥ L u = 0` on the support of `pU` and complementary slackness for the rate
and leakage constraints. -/
theorem exists_kkt_multipliers_of_optimal [Fintype U] [Fintype X] [DecidableEq X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {R' Θ' : ℝ} {pU : PMF U} {L : U → X → ℝ}
    (hU : 2 ≤ Fintype.card U) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX)
    (hR' : 0 < R') (hΘ' : 0 < Θ')
    (hfeas : IsEITSICFeasible pX Λ R' Θ' pU L)
    (hopt : eitObjective V pU L = eitOptValue U pX V Λ R' Θ') :
    ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧
      (∀ u : U, 0 < (pU u).toReal → (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L u = 0) ∧
      ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) - R') = 0 ∧
      ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) - Θ') = 0 := by
  classical
  obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ :=
    exists_sdpDual_attained_eq_mixOpt (pX := pX) (V := V) (Λ := Λ) hR' hΘ'
  have hobj_eq : eitObjective V pU L = ρ * R' + ν * Θ' := by
    rw [hopt, eitOptValue_eq_sdpDualOpt U hU hV hΛ hR' hΘ', ← hmix_eq, ← hdual_val]
  obtain ⟨hR, hΘ, hortho, _⟩ := hfeas
  set K : Matrix X X ℝ := -V + ρ • (1 : Matrix X X ℝ) + ν • Λ
  have hK_herm : K.IsHermitian := quad_isHermitian_K hV hΛ ρ ν
  have hK_psd : ∀ v : X → ℝ, v ⬝ᵥ sqrtVec pX = 0 → 0 ≤ v ⬝ᵥ (K *ᵥ v) := fun v hv ↦ by
    rw [dotProduct_K_mulVec]
    linarith [hdual.2.2 v hv]
  have hgap : (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (K *ᵥ L u))) +
      ρ * (R' - ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u)) +
      ν * (Θ' - ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) = 0 := by
    have hsum : ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (K *ᵥ L u)) =
        -eitObjective V pU L + ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u)) +
          ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) := by
      have hterm : ∀ u : U, (pU u).toReal * (L u ⬝ᵥ (K *ᵥ L u)) =
          -((pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u))) +
            ρ * ((pU u).toReal * (L u ⬝ᵥ L u)) +
            ν * ((pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) := fun u ↦ by
        rw [dotProduct_K_mulVec]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
      rfl
    rw [hsum, hobj_eq]
    ring
  have h1_nn : 0 ≤ ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (K *ᵥ L u)) :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hK_psd (L u) (hortho u))
  have h2_nn : 0 ≤ ρ * (R' - ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u)) :=
    mul_nonneg hdual.1 (sub_nonneg.mpr hR)
  have h3_nn : 0 ≤ ν * (Θ' - ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u))) :=
    mul_nonneg hdual.2.1 (sub_nonneg.mpr hΘ)
  have hK_sum0 : ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (K *ᵥ L u)) = 0 := by linarith
  have hcsR : ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) - R') = 0 := by linarith
  have hcsΘ : ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) - Θ') = 0 := by linarith
  refine ⟨ρ, ν, hdual, fun u hu ↦ ?_, hcsR, hcsΘ⟩
  have hquad0 : L u ⬝ᵥ (K *ᵥ L u) = 0 := by
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hK_psd (L k) (hortho k))).mp
        hK_sum0 u (Finset.mem_univ u)
    exact (mul_eq_zero.mp hterm0).resolve_left hu.ne'
  have hK_eig : K *ᵥ sqrtVec pX = (-1 + ρ + ν) • sqrtVec pX := by
    simp only [K, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hV_eig, hΛ_eig]
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hKL_orth : (K *ᵥ L u) ⬝ᵥ sqrtVec pX = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_of_isHermitian hK_herm, hK_eig, dotProduct_smul,
      smul_eq_mul, hortho u, mul_zero]
  have hself : (K *ᵥ L u) ⬝ᵥ (K *ᵥ L u) = 0 :=
    dotProduct_K_mulVec_eq_zero_of_quad_eq_zero hK_herm hK_psd (hortho u) hKL_orth hquad0
  exact (dotProduct_self_eq_zero_iff (K *ᵥ L u)).mp hself

end KKTConditions

/-! ### 6. Approximate Local Secrecy Capacity Formula -/

section LocalSecrecyCapacity

variable {U X : Type*}

/-- Given KKT stationarity on the support of `pU` and complementary slackness for the scaled rate
`R' = 2 R / ε²` and scaled leakage `Θ' = 2 Θ / ε²`, the scaled objective
`(ε² / 2) * eitObjective V pU L` equals `ρ * R + ν * Θ`. -/
theorem c_lic_formula_of_kkt [Fintype U] [Fintype X] [DecidableEq X]
    {V Λ : Matrix X X ℝ} {ε R Θ ρ ν : ℝ} {pU : PMF U} {L : U → X → ℝ}
    (hε : ε ≠ 0)
    (hstat : ∀ u : U, 0 < (pU u).toReal →
      (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L u = 0)
    (hcsR : ρ * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) - 2 * R / ε ^ 2) = 0)
    (hcsΘ : ν * (∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) - 2 * Θ / ε ^ 2) = 0) :
    (ε ^ 2 / 2) * eitObjective V pU L = ρ * R + ν * Θ := by
  rw [lagrangian_dual_value_eq_of_kkt hstat hcsR hcsΘ]
  field_simp [hε]

/-- Strong duality characterization of approximate local secrecy capacity: for
`2 ≤ Fintype.card U`, symmetric `V, Λ`, `ε ≠ 0`, `0 < R`, and `0 < Θ`, there exist SDP-dual
optimal multipliers `(ρ, ν)` such that
`approxLocalSecrecyCapacity U pX V Λ ε R Θ = ρ * R + ν * Θ = sdpDualOpt pX V Λ R Θ`. -/
theorem approxLocalSecrecyCapacity_eq_sdpDualOpt (U : Type*) [Fintype U] [Fintype X]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {ε R Θ : ℝ}
    (hU : 2 ≤ Fintype.card U) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ) :
    ∃ ρ ν : ℝ, IsSDPDualFeasible pX V Λ ρ ν ∧
      approxLocalSecrecyCapacity U pX V Λ ε R Θ = ρ * R + ν * Θ ∧
      ρ * R + ν * Θ = sdpDualOpt pX V Λ R Θ := by
  obtain ⟨ρ, ν, hdual, hdual_val, hmix_eq⟩ :=
    exists_sdpDual_attained_eq_mixOpt (pX := pX) (V := V) (Λ := Λ) hR hΘ
  have hopt_base : ρ * R + ν * Θ = sdpDualOpt pX V Λ R Θ := by rw [hdual_val, hmix_eq]
  have hR' : 0 < 2 * R / ε ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hε)
  have hΘ' : 0 < 2 * Θ / ε ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hε)
  have hsdp_scaled : sdpDualOpt pX V Λ (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) =
      ρ * (2 * R / ε ^ 2) + ν * (2 * Θ / ε ^ 2) := by
    have hDne : {v : ℝ | ∃ a b : ℝ, IsSDPDualFeasible pX V Λ a b ∧
        v = a * (2 * R / ε ^ 2) + b * (2 * Θ / ε ^ 2)}.Nonempty :=
      ⟨_, ρ, ν, hdual, rfl⟩
    rw [sdpDualOpt_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨ρ, ν, hdual, rfl⟩
      rintro _ ⟨a, b, ⟨ha, hb, _⟩, rfl⟩
      exact add_nonneg (mul_nonneg ha hR'.le) (mul_nonneg hb hΘ'.le)
    · refine le_csInf hDne ?_
      rintro _ ⟨a, b, hab, rfl⟩
      have hle : ρ * R + ν * Θ ≤ a * R + b * Θ := by
        rw [hopt_base, sdpDualOpt_def]
        refine csInf_le ⟨0, ?_⟩ ⟨a, b, hab, rfl⟩
        rintro _ ⟨c, d, ⟨hc, hd, _⟩, rfl⟩
        exact add_nonneg (mul_nonneg hc hR.le) (mul_nonneg hd hΘ.le)
      have hc : 0 < 2 / ε ^ 2 := div_pos two_pos (sq_pos_of_ne_zero hε)
      have hmul := mul_le_mul_of_nonneg_left hle hc.le
      calc ρ * (2 * R / ε ^ 2) + ν * (2 * Θ / ε ^ 2)
          = (2 / ε ^ 2) * (ρ * R + ν * Θ) := by ring
        _ ≤ (2 / ε ^ 2) * (a * R + b * Θ) := hmul
        _ = a * (2 * R / ε ^ 2) + b * (2 * Θ / ε ^ 2) := by ring
  refine ⟨ρ, ν, hdual, ?_, hopt_base⟩
  rw [approxLocalSecrecyCapacity_def, eitOptValue_eq_sdpDualOpt U hU hV hΛ hR' hΘ', hsdp_scaled]
  field_simp [hε]

end LocalSecrecyCapacity

end Papers.arxiv_2510_13661
