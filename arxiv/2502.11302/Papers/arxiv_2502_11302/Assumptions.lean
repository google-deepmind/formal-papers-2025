module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.Problem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Cauchy 1D Bound, Problem Assumptions, and `Fin 2` Witnesses (`arxiv-2502.11302`)

Formalizes the 1D trust-region Cauchy quadratic bound (`Lemma 4.3`), domain/noise/rank
assumptions (`AssumptionErr0`, `TrialSegInDomain`, `AssumptionSigmaJ`), and concrete `Fin 2`
witnesses for Curtis, Dezfulian, and Wächter (*An Interior-Point Algorithm for Continuous
Nonlinearly Constrained Optimization with Noisy Function and Derivative Evaluations*).

## Main declarations

- Cauchy scalar bound: `prelimQuad`, `prelimBound`, `exists_isMinOn_prelimQuad_le`,
  `prelimQuad_le_prelimBound_of_isMinOn`.
- Assumptions: `AssumptionErr0`, `TrialSegInDomain`, `trialSegInDomain_of_endpoint`,
  `AssumptionSigmaJ`, `sigmaJ_bounds_of_assumptionSigmaJ`.
- Non-vacuity `Fin 2` witnesses: `exists_isNlpKKT_witness_fin2`,
  `exists_not_isNlpKKT_witness_fin2`, `exists_isSlackInfeasStationary_witness_fin2`,
  `exists_isInfeasStationary_not_slack_witness_fin2`, `exists_isBarrierKKT_witness_fin2`,
  `exists_not_isBarrierKKT_witness_fin2`, `exists_assumptionSigmaJ_witness_fin2`.

## Source correspondence

* `body.tex`, Sections 2,
  4.2, 4.3: `Assumption 2.1`,
  `Assumption 4.3`, `(24)`, `Lemma 4.3`.

## Formalization notes

* Cauchy minimization (`body.tex:367-371`): uses closed `[0, ω]` and explicit `a = 0` guard.
* Domain assumption (`body.tex:55`): separates iterate containment in open convex `X`
  from trial-segment containment `TrialSegInDomain`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 6. Cauchy 1D Trust-Region Quadratic Bound (`Lemma 4.3`) -/

section CauchyScalarLemma

/-- Scalar Cauchy quadratic `Φ(z) = 1/2 * z^2 * a - z * b`. -/
def prelimQuad (a b z : ℝ) : ℝ := (1 / 2 : ℝ) * z ^ 2 * a - z * b

/-- Cauchy decrease upper bound with `a = 0` totalized-division guard. -/
def prelimBound (a b ω : ℝ) : ℝ :=
  if a = 0 then -(b / 2) * ω else -(b / 2) * min (b / |a|) ω

theorem prelimQuad_def (a b z : ℝ) : prelimQuad a b z = (1 / 2 : ℝ) * z ^ 2 * a - z * b := by rfl

theorem prelimBound_def (a b ω : ℝ) :
    prelimBound a b ω = if a = 0 then -(b / 2) * ω else -(b / 2) * min (b / |a|) ω := by rfl

private lemma exists_witness_prelimQuad_le (a : ℝ) {b ω : ℝ} (hb : 0 ≤ b) (hω : 0 < ω) :
    ∃ z ∈ Set.Icc 0 ω, prelimQuad a b z ≤ prelimBound a b ω := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine ⟨ω, ⟨hω.le, le_rfl⟩, ?_⟩
    rw [prelimQuad_def, prelimBound_def, ite_eq_right (fun h ↦ absurd h ha.ne)]
    have h1 : (1 / 2 : ℝ) * ω ^ 2 * a - ω * b ≤ -ω * b := by
      have : (1 / 2 : ℝ) * ω ^ 2 * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ha.le
      linarith
    have hmin : min (b / |a|) ω ≤ ω := min_le_right _ _
    have h2 : -(b / 2) * ω ≤ -(b / 2) * min (b / |a|) ω := by nlinarith [hb, hmin]
    nlinarith [hb, hω]
  · refine ⟨ω, ⟨hω.le, le_rfl⟩, ?_⟩
    simp [prelimQuad_def, prelimBound_def]
    nlinarith [hb, hω]
  · refine ⟨min (b / a) ω, ⟨le_min (div_nonneg hb ha.le) hω.le, min_le_right _ _⟩, ?_⟩
    rw [prelimQuad_def, prelimBound_def, ite_eq_right (fun h ↦ absurd h ha.ne'), abs_of_pos ha]
    rcases le_total (b / a) ω with hba | hba
    · rw [min_eq_left hba]
      have ha_ne : a ≠ 0 := ha.ne'
      have heq : (1 / 2 : ℝ) * (b / a) ^ 2 * a - b / a * b = -(b / 2) * (b / a) := by
        field_simp; ring
      exact heq.le
    · rw [min_eq_right hba]
      have hωa : ω * a ≤ b := (le_div_iff₀ ha).mp hba
      nlinarith [hω.le]

theorem exists_isMinOn_prelimQuad_le (a : ℝ) {b ω : ℝ} (hb : 0 ≤ b) (hω : 0 < ω) :
    ∃ zstar ∈ Set.Icc 0 ω,
      IsMinOn (prelimQuad a b) (Set.Icc 0 ω) zstar ∧ prelimQuad a b zstar ≤ prelimBound a b ω := by
  have hcont : ContinuousOn (prelimQuad a b) (Set.Icc 0 ω) := by unfold prelimQuad; fun_prop
  obtain ⟨zstar, hzmem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hω.le⟩⟩ hcont
  obtain ⟨zw, hzw, hle⟩ := exists_witness_prelimQuad_le a hb hω
  exact ⟨zstar, hzmem, hmin, (hmin hzw).trans hle⟩

theorem prelimQuad_le_prelimBound_of_isMinOn {a b ω zstar : ℝ} (hb : 0 ≤ b) (hω : 0 < ω)
    (hmin : IsMinOn (prelimQuad a b) (Set.Icc 0 ω) zstar) :
    prelimQuad a b zstar ≤ prelimBound a b ω := by
  obtain ⟨zw, hzw, hle⟩ := exists_witness_prelimQuad_le a hb hω
  exact (hmin hzw).trans hle

end CauchyScalarLemma

/-! ### 7. Assumptions `AssumptionErr0`, `TrialSegInDomain`, and `AssumptionSigmaJ` -/

section Assumptions

variable {n q : ℕ}

/-- Smoothness, uniform bounds, Lipschitz continuity, and deterministic noise bounds
(`Assumption 2.1`). -/
structure AssumptionErr0 (P : NlpProblem n q) (O : NoisyOracle n q)
    (ε : NoiseBounds) (X : Set (EuclideanSpace ℝ (Fin n)))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  iter_mem : ∀ k, xSeq k ∈ X
  isOpen_X : IsOpen X
  convex_X : Convex ℝ X
  contDiff_fBar0 : ContDiffOn ℝ 1 P.fBar0 X
  contDiff_cBarI : ContDiffOn ℝ 1 P.cBarI X
  bddBelow_fBar0 : ∃ fInf : ℝ, ∀ x ∈ X, fInf ≤ P.fBar0 x
  bdd_cBarI : ∃ cISup : ℝ, 0 < cISup ∧ ∀ x ∈ X, ‖P.cBarI x‖ ≤ cISup
  bdd_trueGrad0 : ∃ g0Sup : ℝ, 0 < g0Sup ∧ ∀ x ∈ X, ‖P.trueGrad0 x‖ ≤ g0Sup
  bdd_trueJacI : ∃ JSup : ℝ, 0 < JSup ∧ ∀ x ∈ X, ‖P.trueJacI x‖ ≤ JSup
  lipschitz_trueGrad0 :
    ∃ Lg : ℝ, 0 < Lg ∧ ∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖
  lipschitz_trueJacI :
    ∃ LJ : ℝ, 0 < LJ ∧ ∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖
  pos_noise : ε.IsPos
  err_f0 : ∀ x ∈ X, |P.fBar0 x - O.f0 x| ≤ ε.epsF
  err_g0 : ∀ x ∈ X, ‖P.trueGrad0 x - O.g0 x‖ ≤ ε.epsG
  err_cI : ∀ x ∈ X, ‖P.cBarI x - O.cI x‖ ≤ ε.epsC
  err_JI : ∀ x ∈ X, ‖P.trueJacI x - O.JI x‖ ≤ ε.epsJ

theorem AssumptionErr0.barrierObj_error_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (h : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X) :
    |P.trueBarrierObj μ z - O.barrierObj μ z| ≤ ε.epsF := by
  have hdiff : P.trueBarrierObj μ z - O.barrierObj μ z =
      P.fBar0 (primalX z) - O.f0 (primalX z) := by
    simp only [NlpProblem.trueBarrierObj_def, NoisyOracle.barrierObj_def]; ring
  rw [hdiff]
  exact h.err_f0 (primalX z) hx

theorem AssumptionErr0.barrierCon_error_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (h : AssumptionErr0 P O ε X xSeq)
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X) :
    ‖P.trueBarrierCon z - O.barrierCon z‖ ≤ ε.epsC := by
  have hdiff : P.trueBarrierCon z - O.barrierCon z = P.cBarI (primalX z) - O.cI (primalX z) := by
    simp only [NlpProblem.trueBarrierCon_def, NoisyOracle.barrierCon_def]; abel
  rw [hdiff]
  exact h.err_cI (primalX z) hx

theorem AssumptionErr0.barrierGrad_error_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (h : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X) :
    ‖P.trueBarrierGrad μ z - O.barrierGrad μ z‖ ≤ ε.epsG := by
  rw [NlpProblem.trueBarrierGrad_def, NoisyOracle.barrierGrad_def, norm_combinedGrad_sub]
  exact h.err_g0 (primalX z) hx

theorem AssumptionErr0.barrierJac_error_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (h : AssumptionErr0 P O ε X xSeq)
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hx : primalX z ∈ X) :
    ‖P.trueBarrierJac z - O.barrierJac z‖ ≤ ε.epsJ := by
  rw [NlpProblem.trueBarrierJac_def, NoisyOracle.barrierJac_def, l2_opNorm_combinedJac_sub]
  exact h.err_JI (primalX z) hx

/-- Segment invariance along trial steps `x_k + [0, α_k^max] d_k^x ⊆ X` (Formalization Note 5). -/
@[expose] def TrialSegInDomain (X : Set (EuclideanSpace ℝ (Fin n)))
    (zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
    (alphaMaxSeq : ℕ → ℝ) : Prop :=
  ∀ k α, α ∈ Set.Icc 0 (alphaMaxSeq k) → primalX (zSeq k) + α • primalX (dSeq k) ∈ X

theorem trialSegInDomain_of_endpoint {X : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ X)
    {zSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {alphaMaxSeq : ℕ → ℝ}
    (hx : ∀ k, primalX (zSeq k) ∈ X) (ha : ∀ k, 0 < alphaMaxSeq k)
    (hend : ∀ k, primalX (zSeq k) + alphaMaxSeq k • primalX (dSeq k) ∈ X) :
    TrialSegInDomain X zSeq dSeq alphaMaxSeq := by
  intro k α hα
  have hseg := hconv.segment_subset (hx k) (hend k)
  let t : ℝ := α / alphaMaxSeq k
  have ha_pos : 0 < alphaMaxSeq k := ha k
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hα.1 ha_pos.le, (div_le_one ha_pos).mpr hα.2⟩
  have hmem : (1 - t) • primalX (zSeq k) +
      t • (primalX (zSeq k) + alphaMaxSeq k • primalX (dSeq k)) ∈ X :=
    hseg ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have heq : (1 - t) • primalX (zSeq k) +
      t • (primalX (zSeq k) + alphaMaxSeq k • primalX (dSeq k)) =
      primalX (zSeq k) + α • primalX (dSeq k) := by
    rw [smul_add, smul_smul]; simp only [t, div_mul_cancel₀ _ ha_pos.ne']; module
  rwa [← heq]

/-- Eventual lower singular-value bound `σ_min(J_k) ≥ γ > ε_J`
(`Assumption 4.3`). -/
@[expose] def AssumptionSigmaJ (O : NoisyOracle n q) (ε : NoiseBounds)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) : Prop :=
  ∃ (kJ : ℕ) (γ : ℝ), ε.epsJ < γ ∧
    ∀ k, kJ ≤ k → γ ≤ minRowSingularValue (O.barrierJac (zSeq k))

theorem sigmaJ_bounds_of_assumptionSigmaJ {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hSig : AssumptionSigmaJ O ε zSeq) :
    0 < q ∧ ∃ (kJ : ℕ) (γ σBarJ σJ : ℝ),
      ε.epsJ < γ ∧ 0 < σBarJ ∧ 0 < σJ ∧
      (∀ k, kJ ≤ k →
        γ ≤ minRowSingularValue (O.barrierJac (zSeq k)) ∧
        γ - ε.epsJ ≤ minRowSingularValue (P.trueBarrierJac (zSeq k)) ∧
        (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ).PosDef ∧
        (O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ).PosDef ∧
        ‖(P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σBarJ ∧
        ‖(O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σJ) := by
  rcases hSig with ⟨kJ, γ, hγ_gt, hγ⟩
  have hepsJ_pos : 0 < ε.epsJ := hErr.pos_noise.2.2.2
  have hγ_pos : 0 < γ := hepsJ_pos.trans hγ_gt
  have hq : 0 < q := by
    by_contra hq0
    have hle := hγ kJ le_rfl
    simp [minRowSingularValue_def, Nat.eq_zero_of_not_pos hq0] at hle
    linarith
  let σBarJ : ℝ := ((γ - ε.epsJ) ^ 2)⁻¹
  let σJ : ℝ := (γ ^ 2)⁻¹
  have hdiff_pos : 0 < γ - ε.epsJ := sub_pos.mpr hγ_gt
  refine ⟨hq, kJ, γ, σBarJ, σJ, hγ_gt, inv_pos.mpr (sq_pos_of_pos hdiff_pos),
    inv_pos.mpr (sq_pos_of_pos hγ_pos), fun k hk ↦ ?_⟩
  have hJ_min : γ ≤ minRowSingularValue (O.barrierJac (zSeq k)) := hγ k hk
  have herr_J := hErr.barrierJac_error_le (hErr.iter_mem k)
  have hweyl := abs_minRowSingularValue_sub_le (P.trueBarrierJac (zSeq k)) (O.barrierJac (zSeq k))
  have hJbar_min : γ - ε.epsJ ≤ minRowSingularValue (P.trueBarrierJac (zSeq k)) := by
    linarith [(abs_le.mp (hweyl.trans herr_J)).1]
  refine ⟨hJ_min, hJbar_min,
    posDef_mul_transpose_of_minRowSingularValue_pos hq (hdiff_pos.trans_le hJbar_min),
    posDef_mul_transpose_of_minRowSingularValue_pos hq (hγ_pos.trans_le hJ_min),
    l2_opNorm_inv_mul_transpose_le hq hdiff_pos hJbar_min,
    l2_opNorm_inv_mul_transpose_le hq hγ_pos hJ_min⟩

end Assumptions

private lemma inner_transpose_toEuclideanLin_self {q : ℕ} {col : Type*}
    [Fintype col] (A : Matrix (Fin q) col ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    ⟪y, (A * Aᵀ).toEuclideanLin y⟫_ℝ = ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  have hadj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have heq : (A * Aᵀ).toEuclideanLin y = A.toEuclideanLin (Aᵀ.toEuclideanLin y) := by
    ext i; exact (congrFun (Matrix.mulVec_mulVec y.ofLp A Aᵀ) i).symm
  rw [heq, hadj, LinearMap.adjoint_inner_right]

/-! ### 8. Concrete `Fin 2` Witnesses -/

section Witnesses

private def witnessProblemFin2 : NlpProblem 2 2 where
  fBar0 x := x 0 ^ 2 / 2 + x 1 ^ 2 / 2 - 2 * x 0
  cBarI x := WithLp.toLp 2 ![x 0 + x 1 - 1, x 0 - x 1 - 1]

private lemma hasFDerivAt_fin2_of_linear (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdiff : ∀ x y : EuclideanSpace ℝ (Fin 2),
      c (x + y) - c x - (M.toEuclideanLin y) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt c (LinearMap.toContinuousLinearMap M.toEuclideanLin) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [show (fun y ↦ c (x + y) - c x - (LinearMap.toContinuousLinearMap M.toEuclideanLin) y) =
    fun _ ↦ 0 from funext fun y ↦ hdiff x y]
  exact Asymptotics.isLittleO_zero _ _

private lemma trueJacI_fin2_of_linear (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdiff : ∀ x y : EuclideanSpace ℝ (Fin 2),
      c (x + y) - c x - (M.toEuclideanLin y) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (NlpProblem.mk (fun _ ↦ 0) c).trueJacI x = M := by
  have hc := hasFDerivAt_fin2_of_linear c M hdiff x
  ext i j
  rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]
  change (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = M i j
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext k; simp [PiLp.single_apply, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rfl

private lemma hasFDerivAt_witness_fBar0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessProblemFin2.fBar0
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x 0 - 2, x 1])) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsq0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ 2 / 2) ((x 0) • p0) x := by
    have hpow := ((hasDerivAt_pow 2 (x 0)).div_const 2).comp_hasFDerivAt
      (f := p0) x p0.hasFDerivAt
    have hd0 : (((2 : ℕ) : ℝ) * x 0 ^ (2 - 1) / 2) = x 0 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rwa [hd0] at hpow
  have hsq1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2 / 2) ((x 1) • p1) x := by
    have hpow := ((hasDerivAt_pow 2 (x 1)).div_const 2).comp_hasFDerivAt
      (f := p1) x p1.hasFDerivAt
    have hd1 : (((2 : ℕ) : ℝ) * x 1 ^ (2 - 1) / 2) = x 1 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    rwa [hd1] at hpow
  have hf : HasFDerivAt witnessProblemFin2.fBar0
      (x 0 • p0 + x 1 • p1 - (2 : ℝ) • p0) x :=
    (hsq0.add hsq1).sub (p0.hasFDerivAt.const_smul (2 : ℝ))
  have hd_eq : x 0 • p0 + x 1 • p1 - (2 : ℝ) • p0 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![x 0 - 2, x 1]) := by
    ext h
    simp [p0, p1, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  rwa [hd_eq] at hf

private lemma witness_diff_cBarI (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ witnessProblemFin2.cBarI x :=
  (hasFDerivAt_fin2_of_linear witnessProblemFin2.cBarI (Matrix.of ![![1, 1], ![1, -1]])
    (fun u y ↦ by
      ext i; fin_cases i <;>
        simp [witnessProblemFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
    x).differentiableAt

private lemma witness_trueGrad0_eq (x : EuclideanSpace ℝ (Fin 2)) :
    witnessProblemFin2.trueGrad0 x = WithLp.toLp 2 ![x 0 - 2, x 1] := by
  rw [NlpProblem.trueGrad0_def]
  simpa using (hasFDerivAt_witness_fBar0 x).hasGradientAt.gradient

private lemma witness_trueJacI_eq (x : EuclideanSpace ℝ (Fin 2)) :
    witnessProblemFin2.trueJacI x = Matrix.of ![![1, 1], ![1, -1]] := by
  have h := trueJacI_fin2_of_linear witnessProblemFin2.cBarI
    (Matrix.of ![![1, 1], ![1, -1]]) (fun u y ↦ ?_) x
  · rw [NlpProblem.trueJacI_def] at h ⊢; exact h
  ext i
  fin_cases i <;>
    simp [witnessProblemFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem exists_isNlpKKT_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (x y : EuclideanSpace ℝ (Fin 2)),
      P.IsNlpKKT x y ∧ P.trueGrad0 x ≠ 0 := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  refine ⟨witnessProblemFin2, x, y, ⟨(hasFDerivAt_witness_fBar0 x).differentiableAt,
    witness_diff_cBarI x, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i
    rw [witness_trueGrad0_eq, witness_trueJacI_eq]
    fin_cases i <;> simp [x, y]
    norm_num
  · intro i; fin_cases i <;> simp [witnessProblemFin2, x]
  · intro i; fin_cases i <;> simp [y]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      witnessProblemFin2, x, y]
  · intro h
    rw [witness_trueGrad0_eq] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x] at h0
    norm_num at h0

theorem exists_not_isNlpKKT_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (x y : EuclideanSpace ℝ (Fin 2)), ¬ P.IsNlpKKT x y := by
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨witnessProblemFin2, x, y, fun h ↦ ?_⟩
  have h0 := congrFun h.2.2.1 0
  rw [witness_trueGrad0_eq, witness_trueJacI_eq] at h0
  simp [x, y] at h0

private def witnessInfeasProblemFin2 : NlpProblem 2 2 where
  fBar0 _ := 0
  cBarI x := WithLp.toLp 2 ![x 0 + x 1 - 2, -(x 0 + x 1) + 4]

private lemma witnessInfeas_diff_cBarI (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ witnessInfeasProblemFin2.cBarI x :=
  (hasFDerivAt_fin2_of_linear witnessInfeasProblemFin2.cBarI (Matrix.of ![![1, 1], ![-1, -1]])
    (fun u y ↦ by
      ext i; fin_cases i <;>
        simp [witnessInfeasProblemFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
    x).differentiableAt

private lemma witnessInfeas_trueJacI_eq (x : EuclideanSpace ℝ (Fin 2)) :
    witnessInfeasProblemFin2.trueJacI x = Matrix.of ![![1, 1], ![-1, -1]] := by
  have h := trueJacI_fin2_of_linear witnessInfeasProblemFin2.cBarI
    (Matrix.of ![![1, 1], ![-1, -1]]) (fun u y ↦ ?_) x
  · rw [NlpProblem.trueJacI_def] at h ⊢; exact h
  ext i
  fin_cases i <;>
    simp [witnessInfeasProblemFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem exists_isSlackInfeasStationary_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (x s : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ (P.cBarI x + s) i) ∧
      P.IsSlackInfeasStationary x s ∧ P.IsStrictInfeasStationary x := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let s : EuclideanSpace ℝ (Fin 2) := 0
  have hs : ∀ i, 0 ≤ s i := fun _ ↦ le_rfl
  have hc : ∀ i, 0 ≤ (witnessInfeasProblemFin2.cBarI x + s) i := fun i ↦ by
    fin_cases i <;> simp [witnessInfeasProblemFin2, x, s] <;> norm_num
  have hstat : witnessInfeasProblemFin2.IsSlackInfeasStationary x s := by
    refine ⟨witnessInfeas_diff_cBarI x, ?_, ?_⟩
    · ext j
      rw [witnessInfeas_trueJacI_eq]
      fin_cases j <;>
        simp [witnessInfeasProblemFin2, x, s] <;> norm_num
    · ext i; simp [diagMat_def, s]
  refine ⟨witnessInfeasProblemFin2, x, s, hs, hc, hstat, hstat.isInfeasStationary hs hc, ?_⟩
  intro hle
  have h0 := hle 0
  simp [witnessInfeasProblemFin2, x] at h0
  norm_num at h0

theorem exists_isInfeasStationary_not_slack_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (x s : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ (P.cBarI x + s) i) ∧
      P.IsInfeasStationary x ∧ ¬ P.IsSlackInfeasStationary x s := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  refine ⟨witnessInfeasProblemFin2, x, s, ?_, ?_, ⟨witnessInfeas_diff_cBarI x, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [s]
  · intro i; fin_cases i <;> simp [witnessInfeasProblemFin2, x, s] <;> norm_num
  · ext j
    rw [witnessInfeas_trueJacI_eq]
    fin_cases j <;>
      simp [witnessInfeasProblemFin2, x, posPartVec_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> norm_num
  · intro hstat
    have h0 := congrFun hstat.2.2 0
    simp [diagMat_def, Matrix.mulVec_diagonal, witnessInfeasProblemFin2, x, s] at h0
    norm_num at h0

theorem exists_isBarrierKKT_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (μ : ℝ) (x s y : EuclideanSpace ℝ (Fin 2)),
      0 < μ ∧ P.cBarI x ≠ 0 ∧ P.IsBarrierKKT μ x s y := by
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let s : EuclideanSpace ℝ (Fin 2) := onesVec 2
  let y : EuclideanSpace ℝ (Fin 2) := onesVec 2
  refine ⟨witnessProblemFin2, 1, x, s, y, zero_lt_one, ?_,
    ⟨(hasFDerivAt_witness_fBar0 x).differentiableAt, witness_diff_cBarI x, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [witnessProblemFin2, x] at h0'
  · ext j
    rw [witness_trueGrad0_eq, witness_trueJacI_eq]
    fin_cases j <;> simp [x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · intro i; simp [s, y]
  · ext i; fin_cases i <;> simp [witnessProblemFin2, x, s]
  · intro i; simp [s]

theorem exists_not_isBarrierKKT_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (μ : ℝ) (x s y : EuclideanSpace ℝ (Fin 2)),
      ¬ P.IsBarrierKKT μ x s y := by
  refine ⟨witnessProblemFin2, 1, 0, onesVec 2, 0, fun h ↦ ?_⟩
  have h0 := h.2.2.2.1 0
  simp [onesVec_apply] at h0

theorem exists_assumptionSigmaJ_witness_fin2 :
    ∃ (O : NoisyOracle 2 2) (ε : NoiseBounds)
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      ε.IsPos ∧ AssumptionSigmaJ O ε zSeq ∧
      ∀ k, (3 : ℝ) / 2 ≤ minRowSingularValue (O.barrierJac (zSeq k)) := by
  let J0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  let O : NoisyOracle 2 2 :=
    { f0 := fun _ ↦ 0, g0 := fun _ ↦ 0, cI := fun _ ↦ 0, JI := fun _ ↦ J0 }
  let ε : NoiseBounds := ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4⟩
  let z0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := mkPrimal 0 (onesVec 2)
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun _ ↦ z0
  have hgram : ∀ k, O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ = (3 : ℝ) • 1 := by
    intro k
    rw [NoisyOracle.barrierJac_def, combinedJac_mul_transpose]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [O, J0, zSeq, z0] <;> norm_num
  have hmin : ∀ k, (3 : ℝ) / 2 ≤ minRowSingularValue (O.barrierJac (zSeq k)) := by
    intro k
    refine le_minRowSingularValue_of_forall (by simp) _ fun y ↦ ?_
    have hsq : ‖(O.barrierJac (zSeq k))ᵀ.toEuclideanLin y‖ ^ 2 = 3 * ‖y‖ ^ 2 := by
      rw [← inner_transpose_toEuclideanLin_self, hgram k]
      simp [inner_smul_right]
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, hsq]
    nlinarith [sq_nonneg ‖y‖]
  refine ⟨O, ε, zSeq, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨0, 3 / 2, by norm_num, fun k _ ↦ hmin k⟩, hmin⟩

end Witnesses


end

end Papers.arxiv_2502_11302
